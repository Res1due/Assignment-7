/**
 * SSELib.cpp
 * @author kisslune 
 */

#include "SSEHeader.h"
#include "Util/Options.h"
#include <algorithm>

using namespace SVF;
using namespace SVFUtil;
using namespace llvm;
using namespace z3;

void SSE::reachability(const ICFGEdge* curEdge, const ICFGNode* snk) {
    const ICFGEdgeStackPair state(curEdge, callstack);
    if (!visited.insert(state).second)
        return;

    path.push_back(curEdge);
    const ICFGNode* node = curEdge->getDstNode();
    if (node == snk) {
        collectAndTranslatePath();
    } else {
        for (const ICFGEdge* next : node->getOutEdges()) {
            if (next->isCallCFGEdge()) {
                if (std::find(callstack.begin(), callstack.end(), node) != callstack.end())
                    continue;
                callstack.push_back(node);
                reachability(next, snk);
                callstack.pop_back();
            } else if (next->isRetCFGEdge()) {
                const auto* site = SVFUtil::cast<RetICFGNode>(next->getDstNode())->getCallICFGNode();
                if (callstack.empty() || callstack.back() != site)
                    continue;
                callstack.pop_back();
                reachability(next, snk);
                callstack.push_back(site);
            } else {
                reachability(next, snk);
            }
        }
    }
    path.pop_back();
    visited.erase(state);
}

void SSE::collectAndTranslatePath() {
    std::ostringstream out;
    out << "START";
    for (const ICFGEdge* edge : path)
        out << "->" << edge->getDstNode()->getId();
    out << "->END";
    paths.insert(out.str());

    if (translatePath(path) && getSolver().check() == z3::sat)
        assertchecking(path.back()->getDstNode());
    resetSolver();
    z3Mgr->resetZ3ExprMap();
}

void SSE::handleCall(const CallCFGEdge* edge) {
    const auto& params = edge->getCallPEs();
    std::vector<expr> actuals;
    for (const CallPE* param : params)
        actuals.push_back(getZ3Expr(param->getRHSVarID()));
    pushCallingCtx(edge->getSrcNode());
    for (size_t i = 0; i < params.size(); ++i)
        addToSolver(getZ3Expr(params[i]->getLHSVarID()) == actuals[i]);
}

void SSE::handleRet(const RetCFGEdge* edge) {
    const RetPE* ret = edge->getRetPE();
    if (ret) {
        expr value = getZ3Expr(ret->getRHSVarID());
        popCallingCtx();
        addToSolver(getZ3Expr(ret->getLHSVarID()) == value);
    } else {
        popCallingCtx();
    }
}

bool SSE::handleBranch(const IntraCFGEdge* edge) {
    expr cond = getZ3Expr(edge->getCondition()->getId());
    auto* modules = LLVMModuleSet::getLLVMModuleSet();
    const auto* inst = modules->getLLVMValue(edge->getSrcNode());
    if (const auto* sw = llvm::dyn_cast<llvm::SwitchInst>(inst)) {
        const auto* dest = llvm::cast<llvm::Instruction>(
            modules->getLLVMValue(edge->getDstNode()))->getParent();
        expr matches = getCtx().bool_val(false);
        expr isDefault = getCtx().bool_val(true);
        for (const auto& arm : sw->cases()) {
            expr value = getCtx().int_val(arm.getCaseValue()->getSExtValue());
            isDefault = isDefault && cond != value;
            if (arm.getCaseSuccessor() == dest)
                matches = matches || cond == value;
        }
        if (sw->getDefaultDest() == dest)
            matches = matches || isDefault;
        addToSolver(matches);
    } else {
        addToSolver(cond == getCtx().int_val(static_cast<int64_t>(edge->getSuccessorCondValue())));
    }
    return getSolver().check() == z3::sat;
}

bool SSE::handleNonBranch(const IntraCFGEdge* edge) {
    const ICFGNode* dstNode = edge->getDstNode();
    const ICFGNode* srcNode = edge->getSrcNode();
    DBOP(if(!SVFUtil::isa<CallICFGNode>(dstNode) && !SVFUtil::isa<RetICFGNode>(dstNode)) std::cout << "\n## Analyzing "<< dstNode->toString() << "\n");

    for (const SVFStmt *stmt : dstNode->getSVFStmts())
    {
        if (const AddrStmt *addr = SVFUtil::dyn_cast<AddrStmt>(stmt))
        {
            addToSolver(getZ3Expr(addr->getLHSVarID()) == getMemObjAddress(addr->getRHSVarID()));
        }
        else if (const CopyStmt *copy = SVFUtil::dyn_cast<CopyStmt>(stmt))
        {
            addToSolver(getZ3Expr(copy->getLHSVarID()) == getZ3Expr(copy->getRHSVarID()));
        }
        else if (const LoadStmt *load = SVFUtil::dyn_cast<LoadStmt>(stmt))
        {
            addToSolver(getZ3Expr(load->getLHSVarID()) == z3Mgr->loadValue(getZ3Expr(load->getRHSVarID())));
        }
        else if (const StoreStmt *store = SVFUtil::dyn_cast<StoreStmt>(stmt))
        {
            z3Mgr->storeValue(getZ3Expr(store->getLHSVarID()), getZ3Expr(store->getRHSVarID()));
        }
        else if (const GepStmt *gep = SVFUtil::dyn_cast<GepStmt>(stmt))
        {
            expr base = getZ3Expr(gep->getRHSVarID());
            auto offset = z3Mgr->getGepOffset(gep, callingCtx);
            addToSolver(getZ3Expr(gep->getLHSVarID()) == z3Mgr->getGepObjAddress(base, offset));
        }
            /// Given a CmpStmt "r = a > b"
            /// cmp->getOpVarID(0)/cmp->getOpVarID(1) returns the first/second operand, i.e., "a" and "b"
            /// cmp->getResID() returns the result operand "r" and cmp->getPredicate() gives you the predicate ">"
            /// Find the comparison predicates in "class CmpStmt:Predicate" under SVF/svf/include/SVFIR/SVFStatements.h
            /// You are only required to handle integer predicates, including ICMP_EQ, ICMP_NE, ICMP_UGT, ICMP_UGE, ICMP_ULT, ICMP_ULE, ICMP_SGT, ICMP_SGE, ICMP_SLE, ICMP_SLT
            /// We assume integer-overflow-free in this assignment
        else if (const CmpStmt *cmp = SVFUtil::dyn_cast<CmpStmt>(stmt))
        {
            expr lhs = getZ3Expr(cmp->getOpVarID(0));
            expr rhs = getZ3Expr(cmp->getOpVarID(1));
            const auto pred = cmp->getPredicate();
            if (pred >= CmpStmt::ICMP_UGT && pred <= CmpStmt::ICMP_ULE) {
                const auto* type = LLVMModuleSet::getLLVMModuleSet()->getLLVMValue(cmp->getOpVar(0))->getType();
                if (type->isIntegerTy()) {
                    unsigned width = type->getIntegerBitWidth();
                    lhs = bv2int(int2bv(width, lhs), false);
                    rhs = bv2int(int2bv(width, rhs), false);
                }
            }
            expr result(getCtx());
            switch (pred) {
                case CmpStmt::ICMP_EQ: result = lhs == rhs; break;
                case CmpStmt::ICMP_NE: result = lhs != rhs; break;
                case CmpStmt::ICMP_UGT: case CmpStmt::ICMP_SGT: result = lhs > rhs; break;
                case CmpStmt::ICMP_UGE: case CmpStmt::ICMP_SGE: result = lhs >= rhs; break;
                case CmpStmt::ICMP_ULT: case CmpStmt::ICMP_SLT: result = lhs < rhs; break;
                case CmpStmt::ICMP_ULE: case CmpStmt::ICMP_SLE: result = lhs <= rhs; break;
                default: continue; // Only integer comparisons are modeled.
            }
            addToSolver(getZ3Expr(cmp->getResID()) ==
                        ite(result, getCtx().int_val(1), getCtx().int_val(0)));
        }
        else if (const BinaryOPStmt *binary = SVFUtil::dyn_cast<BinaryOPStmt>(stmt))
        {
            expr op0 = getZ3Expr(binary->getOpVarID(0));
            expr op1 = getZ3Expr(binary->getOpVarID(1));
            expr res = getZ3Expr(binary->getResID());
            switch (binary->getOpcode())
            {
                case BinaryOperator::Add:
                    addToSolver(res == op0 + op1);
                    break;
                case BinaryOperator::Sub:
                    addToSolver(res == op0 - op1);
                    break;
                case BinaryOperator::Mul:
                    addToSolver(res == op0 * op1);
                    break;
                case BinaryOperator::SDiv:
                    addToSolver(res == op0 / op1);
                    break;
                case BinaryOperator::SRem:
                    addToSolver(res == op0 % op1);
                    break;
                case BinaryOperator::Xor:
                    addToSolver(res == bv2int(int2bv(32, op0) ^ int2bv(32, op1), 1));
                    break;
                case BinaryOperator::And:
                    addToSolver(res == bv2int(int2bv(32, op0) & int2bv(32, op1), 1));
                    break;
                case BinaryOperator::Or:
                    addToSolver(res == bv2int(int2bv(32, op0) | int2bv(32, op1), 1));
                    break;
                case BinaryOperator::AShr:
                    addToSolver(res == bv2int(ashr(int2bv(32, op0), int2bv(32, op1)), 1));
                    break;
                case BinaryOperator::Shl:
                    addToSolver(res == bv2int(shl(int2bv(32, op0), int2bv(32, op1)), 1));
                    break;
                default:
                    assert(false && "implement this part");
            }
        }
        else if (const BranchStmt *br = SVFUtil::dyn_cast<BranchStmt>(stmt))
        {
            DBOP(std::cout << "\t skip handled when traversal Conditional IntraCFGEdge \n");
        }
        else if (const SelectStmt *select = SVFUtil::dyn_cast<SelectStmt>(stmt)) {
            expr res = getZ3Expr(select->getResID());
            expr tval = getZ3Expr(select->getTrueValue()->getId());
            expr fval = getZ3Expr(select->getFalseValue()->getId());
            expr cond = getZ3Expr(select->getCondition()->getId());
            addToSolver(res == ite(cond == getCtx().int_val(1), tval, fval));
        }
        else if (const PhiStmt *phi = SVFUtil::dyn_cast<PhiStmt>(stmt)) {
            expr res = getZ3Expr(phi->getResID());
            bool opINodeFound = false;
            for(u32_t i = 0; i < phi->getOpVarNum(); i++){
                assert(srcNode && "we don't have a predecessor ICFGNode?");
                if (srcNode->getFun()->postDominate(srcNode->getBB(),phi->getOpICFGNode(i)->getBB()))
                {
                    expr ope = getZ3Expr(phi->getOpVar(i)->getId());
                    addToSolver(res == ope);
                    opINodeFound = true;
                }
            }
            assert(opINodeFound && "predecessor ICFGNode of this PhiStmt not found?");
        }
    }

    return true;
}

/// Traverse each program path
bool SSE::translatePath(std::vector<const ICFGEdge*>& path) {
    for (const ICFGEdge* edge : path) {
        if (const IntraCFGEdge* intraEdge = SVFUtil::dyn_cast<IntraCFGEdge>(edge)) {
            if (handleIntra(intraEdge) == false)
                return false;
        }
        else if (const CallCFGEdge* call = SVFUtil::dyn_cast<CallCFGEdge>(edge)) {
            handleCall(call);
        }
        else if (const RetCFGEdge* ret = SVFUtil::dyn_cast<RetCFGEdge>(edge)) {
            handleRet(ret);
        }
        else
            assert(false && "what other edges we have?");
    }

    return true;
}

/// Program entry
void SSE::analyse() {
    for (const ICFGNode* src : identifySources()) {
        assert(SVFUtil::isa<GlobalICFGNode>(src) && "reachability should start with GlobalICFGNode!");
        for (const ICFGNode* sink : identifySinks()) {
            const IntraCFGEdge startEdge(nullptr, const_cast<ICFGNode*>(src));
            /// start traversing from the entry to each assertion and translate each path
            reachability(&startEdge, sink);
            resetSolver();
        }
    }
}