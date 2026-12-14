package impl;

import generated.Splc;
import impl.ir.Inst;
import impl.ir.IrType;
import impl.ir.Operand;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;

final class Expressions {
    private final Generation g;

    Expressions(Generation g) {
        this.g = g;
    }

    private static Splc.ExpressionContext unwrapParens(Splc.ExpressionContext ctx) {
        Splc.ExpressionContext cur = ctx;
        while (cur instanceof Splc.ParenExprContext paren) {
            cur = paren.expression();
        }
        return cur;
    }

    Value emitValue(Splc.ExpressionContext rawCtx) {
        Splc.ExpressionContext ctx = unwrapParens(rawCtx);
        if (ctx instanceof Splc.NumberExprContext number) {
            int val = (int) Long.parseLong(number.getText());
            return new Value(Type.Int.INSTANCE, Operand.i32(val));
        }
        if (ctx instanceof Splc.NameExprContext || ctx instanceof Splc.IndexExprContext
                || ctx instanceof Splc.MemberExprContext) {
            return g.storage.load(g.storage.emitAddress(ctx));
        }
        if (ctx instanceof Splc.AssignExprContext assign) {
            return emitAssignChain(assign);
        }
        if (ctx instanceof Splc.CallExprContext call) {
            return emitCall(call);
        }
        if (ctx instanceof Splc.UnaryExprContext unary) {
            return emitUnaryChain(unary);
        }
        if (ctx instanceof Splc.PowerExprContext power) {
            return emitPowerChain(power);
        }
        if (ctx instanceof Splc.ProductExprContext || ctx instanceof Splc.SumExprContext
                || ctx instanceof Splc.OrderExprContext || ctx instanceof Splc.EqualityExprContext) {
            return emitLeftAssociativeBinary(ctx);
        }
        if (ctx instanceof Splc.AndExprContext) {
            return emitShortCircuitChain(ctx, true);
        }
        if (ctx instanceof Splc.OrExprContext) {
            return emitShortCircuitChain(ctx, false);
        }
        throw Generation.pending("B/expression", ctx);
    }

    private Value emitAssignChain(Splc.AssignExprContext top) {
        // Right-associative: a = b = c evaluates addresses left-to-right, then stores right-to-left.
        List<Address> targets = new ArrayList<>();
        Splc.ExpressionContext cur = top;
        while (cur instanceof Splc.AssignExprContext assign) {
            targets.add(g.storage.emitAddress(assign.expression(0)));
            cur = unwrapParens(assign.expression(1));
        }
        Value rhs = emitValue(cur);
        for (int i = targets.size() - 1; i >= 0; --i) {
            g.storage.store(targets.get(i), rhs);
        }
        return rhs;
    }

    private Value emitPowerChain(Splc.PowerExprContext top) {
        // Right-associative: a ^ b ^ c = a ^ (b ^ c). Evaluate operands left-to-right, combine right-to-left.
        List<Operand> operands = new ArrayList<>();
        Splc.ExpressionContext cur = top;
        while (cur instanceof Splc.PowerExprContext p) {
            operands.add(emitValue(p.expression(0)).operand());
            cur = unwrapParens(p.expression(1));
        }
        Operand acc = emitValue(cur).operand();
        for (int i = operands.size() - 1; i >= 0; --i) {
            acc = g.ir.call(IrType.I32.INSTANCE, "@__spl_pow", List.of(operands.get(i), acc));
        }
        return new Value(Type.Int.INSTANCE, acc);
    }

    private Value emitUnaryChain(Splc.UnaryExprContext top) {
        // Unwind deep unary chains (+, -, !) iteratively to avoid Java call-stack overflow.
        Deque<Splc.UnaryExprContext> ops = new ArrayDeque<>();
        Splc.ExpressionContext cur = top;
        while (cur instanceof Splc.UnaryExprContext u) {
            ops.push(u);
            cur = unwrapParens(u.expression());
        }
        Value val;
        if (!ops.isEmpty() && ops.peek().MINUS() != null && cur instanceof Splc.NumberExprContext num) {
            ops.pop();
            int neg = (int) (-Long.parseLong(num.getText()));
            val = new Value(Type.Int.INSTANCE, Operand.i32(neg));
        } else {
            val = emitValue(cur);
        }
        while (!ops.isEmpty()) {
            Splc.UnaryExprContext u = ops.pop();
            if (u.PLUS() != null) continue;
            if (u.MINUS() != null) {
                Operand.Local neg = g.ir.binary(Inst.BinOp.SUB, IrType.I32.INSTANCE,
                        Operand.i32(0), val.operand());
                val = new Value(Type.Int.INSTANCE, neg);
            } else {
                Operand.Local isZero = g.ir.icmp(Inst.CmpPred.EQ, val.operand(), Operand.i32(0));
                val = booleanValue(isZero);
            }
        }
        return val;
    }

    private record BinaryStep(Inst.BinOp binOp, Inst.CmpPred cmpPred, Splc.ExpressionContext rhs) {}

    private Value emitLeftAssociativeBinary(Splc.ExpressionContext top) {
        // Iteratively unwind left spine of + / - / * / / / % / comparisons / equality in O(1) call stack.
        Deque<BinaryStep> steps = new ArrayDeque<>();
        Splc.ExpressionContext cur = top;
        while (true) {
            cur = unwrapParens(cur);
            if (cur instanceof Splc.SumExprContext sum) {
                Inst.BinOp op = sum.PLUS() != null ? Inst.BinOp.ADD : Inst.BinOp.SUB;
                steps.push(new BinaryStep(op, null, sum.expression(1)));
                cur = sum.expression(0);
            } else if (cur instanceof Splc.ProductExprContext prod) {
                Inst.BinOp op = switch (prod.getChild(1).getText()) {
                    case "*" -> Inst.BinOp.MUL;
                    case "/" -> Inst.BinOp.SDIV;
                    case "%" -> Inst.BinOp.SREM;
                    default -> throw Generation.pending("B/product", prod);
                };
                steps.push(new BinaryStep(op, null, prod.expression(1)));
                cur = prod.expression(0);
            } else if (cur instanceof Splc.OrderExprContext order) {
                steps.push(new BinaryStep(null, orderPred(order), order.expression(1)));
                cur = order.expression(0);
            } else if (cur instanceof Splc.EqualityExprContext eq) {
                Inst.CmpPred pred = eq.EQ() != null ? Inst.CmpPred.EQ : Inst.CmpPred.NE;
                steps.push(new BinaryStep(null, pred, eq.expression(1)));
                cur = eq.expression(0);
            } else {
                break;
            }
        }
        Operand acc = emitValue(cur).operand();
        while (!steps.isEmpty()) {
            BinaryStep step = steps.pop();
            Operand right = emitValue(step.rhs()).operand();
            if (step.binOp() != null) {
                acc = emitSafeIntBinary(step.binOp(), acc, right);
            } else {
                acc = booleanValue(g.ir.icmp(step.cmpPred(), acc, right)).operand();
            }
        }
        return new Value(Type.Int.INSTANCE, acc);
    }

    private Operand emitSafeIntBinary(Inst.BinOp op, Operand left, Operand right) {
        if (left instanceof Operand.IntConst lc && right instanceof Operand.IntConst rc) {
            int a = lc.asI32(), b = rc.asI32();
            switch (op) {
                case ADD -> { return Operand.i32(a + b); }
                case SUB -> { return Operand.i32(a - b); }
                case MUL -> { return Operand.i32(a * b); }
                case SDIV -> {
                    if (b != 0) return Operand.i32(a == Integer.MIN_VALUE && b == -1 ? Integer.MIN_VALUE : a / b);
                }
                case SREM -> {
                    if (b != 0) return Operand.i32(b == -1 ? 0 : a % b);
                }
                default -> {}
            }
        }
        if (op == Inst.BinOp.SDIV || op == Inst.BinOp.SREM) {
            // Fast path: non-zero, non-(-1) constant divisor can never trigger INT_MIN / -1 overflow.
            if (right instanceof Operand.IntConst c && c.asI32() != 0 && c.asI32() != -1) {
                return g.ir.binary(op, IrType.I32.INSTANCE, left, right);
            }
            if (op == Inst.BinOp.SREM) {
                // For y == -1, x % -1 == 0 == x % 1 for every int32 (including INT_MIN), avoiding x86 idivl SIGFPE.
                Operand.Local isNegOne = g.ir.icmp(Inst.CmpPred.EQ, right, Operand.i32(-1));
                Operand.Local safeDiv = selectI32(isNegOne, Operand.i32(1), right);
                return g.ir.binary(Inst.BinOp.SREM, IrType.I32.INSTANCE, left, safeDiv);
            } else {
                // For x == INT_MIN && y == -1, two's-complement wrapping quotient is INT_MIN == INT_MIN / 1.
                Operand.Local isMin = g.ir.icmp(Inst.CmpPred.EQ, left, Operand.i32(Integer.MIN_VALUE));
                Operand.Local isNegOne = g.ir.icmp(Inst.CmpPred.EQ, right, Operand.i32(-1));
                Operand.Local ovf = g.ir.binary(Inst.BinOp.AND, IrType.I1.INSTANCE, isMin, isNegOne);
                Operand.Local safeDiv = selectI32(ovf, Operand.i32(1), right);
                return g.ir.binary(Inst.BinOp.SDIV, IrType.I32.INSTANCE, left, safeDiv);
            }
        }
        return g.ir.binary(op, IrType.I32.INSTANCE, left, right);
    }

    private Operand.Local selectI32(Operand condI1, Operand tVal, Operand fVal) {
        Operand.Local dest = g.ir.freshSelect(IrType.I32.INSTANCE, condI1, tVal, fVal);
        return dest;
    }

    void emitBranch(Splc.ExpressionContext rawCtx, String yesLabel, String noLabel) {
        Splc.ExpressionContext ctx = unwrapParens(rawCtx);
        if (ctx instanceof Splc.UnaryExprContext unary && unary.NOT() != null) {
            boolean invert = false;
            Splc.ExpressionContext cur = ctx;
            while (cur instanceof Splc.UnaryExprContext u && u.NOT() != null) {
                invert = !invert;
                cur = unwrapParens(u.expression());
            }
            emitBranch(cur, invert ? noLabel : yesLabel, invert ? yesLabel : noLabel);
            return;
        }
        if (ctx instanceof Splc.AndExprContext) {
            List<Splc.ExpressionContext> terms = unwindLogical(ctx, true);
            for (int i = 0; i < terms.size() - 1; i++) {
                String nextLabel = g.ir.freshLabel();
                emitBranch(terms.get(i), nextLabel, noLabel);
                g.ir.startBlock(nextLabel);
            }
            emitBranch(terms.get(terms.size() - 1), yesLabel, noLabel);
            return;
        }
        if (ctx instanceof Splc.OrExprContext) {
            List<Splc.ExpressionContext> terms = unwindLogical(ctx, false);
            for (int i = 0; i < terms.size() - 1; i++) {
                String nextLabel = g.ir.freshLabel();
                emitBranch(terms.get(i), yesLabel, nextLabel);
                g.ir.startBlock(nextLabel);
            }
            emitBranch(terms.get(terms.size() - 1), yesLabel, noLabel);
            return;
        }
        Operand cond = emitConditionI1(ctx);
        g.ir.branch(cond, yesLabel, noLabel);
    }

    private static List<Splc.ExpressionContext> unwindLogical(Splc.ExpressionContext top, boolean isAnd) {
        Deque<Splc.ExpressionContext> rhsStack = new ArrayDeque<>();
        Splc.ExpressionContext cur = top;
        while (true) {
            cur = unwrapParens(cur);
            if (isAnd && cur instanceof Splc.AndExprContext and) {
                rhsStack.push(and.expression(1));
                cur = and.expression(0);
            } else if (!isAnd && cur instanceof Splc.OrExprContext or) {
                rhsStack.push(or.expression(1));
                cur = or.expression(0);
            } else {
                break;
            }
        }
        List<Splc.ExpressionContext> terms = new ArrayList<>(1 + rhsStack.size());
        terms.add(cur);
        while (!rhsStack.isEmpty()) terms.add(rhsStack.pop());
        return terms;
    }

    Operand emitConditionI1(Splc.ExpressionContext rawCtx) {
        Splc.ExpressionContext ctx = unwrapParens(rawCtx);
        if (ctx instanceof Splc.NumberExprContext num) {
            int val = (int) Long.parseLong(num.getText());
            return Operand.i1(val != 0);
        }
        if (ctx instanceof Splc.OrderExprContext order) {
            return emitComparisonI1(orderPred(order), order.expression(0), order.expression(1));
        }
        if (ctx instanceof Splc.EqualityExprContext eq) {
            Inst.CmpPred pred = eq.EQ() != null ? Inst.CmpPred.EQ : Inst.CmpPred.NE;
            return emitComparisonI1(pred, eq.expression(0), eq.expression(1));
        }
        if (ctx instanceof Splc.UnaryExprContext unary && unary.NOT() != null) {
            boolean invert = false;
            Splc.ExpressionContext cur = ctx;
            while (cur instanceof Splc.UnaryExprContext u && u.NOT() != null) {
                invert = !invert;
                cur = unwrapParens(u.expression());
            }
            Operand inner = emitConditionI1(cur);
            return invert ? g.ir.binary(Inst.BinOp.XOR, IrType.I1.INSTANCE, inner, Operand.i1(true)) : inner;
        }
        Value value = emitValue(ctx);
        return g.ir.icmp(Inst.CmpPred.NE, value.operand(), Operand.i32(0));
    }

    private static Inst.CmpPred orderPred(Splc.OrderExprContext order) {
        return switch (order.getChild(1).getText()) {
            case "<" -> Inst.CmpPred.SLT;
            case "<=" -> Inst.CmpPred.SLE;
            case ">" -> Inst.CmpPred.SGT;
            case ">=" -> Inst.CmpPred.SGE;
            default -> throw Generation.pending("B/order", order);
        };
    }

    private Operand emitComparisonI1(Inst.CmpPred pred, Splc.ExpressionContext lhs, Splc.ExpressionContext rhs) {
        Value left = emitValue(lhs);
        Value right = emitValue(rhs);
        return g.ir.icmp(pred, left.operand(), right.operand());
    }

    private Value emitShortCircuitChain(Splc.ExpressionContext top, boolean isAnd) {
        List<Splc.ExpressionContext> terms = unwindLogical(top, isAnd);
        String mergeLabel = g.ir.freshLabel();
        List<Inst.PhiIncoming> incomings = new ArrayList<>(terms.size());
        Operand skipped = Operand.i32(isAnd ? 0 : 1);

        for (int i = 0; i < terms.size() - 1; i++) {
            Operand cond = emitConditionI1(terms.get(i));
            String fromBlock = g.ir.currentBlock();
            String nextLabel = g.ir.freshLabel();
            incomings.add(new Inst.PhiIncoming(skipped, fromBlock));
            if (isAnd) {
                g.ir.branch(cond, nextLabel, mergeLabel);
            } else {
                g.ir.branch(cond, mergeLabel, nextLabel);
            }
            g.ir.startBlock(nextLabel);
        }

        Value last = booleanValue(emitConditionI1(terms.get(terms.size() - 1)));
        String lastBlock = g.ir.currentBlock();
        incomings.add(new Inst.PhiIncoming(last.operand(), lastBlock));
        g.ir.jump(mergeLabel);

        g.ir.startBlock(mergeLabel);
        Operand.Local phi = g.ir.phi(IrType.I32.INSTANCE, incomings);
        return new Value(Type.Int.INSTANCE, phi);
    }

    private Value booleanValue(Operand conditionI1) {
        if (conditionI1 instanceof Operand.IntConst ic) {
            return new Value(Type.Int.INSTANCE, Operand.i32(ic.asBool() ? 1 : 0));
        }
        return new Value(Type.Int.INSTANCE, g.ir.zextI1ToI32(conditionI1));
    }

    private Value emitCall(Splc.CallExprContext ctx) {
        String name = ctx.Identifier().getText();
        Signature signature = g.functions.signature(name);
        List<Splc.ExpressionContext> arguments = ctx.argumentList() == null
                ? List.of() : ctx.argumentList().expression();
        List<Operand> operands = new ArrayList<>(arguments.size());
        for (int i = 0; i < arguments.size(); i++) {
            Splc.ExpressionContext argument = arguments.get(i);
            if (signature.parameters().get(i) instanceof Type.Array) {
                Address address = g.storage.emitAddress(argument);
                operands.add(address.pointer());
            } else {
                operands.add(emitValue(argument).operand());
            }
        }
        Operand.Local res = g.ir.call(signature.result().toIr(), Functions.llvmSymbol(name), operands);
        return new Value(signature.result(), res);
    }
}
