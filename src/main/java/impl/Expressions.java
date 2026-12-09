package impl;

import generated.Splc;
import java.util.List;
import java.util.StringJoiner;

final class Expressions {
    private final Generation g;

    Expressions(Generation g) {
        this.g = g;
    }

    Value emitValue(Splc.ExpressionContext ctx) {
        if (ctx instanceof Splc.NumberExprContext number) {
            return new Value(Type.Int.INSTANCE, number.getText());
        }
        if (ctx instanceof Splc.ParenExprContext paren) {
            return emitValue(paren.expression());
        }
        if (ctx instanceof Splc.NameExprContext || ctx instanceof Splc.IndexExprContext
                || ctx instanceof Splc.MemberExprContext) {
            return g.storage.load(g.storage.emitAddress(ctx));
        }
        if (ctx instanceof Splc.AssignExprContext assign) {
            Address destination = g.storage.emitAddress(assign.expression(0));
            Value value = emitValue(assign.expression(1));
            g.storage.store(destination, value);
            return value;
        }
        if (ctx instanceof Splc.CallExprContext call) {
            return emitCall(call);
        }
        if (ctx instanceof Splc.UnaryExprContext unary) {
            Value operand = emitValue(unary.expression());
            if (unary.PLUS() != null) return operand;
            if (unary.MINUS() != null) return intResult("sub i32 0, " + operand.operand());
            return booleanValue(g.ir.result("icmp eq " + operand.typed() + ", 0"));
        }
        if (ctx instanceof Splc.PowerExprContext power) {
            Value base = emitValue(power.expression(0));
            Value exponent = emitValue(power.expression(1));
            return intResult("call i32 @__spl_pow(" + base.typed() + ", " + exponent.typed() + ")");
        }
        if (ctx instanceof Splc.ProductExprContext product) {
            String opcode = switch (product.getChild(1).getText()) {
                case "*" -> "mul";
                case "/" -> "sdiv";
                case "%" -> "srem";
                default -> throw Generation.pending("B/product", product);
            };
            return emitArithmetic(opcode, product.expression(0), product.expression(1));
        }
        if (ctx instanceof Splc.SumExprContext sum) {
            String opcode = sum.PLUS() != null ? "add" : "sub";
            return emitArithmetic(opcode, sum.expression(0), sum.expression(1));
        }
        if (ctx instanceof Splc.OrderExprContext order) {
            String predicate = switch (order.getChild(1).getText()) {
                case "<" -> "slt";
                case "<=" -> "sle";
                case ">" -> "sgt";
                case ">=" -> "sge";
                default -> throw Generation.pending("B/order", order);
            };
            return emitComparison(predicate, order.expression(0), order.expression(1));
        }
        if (ctx instanceof Splc.EqualityExprContext equality) {
            String predicate = equality.EQ() != null ? "eq" : "ne";
            return emitComparison(predicate, equality.expression(0), equality.expression(1));
        }
        if (ctx instanceof Splc.AndExprContext and) {
            return emitShortCircuit(and.expression(0), and.expression(1), true);
        }
        if (ctx instanceof Splc.OrExprContext or) {
            return emitShortCircuit(or.expression(0), or.expression(1), false);
        }
        throw Generation.pending("B/expression", ctx);
    }

    private Value emitArithmetic(String opcode, Splc.ExpressionContext lhs, Splc.ExpressionContext rhs) {
        Value left = emitValue(lhs);
        Value right = emitValue(rhs);
        return intResult(opcode + " " + left.typed() + ", " + right.operand());
    }

    private Value emitComparison(String predicate, Splc.ExpressionContext lhs, Splc.ExpressionContext rhs) {
        Value left = emitValue(lhs);
        Value right = emitValue(rhs);
        String condition = g.ir.result("icmp " + predicate + " " + left.typed() + ", " + right.operand());
        return booleanValue(condition);
    }

    private Value emitShortCircuit(Splc.ExpressionContext lhs, Splc.ExpressionContext rhs, boolean isAnd) {
        String left = emitTruth(lhs);
        String leftBlock = g.ir.currentBlock();
        String rightLabel = g.ir.freshLabel();
        String mergeLabel = g.ir.freshLabel();

        if (isAnd) {
            g.ir.branch(left, rightLabel, mergeLabel);
        } else {
            g.ir.branch(left, mergeLabel, rightLabel);
        }

        g.ir.startBlock(rightLabel);
        Value right = booleanValue(emitTruth(rhs));
        // A nested logical expression can finish in its own merge block.
        String rightBlock = g.ir.currentBlock();
        g.ir.jump(mergeLabel);

        g.ir.startBlock(mergeLabel);
        String skipped = isAnd ? "0" : "1";
        return intResult("phi i32 [ " + skipped + ", %" + leftBlock + " ], [ "
                + right.operand() + ", %" + rightBlock + " ]");
    }

    String emitTruth(Splc.ExpressionContext ctx) {
        Value value = emitValue(ctx);
        return g.ir.result("icmp ne " + value.typed() + ", 0");
    }

    private Value booleanValue(String condition) {
        return intResult("zext i1 " + condition + " to i32");
    }

    private Value intResult(String operation) {
        return new Value(Type.Int.INSTANCE, g.ir.result(operation));
    }

    private Value emitCall(Splc.CallExprContext ctx) {
        String name = ctx.Identifier().getText();
        Signature signature = g.functions.signature(name);
        List<Splc.ExpressionContext> arguments = ctx.argumentList() == null
                ? List.of() : ctx.argumentList().expression();
        StringJoiner operands = new StringJoiner(", ");
        for (int i = 0; i < arguments.size(); i++) {
            Splc.ExpressionContext argument = arguments.get(i);// 实际传入的表达式
            if (signature.parameters().get(i) instanceof Type.Array) {  //signature.parameters().get(i)是表示函数中第i个形参类型
                Address address = g.storage.emitAddress(argument);
                operands.add("ptr " + address.operand());
            } else {
                operands.add(emitValue(argument).typed());
            }
        }
        String call = "call " + signature.result().llvm() + " " + Functions.llvmSymbol(name)
                + "(" + operands + ")";
        return new Value(signature.result(), g.ir.result(call));
    }
}
