package impl;

import generated.Splc;
import java.util.*;

final class Expressions {
    private final Generation g;
    Expressions(Generation g) { this.g = g; }

    Value emitValue(Splc.ExpressionContext ctx) {
        if (ctx instanceof Splc.NumberExprContext n) return new Value(Type.Int.INSTANCE, n.getText());
        if (ctx instanceof Splc.ParenExprContext p) return emitValue(p.expression());
        if (ctx instanceof Splc.NameExprContext || ctx instanceof Splc.IndexExprContext
                || ctx instanceof Splc.MemberExprContext) {
            return g.storage.load(g.storage.emitAddress(ctx));
        }
        if (ctx instanceof Splc.AssignExprContext a) {
            Address dest = g.storage.emitAddress(a.expression(0));
            Value v = emitValue(a.expression(1));
            g.storage.store(dest, v);
            return v;
        }
        if (ctx instanceof Splc.SumExprContext s) {
            Value left = emitValue(s.expression(0));
            Value right = emitValue(s.expression(1));
            String op = s.PLUS() != null ? "add" : "sub";
            return new Value(left.type(), g.ir.result(op + " " + left.typed() + ", " + right.operand()));
        }
        if (ctx instanceof Splc.CallExprContext c) {
            String name = c.Identifier().getText();
            Signature signature = g.functions.signature(name);
            List<String> args = new ArrayList<>();
            if (c.argumentList() != null) {
                for (var arg : c.argumentList().expression()) args.add(emitValue(arg).typed());
            }
            String call = "call " + signature.result().llvm() + " @" + name + "(" + String.join(", ", args) + ")";
            return new Value(signature.result(), g.ir.result(call));
        }
        throw Generation.pending("B/expression", ctx);
    }
}
