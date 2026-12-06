package impl;

import generated.Splc;
import java.util.*;

final class Storage {
    private final Generation g;
    private final Deque<Map<String, Address>> scopes = new ArrayDeque<>();
    Storage(Generation g) { this.g = g; enter(); }

    void enter() { scopes.push(new HashMap<>()); }
    void leave() { scopes.pop(); }
    void bind(String name, Address location) { scopes.element().put(name, location); }
    void global(Splc.GlobalDefContext ctx) { throw Generation.pending("A/global", ctx); }

    Type type(Splc.TypeContext ctx) {
        if (ctx.INT() != null) return Type.Int.INSTANCE;
        throw Generation.pending("A/struct type", ctx);
    }
    Type declaredType(Splc.VariableDeclContext ctx) {
        Type t = type(ctx.type());
        var dimensions = ctx.arrayDimension();
        for (int i = dimensions.size() - 1; i >= 0; --i)
            t = new Type.Array(Integer.parseInt(dimensions.get(i).Number().getText()), t);
        return t;
    }
    void local(Splc.LocalVarDefContext ctx) {
        var decl = ctx.variableDecl();
        Type type = declaredType(decl);
        Address address = new Address(type, g.ir.result("alloca " + type.llvm()));
        bind(decl.Identifier().getText(), address);
        if (ctx.expression() != null) store(address, g.expressions.emitValue(ctx.expression()));
    }
    Address emitAddress(Splc.ExpressionContext ctx) {
        if (ctx instanceof Splc.ParenExprContext p) return emitAddress(p.expression());
        if (ctx instanceof Splc.NameExprContext n) {
            for (var scope : scopes) {
                Address address = scope.get(n.Identifier().getText());
                if (address != null) return address;
            }
        }
        throw Generation.pending("A/address", ctx);
    }
    Value load(Address a) {
        return new Value(a.type(), g.ir.result("load " + a.type().llvm() + ", ptr " + a.operand()));
    }
    void store(Address a, Value v) { g.ir.instruction("store " + v.typed() + ", ptr " + a.operand()); }
}
