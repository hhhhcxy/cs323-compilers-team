package impl;

import generated.Splc;
import java.util.*;

final class Functions {
    private final Generation g;
    private final Map<String, Signature> signatures = new HashMap<>();
    Functions(Generation g) {
        this.g = g;
        signatures.put("read", new Signature(Type.Int.INSTANCE, List.of()));
        signatures.put("write", new Signature(Type.Int.INSTANCE, List.of(Type.Int.INSTANCE)));
    }
    Signature signature(String name) {
        return Objects.requireNonNull(signatures.get(name), "Unknown function " + name);
    }
    void define(Splc.FunctionDefContext ctx) {
        if (ctx.parameterList() != null) throw Generation.pending("C/parameters", ctx);
        String name = ctx.Identifier().getText();
        Type result = g.storage.type(ctx.type());
        signatures.put(name, new Signature(result, List.of()));
        g.ir.beginFunction("define " + result.llvm() + " @" + name + "()");
        block(ctx.block());
        g.ir.endFunction();
    }
    private void block(Splc.BlockContext block) {
        g.storage.enter();
        for (var stmt : block.statement()) {
            if (g.ir.terminated()) break;
            if (stmt.localVarDef() != null) g.storage.local(stmt.localVarDef());
            else if (stmt.expressionStatement() != null) g.expressions.emitValue(stmt.expressionStatement().expression());
            else if (stmt.returnStatement() != null) g.ir.ret(g.expressions.emitValue(stmt.returnStatement().expression()));
            else if (stmt.block() != null) block(stmt.block());
            else throw Generation.pending("C/statement", stmt);
        }
        g.storage.leave();
    }
}
