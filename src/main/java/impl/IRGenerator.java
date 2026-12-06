package impl;

import generated.Splc;

public class IRGenerator {
    public String generate(Splc.ProgramContext tree) {
        Generation g = new Generation();
        g.ir.moduleLine("declare i32 @read()");
        g.ir.moduleLine("declare i32 @write(i32)");
        g.ir.moduleLine("declare i32 @__spl_pow(i32, i32)");
        for (var def : tree.globalDef()) {
            if (def.functionDef() != null) g.functions.define(def.functionDef());
            else g.storage.global(def);
        }
        return g.ir.render();
    }
}

// Every generate call owns a fresh set of bindings, signatures and SSA names.
final class Generation {
    final IrBuilder ir = new IrBuilder();
    final Storage storage = new Storage(this);
    final Expressions expressions = new Expressions(this);
    final Functions functions = new Functions(this);

    static UnsupportedOperationException pending(String owner, org.antlr.v4.runtime.ParserRuleContext ctx) {
        return new UnsupportedOperationException(owner + " pending at line " + ctx.start.getLine() + ": " + ctx.getText());
    }
}
