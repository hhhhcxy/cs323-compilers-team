package impl;

import generated.Splc;
import impl.ir.IrModule;
import impl.opt.OptPipeline;

public class IRGenerator {
    public String generate(Splc.ProgramContext tree) {
        Generation g = new Generation();
        IrModule module = g.ir.module();
        module.addDeclaration("declare i32 @read()");
        module.addDeclaration("declare i32 @write(i32)");
        module.addDeclaration("declare i32 @__spl_pow(i32, i32)");
        module.addDeclaration("declare ptr @memset(ptr, i32, i64)");

        // Pass 1: register struct layouts and all function signatures (supports mutual recursion).
        for (var def : tree.globalDef()) {
            if (def.structDef() != null) {
                g.storage.defineStruct(def.structDef());
            }
        }
        for (var def : tree.globalDef()) {
            if (def.functionDef() != null) {
                g.functions.declare(def.functionDef());
            }
        }

        // Pass 2: emit globals and function bodies in source order.
        for (var def : tree.globalDef()) {
            if (def.functionDef() != null) {
                g.functions.define(def.functionDef());
            } else if (def.globalVarDef() != null) {
                g.storage.globalVar(def.globalVarDef());
            }
        }
        OptPipeline.optimize(module);
        return module.render();
    }
}

final class Generation {
    final IrBuilder ir = new IrBuilder();
    final Storage storage = new Storage(this);
    final Expressions expressions = new Expressions(this);
    final Functions functions = new Functions(this);

    static UnsupportedOperationException pending(String owner, org.antlr.v4.runtime.ParserRuleContext ctx) {
        return new UnsupportedOperationException(
                owner + " pending at line " + ctx.start.getLine() + ": " + ctx.getText());
    }
}
