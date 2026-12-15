package impl.opt.loop;

import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.opt.OptimizationPass;

public final class LoopFuncOptPass implements OptimizationPass {
    private final boolean runFunctions;
    private final boolean runLoops;

    public LoopFuncOptPass() {
        this(true, true);
    }

    public LoopFuncOptPass(boolean runFunctions, boolean runLoops) {
        this.runFunctions = runFunctions;
        this.runLoops = runLoops;
    }

    @Override
    public String name() {
        return "loop";
    }

    @Override
    public void run(IrModule module) {
        if (runFunctions) {
            for (IrFunction fn : module.functions()) {
                fn.syncSerialFloor();
                if (!fn.blocks().isEmpty()) FunctionTransforms.eliminateTailCalls(fn);
            }
            FunctionTransforms.inline(module);
            AutoMemoize.run(module);
        }
        if (runLoops) {
            var structs = module.structMap();
            for (IrFunction fn : module.functions()) {
                fn.syncSerialFloor();
                if (!fn.blocks().isEmpty()) new NaturalLoops(fn).optimize(structs);
            }
        }
    }
}
