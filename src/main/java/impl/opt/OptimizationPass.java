package impl.opt;

import impl.ir.IrModule;

public interface OptimizationPass {
    String name();
    void run(IrModule module);
}
