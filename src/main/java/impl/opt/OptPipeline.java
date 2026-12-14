package impl.opt;

import impl.ir.CfgAnalysis;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.opt.loop.LoopFuncOptPass;
import impl.opt.mem.MemoryOptPass;
import impl.opt.scalar.ScalarOptPass;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;

public final class OptPipeline {
    private OptPipeline() {}

    public static void optimize(IrModule module) {
        String mode = System.getProperty("p6.opt.mode");
        if (mode == null || mode.isBlank()) {
            mode = System.getenv("P6_OPT_MODE");
        }
        if (mode == null || mode.isBlank()) {
            mode = "all";
        }
        mode = mode.trim().toLowerCase(Locale.ROOT);
        if ("none".equals(mode) || "off".equals(mode) || "0".equals(mode)) {
            normalizeAll(module);
            return;
        }

        List<OptimizationPass> pipeline = buildPipeline(mode);
        normalizeAll(module);
        for (OptimizationPass pass : pipeline) {
            pass.run(module);
            normalizeAll(module);
        }
    }

    private static List<OptimizationPass> buildPipeline(String mode) {
        if ("all".equals(mode)) {
            // Full decoupled pipeline:
            // 1. MemOpt + ScalarOpt(false): SSA promotion, constant/Select/block cleanup inside every function.
            // 2. LoopFuncOpt(functions): tail-call elimination & bottom-up inlining.
            // 3. MemOpt + ScalarOpt(false): collapse inlined blocks, forward struct fields & GVN before loop passes.
            // 4. LoopFuncOpt(loops): loop rotation, multi-index GEP splitting & LICM, and safe 4x unrolling.
            // 5. MemOpt + ScalarOpt(true): memory forwarding across unrolled lanes, magic-number div/rem & final cleanup.
            return List.of(
                    new MemoryOptPass(),
                    new ScalarOptPass(false),
                    new LoopFuncOptPass(true, false),
                    new MemoryOptPass(),
                    new ScalarOptPass(false),
                    new LoopFuncOptPass(false, true),
                    new MemoryOptPass(),
                    new ScalarOptPass(true)
            );
        }

        List<OptimizationPass> list = new ArrayList<>();
        for (String token : mode.split(",")) {
            String part = token.trim();
            switch (part) {
                case "mem" -> list.add(new MemoryOptPass());
                case "scalar" -> list.add(new ScalarOptPass(true));
                case "loop" -> list.add(new LoopFuncOptPass());
                case "" -> {}
                default -> throw new IllegalArgumentException("Unknown P6_OPT_MODE token: " + part);
            }
        }
        return list;
    }

    private static void normalizeAll(IrModule module) {
        for (IrFunction fn : module.functions()) {
            fn.syncSerialFloor();
            CfgAnalysis.normalizeAndPruneUnreachable(fn);
        }
    }
}
