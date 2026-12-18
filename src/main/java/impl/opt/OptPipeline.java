package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.Operand;
import impl.opt.loop.LoopFuncOptPass;
import impl.opt.mem.ArrayLayoutOpt;
import impl.opt.mem.GlobalPromotion;
import impl.opt.mem.MemoryOptPass;
import impl.opt.scalar.ScalarOptPass;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;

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
            normalizeAll(module, false);
            return;
        }

        List<OptimizationPass> pipeline = buildPipeline(mode);
        normalizeAll(module, true);
        for (OptimizationPass pass : pipeline) {
            pass.run(module);
            normalizeAll(module, true);
        }
    }

    private static List<OptimizationPass> buildPipeline(String mode) {
        if ("all".equals(mode)) {
            // Full decoupled pipeline:
            // 1. Layout + MemOpt + ScalarOpt(false): SSA promotion, constant/Select/block cleanup inside every function.
            // 2. LoopFuncOpt(functions): tail-call elimination & bottom-up inlining.
            // 3. MemOpt + GlobalPromotion + ScalarOpt(false): memory and SSA cleanup after inlining.
            // 4. LoopFuncOpt(loops): loop rotation, LICM, and adaptive unrolling.
            // 5. ScalarOpt(false) + MemOpt + ScalarOpt(true): simplify and merge lanes, forward memory,
            //    then lower constant div/rem and GEP offsets before final cleanup.
            return List.of(
                    new ArrayLayoutOpt(),
                    new MemoryOptPass(),
                    new ScalarOptPass(false),
                    new LoopFuncOptPass(true, false),
                    new MemoryOptPass(),
                    new GlobalPromotion(),
                    new ScalarOptPass(false),
                    new LoopFuncOptPass(false, true),
                    new ScalarOptPass(false),
                    new MemoryOptPass(),
                    new ScalarOptPass(true)
            );
        }

        List<OptimizationPass> list = new ArrayList<>();
        for (String token : mode.split(",")) {
            String part = token.trim();
            switch (part) {
                case "layout" -> list.add(new ArrayLayoutOpt());
                case "mem" -> list.add(new MemoryOptPass());
                case "globals" -> list.add(new GlobalPromotion());
                case "scalar" -> list.add(new ScalarOptPass(true));
                case "loop" -> list.add(new LoopFuncOptPass());
                case "" -> {}
                default -> throw new IllegalArgumentException("Unknown P6_OPT_MODE token: " + part);
            }
        }
        return list;
    }

    private static void normalizeAll(IrModule module, boolean pruneSymbols) {
        for (IrFunction fn : module.functions()) {
            fn.syncSerialFloor();
            CfgAnalysis.normalizeAndPruneUnreachable(fn);
        }
        if (pruneSymbols) pruneDeadSymbols(module);
    }

    private static void pruneDeadSymbols(IrModule module) {
        Map<String, IrFunction> functions = module.functionMap();
        IrFunction entry = functions.get("@main0");
        if (entry == null) return;

        Set<String> reachable = new HashSet<>();
        ArrayDeque<IrFunction> pending = new ArrayDeque<>();
        reachable.add(entry.name());
        pending.add(entry);
        while (!pending.isEmpty()) {
            IrFunction fn = pending.removeFirst();
            for (BasicBlock block : fn.blocks()) {
                for (Inst inst : block.instructions()) {
                    if (!(inst instanceof Inst.Call call)) continue;
                    IrFunction callee = functions.get(call.callee());
                    if (callee != null && reachable.add(callee.name())) pending.addLast(callee);
                }
            }
        }
        module.functions().removeIf(fn -> !reachable.contains(fn.name()));

        Set<String> usedGlobals = new HashSet<>();
        for (IrFunction fn : module.functions()) {
            for (BasicBlock block : fn.blocks()) {
                for (Inst inst : block.instructions()) {
                    for (Operand use : inst.uses()) {
                        if (use instanceof Operand.Global global) usedGlobals.add(global.name());
                    }
                }
            }
        }
        module.globals().removeIf(global -> !usedGlobals.contains(global.symbol().name()));
    }
}
