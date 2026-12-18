package impl.opt.scalar;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import impl.opt.OptimizationPass;

import java.util.ArrayDeque;
import java.util.HashMap;
import java.util.Map;

public final class ScalarOptPass implements OptimizationPass {
    private final boolean lowerConstantDiv;

    public ScalarOptPass() {
        this(true);
    }

    public ScalarOptPass(boolean lowerConstantDiv) {
        this.lowerConstantDiv = lowerConstantDiv;
    }

    public boolean lowerConstantDiv() {
        return lowerConstantDiv;
    }

    @Override
    public String name() {
        return "scalar";
    }

    @Override
    public void run(IrModule module) {
        InterprocConstProp.run(module);
        for (IrFunction fn : module.functions()) {
            if (fn.blocks().isEmpty()) continue;
            fn.syncSerialFloor();
            CfgAnalysis.normalizeAndPruneUnreachable(fn);
            for (int round = 0; round < 4; round++) {
                boolean changed = new Sccp(fn).run(fn);
                changed |= ControlFlow.foldPhis(fn);
                changed |= new ValueNumbering(fn).run();
                changed |= eliminateDead(fn);
                if (fn.blocks().size() > 1) changed |= new ControlFlow(fn).run();
                if (!changed) break;
            }
            // Delay expansion so quotient and remainder share the same numerator
            // and the final numbering pass can reuse their quotient calculation.
            // In the full pipeline, memory forwarding also uses the original GEPs.
            if (lowerConstantDiv) {
                if (new ConstantDivision(fn).lower()) {
                    new ValueNumbering(fn).run();
                    eliminateDead(fn);
                }
                RegPressureSchedule.run(fn);
            }
        }
    }

    static boolean safeBinary(Inst.Binary b) {
        if (!b.op().mayTrap()) return true;
        return b.right() instanceof Operand.IntConst c && !(c.type() instanceof IrType.I1)
                && c.value() != 0 && c.value() != -1;
    }

    private static boolean removable(Inst inst) {
        if (inst.def() == null) return false;
        if (inst instanceof Inst.Call call) return call.isPureIntrinsic() || ConstantFolding.isPow(inst);
        return !(inst instanceof Inst.Binary b) || safeBinary(b);
    }

    private static boolean eliminateDead(IrFunction fn) {
        Map<Local, Inst> candidates = new HashMap<>();
        Map<Local, Integer> uses = new HashMap<>();
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (removable(inst)) candidates.put(inst.def(), inst);
                for (Operand op : inst.uses()) {
                    if (op instanceof Local l) uses.merge(l, 1, Integer::sum);
                }
            }
        }
        var dead = new ArrayDeque<Inst>();
        for (Inst inst : candidates.values()) {
            if (!uses.containsKey(inst.def())) dead.add(inst);
        }
        if (dead.isEmpty()) return false;
        while (!dead.isEmpty()) {
            for (Operand op : dead.remove().uses()) {
                if (op instanceof Local l && uses.merge(l, -1, Integer::sum) == 0 && candidates.containsKey(l))
                    dead.add(candidates.get(l));
            }
        }
        for (BasicBlock block : fn.blocks()) {
            block.instructions().removeIf(i -> candidates.containsKey(i.def()) && uses.getOrDefault(i.def(), 0) == 0);
        }
        return true;
    }
}
