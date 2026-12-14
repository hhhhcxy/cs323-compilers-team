package impl.opt.scalar;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.Operand;
import impl.ir.Operand.IntConst;
import impl.ir.Operand.Local;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class Sccp {
    private record Edge(String from, String to) {}

    // Missing entry = not yet known. Undef is conservatively overdefined,
    // never a constant to substitute into a use.
    private final Map<Local, Operand> values = new HashMap<>();
    private final Map<Local, List<Inst>> users = new HashMap<>();
    private final Map<Inst, String> owner = new HashMap<>();
    private final Map<String, BasicBlock> blocks;
    private final Set<String> reachable = new HashSet<>();
    private final Set<Edge> edges = new HashSet<>();
    private final ArrayDeque<Inst> work = new ArrayDeque<>();
    private final Set<Inst> pending = new HashSet<>();

    Sccp(IrFunction fn) {
        blocks = fn.blockMap();
        for (Local p : fn.parameters()) values.put(p, new Operand.Undef(p.type()));
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (inst.def() == null && !(inst instanceof Inst.Branch || inst instanceof Inst.Jump)) continue;
                owner.put(inst, block.label());
                for (Operand op : inst.uses()) {
                    if (op instanceof Local l) users.computeIfAbsent(l, k -> new ArrayList<>()).add(inst);
                }
            }
        }
    }

    private void enqueue(Inst inst) {
        if (pending.add(inst)) work.add(inst);
    }

    private void activate(String from, String to) {
        if (!edges.add(new Edge(from, to))) return;
        BasicBlock block = blocks.get(to);
        if (reachable.add(to)) {
            for (Inst inst : block.instructions()) {
                if (owner.containsKey(inst)) enqueue(inst);
            }
        }
        else block.phis().forEach(this::enqueue);
    }

    private Operand value(Operand op) {
        return op instanceof Local l ? values.get(l) : op;
    }

    private static Operand join(Operand a, Operand b) {
        if (a == null) return b;
        if (b == null || a.equals(b) || a instanceof Operand.Undef) return a;
        return new Operand.Undef(a.type());
    }

    private Operand evaluate(Inst inst) {
        if (inst instanceof Inst.Phi phi) {
            Operand result = null;
            for (var in : phi.incomings()) {
                if (edges.contains(new Edge(in.blockLabel(), owner.get(phi)))) {
                    result = join(result, value(in.value()));
                    if (result instanceof Operand.Undef) break;
                }
            }
            return result;
        }
        if (inst instanceof Inst.Select s) {
            Operand cond = value(s.condition());
            if (cond instanceof IntConst c) return value(c.asBool() ? s.trueValue() : s.falseValue());
            if (cond == null) return null;
            return join(value(s.trueValue()), value(s.falseValue()));
        }
        if (inst instanceof Inst.Binary b) {
            Operand x = value(b.left()), y = value(b.right());
            if (x == null || y == null) return null;
            if (x instanceof IntConst a && y instanceof IntConst c) {
                IntConst result = ConstantFolding.binary(b.op(), a, c);
                if (result != null) return result;
            }
        } else if (inst instanceof Inst.ICmp cmp) {
            Operand x = value(cmp.left()), y = value(cmp.right());
            if (x == null || y == null) return null;
            if (x instanceof IntConst a && y instanceof IntConst b)
                return ConstantFolding.compare(cmp.pred(), a, b);
        } else if (inst instanceof Inst.Cast cast) {
            Operand src = value(cast.source());
            if (src == null) return null;
            if (src instanceof IntConst c) return ConstantFolding.cast(cast, c);
        } else if (inst instanceof Inst.Call call && ConstantFolding.isPow(call)) {
            Operand x = value(call.args().get(0)), y = value(call.args().get(1));
            if (y instanceof IntConst exp) {
                if (exp.asI32() <= 0) return Operand.i32(exp.asI32() == 0 ? 1 : 0);
                if (x instanceof IntConst base) return ConstantFolding.pow(base.asI32(), exp.asI32());
            }
            if (x == null || y == null) return null;
        }
        return new Operand.Undef(inst.def().type());
    }

    private void visit(Inst inst) {
        String from = owner.get(inst);
        if (inst instanceof Inst.Jump jump) {
            activate(from, jump.targetLabel());
        } else if (inst instanceof Inst.Branch br) {
            Operand cond = value(br.condition());
            if (cond instanceof IntConst c) activate(from, c.asBool() ? br.trueLabel() : br.falseLabel());
            else if (cond != null) {
                activate(from, br.trueLabel());
                activate(from, br.falseLabel());
            }
        } else if (inst.def() != null) {
            Operand old = values.get(inst.def());
            if (old instanceof Operand.Undef) return;
            Operand next = join(old, evaluate(inst));
            if (next == old) return;
            values.put(inst.def(), next);
            for (Inst use : users.getOrDefault(inst.def(), List.of())) {
                if (reachable.contains(owner.get(use))) enqueue(use);
            }
        }
    }

    private Operand replace(Operand op) {
        Operand v = value(op);
        return v == null || v instanceof Operand.Undef ? op : v;
    }

    boolean run(IrFunction fn) {
        activate(null, fn.entryBlock().label());
        while (!work.isEmpty()) {
            Inst inst = work.remove();
            pending.remove(inst);
            visit(inst);
        }
        boolean changed = false;
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) inst.replaceUses(this::replace);
            if (block.terminator() instanceof Inst.Branch br && br.condition() instanceof IntConst c) {
                String taken = c.asBool() ? br.trueLabel() : br.falseLabel();
                String dropped = c.asBool() ? br.falseLabel() : br.trueLabel();
                block.setTerminator(new Inst.Jump(taken));
                for (Inst.Phi phi : blocks.get(dropped).phis()) phi.removePredecessor(block.label());
                changed = true;
            }
        }
        if (changed) CfgAnalysis.normalizeAndPruneUnreachable(fn);
        return changed;
    }
}
