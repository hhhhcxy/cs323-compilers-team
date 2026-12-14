package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class Licm {
    private final IrFunction fn;
    private final Map<String, IrModule.StructDef> structs;
    private final CfgAnalysis.DominatorTree dom;
    private final Map<String, Integer> order = new HashMap<>();
    private final Map<Operand, Operand> roots = new HashMap<>();
    private final Set<Operand> slots = new HashSet<>();
    private final Set<Operand> parameters;

    Licm(IrFunction fn, Map<String, IrModule.StructDef> structs, CfgAnalysis.DominatorTree dom) {
        this.fn = fn;
        this.structs = structs;
        this.dom = dom;
        parameters = new HashSet<>(fn.parameters());
        for (BasicBlock block : dom.rpo()) {
            order.put(block.label(), order.size());
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Alloca a) slots.add(a.def());
                if (inst instanceof Inst.Gep g) roots.put(g.def(), root(g.basePtr()));
            }
        }
    }

    static boolean pure(Inst inst) {
        if (inst instanceof Inst.Binary b) {
            return !b.op().mayTrap() || b.right() instanceof Operand.IntConst divisor
                    && !(divisor.type() instanceof IrType.I1) && divisor.value() != 0 && divisor.value() != -1;
        }
        return inst instanceof Inst.ICmp || inst instanceof Inst.Cast || inst instanceof Inst.Select
                || inst instanceof Inst.Gep || inst instanceof Inst.ExtractValue || inst instanceof Inst.InsertValue;
    }

    private Operand root(Operand ptr) {
        return roots.getOrDefault(ptr, ptr);
    }

    private boolean known(Operand base) {
        return base instanceof Operand.Global || slots.contains(base) || parameters.contains(base);
    }

    private boolean mayAlias(Operand a, Operand b) {
        if (a.equals(b) || !known(a) || !known(b)) return true;
        if (slots.contains(a) || slots.contains(b)) return false;
        return !(a instanceof Operand.Global && b instanceof Operand.Global);
    }

    void hoist(Set<String> labels, BasicBlock pre, boolean guarded, List<String> latches) {
        List<BasicBlock> body = new ArrayList<>();
        Set<Operand> varying = new HashSet<>(), writes = new HashSet<>();
        boolean allowLoads = guarded;
        for (String label : labels) {
            BasicBlock block = dom.rpo().get(order.get(label));
            body.add(block);
            for (Inst inst : block.instructions()) {
                if (inst.def() != null) varying.add(inst.def());
                if (inst instanceof Inst.Store store) writes.add(root(store.address()));
                if (inst instanceof Inst.Call call) {
                    switch (call.callee()) {
                        case "@read", "@write", "@__spl_pow" -> {}
                        default -> allowLoads = false;
                    }
                }
            }
        }
        // Non-phi SSA definitions precede their uses in reverse postorder.
        // Removing a moved definition immediately exposes dependent invariants.
        body.sort(Comparator.comparingInt(b -> order.get(b.label())));
        for (BasicBlock block : body) {
            boolean mustExecute = allowLoads && latches.stream().allMatch(l -> dom.dominates(block.label(), l));
            var it = block.instructions().listIterator();
            while (it.hasNext()) {
                Inst inst = it.next();
                if (inst instanceof Inst.Load load) {
                    if (!mustExecute || varying.contains(load.address())) continue;
                    Operand base = root(load.address());
                    if (writes.stream().anyMatch(w -> mayAlias(base, w))) continue;
                } else if (!pure(inst)) continue;
                if (inst.uses().stream().noneMatch(varying::contains)) {
                    it.remove();
                    pre.insertBeforeTerminator(inst);
                    varying.remove(inst.def());
                } else if (inst instanceof Inst.Gep gep) {
                    Inst.Gep suffix = split(gep, varying, pre);
                    if (suffix != null) it.set(suffix);
                }
            }
        }
    }

    private Inst.Gep split(Inst.Gep gep, Set<Operand> varying, BasicBlock pre) {
        var indices = gep.indices();
        if (indices.size() < 3 || varying.contains(gep.basePtr())
                || !(indices.get(0) instanceof Operand.IntConst zero) || zero.value() != 0) return null;
        IrType type = gep.baseType();
        int end = 1;
        while (end < indices.size() && !varying.contains(indices.get(end))) {
            if (type instanceof IrType.Array array) type = array.element();
            else if (type instanceof IrType.Struct struct && indices.get(end) instanceof Operand.IntConst k) {
                var def = structs.get(struct.name());
                if (def == null || k.value() < 0 || k.value() >= def.fields().size()) return null;
                type = def.fields().get((int) k.value());
            } else return null;
            end++;
        }
        if (end == 1 || end == indices.size()) return null;
        Local prefix = fn.freshReg(IrType.Ptr.INSTANCE);
        pre.insertBeforeTerminator(new Inst.Gep(prefix, gep.baseType(), gep.basePtr(), indices.subList(0, end)));
        roots.put(prefix, root(gep.basePtr()));
        List<Operand> suffix = new ArrayList<>();
        suffix.add(Operand.i32(0));
        suffix.addAll(indices.subList(end, indices.size()));
        return new Inst.Gep(gep.def(), type, prefix, suffix);
    }
}
