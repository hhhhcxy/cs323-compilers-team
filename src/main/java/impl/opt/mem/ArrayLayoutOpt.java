package impl.opt.mem;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.IrType.Array;
import impl.ir.Operand;
import impl.ir.Operand.Global;
import impl.opt.OptimizationPass;
import java.util.HashMap;
import java.util.Map;

public final class ArrayLayoutOpt implements OptimizationPass {
    @Override public String name() { return "layout"; }

    @Override
    public void run(IrModule module) {
        Map<String, Global> candidates = new HashMap<>();
        for (var global : module.globals()) {
            if (!(global.valueType() instanceof Array matrix) || !(matrix.element() instanceof Array row)
                    || row.element() != IrType.I32.INSTANCE || !matrix.equals(global.symbol().valueType())) continue;
            int r = matrix.length(), c = row.length();
            if (r >= 64 && c >= 256 && c <= 16384 && c % 256 == 0 && (long) r * (c + 16) <= 64_000_000L)
                candidates.put(global.symbol().name(), global.symbol());
        }
        if (candidates.isEmpty()) return;

        // Delay all changes until every function has been checked. One escape
        // invalidates even the accesses already recorded in other functions.
        Map<Inst.Gep, Global> references = new HashMap<>();
        for (IrFunction fn : module.functions()) checkUses(fn, candidates, references);
        if (candidates.isEmpty()) return;

        Map<Global, Global> replacements = new HashMap<>();
        module.globals().replaceAll(global -> {
            if (!candidates.containsKey(global.symbol().name())) return global;
            Array matrix = (Array) global.valueType();
            Array row = (Array) matrix.element();
            Array type = new Array(matrix.length(), new Array(row.length() + 16, row.element()));
            Global symbol = new Global(global.symbol().name(), type);
            replacements.put(global.symbol(), symbol);
            return new IrModule.GlobalVar(symbol, type);
        });
        for (IrFunction fn : module.functions()) {
            for (BasicBlock block : fn.blocks()) {
                block.instructions().replaceAll(inst -> {
                    if (!(inst instanceof Inst.Gep gep)) return inst;
                    Global symbol = replacements.get(references.get(gep));
                    if (symbol == null) return inst;
                    Array matrix = (Array) symbol.valueType();
                    boolean parent = gep.basePtr() instanceof Global;
                    return new Inst.Gep(gep.dest(), parent ? matrix : matrix.element(),
                            parent ? symbol : gep.basePtr(), gep.indices());
                });
            }
        }
    }

    private static void checkUses(IrFunction fn, Map<String, Global> candidates, Map<Inst.Gep, Global> references) {
        // Local names repeat across functions and blocks can be out of dominance order.
        Map<Operand, Global> rows = new HashMap<>();
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Gep gep && gep.basePtr() instanceof Global g
                        && candidates.containsKey(g.name()) && gep.indices().size() == 2)
                    rows.put(gep.dest(), g);
            }
        }
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                for (Operand use : inst.uses()) {
                    Global g = use instanceof Global global ? global : rows.get(use);
                    if (g == null || !candidates.containsKey(g.name())) continue;
                    if (!g.equals(candidates.get(g.name())) || !(inst instanceof Inst.Gep gep)
                            || !validAddress(gep, use, (Array) g.valueType())) candidates.remove(g.name());
                    else references.put(gep, g);
                }
            }
        }
    }

    private static boolean validAddress(Inst.Gep gep, Operand use, Array matrix) {
        boolean parent = use instanceof Global;
        var indices = gep.indices();
        return gep.basePtr().equals(use) && !indices.contains(use)
                && gep.baseType().equals(parent ? matrix : matrix.element())
                && (indices.size() == 2 || parent && indices.size() == 3)
                && indices.get(0) instanceof Operand.IntConst first && first.value() == 0;
    }
}
