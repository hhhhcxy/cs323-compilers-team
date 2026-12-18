package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.Inst.BinOp;
import impl.ir.Inst.CmpPred;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class AutoMemoize {
    private AutoMemoize() {}

    static Set<IrFunction> run(IrModule module) {
        Set<IrFunction> memoized = new HashSet<>();
        Set<String> names = new HashSet<>(module.functionMap().keySet());
        for (var global : module.globals()) names.add(global.symbol().name());
        int id = 0;
        for (IrFunction fn : module.functions()) {
            if (!eligible(fn)) continue;
            int fields = fn.parameters().size() + 2;
            String name;
            do {
                name = "@memo.table." + id++;
            } while (!names.add(name));
            memoize(module, fn, name, fields);
            memoized.add(fn);
            if (memoized.size() == 2) break;
        }
        return memoized;
    }

    private static boolean eligible(IrFunction fn) {
        if (fn.blocks().isEmpty() || fn.name().equals("@main0") || fn.returnType() != IrType.I32.INSTANCE
                || fn.parameters().isEmpty() || fn.parameters().size() > 3
                || !fn.entryBlock().phis().isEmpty()) return false;
        for (Local param : fn.parameters()) if (param.type() != IrType.I32.INSTANCE) return false;
        Map<Operand, Inst> defs = NaturalLoops.definitions(fn.blocks());
        int calls = 0;
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Call call) {
                    if (call.callee().equals(fn.name())) calls++;
                    else if (!call.callee().equals("@__spl_pow")) return false;
                } else if (inst instanceof Inst.Load load && !local(load.address(), defs)
                        || inst instanceof Inst.Store store && !local(store.address(), defs)) return false;
            }
        }
        return calls >= 2;
    }

    private static boolean local(Operand address, Map<Operand, Inst> defs) {
        while (defs.get(address) instanceof Inst.Gep gep) address = gep.basePtr();
        return defs.get(address) instanceof Inst.Alloca;
    }

    private static void memoize(IrModule module, IrFunction fn, String name, int fields) {
        BasicBlock oldEntry = fn.entryBlock();
        BasicBlock entry = new BasicBlock(fn.freshLabel("memo.entry"));
        BasicBlock hit = new BasicBlock(fn.freshLabel("memo.hit"));
        oldEntry.instructions().removeIf(inst -> {
            if (!(inst instanceof Inst.Alloca)) return false;
            entry.add(inst);
            return true;
        });
        Operand a = fn.parameters().get(0);
        Operand b = fields >= 4 ? fn.parameters().get(1) : null;
        Operand c = fields == 5 ? fn.parameters().get(2) : null;
        // Keep adjacent small subproblems on nearby pages. Fold high
        // bits before masking and always compare every key on a hit.
        Operand hash = a;
        if (b != null) {
            hash = Unroll.binary(fn, entry, BinOp.MUL, hash, Operand.i32(257));
            hash = Unroll.binary(fn, entry, BinOp.ADD, hash, b);
        }
        if (c != null) {
            Operand h3 = Unroll.binary(fn, entry, BinOp.MUL, c, Operand.i32(-1028477379));
            hash = Unroll.binary(fn, entry, BinOp.XOR, hash, h3);
        }
        Operand high = Unroll.binary(fn, entry, BinOp.LSHR, hash, Operand.i32(16));
        hash = Unroll.binary(fn, entry, BinOp.XOR, hash, high);
        Operand index = Unroll.binary(fn, entry, BinOp.AND, hash, Operand.i32(65535));
        var row = new IrType.Array(fields <= 4 ? 4 : 8, IrType.I32.INSTANCE);
        var table = new IrType.Array(65536, row);
        var global = new Operand.Global(name, table);
        module.addGlobal(global, table);
        Local base = fn.freshReg(IrType.Ptr.INSTANCE);
        entry.add(new Inst.Gep(base, table, global, List.of(Operand.i32(0), index)));
        Local[] slots = new Local[fields];
        for (int i = 0; i < fields; i++) {
            slots[i] = fn.freshReg(IrType.Ptr.INSTANCE);
            entry.add(new Inst.Gep(slots[i], row, base, List.of(Operand.i32(0), Operand.i32(i))));
        }
        Operand valid = Unroll.compare(fn, entry, CmpPred.NE, load(fn, entry, slots[0]), Operand.i32(0));
        Operand key0 = Unroll.compare(fn, entry, CmpPred.EQ, load(fn, entry, slots[1]), a);
        Operand matches = Unroll.binary(fn, entry, BinOp.AND, valid, key0);
        if (b != null) {
            Operand key1 = Unroll.compare(fn, entry, CmpPred.EQ, load(fn, entry, slots[3]), b);
            matches = Unroll.binary(fn, entry, BinOp.AND, matches, key1);
        }
        if (c != null) {
            Operand key2 = Unroll.compare(fn, entry, CmpPred.EQ, load(fn, entry, slots[4]), c);
            matches = Unroll.binary(fn, entry, BinOp.AND, matches, key2);
        }
        entry.add(new Inst.Branch(matches, hit.label(), oldEntry.label()));
        hit.add(new Inst.Ret(load(fn, hit, slots[2])));

        for (BasicBlock block : fn.blocks()) {
            if (!(block.terminator() instanceof Inst.Ret ret)) continue;
            block.insertBeforeTerminator(new Inst.Store(a, slots[1]));
            if (b != null) block.insertBeforeTerminator(new Inst.Store(b, slots[3]));
            if (c != null) block.insertBeforeTerminator(new Inst.Store(c, slots[4]));
            block.insertBeforeTerminator(new Inst.Store(ret.value(), slots[2]));
            block.insertBeforeTerminator(new Inst.Store(Operand.i32(1), slots[0]));
        }
        fn.blocks().addAll(0, List.of(entry, hit));
    }

    private static Local load(IrFunction fn, BasicBlock block, Operand address) {
        Local result = fn.freshReg(IrType.I32.INSTANCE);
        block.add(new Inst.Load(result, address));
        return result;
    }
}
