package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import java.util.HashMap;
import java.util.Map;
import java.util.LinkedHashMap;
import java.util.List;

/** Try one alternative physical layout before LICM splits two-dimensional addresses.
 * The original function and global declarations survive until the trial wins. */
final class TransposeTrial {
    private static final IrType I32 = IrType.I32.INSTANCE;
    private record Choice(Operand root, IrType.Array type, int gain, int reads) {}

    static void run(IrModule module, IrFunction fn, Map<String,IrModule.StructDef> structs) {
        NaturalLoops normal = new NaturalLoops(fn);
        Choice choice = LoopOptions.TRANSPOSE && fn.blocks().size() < 150
                ? choose(module, fn, normal) : null;
        if (choice == null) {
            normal.optimize(structs);
            return;
        }
        var matrix = choice.type();
        int cols = ((IrType.Array) matrix.element()).length();
        var type = new IrType.Array(cols, new IrType.Array(matrix.length(), I32));
        Operand root = choice.root() instanceof Operand.Global g
                ? new Operand.Global(g.name(), type) : choice.root();
        IrFunction trial = copySwapped(fn, choice.root(), root, type);
        normal.optimize(structs);
        new NaturalLoops(trial).optimize(structs);
        int oldWidth = vectorWidth(fn, choice.root()), newWidth = vectorWidth(trial, root);
        // Losing a packed read is expensive for nonlinear recurrences. For equal
        // widths, demand repeated strided reads to pay for strided initialization.
        if (newWidth < oldWidth || newWidth == oldWidth
                && (choice.gain() < 64 || oldWidth > 0 && choice.reads() < 2)) return;
        if (root instanceof Operand.Global g) {
            module.globals().replaceAll(v -> v.symbol().equals(choice.root())
                    ? new IrModule.GlobalVar(g, type) : v);
        }
        fn.blocks().clear();
        fn.blocks().addAll(trial.blocks());
        fn.syncSerialFloor();
    }

    private static Choice choose(IrModule module, IrFunction fn, NaturalLoops normal) {
        Map<Operand,IrType> roots = new LinkedHashMap<>();
        int size = 0;
        for (var b : fn.blocks()) for (var i : b.instructions()) {
            if (++size > 2400) return null;
            if (i instanceof Inst.Alloca a) roots.put(a.def(), a.allocatedType());
            if (i instanceof Inst.Gep a && a.basePtr() instanceof Operand.Global g)
                roots.put(g, g.valueType());
        }
        roots.values().removeIf(t -> !(t instanceof IrType.Array a && a.element() instanceof IrType.Array r
                && r.element() == I32 && r.length() >= 2 && a.length() >= 2));
        if (roots.isEmpty()) return null;
        // Local SSA names are scoped to one function. A global used by any other
        // function cannot be relaid out by a function-local trial.
        for (var other : module.functions()) if (other != fn)
            for (var b : other.blocks()) for (var i : b.instructions())
                for (var use : i.uses()) if (use instanceof Operand.Global) roots.remove(use);
        var depth = normal.nesting();
        Map<Operand,Integer> levels = new HashMap<>();
        for (var b : fn.blocks()) for (var p : b.phis()) levels.put(p.def(),depth.getOrDefault(b,0));
        Choice best = null;
        int tried = 0;
        for (var e : roots.entrySet()) {
            if (++tried > 12) break;
            Choice c = inspect(fn, e.getKey(), (IrType.Array)e.getValue(), depth, levels);
            if (c != null && (best == null || c.gain() > best.gain())) best = c;
        }
        return best;
    }

    private static Choice inspect(IrFunction fn, Operand root, IrType.Array matrix,
                                  Map<BasicBlock,Integer> depth, Map<Operand,Integer> levels) {
        var addresses = new HashMap<Operand, Inst.Gep>();
        int rows = matrix.length(), cols = ((IrType.Array) matrix.element()).length();
        for (var b : fn.blocks()) for (var i : b.instructions()) {
            if (!i.uses().contains(root)) continue;
            if (i instanceof Inst.Call c && c.callee().equals("@memset") && c.def() == null
                    && c.args().equals(List.of(root,Operand.i32(0),Operand.i64(4L*rows*cols)))) continue;
            if (!(i instanceof Inst.Gep a) || !a.basePtr().equals(root) || !matrix.equals(a.baseType())
                    || a.indices().size()!=3 || !a.indices().get(0).equals(Operand.i32(0))
                    || invalid(a.indices().get(1),rows) || invalid(a.indices().get(2),cols)) return null;
            addresses.put(a.def(), a);
        }
        int gain = 0, reads = 0, writes = 0;
        for (var b : fn.blocks()) for (var i : b.instructions()) for (var o : i.uses()) {
            var a = addresses.get(o);
            if (a == null) continue;
            int d = depth.getOrDefault(b,0);
            // Approximate reuse by loop nesting. Discount writes once per init.
            int weight = d < 2 ? 1 : 1 << Math.min(12, 3*(d-1));
            if (i instanceof Inst.Store s && s.address().equals(o) && s.value().type()==I32 && s.align()<=4) {
                gain -= weight;
                writes++;
            } else if (i instanceof Inst.Load l && l.address().equals(o) && l.def().type()==I32 && l.align()<=4) {
                if (d >= 2 && levels.getOrDefault(a.indices().get(1),0)==d
                        && levels.getOrDefault(a.indices().get(2),0)!=d) {
                    gain += 2*weight;
                    reads++;
                } else gain -= weight;
            } else return null;
        }
        return writes>0 && reads>0 && gain>0 ? new Choice(root,matrix,gain,reads) : null;
    }

    // Like ArrayLayoutOpt, require ordinary in-bounds SPL subscripts. Reject
    // statically invalid indices and never reinterpret flattened pointer math.
    private static boolean invalid(Operand x, int length) {
        return x.type()!=I32 || x instanceof Operand.Undef
                || x instanceof Operand.IntConst c && (c.value()<0 || c.value()>=length);
    }

    private static IrFunction copySwapped(IrFunction f, Operand old, Operand root, IrType.Array type) {
        var r = new IrFunction(f.name(),f.returnType(),f.parameters());
        for (var b : f.blocks()) {
            BasicBlock out = new BasicBlock(b.label());
            for (var i : b.instructions()) {
                if (i instanceof Inst.Alloca a && a.def().equals(old)) out.add(new Inst.Alloca(a.def(),type));
                else if (i instanceof Inst.Gep g && g.basePtr().equals(old))
                    out.add(new Inst.Gep(g.dest(), type, root,
                            List.of(Operand.i32(0),g.indices().get(2),g.indices().get(1))));
                else out.add(i.copyWith(i.def(), x -> old.equals(x) ? root : x, x -> x));
            }
            r.blocks().add(out);
        }
        r.syncSerialFloor();
        return r;
    }

    private static int vectorWidth(IrFunction f, Operand root) {
        var geps = NaturalLoops.geps(f);
        int width = 0;
        for (var b : f.blocks()) for (var i : b.instructions())
            if (i instanceof Inst.Load l && l.def().type() instanceof IrType.Vector v
                    && NaturalLoops.memoryRoot(geps,l.address()).equals(root))
                width = Math.max(width,v.lanes());
        return width;
    }
}
