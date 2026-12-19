package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.Inst.BinOp;
import impl.ir.Inst.CmpPred;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import java.util.ArrayList;
import java.util.List;

import static impl.opt.loop.Unroll.binary;
import static impl.opt.loop.Unroll.compare;

/** Adjacent accesses that cannot be treated as independent SIMD lanes. */
final class AdjacentScan {
    private static final int W = 16;
    private static final IrType I32 = IrType.I32.INSTANCE;
    private static final IrType V = new IrType.Vector(W, I32);
    private AdjacentScan() {}

    private static boolean array(Inst.Gep g) {
        return g.basePtr() instanceof Operand.Global && g.baseType() instanceof IrType.Array a
                && a.element() == I32 && g.indices().size() == 2 && g.indices().get(0).equals(Operand.i32(0));
    }

    private static Local at(IrFunction fn, BasicBlock b, Inst.Gep g, Operand index) {
        Local ptr = fn.freshReg(IrType.Ptr.INSTANCE);
        b.add(new Inst.Gep(ptr, g.baseType(), g.basePtr(), List.of(Operand.i32(0), index)));
        return ptr;
    }

    private static Local load(IrFunction fn, BasicBlock b, Operand ptr, IrType type) {
        Local x = fn.freshReg(type);
        b.add(new Inst.Load(x, ptr, 4));
        return x;
    }

    // For a chain of adjacent compare-exchanges, the right output is an
    // inclusive prefix maximum (or minimum). The left output is the opposite
    // extremum of the previous carry and this element. Load before overwriting.
    static boolean exchange(IrFunction fn, BasicBlock pre, BasicBlock b) {
        if (b.phis().size() != 1 || b.instructions().size() > 18) return false;
        var defs = NaturalLoops.definitions(List.of(b));
        var c = NaturalLoops.unitCounter(b, pre, b, defs);
        if (c == null || c.predicate() != CmpPred.SLT
                || Unroll.smallConstantTrips(c.start(), c.bound(), c.predicate(), 1) > 0) return false;
        List<Inst.Load> loads = new ArrayList<>();
        List<Inst.Store> stores = new ArrayList<>();
        for (Inst i : b.instructions()) {
            if (i instanceof Inst.Load l && stores.isEmpty() && l.def().type() == I32) loads.add(l);
            else if (i instanceof Inst.Store s) stores.add(s);
            else if (!(i instanceof Inst.Phi) && !i.isTerminator() && !Licm.pure(i)) return false;
        }
        if (loads.size() != 2 || stores.size() != 2) return false;
        Inst.Load x = loads.get(0), y = loads.get(1);
        if (!(defs.get(x.address()) instanceof Inst.Gep a) || !(defs.get(y.address()) instanceof Inst.Gep d)
                || !array(a) || !array(d) || !a.basePtr().equals(d.basePtr())) return false;
        Operand iv = c.iv().def();
        // Accept both [i-1,i] and [i,i+1] in either load order.
        boolean firstIsIv = a.indices().get(1).equals(iv);
        if (firstIsIv == d.indices().get(1).equals(iv)) return false;
        Operand shifted = (firstIsIv ? d : a).indices().get(1);
        if (!(defs.get(shifted) instanceof Inst.Binary off)) return false;
        int delta = Unroll.constStep(off, iv);
        if (delta != -1 && delta != 1) return false;
        int offset = delta < 0 ? -1 : 0;
        if (firstIsIv == (delta < 0)) {
            Inst.Gep tmp = a; a = d; d = tmp;
            Inst.Load temp = x; x = y; y = temp;
        }
        CmpPred left = null, right = null;
        for (Inst.Store s : stores) {
            if (!(defs.get(s.value()) instanceof Inst.Select sel)
                    || !List.of(sel.trueValue(), sel.falseValue()).containsAll(List.of(x.def(), y.def()))) return false;
            CmpPred pred = NaturalLoops.minMax(sel, sel.trueValue(), defs);
            if (s.address().equals(x.address())) left = pred;
            if (s.address().equals(y.address())) right = pred;
        }
        if (left == null || right == null || left == right) return false;
        BasicBlock init = new BasicBlock(fn.freshLabel("scanInit"));
        BasicBlock loop = new BasicBlock(fn.freshLabel("prefixScan"));
        BasicBlock done = new BasicBlock(fn.freshLabel("scanEnd"));
        Operand limit = binary(fn, pre, BinOp.SUB, Unroll.wide(fn, pre, c.bound()), Operand.i64(W));
        Operand full = compare(fn, pre, CmpPred.SLT, Unroll.wide(fn, pre, c.start()), limit);
        Operand valid = compare(fn, pre, CmpPred.SGE, c.start(), Operand.i32(-offset));
        pre.setTerminator(new Inst.Branch(binary(fn, pre, BinOp.AND, full, valid), init.label(), b.label()));
        var e = new LoopVectorize.Emitter(fn, init, loop, W);
        Operand first = binary(fn, init, BinOp.ADD, c.start(), Operand.i32(offset));
        Operand seed = e.broadcast(load(fn, init, at(fn, init, a, first), I32));
        init.add(new Inst.Jump(loop.label()));
        Local pos = fn.freshReg(I32), carry = fn.freshReg(V);
        Operand base = binary(fn, loop, BinOp.ADD, pos, Operand.i32(offset+1));
        Operand v = load(fn, loop, at(fn, loop, a, base), V);
        Operand prefix = v;
        for (int step = 1; step < W; step *= 2) {
            int distance = step;
            Operand prev = e.shuffle(loop, prefix, new Operand.Undef(V), e.mask(i -> Math.max(0, i - distance)));
            prefix = e.minMax(loop, right, prefix, prev);
        }
        Operand inclusive = e.minMax(loop, right, prefix, carry);
        Operand exclusive = e.shuffle(loop, carry, inclusive, e.mask(i -> W - 1 + i));
        Operand output = e.minMax(loop, left, exclusive, v);
        Operand low = binary(fn, loop, BinOp.ADD, pos, Operand.i32(offset));
        loop.add(new Inst.Store(output, at(fn, loop, a, low), 4));
        Operand high = e.shuffle(loop, inclusive, new Operand.Undef(V), e.mask(i -> W-1));
        Local inc = binary(fn, loop, BinOp.ADD, pos, Operand.i32(W));
        loop.addPhi(NaturalLoops.merge(pos, c.start(), init, inc, loop));
        loop.addPhi(NaturalLoops.merge(carry, seed, init, high, loop));
        loop.add(new Inst.Branch(compare(fn, loop, CmpPred.SLT, Unroll.wide(fn, loop, inc), limit),
                loop.label(), done.label()));
        Local end = fn.freshReg(I32);
        done.add(new Inst.ExtractElement(end, inclusive, Operand.i32(W-1)));
        Operand last = binary(fn, done, BinOp.ADD, inc, Operand.i32(offset));
        done.add(new Inst.Store(end, at(fn, done, a, last)));
        done.add(new Inst.Jump(b.label()));
        c.iv().incomings().add(new Inst.PhiIncoming(inc, done.label()));
        fn.blocks().addAll(List.of(init, loop, done));
        return true;
    }
}
