package impl.opt.scalar;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.Inst.CmpPred;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.IrType.I32;
import impl.ir.IrType.I64;
import impl.ir.Operand;
import impl.ir.Operand.IntConst;
import impl.ir.Operand.Local;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;

import static impl.ir.Inst.BinOp.*;
import static impl.ir.Operand.i32;
import static impl.ir.Operand.i64;

final class ConstantDivision {
    private record Range(long lo, long hi) {}
    private record RemKey(Operand base, long ad) {}
    private record EdgeCondition(Operand value, boolean holds) {}
    private record GepAnchorKey(IrType baseType, Operand basePtr, List<Operand> indices) {}

    private static final Range FULL = new Range(Integer.MIN_VALUE, Integer.MAX_VALUE);
    private static final Range BOOL = new Range(0, 1);
    private final IrFunction fn;
    private final List<Inst> out = new ArrayList<>();
    private final Map<Local, Range> ranges = new HashMap<>();
    private final Map<Local, Inst.Binary> i32Adds = new HashMap<>();
    private final Map<RemKey, Local> remCache = new HashMap<>();
    private final Map<GepAnchorKey, Local> anchors = new HashMap<>();

    ConstantDivision(IrFunction fn) {
        this.fn = fn;
    }

    boolean lower() {
        if (fn.blocks().stream().noneMatch(block ->
                block.instructions().stream().anyMatch(inst -> lowerable(inst) || arrayGep(inst)))) return false;
        collectRanges();
        boolean changed = false;
        for (BasicBlock block : fn.blocks()) {
            List<Inst> instructions = block.instructions();
            out.clear();
            i32Adds.clear();
            remCache.clear();
            anchors.clear();
            for (int i = 0; i < instructions.size(); i++) {
                Inst inst = instructions.get(i);
                if (lowerable(inst)) {
                    Inst.Binary b = (Inst.Binary) inst;
                    int d = ((IntConst) b.right()).asI32();
                    if (out.isEmpty()) out.addAll(instructions.subList(0, i));
                    emit(b, d);
                    if (b.op() == SREM && range(b.left()).lo >= 0)
                        remCache.put(new RemKey(b.left(), Math.abs((long) d)), b.def());
                    changed = true;
                } else {
                    if (arrayGep(inst)) {
                        Inst.Gep gep = (Inst.Gep) inst;
                        Inst.Gep offset = lowerGep(gep);
                        if (offset != gep) {
                            inst = offset;
                            if (out.isEmpty()) instructions.set(i, offset);
                            changed = true;
                        }
                    }
                    if (!out.isEmpty()) out.add(inst);
                }
                if (inst instanceof Inst.Binary b && b.op() == ADD && b.def().type() == I32.INSTANCE)
                    i32Adds.put(b.def(), b);
            }
            if (!out.isEmpty()) {
                instructions.clear();
                instructions.addAll(out);
            }
        }
        return changed;
    }

    private static boolean lowerable(Inst inst) {
        return inst instanceof Inst.Binary b && b.op().mayTrap() && b.def().type() == I32.INSTANCE
                && b.right() instanceof IntConst c && Math.abs(c.value()) >= 2;
    }

    private static boolean arrayGep(Inst inst) {
        return inst instanceof Inst.Gep gep && gep.baseType() instanceof IrType.Array
                && gep.indices().size() >= 2 && gep.indices().get(0) instanceof IntConst first
                && first.value() == 0;
    }

    private Inst.Gep lowerGep(Inst.Gep gep) {
        List<Operand> indices = gep.indices();
        IrType elementType = gep.baseType();
        long[] strides = new long[indices.size()];
        for (int d = 1; d < indices.size(); d++) {
            if (!(elementType instanceof IrType.Array array)) return gep;
            strides[d] = array.length();
            elementType = array.element();
        }
        long stride = 1;
        for (int d = indices.size() - 1; d >= 1; d--) {
            long length = strides[d];
            strides[d] = stride;
            // LLVM GEP offset arithmetic wraps at the pointer index width.
            stride *= length;
        }

        for (int d = 1; d < indices.size(); d++) {
            Operand index = indices.get(d);
            Inst.Binary add = i32Adds.get(index);
            if (add == null || !(add.left() instanceof Local base) || !(add.right() instanceof IntConst off)
                    || off.asI32() <= 0 || range(base).lo < 0 || range(index).lo < 0) continue;
            // A positive i32 offset added to a nonnegative base would wrap to a negative result.
            List<Operand> anchorIndices = new ArrayList<>(indices);
            anchorIndices.set(d, base);
            Local anchor = anchors.get(new GepAnchorKey(gep.baseType(), gep.basePtr(), anchorIndices));
            if (anchor != null) {
                long offset = (long) off.asI32() * strides[d];
                return new Inst.Gep(gep.dest(), elementType, anchor, List.of(i64(offset)));
            }
        }
        anchors.putIfAbsent(new GepAnchorKey(gep.baseType(), gep.basePtr(), List.copyOf(indices)), gep.dest());
        return gep;
    }

    private Range range(Operand value) {
        if (value instanceof IntConst constant && constant.type() == I32.INSTANCE)
            return new Range(constant.asI32(), constant.asI32());
        return ranges.getOrDefault(value, FULL);
    }

    private static Range inI32(long lo, long hi) {
        return lo >= Integer.MIN_VALUE && hi <= Integer.MAX_VALUE ? new Range(lo, hi) : FULL;
    }

    private static Range intersect(Range a, Range b) {
        long lo = Math.max(a.lo, b.lo), hi = Math.min(a.hi, b.hi);
        return lo <= hi ? new Range(lo, hi) : a;
    }

    private void collectRanges() {
        var order = CfgAnalysis.reversePostOrder(fn);
        var preds = CfgAnalysis.predecessors(fn);
        var blocks = fn.blockMap();
        Map<Local, Inst> defs = new HashMap<>();
        var dominators = CfgAnalysis.computeDominators(fn);
        for (BasicBlock block : order) {
            for (Inst inst : block.instructions()) {
                if (inst.def() != null) defs.put(inst.def(), inst);
            }
        }
        Map<Local, Range> ivFloors = new HashMap<>();
        for (int round = 0; round < 4; round++) {
            for (BasicBlock block : order) {
                // Revisit starts as preceding definitions and other loops gain bounds.
                var incoming = preds.get(block.label());
                if (incoming.size() == 2 && !block.phis().isEmpty()) {
                    BasicBlock a = blocks.get(incoming.get(0)), b = blocks.get(incoming.get(1));
                    unitStepFloors(block, a, b, defs, ivFloors);
                    unitStepFloors(block, b, a, defs, ivFloors);
                    boolean backA = dominators.dominates(block.label(), a.label());
                    boolean backB = dominators.dominates(block.label(), b.label());
                    if (backA != backB) modularFloors(block, backA ? b : a, backA ? a : b, defs, ivFloors);
                    if (a == block || b == block)
                        chunkFloors(block, a == block ? b : a, defs, ivFloors);
                }
                for (Inst inst : block.instructions()) {
                    Local dest = inst.def();
                    if (dest == null || dest.type() != I32.INSTANCE) continue;
                    Range old = range(dest);
                    Range refined = intersect(old, transfer(inst));
                    Range floor = ivFloors.get(dest);
                    if (floor != null) refined = intersect(refined, floor);
                    if (!refined.equals(old)) ranges.put(dest, refined);
                }
            }
        }
        optimisticRanges(order, dominators);
    }

    // The preceding analysis provides conservative caps. Seed loop phis
    // from entry edges only, then verify the whole system (including all
    // backedges) before allowing any provisional range to reach lowering.
    private void optimisticRanges(List<BasicBlock> order, CfgAnalysis.DominatorTree dom) {
        Map<Local, Range> seeds = new HashMap<>();
        List<Inst> work = new ArrayList<>();
        for (BasicBlock b : order) {
            for (Inst inst : b.instructions()) {
                if (inst.def() == null || inst.def().type() != I32.INSTANCE) continue;
                work.add(inst);
                if (!(inst instanceof Inst.Phi phi)) continue;
                Range seed = null;
                boolean back = false;
                for (var inc : phi.incomings()) {
                    if (dom.dominates(b.label(), inc.blockLabel())) {
                        back = true;
                        continue;
                    }
                    Range r = range(inc.value());
                    seed = seed == null ? r : union(seed, r);
                }
                if (back && seed != null && !seed.equals(FULL))
                    seeds.put(phi.def(), intersect(range(phi.def()), seed));
            }
        }
        if (seeds.isEmpty()) return;
        Map<Local, Range> caps = new HashMap<>(ranges);
        ranges.putAll(seeds);
        for (int round = 0; round < 32; round++) {
            boolean changed = false;
            for (Inst inst : work) {
                Local dest = inst.def();
                if (round == 0 && seeds.containsKey(dest)) continue;
                Range old = range(dest);
                Range cap = caps.getOrDefault(dest, FULL);
                Range next = intersect(cap, transfer(inst));
                if (seeds.containsKey(dest)) {
                    next = union(old, next);
                    if (round >= 24 && !next.equals(old)) next = cap;
                }
                if (!next.equals(old)) {
                    ranges.put(dest, next);
                    changed = true;
                }
            }
            if (round > 0 && !changed) return;
        }
        // A budget cutoff is never a proof.
        ranges.clear();
        ranges.putAll(caps);
    }

    private static Range union(Range a, Range b) {
        return new Range(Math.min(a.lo, b.lo), Math.max(a.hi, b.hi));
    }

    private void modularFloors(BasicBlock block, BasicBlock pre, BasicBlock latch,
                               Map<Local, Inst> defs, Map<Local, Range> floors) {
        for (Inst.Phi phi : block.phis()) {
            if (phi.def().type() != I32.INSTANCE || phi.incomings().size() != 2
                    || !(defs.get(phi.valueFrom(latch.label())) instanceof Inst.Binary rem)
                    || rem.op() != SREM || !(rem.right() instanceof IntConst modulus) || modulus.value() <= 0
                    || !latch.instructions().contains(rem)
                    || !(defs.get(rem.left()) instanceof Inst.Binary add) || add.op() != ADD) continue;
            Operand term = otherOperand(add, phi.def());
            if (term == null || term.equals(phi.def())) continue;
            Range init = range(phi.valueFrom(pre.label())), input = range(term);
            // The initial value is also used by the first sum, even if it exceeds the modulus.
            long hi = Math.max(init.hi, modulus.value() - 1);
            if (init.lo >= 0 && input.lo >= 0 && hi + input.hi <= Integer.MAX_VALUE)
                floors.put(phi.def(), new Range(0, hi));
        }
    }

    private Range transfer(Inst inst) {
        if (inst instanceof Inst.Phi phi && !phi.incomings().isEmpty()) {
            long lo = Integer.MAX_VALUE, hi = Integer.MIN_VALUE;
            for (Inst.PhiIncoming incoming : phi.incomings()) {
                Range r = range(incoming.value());
                lo = Math.min(lo, r.lo);
                hi = Math.max(hi, r.hi);
            }
            return new Range(lo, hi);
        }
        if (inst instanceof Inst.Cast cast && cast.op() == Inst.CastOp.ZEXT
                && cast.source().type() == IrType.I1.INSTANCE) return BOOL;
        if (inst instanceof Inst.Select sel) {
            Range t = range(sel.trueValue()), f = range(sel.falseValue());
            return new Range(Math.min(t.lo, f.lo), Math.max(t.hi, f.hi));
        }
        if (!(inst instanceof Inst.Binary b)) return FULL;
        Range x = range(b.left()), y = range(b.right());
        IntConst c = b.right() instanceof IntConst constant ? constant : null;
        int n = c == null ? 0 : c.asI32();
        return switch (b.op()) {
            case ADD -> inI32(x.lo + y.lo, x.hi + y.hi);
            case SUB -> inI32(x.lo - y.hi, x.hi - y.lo);
            case MUL -> {
                long ll = x.lo * y.lo, lh = x.lo * y.hi, hl = x.hi * y.lo, hh = x.hi * y.hi;
                yield inI32(Math.min(Math.min(ll, lh), Math.min(hl, hh)),
                        Math.max(Math.max(ll, lh), Math.max(hl, hh)));
            }
            case SREM -> {
                if (n == 0) yield FULL;
                long cap = Math.abs((long) n) - 1;
                yield new Range(x.lo < 0 ? Math.max(x.lo, -cap) : 0,
                        x.hi > 0 ? Math.min(x.hi, cap) : 0);
            }
            case SDIV -> {
                if (n == 0 || n == -1 && x.lo == Integer.MIN_VALUE) yield FULL;
                long q1 = x.lo / n, q2 = x.hi / n;
                yield new Range(Math.min(q1, q2), Math.max(q1, q2));
            }
            case AND -> {
                if (c != null && n >= 0) yield masked(x, n);
                if (b.left() instanceof IntConst mask && mask.asI32() >= 0)
                    yield masked(y, mask.asI32());
                yield FULL;
            }
            case LSHR -> n >= 1 && n <= 31
                    ? new Range(0, x.lo >= 0 ? x.hi >>> n : (1L << (32 - n)) - 1) : FULL;
            case ASHR -> c != null && n >= 0 && n <= 31 ? new Range(x.lo >> n, x.hi >> n) : FULL;
            default -> FULL;
        };
    }

    private static Range masked(Range r, int mask) {
        return new Range(0, r.lo >= 0 ? Math.min(r.hi, mask) : mask);
    }

    private void unitStepFloors(BasicBlock block, BasicBlock pre, BasicBlock latch,
                                Map<Local, Inst> defs, Map<Local, Range> floors) {
        if (pre == block || !(latch.terminator() instanceof Inst.Branch br)
                || !br.trueLabel().equals(block.label()) || br.falseLabel().equals(block.label())
                || !(defs.get(br.condition()) instanceof Inst.ICmp cmp)) return;
        for (Inst.Phi phi : block.phis()) {
            if (phi.def().type() != I32.INSTANCE) continue;
            Operand next = phi.valueFrom(latch.label());
            if (!adds(defs.get(next), phi.def(), i32(1))) continue;
            if (!(cmp.pred() == CmpPred.SLT && cmp.left().equals(next)
                    || cmp.pred() == CmpPred.SGT && cmp.right().equals(next))) continue;
            Range start = range(phi.valueFrom(pre.label()));
            if (start.lo >= 0 && start.hi < Integer.MAX_VALUE)
                floors.put(phi.def(), new Range(start.lo, Integer.MAX_VALUE - 1L));
        }
    }

    private void chunkFloors(BasicBlock block, BasicBlock pre, Map<Local, Inst> defs,
                             Map<Local, Range> floors) {
        if (!(block.terminator() instanceof Inst.Branch br) || !br.trueLabel().equals(block.label())
                || br.falseLabel().equals(block.label()) || !(defs.get(br.condition()) instanceof Inst.ICmp cmp))
            return;
        for (Inst.Phi count : block.phis()) {
            if (count.def().type() != I64.INSTANCE
                    || !(defs.get(count.valueFrom(block.label())) instanceof Inst.Binary dec)
                    || dec.op() != SUB || !dec.left().equals(count.def()) || !dec.right().equals(i64(1))) continue;
            CmpPred test = predicate(cmp, dec.def(), i64(0));
            if (test != CmpPred.SGT && test != CmpPred.NE) continue;
            if (!(defs.get(count.valueFrom(pre.label())) instanceof Inst.Binary chunks)
                    || chunks.op() != LSHR || !(chunks.right() instanceof IntConst k)
                    || k.value() < 1 || k.value() > 5) continue;
            int shift = (int) k.value(), step = 1 << shift;
            for (Inst.Phi iv : block.phis()) {
                if (!(iv.valueFrom(pre.label()) instanceof IntConst start) || start.type() != I32.INSTANCE
                        || start.asI32() < 0 || start.asI32() > Integer.MAX_VALUE - step
                        || !adds(defs.get(iv.valueFrom(block.label())), iv.def(), i32(step))) continue;
                long maxTrips = chunkTripLimit(chunks.left(), start, pre, block, defs,
                        test == CmpPred.NE ? step : 0);
                if (maxTrips < 0) continue;
                // A zero count with an sgt latch still executes the first chunk.
                long iterations = Math.max(1, maxTrips >> shift);
                long last = start.asI32() + (iterations - 1) * step;
                floors.put(iv.def(), new Range(start.asI32(), last));
            }
        }
    }

    private long chunkTripLimit(Operand trips, IntConst start, BasicBlock pre, BasicBlock block,
                                Map<Local, Inst> defs, int minTrips) {
        Operand bound = tripBound(trips, start, defs);
        boolean inclusive = false;
        if (bound == null && defs.get(trips) instanceof Inst.Binary add && add.op() == ADD) {
            Operand difference = otherOperand(add, i64(1));
            if (difference != null) bound = tripBound(difference, start, defs);
            if (bound == null) {
                Operand wideBound = otherOperand(add, i64(1L - start.asI32()));
                if (wideBound != null) bound = sextSource(wideBound, defs);
            }
            inclusive = true;
        }
        // Reassociation can cancel both offsets in sext(bound) - 1 + 1.
        if (bound == null && start.asI32() == 1) {
            bound = sextSource(trips, defs);
            inclusive = true;
        }
        if (bound == null) return -1;
        Range limits = range(bound);
        long hi = limits.hi, offset = (inclusive ? 1L : 0L) - start.asI32();
        if (inclusive && hi == Integer.MAX_VALUE) {
            if (!entryImplies(pre, block, bound, CmpPred.NE, Integer.MAX_VALUE, defs)) return -1;
            hi--;
        }
        // lshr treats a negative trip count as unsigned. An ne latch also needs
        // a nonzero initial chunk count to avoid wrapping the decrement.
        if (limits.lo + offset < minTrips
                && !entryImplies(pre, block, trips, CmpPred.SGE, minTrips, defs)
                && !entryImplies(pre, block, bound, CmpPred.SGE, minTrips - offset, defs)) return -1;
        return hi + offset;
    }

    private static Operand tripBound(Operand trips, IntConst start, Map<Local, Inst> defs) {
        if (defs.get(trips) instanceof Inst.Binary b && b.op() == SUB
                && start.equals(sextSource(b.right(), defs))) return sextSource(b.left(), defs);
        return start.asI32() == 0 ? sextSource(trips, defs) : null;
    }

    private static Operand sextSource(Operand wide, Map<Local, Inst> defs) {
        if (wide instanceof IntConst c && c.type() == I64.INSTANCE && c.value() == c.asI32())
            return i32(c.asI32());
        if (defs.get(wide) instanceof Inst.Cast cast && cast.op() == Inst.CastOp.SEXT
                && cast.source().type() == I32.INSTANCE && cast.def().type() == I64.INSTANCE)
            return cast.source();
        return null;
    }

    private static boolean adds(Inst inst, Operand base, IntConst step) {
        return inst instanceof Inst.Binary add && add.op() == ADD && base.equals(otherOperand(add, step));
    }

    private static Operand otherOperand(Inst.Binary b, Operand value) {
        if (b.right().equals(value)) return b.left();
        return b.left().equals(value) ? b.right() : null;
    }

    private static CmpPred predicate(Inst.ICmp cmp, Operand left, Operand right) {
        if (cmp.left().equals(left) && cmp.right().equals(right)) return cmp.pred();
        if (cmp.right().equals(left) && cmp.left().equals(right)) return cmp.pred().swapOperands();
        return null;
    }

    private static boolean entryImplies(BasicBlock pre, BasicBlock block, Operand value,
                                        CmpPred needed, long limit, Map<Local, Inst> defs) {
        if (!(pre.terminator() instanceof Inst.Branch br) || br.trueLabel().equals(br.falseLabel()))
            return false;
        var work = new ArrayDeque<EdgeCondition>();
        var visited = new HashSet<EdgeCondition>();
        work.push(new EdgeCondition(br.condition(), br.trueLabel().equals(block.label())));
        while (!work.isEmpty()) {
            var edge = work.pop();
            if (!visited.add(edge)) continue;
            Inst test = defs.get(edge.value());
            if (test instanceof Inst.Binary b && b.op() == (edge.holds() ? AND : OR)) {
                work.push(new EdgeCondition(b.left(), edge.holds()));
                work.push(new EdgeCondition(b.right(), edge.holds()));
            } else if (test instanceof Inst.Select s) {
                Operand inactive = edge.holds() ? s.falseValue() : s.trueValue();
                if (inactive.equals(Operand.i1(!edge.holds()))) {
                    work.push(new EdgeCondition(s.condition(), edge.holds()));
                    work.push(new EdgeCondition(edge.holds() ? s.trueValue() : s.falseValue(), edge.holds()));
                }
            } else if (test instanceof Inst.ICmp cmp) {
                Operand rhs = cmp.left().equals(value) ? cmp.right() : cmp.left();
                if (!(rhs instanceof IntConst c)) continue;
                CmpPred pred = predicate(cmp, value, rhs);
                if (pred == null) continue;
                if (!edge.holds()) pred = pred.negate();
                if (needed == CmpPred.NE && pred == CmpPred.NE && c.value() == limit) return true;
                if (needed == CmpPred.SGE && (pred == CmpPred.SGE && c.value() >= limit
                        || pred == CmpPred.SGT && c.value() >= limit - 1)) return true;
            }
        }
        return false;
    }

    private Local binary(Inst.BinOp op, Operand x, Operand y) {
        Local dest = fn.freshReg(x.type());
        out.add(new Inst.Binary(dest, op, x, y));
        return dest;
    }

    private Local compare(CmpPred pred, Operand x, Operand y) {
        Local dest = fn.freshReg(IrType.I1.INSTANCE);
        out.add(new Inst.ICmp(dest, pred, x, y));
        return dest;
    }

    private boolean reuseRemainder(Local dest, Operand x, long ad) {
        Inst.Binary add = i32Adds.get(x);
        if (add == null || !(add.right() instanceof IntConst off))
            return false;
        Operand base = add.left();
        int offset = off.asI32();
        if (offset <= 0 || offset >= ad || range(base).lo < 0) return false;
        Local prior = remCache.get(new RemKey(base, ad));
        if (prior == null) return false;
        // Nonnegative base and x rule out wrapping base + offset.
        // prior <= base, so prior + offset also fits in signed i32.
        Local sum = binary(ADD, prior, off);
        IntConst divisor = i32((int) ad);
        Local ge = compare(CmpPred.SGE, sum, divisor);
        Local sub = binary(SUB, sum, divisor);
        out.add(new Inst.Select(dest, ge, sub, sum));
        return true;
    }

    private void emit(Inst.Binary b, int d) {
        Operand x = b.left();
        Local dest = b.def();
        boolean rem = b.op() == SREM;
        if (d == Integer.MIN_VALUE) {
            Local eq = compare(CmpPred.EQ, x, i32(d));
            if (rem) out.add(new Inst.Select(dest, eq, i32(0), x));
            else out.add(new Inst.Cast(dest, Inst.CastOp.ZEXT, eq));
            return;
        }

        Range rx = range(x);
        long maxMag = Math.max(Math.abs(rx.lo), Math.abs(rx.hi));
        boolean nonNeg = rx.lo >= 0;
        long ad = Math.abs((long) d);
        if (maxMag < ad) {
            out.add(new Inst.Binary(dest, rem ? ADD : AND, x, i32(0)));
            return;
        }
        if (rem && nonNeg && reuseRemainder(dest, x, ad)) return;

        int k = 63 - Long.numberOfLeadingZeros(ad);
        boolean power = ad == (1L << k);
        IntConst divisor = i32((int) ad);
        if (!power && maxMag < 2 * ad && (nonNeg || rem)) {
            Local high = compare(CmpPred.SGE, x, divisor);
            if (!rem) {
                Local q = d > 0 ? dest : fn.freshReg(I32.INSTANCE);
                out.add(new Inst.Cast(q, Inst.CastOp.ZEXT, high));
                if (d < 0) out.add(new Inst.Binary(dest, SUB, i32(0), q));
                return;
            }
            Local positive = binary(SUB, x, divisor);
            Operand fallback = x;
            if (!nonNeg) {
                Local low = compare(CmpPred.SLE, x, i32((int) -ad));
                Local negative = binary(ADD, x, divisor);
                Local corrected = fn.freshReg(I32.INSTANCE);
                out.add(new Inst.Select(corrected, low, negative, x));
                fallback = corrected;
            }
            out.add(new Inst.Select(dest, high, positive, fallback));
            return;
        }

        Local q = !rem && d > 0 ? dest : fn.freshReg(I32.INSTANCE);
        if (power) {
            if (nonNeg) {
                if (rem) {
                    out.add(new Inst.Binary(dest, AND, x, i32((int) (ad - 1))));
                    return;
                }
                out.add(new Inst.Binary(q, LSHR, x, i32(k)));
            } else {
                Local sign = binary(ASHR, x, i32(31));
                Local bias = binary(LSHR, sign, i32(32 - k));
                Local biased = binary(ADD, x, bias);
                if (rem) {
                    Local multiple = binary(AND, biased, i32((int) -ad));
                    out.add(new Inst.Binary(dest, SUB, x, multiple));
                    return;
                }
                out.add(new Inst.Binary(q, ASHR, biased, i32(k)));
            }
        } else {
            int p = 32 + k;
            long m = ((1L << p) + ad - 1) / ad;
            int commonShift = Long.numberOfTrailingZeros(m);
            m >>= commonShift;
            p -= commonShift;
            Local wide = fn.freshReg(I64.INSTANCE);
            out.add(new Inst.Cast(wide, nonNeg ? Inst.CastOp.ZEXT : Inst.CastOp.SEXT, x));
            Local product = binary(MUL, wide, i64(m));
            Local high = binary(nonNeg ? LSHR : ASHR, product, i64(p));
            Local q0 = nonNeg ? q : fn.freshReg(I32.INSTANCE);
            out.add(new Inst.Cast(q0, Inst.CastOp.TRUNC, high));
            if (rem) {
                Local multiple = binary(MUL, q0, divisor);
                Operand adjusted = x;
                if (!nonNeg) {
                    Local mask = binary(ASHR, x, i32(31));
                    Local correction = binary(AND, mask, divisor);
                    adjusted = binary(SUB, x, correction);
                }
                out.add(new Inst.Binary(dest, SUB, adjusted, multiple));
                return;
            }
            if (!nonNeg) {
                Local sign = binary(LSHR, x, i32(31));
                out.add(new Inst.Binary(q, ADD, q0, sign));
            }
        }
        if (d < 0) out.add(new Inst.Binary(dest, SUB, i32(0), q));
    }
}
