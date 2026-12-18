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
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class Unroll {
    private record Counter(Inst.Phi iv, Operand start, Operand bound, CmpPred predicate, int step) {
        boolean descending() { return step < 0; }
        boolean inclusive() { return predicate == CmpPred.SLE || predicate == CmpPred.SGE; }
    }

    private Unroll() {}

    // Request CFG rediscovery when a backedge was removed or redirected.
    static boolean tryExpand(IrFunction fn, BasicBlock pre, BasicBlock body, BasicBlock exit, Inst.Branch br,
                             boolean preferPointerLsr) {
        if (body.instructions().size() > 48) return false;
        Map<Operand, Inst> defs = new HashMap<>();
        Map<Operand, Integer> uses = new HashMap<>();
        int weight = 0;
        for (Inst inst : body.instructions()) {
            if (inst instanceof Inst.Alloca || inst instanceof Inst.Call c && !c.callee().equals("@__spl_pow"))
                return false;
            if (inst.def() != null) defs.put(inst.def(), inst);
            if (!(inst instanceof Inst.Phi) && !inst.isTerminator())
                weight += inst instanceof Inst.Binary bin && bin.op().mayTrap() ? 7 : 1;
            for (Operand use : inst.uses()) uses.merge(use, 1, Integer::sum);
        }
        if (!(defs.get(br.condition()) instanceof Inst.ICmp cmp))
            return chain(fn, body, body, List.of(body), exit, 4);
        List<Inst.Phi> phis = body.phis();
        for (Inst.Phi phi : phis) {
            if (!(phi.def().type() instanceof IrType.I32)) continue;
            Operand start = phi.valueFrom(pre.label()), next = phi.valueFrom(body.label());
            if (start == null || defs.containsKey(start) || start instanceof Operand.Undef
                    || !(defs.get(next) instanceof Inst.Binary update)) continue;
            int step = constStep(update, phi.def());
            boolean left = cmp.left().equals(next);
            if (!left && !cmp.right().equals(next)) continue;
            Operand bound = left ? cmp.right() : cmp.left();
            CmpPred pred = left ? cmp.pred() : cmp.pred().swapOperands();
            if (defs.containsKey(bound) || bound instanceof Operand.Undef) continue;
            if (step == 0) {
                if (variable(fn, pre, body, exit, phi, start, bound, pred, update, defs)) return false;
                continue;
            }
            boolean ordered = step > 0 ? pred == CmpPred.SLT || pred == CmpPred.SLE
                    : pred == CmpPred.SGT || pred == CmpPred.SGE;
            if (!ordered && !((step == 1 || step == -1) && pred == CmpPred.NE)) continue;
            Counter counter = new Counter(phi, start, bound, pred, step);
            int exactTrips = smallConstantTrips(start, bound, pred, step);
            int workInsts = body.instructions().size() - phis.size() - 1;
            boolean full = exactTrips > 0 && exactTrips * workInsts <= 140;
            if (!full && preferPointerLsr && (weight > 16 || body.instructions().stream()
                    .anyMatch(i -> i instanceof Inst.Store || i instanceof Inst.Call
                            || i instanceof Inst.Binary b && b.op().mayTrap()))) return false;
            if (!full && (step < -1024 || step > 1024)) continue;
            Set<Operand> escapes = new HashSet<>();
            for (BasicBlock block : fn.blocks()) {
                if (block == body) continue;
                for (Inst inst : block.instructions())
                    for (Operand use : inst.uses())
                        if (defs.containsKey(use)) escapes.add(use);
            }
            Inst skip = uses.getOrDefault(cmp.def(), 0) == 1 && !escapes.contains(cmp.def()) ? cmp : null;
            if (full) {
                fullUnroll(fn, pre, body, exit, phis, exactTrips, skip);
                return true;
            }
            expand(fn, pre, body, exit, phis, counter, defs, uses, escapes, skip, weight <= 24 ? 3 : 2);
            return false;
        }
        return chain(fn, body, body, List.of(body), exit, 4);
    }

    // Compare sext(iv) against bound - 3*step. The first three updates
    // cannot wrap. The fourth is the original i32 update, including wrap,
    // so sign-extend its actual result for the next group test.
    private static boolean variable(IrFunction fn, BasicBlock pre, BasicBlock tail, BasicBlock exit,
                                    Inst.Phi iv, Operand start, Operand bound, CmpPred pred,
                                    Inst.Binary update, Map<Operand, Inst> defs) {
        boolean up = pred == CmpPred.SLT || pred == CmpPred.SLE;
        if (!up && pred != CmpPred.SGT && pred != CmpPred.SGE) return false;
        boolean sub = update.op() == BinOp.SUB;
        if (!sub && update.op() != BinOp.ADD) return false;
        Operand step = update.left().equals(iv.def()) ? update.right()
                : !sub && update.right().equals(iv.def()) ? update.left() : null;
        if (!(step instanceof Local) || defs.containsKey(step) || tail.instructions().size() > 24) return false;
        Local sign = compare(fn, pre, up != sub ? CmpPred.SGT : CmpPred.SLT, step, Operand.i32(0));
        Local span = binary(fn, pre, BinOp.MUL, wide(fn, pre, step), Operand.i64(sub ? -3 : 3));
        Local limit = binary(fn, pre, BinOp.SUB, wide(fn, pre, bound), span);
        Local enough = compare(fn, pre, pred, wide(fn, pre, start), limit);
        BasicBlock main = new BasicBlock(fn.freshLabel("stride4"));
        BasicBlock rem = new BasicBlock(fn.freshLabel("strideRem"));
        BasicBlock done = new BasicBlock(fn.freshLabel("strideExit"));
        pre.setTerminator(new Inst.Branch(binary(fn, pre, BinOp.AND, sign, enough), main.label(), tail.label()));
        List<Inst.Phi> phis = tail.phis();
        Map<Operand, Operand> initial = new HashMap<>();
        for (Inst.Phi phi : phis) initial.put(phi.def(), fn.freshReg(phi.def().type()));
        var inputs = initial;
        Map<Operand, Operand> last = initial;
        Operand cond = ((Inst.Branch) tail.terminator()).condition();
        boolean live = tail.instructions().stream().anyMatch(i -> !i.isTerminator() && i.uses().contains(cond))
                || fn.blocks().stream().filter(b -> b != tail).flatMap(b -> b.instructions().stream())
                .anyMatch(i -> i.uses().contains(cond));
        Set<Inst> skip = live ? Set.of() : Set.of(defs.get(cond));
        for (int i = 0; i < 4; i++) {
            last = cloneLane(fn, tail, main, inputs, skip);
            inputs = nextInputs(phis, tail, last);
        }
        for (Inst.Phi phi : phis) {
            Operand value = inputs.get(phi.def());
            main.addPhi(NaturalLoops.merge((Local) initial.get(phi.def()), phi.valueFrom(pre.label()), pre, value, main));
            phi.incomings().add(new Inst.PhiIncoming(value, rem.label()));
        }
        Operand next = inputs.get(iv.def());
        main.add(new Inst.Branch(compare(fn, main, pred, wide(fn, main, next), limit), main.label(), rem.label()));
        rem.add(new Inst.Branch(compare(fn, rem, pred, next, bound), tail.label(), done.label()));
        NaturalLoops.mergeEscapes(fn, Set.of(tail.label()), tail, Map.of(), rem, last, done, exit);
        ((Inst.Branch) tail.terminator()).setFalseLabel(done.label());
        done.add(new Inst.Jump(exit.label()));
        fn.blocks().addAll(List.of(main, rem, done));
        return true;
    }

    static Local wide(IrFunction fn, BasicBlock block, Operand value) {
        Local dest = fn.freshReg(IrType.I64.INSTANCE);
        block.insertBeforeTerminator(new Inst.Cast(dest, Inst.CastOp.SEXT, value));
        return dest;
    }

    // Chain copies without moving tests across loads. Each original exit edge
    // has a corresponding edge in every copy. Preserve existing phi inputs
    // and create exit phis for values previously used directly downstream.
    static boolean chain(IrFunction fn, BasicBlock head, BasicBlock latch, List<BasicBlock> region,
                         BasicBlock exit, int factor) {
        boolean single = head == latch;
        // A load scan carrying a pointer into the exit would multiply
        // both the pointer copies and branch sites on short searches.
        if (single && exit.phis().stream().anyMatch(p -> p.def().type() instanceof IrType.Ptr)) return false;
        var defs = NaturalLoops.definitions(region);
        Set<String> inside = new HashSet<>();
        List<BasicBlock> exiting = new ArrayList<>();
        int size = 0;
        for (BasicBlock b : region) {
            inside.add(b.label());
            if (b.successors().contains(exit.label())) exiting.add(b);
            size += b.instructions().size();
            for (Inst inst : b.instructions()) {
                if (inst instanceof Inst.Call || inst instanceof Inst.Alloca
                        || single && (inst instanceof Inst.Store || inst instanceof Inst.Binary && !Licm.pure(inst)))
                    return false;
            }
        }
        if (size > (single ? 16 : 18) || exiting.isEmpty()) return false;
        for (BasicBlock b : region)
            for (String target : b.successors())
                if (!inside.contains(target) && !target.equals(exit.label())) return false;
        List<Inst.Phi> phis = head.phis(), outputs = exit.phis();
        Map<Operand, Local> escapes = new LinkedHashMap<>();
        for (BasicBlock b : fn.blocks()) {
            if (inside.contains(b.label())) continue;
            for (Inst inst : b.instructions()) {
                if (b == exit && inst instanceof Inst.Phi) continue;
                for (Operand value : inst.uses())
                    if (defs.containsKey(value)) escapes.computeIfAbsent(value, v -> fn.freshReg(v.type()));
            }
        }
        if (!escapes.isEmpty()) {
            for (BasicBlock b : fn.blocks())
                if (!inside.contains(b.label()) && b.successors().contains(exit.label())) return false;
            for (BasicBlock b : fn.blocks()) {
                if (inside.contains(b.label())) continue;
                for (Inst inst : b.instructions()) {
                    if (b == exit && inst instanceof Inst.Phi) continue;
                    inst.replaceUses(v -> escapes.containsKey(v) ? escapes.get(v) : v);
                }
            }
            escapes.forEach((value, local) -> {
                List<Inst.PhiIncoming> incoming = new ArrayList<>();
                for (BasicBlock b : exiting) incoming.add(new Inst.PhiIncoming(value, b.label()));
                Inst.Phi phi = new Inst.Phi(local, incoming);
                exit.addPhi(phi);
                outputs.add(phi);
            });
        }

        Inst originalBack = latch.terminator();
        BasicBlock previous = latch;
        Map<Operand, Operand> values = Map.of();
        for (int i = 1; i < factor; i++) {
            Map<Operand, Operand> lane = nextInputs(phis, latch, values);
            Map<String, String> labels = new HashMap<>();
            for (BasicBlock b : region) {
                labels.put(b.label(), fn.freshLabel("lane"));
                for (Inst inst : b.instructions())
                    if (inst.def() != null && !lane.containsKey(inst.def()))
                        lane.put(inst.def(), fn.freshReg(inst.def().type()));
            }
            BasicBlock back = null;
            for (BasicBlock b : region) {
                BasicBlock copy = new BasicBlock(labels.get(b.label()));
                for (Inst inst : b.instructions()) {
                    if (b == head && inst instanceof Inst.Phi) continue;
                    if (b == latch && inst.isTerminator()) inst = originalBack;
                    copy.add(inst.copyWith((Local) lane.get(inst.def()), v -> lane.getOrDefault(v, v),
                            s -> s.equals(head.label()) ? s : labels.getOrDefault(s, s)));
                }
                if (b == latch) back = copy;
                fn.blocks().add(copy);
            }
            for (Inst.Phi phi : outputs) {
                for (BasicBlock b : exiting) {
                    Operand old = phi.valueFrom(b.label());
                    phi.incomings().add(new Inst.PhiIncoming(lane.getOrDefault(old, old), labels.get(b.label())));
                }
            }
            previous.setTerminator(previous.terminator().copyWith(null, v -> v,
                    s -> s.equals(head.label()) ? labels.get(s) : s));
            previous = back;
            values = lane;
        }
        var next = nextInputs(phis, latch, values);
        for (Inst.Phi phi : phis) {
            phi.removePredecessor(latch.label());
            phi.incomings().add(new Inst.PhiIncoming(next.get(phi.def()), previous.label()));
        }
        return true;
    }

    static int constStep(Inst.Binary update, Operand iv) {
        if (update.op() == BinOp.ADD) {
            Operand step = update.left().equals(iv) ? update.right()
                    : update.right().equals(iv) ? update.left() : null;
            if (step instanceof Operand.IntConst c) return c.asI32();
        } else if (update.op() == BinOp.SUB && update.left().equals(iv)
                && update.right() instanceof Operand.IntConst c) {
            return -c.asI32();
        }
        return 0;
    }

    static boolean evalInt(CmpPred pred, Operand.IntConst left, Operand.IntConst right) {
        long a = left.value(), b = right.value();
        if (left.type() instanceof IrType.I1) {
            a = -a;
            b = -b;
        }
        return switch (pred) {
            case EQ -> a == b;
            case NE -> a != b;
            case SLT -> a < b;
            case SLE -> a <= b;
            case SGT -> a > b;
            case SGE -> a >= b;
            case ULT -> Long.compareUnsigned(a, b) < 0;
            case ULE -> Long.compareUnsigned(a, b) <= 0;
            case UGT -> Long.compareUnsigned(a, b) > 0;
            case UGE -> Long.compareUnsigned(a, b) >= 0;
        };
    }

    static int smallConstantTrips(Operand initial, Operand limit, CmpPred pred, int step) {
        if (!(initial instanceof Operand.IntConst start) || start.type() != IrType.I32.INSTANCE
                || !(limit instanceof Operand.IntConst bound) || bound.type() != IrType.I32.INSTANCE) return 0;
        int cur = start.asI32();
        for (int trips = 1; trips <= 16; trips++) {
            cur += step;
            if (!evalInt(pred, Operand.i32(cur), bound)) return trips;
        }
        return 0;
    }

    static Map<Operand, Operand> cloneLane(IrFunction fn, BasicBlock source, BasicBlock dest,
                                                    Map<Operand, Operand> inputs, Set<Inst> skip) {
        Map<Operand, Operand> values = new HashMap<>(inputs);
        for (Inst inst : source.instructions()) {
            if (inst instanceof Inst.Phi || inst.isTerminator() || skip.contains(inst)) continue;
            Local def = inst.def() == null ? null : fn.freshReg(inst.def().type());
            dest.add(inst.copyWith(def, v -> values.getOrDefault(v, v), s -> s));
            if (def != null) values.put(inst.def(), def);
        }
        return values;
    }

    static Map<Operand, Operand> nextInputs(List<Inst.Phi> phis, BasicBlock source,
                                                     Map<Operand, Operand> values) {
        // Every backedge input reads from the same lane, including phi swaps.
        Map<Operand, Operand> next = new HashMap<>();
        for (Inst.Phi phi : phis) {
            Operand back = phi.valueFrom(source.label());
            next.put(phi.def(), values.getOrDefault(back, back));
        }
        return next;
    }

    private static void fullUnroll(IrFunction fn, BasicBlock pre, BasicBlock body, BasicBlock exit,
                                   List<Inst.Phi> phis, int trips, Inst skipCond) {
        Map<Operand, Operand> inputs = new HashMap<>();
        for (Inst.Phi phi : phis) inputs.put(phi.def(), phi.valueFrom(pre.label()));
        Set<Inst> skip = skipCond == null ? Set.of() : Set.of(skipCond);
        BasicBlock straight = new BasicBlock(body.label());
        Map<Operand, Operand> last = inputs;
        for (int lane = 0; lane < trips; lane++) {
            last = cloneLane(fn, body, straight, inputs, skip);
            if (lane + 1 < trips) inputs = nextInputs(phis, body, last);
        }
        body.instructions().clear();
        body.instructions().addAll(straight.instructions());
        body.add(new Inst.Jump(exit.label()));
        // The mapping contains phi values on entry to the final lane.
        Map<Operand, Operand> finalLane = last;
        for (BasicBlock block : fn.blocks()) {
            if (block == body) continue;
            for (Inst inst : block.instructions()) inst.replaceUses(v -> finalLane.getOrDefault(v, v));
        }
    }

    static Local binary(IrFunction fn, BasicBlock block, BinOp op, Operand a, Operand b) {
        Local result = fn.freshReg(a.type());
        block.insertBeforeTerminator(new Inst.Binary(result, op, a, b));
        return result;
    }

    static Local compare(IrFunction fn, BasicBlock block, CmpPred pred, Operand a, Operand b) {
        Local result = fn.freshReg(IrType.I1.INSTANCE);
        block.insertBeforeTerminator(new Inst.ICmp(result, pred, a, b));
        return result;
    }

    private static void expand(IrFunction fn, BasicBlock pre, BasicBlock tail, BasicBlock exit,
                               List<Inst.Phi> phis, Counter counter, Map<Operand, Inst> defs,
                               Map<Operand, Integer> uses, Set<Operand> escapes, Inst skipCond, int shift) {
        // Extend before subtraction: the inclusive range can have 2^32 elements.
        // With an inclusive bound at a signed extreme, the original induction may wrap.
        Local start = fn.freshReg(IrType.I64.INSTANCE), bound = fn.freshReg(IrType.I64.INSTANCE);
        pre.insertBeforeTerminator(new Inst.Cast(start, Inst.CastOp.SEXT, counter.start()));
        pre.insertBeforeTerminator(new Inst.Cast(bound, Inst.CastOp.SEXT, counter.bound()));
        Local trips = counter.descending() ? binary(fn, pre, BinOp.SUB, start, bound)
                : binary(fn, pre, BinOp.SUB, bound, start);
        if (counter.inclusive()) trips = binary(fn, pre, BinOp.ADD, trips, Operand.i64(1));
        int stride = Math.abs(counter.step());
        int factor = 1 << shift;
        Local safe = null;
        if (stride > 1) {
            int limit = counter.descending() ? Integer.MIN_VALUE + stride : Integer.MAX_VALUE - stride;
            Local safeBound = compare(fn, pre, counter.descending() ? CmpPred.SGE : CmpPred.SLE,
                    counter.bound(), Operand.i32(limit));
            Local positive = compare(fn, pre, CmpPred.SGT, trips, Operand.i64(0));
            safe = binary(fn, pre, BinOp.AND, safeBound, positive);
            Local numerator = binary(fn, pre, BinOp.ADD, trips, Operand.i64(stride - 1));
            trips = (stride & (stride - 1)) == 0
                    ? binary(fn, pre, BinOp.LSHR, numerator, Operand.i64(Integer.numberOfTrailingZeros(stride)))
                    : binary(fn, pre, BinOp.SDIV, numerator, Operand.i64(stride));
        } else if (counter.inclusive()) {
            int extreme = counter.descending() ? Integer.MIN_VALUE : Integer.MAX_VALUE;
            safe = compare(fn, pre, CmpPred.NE, counter.bound(), Operand.i32(extreme));
        }
        Local enough = compare(fn, pre, CmpPred.SGE, trips, Operand.i64(factor));
        if (safe != null) enough = binary(fn, pre, BinOp.AND, enough, safe);
        if (stride == 1 && skipAdditiveIterations(fn, pre, tail, counter, defs, trips, enough)) return;

        BasicBlock main = new BasicBlock(fn.freshLabel("body" + factor));
        BasicBlock rem = new BasicBlock(fn.freshLabel("remPre"));
        BasicBlock done = new BasicBlock(fn.freshLabel("unrollExit"));
        Local chunks = binary(fn, pre, BinOp.LSHR, trips, Operand.i64(shift));
        // Short trips and rejected ranges keep the original first iteration.
        pre.setTerminator(new Inst.Branch(enough, main.label(), tail.label()));

        Local count = fn.freshReg(IrType.I64.INSTANCE);
        Map<Operand, Operand> entry = new HashMap<>();
        for (Inst.Phi phi : phis) entry.put(phi.def(), fn.freshReg(phi.def().type()));
        List<TreeReduction> trees = findTreeReductions(tail, phis, counter, defs, uses, escapes);
        Set<Inst> skip = new HashSet<>();
        if (skipCond != null) skip.add(skipCond);
        for (TreeReduction tree : trees) skip.add(tree.update());
        Map<Operand, Operand> carried = entry;
        Map<Operand, Operand> last = entry;
        for (int lane = 0; lane < factor; lane++) {
            last = cloneLane(fn, tail, main, carried, skip);
            for (TreeReduction tree : trees) {
                Operand cur = last.getOrDefault(tree.term(), tree.term());
                Operand[] pending = tree.pending();
                int level = 0;
                while (pending[level] != null) {
                    cur = binary(fn, main, tree.update().op(), pending[level], cur);
                    pending[level++] = null;
                }
                pending[level] = cur;
            }
            carried = nextInputs(phis, tail, last);
        }
        for (TreeReduction tree : trees) {
            Operand result = binary(fn, main, tree.update().op(), entry.get(tree.phi().def()), tree.pending()[shift]);
            carried.put(tree.phi().def(), result);
            last.put(tree.update().def(), result);
        }
        Local dec = binary(fn, main, BinOp.SUB, count, Operand.i64(1));
        main.addPhi(NaturalLoops.merge(count, chunks, pre, dec, main));
        for (Inst.Phi phi : phis) {
            Operand value = carried.get(phi.def());
            main.addPhi(NaturalLoops.merge((Local) entry.get(phi.def()), phi.valueFrom(pre.label()), pre, value, main));
            phi.incomings().add(new Inst.PhiIncoming(value, rem.label()));
        }
        Local more = compare(fn, main, CmpPred.SGT, dec, Operand.i64(0));
        main.add(new Inst.Branch(more, main.label(), rem.label()));
        Local leftover = compare(fn, rem, counter.predicate(),
                carried.get(counter.iv().def()), counter.bound());
        rem.add(new Inst.Branch(leftover, tail.label(), done.label()));

        NaturalLoops.mergeEscapes(fn, Set.of(tail.label()), tail, Map.of(), rem, last, done, exit);
        ((Inst.Branch) tail.terminator()).setFalseLabel(done.label());
        done.add(new Inst.Jump(exit.label()));
        fn.blocks().addAll(List.of(main, rem, done));
    }

    private record TreeReduction(Inst.Phi phi, Inst.Binary update, Operand term, Operand[] pending) {}

    private static List<TreeReduction> findTreeReductions(BasicBlock tail, List<Inst.Phi> phis,
                                                          Counter counter, Map<Operand, Inst> defs,
                                                          Map<Operand, Integer> uses, Set<Operand> escapes) {
        List<TreeReduction> trees = new ArrayList<>();
        for (Inst.Phi phi : phis) {
            Local acc = phi.def();
            if (phi == counter.iv() || !(acc.type() instanceof IrType.I32 || acc.type() instanceof IrType.I64)
                    || uses.getOrDefault(acc, 0) != 1 || escapes.contains(acc)
                    || !(defs.get(phi.valueFrom(tail.label())) instanceof Inst.Binary update)
                    || !update.op().isCommutative() || uses.getOrDefault(update.def(), 0) != 1) continue;
            boolean left = update.left().equals(acc), right = update.right().equals(acc);
            if (left != right)
                trees.add(new TreeReduction(phi, update, left ? update.right() : update.left(), new Operand[4]));
        }
        return trees;
    }

    private record Reduction(Inst.Phi phi, BinOp operation, Operand term) {}

    private static boolean skipAdditiveIterations(IrFunction fn, BasicBlock pre, BasicBlock body,
                                                   Counter counter, Map<Operand, Inst> defs,
                                                   Local trips, Local enough) {
        for (Inst inst : body.instructions()) {
            if (!(inst instanceof Inst.Phi || inst instanceof Inst.Branch || Licm.pure(inst))) return false;
        }
        List<Reduction> reductions = new ArrayList<>();
        for (Inst.Phi phi : body.phis()) {
            if (phi.def().type() != IrType.I32.INSTANCE || phi.valueFrom(pre.label()) instanceof Operand.Undef
                    || !(defs.get(phi.valueFrom(body.label())) instanceof Inst.Binary update)) return false;
            Operand term;
            if ((update.op() == BinOp.ADD || update.op() == BinOp.SUB) && update.left().equals(phi.def())) {
                term = update.right();
            } else if (update.op() == BinOp.ADD && update.right().equals(phi.def())) {
                term = update.left();
            } else return false;
            if (term instanceof Operand.Undef || defs.containsKey(term) && !term.equals(counter.iv().def()))
                return false;
            reductions.add(new Reduction(phi, update.op(), term));
        }
        Local prior = binary(fn, pre, BinOp.SUB, trips, Operand.i64(1));
        Local skipped = fn.freshReg(IrType.I64.INSTANCE);
        pre.insertBeforeTerminator(new Inst.Select(skipped, enough, prior, Operand.i64(0)));
        Local count = truncate(fn, pre, skipped);
        Local sum = null;
        for (Reduction reduction : reductions) {
            Local delta;
            if (reduction.term().equals(counter.iv().def())) {
                if (sum == null) {
                    Local previous = binary(fn, pre, BinOp.SUB, skipped, Operand.i64(1));
                    Local product = binary(fn, pre, BinOp.MUL, skipped, previous);
                    Local triangle = truncate(fn, pre, binary(fn, pre, BinOp.LSHR, product, Operand.i64(1)));
                    Local first = binary(fn, pre, BinOp.MUL, count, counter.start());
                    sum = binary(fn, pre, counter.descending() ? BinOp.SUB : BinOp.ADD, first, triangle);
                }
                delta = sum;
            } else {
                delta = binary(fn, pre, BinOp.MUL, count, reduction.term());
            }
            Inst.Phi phi = reduction.phi();
            Local value = binary(fn, pre, reduction.operation(), phi.valueFrom(pre.label()), delta);
            phi.removePredecessor(pre.label());
            phi.incomings().add(new Inst.PhiIncoming(value, pre.label()));
        }
        return true;
    }

    private static Local truncate(IrFunction fn, BasicBlock block, Operand value) {
        Local result = fn.freshReg(IrType.I32.INSTANCE);
        block.insertBeforeTerminator(new Inst.Cast(result, Inst.CastOp.TRUNC, value));
        return result;
    }
}
