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
import impl.opt.loop.NaturalLoops.PointerRange;
import impl.opt.loop.NaturalLoops.UnitCounter;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class LoopInterchange {
    private static final IrType I32 = IrType.I32.INSTANCE;

    private LoopInterchange() {}

    private record Fold(Inst.Phi scalar, Operand init, Inst update, Operand result) {}
    private record Reduction(Inst.Gep target, Inst.Binary index, Operand init, Fold fold, List<Inst> post) {}
    private record Total(Inst.Phi phi, Inst update, Fold fold, int identity, CmpPred minMax) {}

    static boolean tryInterchange(IrFunction fn, BasicBlock outerPre, BasicBlock head, BasicBlock latch,
                                  Set<String> region, Map<String, BasicBlock> blocks, Map<String, List<String>> preds,
                                  Map<BasicBlock, BasicBlock> guarded, Map<BasicBlock, BasicBlock> entries,
                                  Licm licm, Map<String, IrModule.StructDef> structs) {
        if (head == latch || !hasPredecessors(preds, head, outerPre, latch) || head.phis().size() > (LoopOptions.DUAL ? 3 : 2)
                || !(latch.terminator() instanceof Inst.Branch outerBr)
                || region.contains(outerBr.falseLabel())) return false;

        // Initialization may be split from the guard. A constant-true
        // guard may already have merged with the inner preheader.
        List<BasicBlock> prefix = new ArrayList<>();
        BasicBlock guard = null, innerPre = head;
        while (!guarded.containsKey(innerPre)) {
            if (!region.contains(innerPre.label()) || prefix.contains(innerPre)) return false;
            prefix.add(innerPre);
            BasicBlock next;
            if (innerPre.terminator() instanceof Inst.Jump jump) next = blocks.get(jump.targetLabel());
            else if (innerPre.terminator() instanceof Inst.Branch br && guard == null) {
                guard = innerPre;
                next = blocks.get(br.trueLabel());
            } else return false;
            if (!hasPredecessors(preds, next, innerPre)) return false;
            innerPre = next;
        }
        prefix.add(innerPre);
        BasicBlock body = guarded.get(innerPre);
        if (!region.contains(innerPre.label()) || !region.contains(body.label()) || entries.get(body) != innerPre
                || !hasPredecessors(preds, body, innerPre, body)
                || !(innerPre.terminator() instanceof Inst.Jump enter) || !enter.targetLabel().equals(body.label())
                || body.phis().size() > (LoopOptions.MULTI ? 5 : 2) || !(body.terminator() instanceof Inst.Branch innerBr)) return false;
        BasicBlock join = blocks.get(innerBr.falseLabel());
        if (guard != null && !((Inst.Branch) guard.terminator()).falseLabel().equals(join.label())) return false;
        if (guard == null ? !hasPredecessors(preds, join, body)
                          : !hasPredecessors(preds, join, guard, body)) return false;
        if (join != latch && (!(join.terminator() instanceof Inst.Jump jump)
                || !jump.targetLabel().equals(latch.label()) || !hasPredecessors(preds, latch, join))) return false;
        Set<BasicBlock> nest = new HashSet<>(prefix);
        if (!nest.add(body) || !nest.add(join) || (join != latch && !nest.add(latch))
                || nest.size() != region.size() || !region.contains(join.label())) return false;

        Map<Operand, Inst> defs = NaturalLoops.definitions(nest);
        UnitCounter j = NaturalLoops.unitCounter(head, outerPre, latch, defs);
        UnitCounter k = NaturalLoops.unitCounter(body, innerPre, body, defs);
        if (!eligible(j) || !eligible(k) || !latch.instructions().contains(j.next())
                || !latch.instructions().contains(j.test())
                || !matchesGuard(guard, k, NaturalLoops.definitions(fn.blocks()))) return false;

        // Prefer interchange for all nests it already recognizes. The fallback
        // retains the original order of nonlinear recurrences and epilogues.
        if (head.phis().size() <= 2 && body.phis().size() <= 2
                && interchange(fn, outerPre, head, latch, region, blocks, guarded, licm, structs, prefix,
                guard, innerPre, body, join, nest, defs, j, k, outerBr)) return true;
        return ColumnPack.tryPack(fn, outerPre, head, prefix, body, join, latch, j, k, defs,
                guarded, licm, structs);
    }

    private static boolean interchange(IrFunction fn, BasicBlock outerPre, BasicBlock head, BasicBlock latch,
            Set<String> region, Map<String, BasicBlock> blocks, Map<BasicBlock, BasicBlock> guarded,
            Licm licm, Map<String, IrModule.StructDef> structs, List<BasicBlock> prefix,
            BasicBlock guard, BasicBlock innerPre, BasicBlock body, BasicBlock join, Set<BasicBlock> nest,
            Map<Operand, Inst> defs, UnitCounter j, UnitCounter k, Inst.Branch outerBr) {
        Map<Operand, Set<Inst>> users = new HashMap<>();
        Set<Operand> escapes = new HashSet<>();
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                for (Operand use : inst.uses()) {
                    if (!defs.containsKey(use)) continue;
                    if (!nest.contains(block)) escapes.add(use);
                    else users.computeIfAbsent(use, key -> new HashSet<>()).add(inst);
                }
            }
        }
        if (!users.getOrDefault(k.test().def(), Set.of()).equals(Set.of(body.terminator()))) return false;

        Inst.Phi outer = head.phis().size() == 2 ? otherPhi(head, j) : null;
        if (outer == null ? !escapes.isEmpty() : !Set.of(outer.valueFrom(latch.label())).containsAll(escapes))
            return false;
        Inst.Store initial = null, result = null;
        for (BasicBlock block : prefix) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Store store && block == head && initial == null) initial = store;
                else if (inst != j.iv() && inst != outer && !inst.isTerminator() && !safePure(inst)) return false;
            }
        }
        List<Inst> suffix = new ArrayList<>();
        Inst.Load previous = null;
        for (BasicBlock block : join == latch ? List.of(join) : List.of(join, latch)) {
            for (Inst inst : block.instructions()) {
                if (inst == j.next() || inst == j.test() || inst.isTerminator()
                        || inst instanceof Inst.Phi && block == join) continue;
                if (inst instanceof Inst.Store store && result == null) result = store;
                else if (inst instanceof Inst.Load load && previous == null && result == null) previous = load;
                else if (safePure(inst) || inst instanceof Inst.Binary bin && bin.op().mayTrap()
                        && bin.right() instanceof Operand.IntConst c && c.value() != 0) suffix.add(inst);
                else return false;
            }
        }
        var geps = NaturalLoops.geps(fn);
        List<Inst.Load> loads = new ArrayList<>();
        List<Inst.Store> stores = new ArrayList<>();
        boolean profitable = false;
        for (Inst inst : body.instructions()) {
            if (inst instanceof Inst.Load load) {
                loads.add(load);
                profitable |= indexedBy(geps, load.address(), j.iv().def(), k.iv().def(), true, defs, structs);
            } else if (inst instanceof Inst.Store store) stores.add(store);
            else if (!(inst instanceof Inst.Phi) && !inst.isTerminator() && !safePure(inst)) return false;
        }
        if (!profitable) return false;

        Reduction reduction = null;
        Total total = null;
        var aliases = new AliasChecks(fn, licm, geps, defs, j, k, structs);
        if (result != null || outer != null) {
            if (initial != null || !stores.isEmpty() || body.phis().size() != 2) return false;
            Fold fold = scalarReduction(innerPre, body, guard, join, k, defs, users);
            if (fold == null) return false;
            if (outer != null) {
                if (result != null || previous != null) return false;
                total = totalReduction(outer, outerPre, latch, fold, defs, users, suffix);
                if (total == null) return false;
            } else {
                if (result.value().type() != I32
                        || !indexedBy(geps, result.address(), j.iv().def(), k.iv().def(), false, defs, structs))
                    return false;
                for (Inst.Load load : loads) if (!aliases.allow(result.address(), load)) return false;
                Operand init = fold.init();
                List<Inst> post = List.of();
                if (previous != null) {
                    // Wrapping addition can absorb the old C value exactly once.
                    if (!previous.address().equals(result.address()) || !init.equals(Operand.i32(0))
                            || !(fold.update() instanceof Inst.Binary update) || update.op() != BinOp.ADD
                            || !(defs.get(result.value()) instanceof Inst.Binary add) || add.op() != BinOp.ADD
                            || !add.uses().contains(previous.def()) || !add.uses().contains(fold.result())) return false;
                    init = null;
                } else {
                    post = postProcessing(suffix, result.value(), fold.result(), defs);
                    if (post == null) return false;
                }
                reduction = target(geps.get(result.address()), j, init, fold, post, defs);
            }
        } else {
            if (body.phis().size() != 1 || !join.phis().isEmpty() || stores.isEmpty() || previous != null) return false;
            for (Inst.Store store : stores) {
                if (store.value().type() != I32
                        || !indexedBy(geps, store.address(), j.iv().def(), k.iv().def(), false, defs, structs)
                        || !directUpdate(store, stores, loads, geps, defs, users, licm, aliases)) return false;
            }
            if (initial != null) {
                Inst.Store store = stores.get(0);
                if (stores.size() != 1 || !initial.address().equals(store.address())
                        || !invariant(initial.value(), defs)
                        || !(defs.get(store.value()) instanceof Inst.Binary bin) || bin.op() != BinOp.ADD) return false;
                reduction = target(geps.get(store.address()), j, initial.value(), null, List.of(), defs);
            }
        }
        // The target GEP is cloned into both loops. Its base must dominate both.
        if (reduction != null && defs.containsKey(reduction.target().basePtr())) return false;
        prefix.add(body);
        rebuild(fn, outerPre, head, prefix, latch, blocks.get(outerBr.falseLabel()), guarded,
                j, k, reduction, total, aliases, region);
        return true;
    }

    private static boolean eligible(UnitCounter c) {
        return c != null && c.predicate() != CmpPred.NE
                && !(c.predicate() == CmpPred.SLE && c.bound().equals(Operand.i32(Integer.MAX_VALUE)))
                && Unroll.smallConstantTrips(c.start(), c.bound(), c.predicate(), 1) == 0;
    }

    private static boolean safePure(Inst inst) {
        return Licm.pure(inst) && !(inst instanceof Inst.Binary bin && bin.op().mayTrap());
    }

    private static boolean invariant(Operand value, Map<Operand, Inst> defs) {
        return value != null && value.type() == I32 && !(value instanceof Operand.Undef) && !defs.containsKey(value);
    }

    private static Inst.Phi otherPhi(BasicBlock block, UnitCounter counter) {
        return block.phis().get(0) == counter.iv() ? block.phis().get(1) : block.phis().get(0);
    }

    private static Fold scalarReduction(BasicBlock pre, BasicBlock body, BasicBlock guard, BasicBlock join,
                                        UnitCounter k, Map<Operand, Inst> defs, Map<Operand, Set<Inst>> users) {
        Inst.Phi scalar = otherPhi(body, k);
        Operand init = scalar.valueFrom(pre.label());
        Inst update = defs.get(scalar.valueFrom(body.label()));
        if (!invariant(init, defs) || !body.instructions().contains(update)
                || !matchingUpdate(update, scalar.def(), defs, users)) return null;
        // Rotation joins the initial value on the zero-trip path with the last sum.
        Operand result = update.def();
        if (join.phis().size() == 1) {
            Inst.Phi phi = join.phis().get(0);
            if (!update.def().equals(phi.valueFrom(body.label()))
                    || guard != null && !init.equals(phi.valueFrom(guard.label()))
                    || !users.get(update.def()).equals(Set.of(scalar, phi))) return null;
            result = phi.def();
        } else if (guard != null || !join.phis().isEmpty()) return null;
        return new Fold(scalar, init, update, result);
    }

    private static Total totalReduction(Inst.Phi outer, BasicBlock pre, BasicBlock latch, Fold fold,
                                        Map<Operand, Inst> defs, Map<Operand, Set<Inst>> users, List<Inst> suffix) {
        Inst update = defs.get(outer.valueFrom(latch.label()));
        if (!invariant(outer.valueFrom(pre.label()), defs) || !suffix.contains(update)
                || !matchingUpdate(update, outer.def(), defs, users) || !update.uses().contains(fold.result())
                || !users.get(update.def()).equals(Set.of(outer))) return null;
        if (update instanceof Inst.Binary bin && fold.update() instanceof Inst.Binary inner && bin.op() == inner.op()) {
            int identity = switch (bin.op()) {
                case MUL -> 1;
                case AND -> -1;
                default -> 0;
            };
            return new Total(outer, update, fold, identity, null);
        }
        if (update instanceof Inst.Select select && fold.update() instanceof Inst.Select inner) {
            CmpPred pred = NaturalLoops.minMax(select, outer.def(), defs);
            if (pred == NaturalLoops.minMax(inner, fold.scalar().def(), defs))
                return new Total(outer, update, fold, pred == CmpPred.SLT ? Integer.MAX_VALUE : Integer.MIN_VALUE, pred);
        }
        return null;
    }

    // Keep exactly the backwards slice feeding the store. Address computations
    // in the same block are rebuilt separately for each new j induction.
    private static List<Inst> postProcessing(List<Inst> suffix, Operand value, Operand input, Map<Operand, Inst> defs) {
        Set<Operand> needed = new HashSet<>(Set.of(value));
        List<Inst> post = new ArrayList<>();
        for (int i = suffix.size() - 1; i >= 0; i--) {
            Inst inst = suffix.get(i);
            if (!needed.remove(inst.def())) continue;
            if (post.size() == 6 || inst instanceof Inst.Gep) return null;
            post.add(0, inst);
            needed.addAll(inst.uses());
        }
        if (!needed.remove(input)) return null;
        for (Operand use : needed) if (defs.containsKey(use) || use instanceof Operand.Undef) return null;
        return post;
    }

    private static boolean hasPredecessors(Map<String, List<String>> preds, BasicBlock block, BasicBlock... expected) {
        List<String> actual = preds.get(block.label());
        if (actual.size() != expected.length) return false;
        for (BasicBlock pred : expected) if (!actual.contains(pred.label())) return false;
        return true;
    }

    private static boolean matchesGuard(BasicBlock guard, UnitCounter counter, Map<Operand, Inst> defs) {
        if (guard == null)
            return counter.start() instanceof Operand.IntConst start
                    && counter.bound() instanceof Operand.IntConst bound
                    && Unroll.evalInt(counter.predicate(), start, bound);
        Inst.Branch br = (Inst.Branch) guard.terminator();
        return defs.get(br.condition()) instanceof Inst.ICmp cmp
                && (cmp.left().equals(counter.start()) && sameBound(cmp.right(), counter.bound(), defs)
                && cmp.pred() == counter.predicate()
                || cmp.right().equals(counter.start()) && sameBound(cmp.left(), counter.bound(), defs)
                && cmp.pred().swapOperands() == counter.predicate());
    }

    // Rotation can clone a pure bound such as n - 1 into the guard and latch
    // before value numbering has run again.
    private static boolean sameBound(Operand a, Operand b, Map<Operand, Inst> defs) {
        return a.equals(b) || defs.get(a) instanceof Inst.Binary x && defs.get(b) instanceof Inst.Binary y
                && safePure(x) && x.op() == y.op() && x.left().equals(y.left()) && x.right().equals(y.right());
    }

    private static boolean directUpdate(Inst.Store store, List<Inst.Store> stores, List<Inst.Load> loads,
                                        Map<Operand, Inst.Gep> geps, Map<Operand, Inst> defs,
                                        Map<Operand, Set<Inst>> users, Licm licm, AliasChecks aliases) {
        Operand ptr = store.address();
        for (Inst.Store other : stores)
            if (store != other && !NaturalLoops.distinctMemoryRoots(licm, geps, ptr, other.address())) return false;
        Inst update = defs.get(store.value());
        if (update == null || !users.get(update.def()).equals(Set.of(store))) return false;
        int matches = 0;
        for (Inst.Load load : loads) {
            if (!ptr.equals(load.address())) {
                if (!aliases.allow(ptr, load)) return false;
                continue;
            }
            if (load.def().type() != I32 || !matchingUpdate(update, load.def(), defs, users)) return false;
            matches++;
        }
        return matches == 1;
    }

    private static boolean matchingUpdate(Inst update, Operand acc, Map<Operand, Inst> defs,
                                          Map<Operand, Set<Inst>> users) {
        Set<Inst> accesses = users.getOrDefault(acc, Set.of());
        if (update instanceof Inst.Binary bin)
            return bin.op().isCommutative() && (acc.equals(bin.left()) != acc.equals(bin.right()))
                    && accesses.equals(Set.of(bin));
        return update instanceof Inst.Select select && NaturalLoops.minMax(select, acc, defs) != null
                && accesses.equals(Set.of(select, defs.get(select.condition())))
                && users.getOrDefault(select.condition(), Set.of()).equals(Set.of(select));
    }

    private static boolean indexedBy(Map<Operand, Inst.Gep> geps, Operand ptr, Operand j, Operand k,
                                     boolean needsK, Map<Operand, Inst> defs,
                                     Map<String, IrModule.StructDef> structs) {
        Inst.Gep gep = geps.get(ptr);
        if (gep == null || gep.indices().isEmpty() || !NaturalLoops.isI32Element(gep, structs)) return false;
        boolean hasK = false;
        int end = gep.indices().size() - 1;
        Operand column = gep.indices().get(end);
        if (!column.equals(j)) {
            Operand row = addend(column, j, defs);
            if (row == null) return false;
            if (!invariant(row, defs)) {
                if (!rowDependsOnK(row, k, defs)) return false;
                hasK = true;
            }
        }
        while (gep != null) {
            for (int i = 0; i < end; i++) {
                Operand index = gep.indices().get(i);
                if (index.equals(k)) hasK = true;
                else if (defs.containsKey(index) || index instanceof Operand.Undef) return false;
            }
            Operand base = gep.basePtr();
            gep = geps.get(base);
            if (gep == null && (defs.containsKey(base) || base instanceof Operand.Undef)) return false;
            if (gep != null) end = gep.indices().size();
        }
        return hasK == needsK;
    }

    private static Operand addend(Operand sum, Operand iv, Map<Operand, Inst> defs) {
        if (!(defs.get(sum) instanceof Inst.Binary bin) || bin.op() != BinOp.ADD) return null;
        return bin.left().equals(iv) ? bin.right() : bin.right().equals(iv) ? bin.left() : null;
    }

    // A row computation is profitable if k is its only varying input. The
    // alias guard below requires a more specific form for its endpoint proof.
    private static boolean rowDependsOnK(Operand row, Operand k, Map<Operand, Inst> defs) {
        var work = new ArrayDeque<Operand>();
        Set<Operand> seen = new HashSet<>();
        work.push(row);
        while (!work.isEmpty()) {
            Operand value = work.pop();
            if (!seen.add(value) || value.equals(k) || invariant(value, defs)) continue;
            if (!(defs.get(value) instanceof Inst.Binary bin) || !safePure(bin)) return false;
            work.push(bin.left());
            work.push(bin.right());
        }
        return seen.contains(k);
    }

    // Strength reduction can already have turned k * 2^p into k << p.
    private static Operand stride(Operand row, Operand k, Map<Operand, Inst> defs) {
        if (row.equals(k)) return Operand.i32(1);
        if (!(defs.get(row) instanceof Inst.Binary bin)) return null;
        if (bin.op() == BinOp.SHL && bin.left().equals(k) && bin.right() instanceof Operand.IntConst c
                && c.value() >= 0 && c.value() < 32) return Operand.i32(1 << c.asI32());
        if (bin.op() != BinOp.MUL) return null;
        Operand factor = bin.left().equals(k) ? bin.right() : bin.right().equals(k) ? bin.left() : null;
        return invariant(factor, defs) ? factor : null;
    }

    private static Reduction target(Inst.Gep gep, UnitCounter j, Operand init, Fold fold, List<Inst> post,
                                    Map<Operand, Inst> defs) {
        Operand column = gep.indices().get(gep.indices().size() - 1);
        Inst.Binary index = column.equals(j.iv().def()) ? null : (Inst.Binary) defs.get(column);
        return new Reduction(gep, index, init, fold, post);
    }

    // A typed matrix has a positive row stride. For a flattened subscript
    // (offset + iv or k * scale + j), check the signed i32 extrema in i64.
    private record Span(Operand ptr, Inst.Gep gep, UnitCounter column, Operand offset, Operand scale) {}
    private record Pair(Span write, Span read) {}

    private static final class AliasChecks {
        private final IrFunction fn;
        private final Licm licm;
        private final Map<Operand, Inst.Gep> geps;
        private final Map<Operand, Inst> defs;
        private final UnitCounter j, k;
        private final Map<String, IrModule.StructDef> structs;
        private final Set<Operand> roots = new HashSet<>();
        private final Set<Pair> pairs = new LinkedHashSet<>();

        AliasChecks(IrFunction fn, Licm licm, Map<Operand, Inst.Gep> geps, Map<Operand, Inst> defs,
                    UnitCounter j, UnitCounter k, Map<String, IrModule.StructDef> structs) {
            this.fn = fn;
            this.licm = licm;
            this.geps = geps;
            this.defs = defs;
            this.j = j;
            this.k = k;
            this.structs = structs;
        }

        boolean allow(Operand target, Inst.Load load) {
            if (NaturalLoops.distinctMemoryRoots(licm, geps, target, load.address())) return true;
            Operand a = NaturalLoops.memoryRoot(geps, target), b = NaturalLoops.memoryRoot(geps, load.address());
            if (a.equals(b) || load.def().type() != I32
                    || !fn.parameters().contains(a) && !fn.parameters().contains(b)) return false;
            roots.add(a);
            roots.add(b);
            if (roots.size() > 4) return false;
            Span write = span(target), read = span(load.address());
            if (write == null || read == null) return false;
            pairs.add(new Pair(write, read));
            return true;
        }

        private Span span(Operand ptr) {
            if (ptr instanceof Operand.Undef) return null;
            if (!defs.containsKey(ptr)) return new Span(ptr, null, null, null, null);
            Inst.Gep g = geps.get(ptr);
            if (g == null || defs.containsKey(g.basePtr()) || !NaturalLoops.isI32Element(g, structs)) return null;
            int last = g.indices().size() - 1;
            if (last < 0) return null;
            IrType type = g.baseType();
            for (int d = 0; d < last; d++) {
                if (d > 0) {
                    if (!(type instanceof IrType.Array array)) return null;
                    type = array.element();
                }
                Operand index = g.indices().get(d);
                if (index.equals(k.iv().def())) {
                    if (d != last - 1 || !(type instanceof IrType.Array row)
                            || row.length() <= 0 || row.length() > (1L << 28)) return null;
                } else if (!invariant(index, defs)) return null;
            }
            Operand index = g.indices().get(last);
            for (UnitCounter iv : List.of(j, k)) {
                if (index.equals(iv.iv().def())) return new Span(ptr, g, iv, null, null);
                Operand row = addend(index, iv.iv().def(), defs);
                if (invariant(row, defs)) return new Span(ptr, g, iv, row, null);
                if (iv == j && row != null) {
                    Operand scale = stride(row, k.iv().def(), defs);
                    if (scale != null) return new Span(ptr, g, iv, null, scale);
                }
            }
            return null;
        }

        private Operand last(BasicBlock block, UnitCounter c) {
            return c.predicate() == CmpPred.SLE ? c.bound()
                    : Unroll.binary(fn, block, BinOp.SUB, c.bound(), Operand.i32(1));
        }

        private Local endpoint(BasicBlock block, Inst.Gep g, Operand row, Operand column) {
            List<Operand> indices = new ArrayList<>(g.indices());
            indices.replaceAll(v -> v.equals(k.iv().def()) ? row : v);
            indices.set(indices.size() - 1, column);
            Local ptr = fn.freshReg(IrType.Ptr.INSTANCE);
            block.add(new Inst.Gep(ptr, g.baseType(), g.basePtr(), indices));
            return ptr;
        }

        private record Columns(Operand low, Operand high, Operand valid) {}

        private Columns columns(BasicBlock pre, Span span, Operand lastJ, Operand lastK) {
            Operand lo = span.column().start(), hi = span.column() == j ? lastJ : lastK;
            if (span.offset() == null && span.scale() == null) return new Columns(lo, hi, Operand.i1(true));
            Local min, max;
            if (span.scale() == null) min = max = Unroll.wide(fn, pre, span.offset());
            else {
                Operand scale = Unroll.wide(fn, pre, span.scale());
                Operand a = Unroll.binary(fn, pre, BinOp.MUL, Unroll.wide(fn, pre, k.start()), scale);
                Operand b = Unroll.binary(fn, pre, BinOp.MUL, Unroll.wide(fn, pre, lastK), scale);
                Operand forward = Unroll.compare(fn, pre, CmpPred.SLE, a, b);
                min = fn.freshReg(IrType.I64.INSTANCE);
                max = fn.freshReg(IrType.I64.INSTANCE);
                pre.insertBeforeTerminator(new Inst.Select(min, forward, a, b));
                pre.insertBeforeTerminator(new Inst.Select(max, forward, b, a));
            }
            lo = Unroll.binary(fn, pre, BinOp.ADD, min, Unroll.wide(fn, pre, lo));
            hi = Unroll.binary(fn, pre, BinOp.ADD, max, Unroll.wide(fn, pre, hi));
            Operand lower = Unroll.compare(fn, pre, CmpPred.SGE, lo, Operand.i64(Integer.MIN_VALUE));
            Operand upper = Unroll.compare(fn, pre, CmpPred.SLE, hi, Operand.i64(Integer.MAX_VALUE));
            return new Columns(lo, hi, Unroll.binary(fn, pre, BinOp.AND, lower, upper));
        }

        // Validate the scalar coordinates in pre. Only the successful edge
        // computes endpoint pointers and compares them in the alias block.
        Operand emit(BasicBlock pre, BasicBlock block, BasicBlock fast, BasicBlock fallback) {
            Map<Span, PointerRange> ranges = new HashMap<>();
            Operand valid = Unroll.compare(fn, pre, k.predicate(), k.start(), k.bound());
            Operand disjoint = Operand.i1(true);
            Operand lastK = last(pre, k), lastJ = last(pre, j);
            for (Pair pair : pairs) {
                for (Span span : List.of(pair.write(), pair.read())) {
                    if (ranges.containsKey(span)) continue;
                    Operand first = span.ptr(), end = span.ptr();
                    if (span.gep() != null) {
                        Columns cols = columns(pre, span, lastJ, lastK);
                        valid = Unroll.binary(fn, pre, BinOp.AND, valid, cols.valid());
                        first = endpoint(block, span.gep(), k.start(), cols.low());
                        end = endpoint(block, span.gep(), lastK, cols.high());
                    }
                    ranges.put(span, new PointerRange(first, NaturalLoops.advanceI32(fn, block, end, Operand.i64(1))));
                }
                Operand apart = NaturalLoops.disjoint(fn, block, ranges.get(pair.write()), ranges.get(pair.read()));
                disjoint = Unroll.binary(fn, block, BinOp.AND, disjoint, apart);
            }
            block.add(new Inst.Branch(disjoint, fast.label(), fallback.label()));
            return valid;
        }
    }

    private static Local targetAddress(IrFunction fn, BasicBlock block, Reduction reduction, Operand j, Local iv) {
        Map<Operand, Operand> names = new HashMap<>();
        names.put(j, iv);
        if (reduction.index() != null) {
            Local index = fn.freshReg(I32);
            block.add(reduction.index().copyWith(index, v -> names.getOrDefault(v, v), label -> label));
            names.put(reduction.index().def(), index);
        }
        Local ptr = fn.freshReg(IrType.Ptr.INSTANCE);
        block.add(reduction.target().copyWith(ptr, v -> names.getOrDefault(v, v), label -> label));
        return ptr;
    }

    // The original j guard already guarantees one trip, including when k is empty.
    private static BasicBlock rowLoop(IrFunction fn, BasicBlock pre, BasicBlock body, UnitCounter j, Local iv,
                                      Map<BasicBlock, BasicBlock> guarded) {
        BasicBlock end = new BasicBlock(fn.freshLabel("interchangeRowExit"));
        pre.setTerminator(new Inst.Jump(body.label()));
        Local next = Unroll.binary(fn, body, BinOp.ADD, iv, Operand.i32(1));
        body.addPhi(NaturalLoops.merge(iv, j.start(), pre, next, body));
        Operand more = Unroll.compare(fn, body, j.predicate(), next, j.bound());
        body.add(new Inst.Branch(more, body.label(), end.label()));
        fn.blocks().addAll(List.of(body, end));
        guarded.put(pre, body);
        return end;
    }

    private static BasicBlock rowPass(IrFunction fn, BasicBlock pre, UnitCounter j, Reduction reduction,
                                      Map<BasicBlock, BasicBlock> guarded, boolean initialize) {
        BasicBlock body = new BasicBlock(fn.freshLabel(initialize ? "interchangeInit" : "interchangePost"));
        Local iv = fn.freshReg(I32);
        Local ptr = targetAddress(fn, body, reduction, j.iv().def(), iv);
        Operand value = reduction.init();
        if (!initialize) {
            Local input = fn.freshReg(I32);
            body.add(new Inst.Load(input, ptr));
            Map<Operand, Operand> names = new HashMap<>();
            names.put(reduction.fold().result(), input);
            for (Inst inst : reduction.post()) {
                Local def = fn.freshReg(inst.def().type());
                body.add(inst.copyWith(def, v -> names.getOrDefault(v, v), label -> label));
                names.put(inst.def(), def);
                value = def;
            }
        }
        body.add(new Inst.Store(value, ptr));
        return rowLoop(fn, pre, body, j, iv, guarded);
    }

    private static void rebuild(IrFunction fn, BasicBlock pre, BasicBlock head, List<BasicBlock> sources,
                                BasicBlock latch, BasicBlock exit,
                                Map<BasicBlock, BasicBlock> guarded, UnitCounter j, UnitCounter k,
                                Reduction reduction, Total total, AliasChecks aliases, Set<String> region) {
        boolean checkJ = j.predicate() == CmpPred.SLE && !(j.bound() instanceof Operand.IntConst);
        boolean checkK = k.predicate() == CmpPred.SLE && !(k.bound() instanceof Operand.IntConst);
        BasicBlock kGuard = pre;
        Operand seed = total == null ? null : total.phi().valueFrom(pre.label());
        if (checkJ || checkK || !aliases.pairs.isEmpty()) {
            kGuard = new BasicBlock(fn.freshLabel("interchangeGuard"));
            BasicBlock fallback = new BasicBlock(fn.freshLabel("interchangeFallback"));
            Operand safe = Operand.i1(true);
            if (checkJ) safe = Unroll.compare(fn, pre, CmpPred.NE, j.bound(), Operand.i32(Integer.MAX_VALUE));
            if (checkK) {
                Operand finiteK = Unroll.compare(fn, pre, CmpPred.NE, k.bound(), Operand.i32(Integer.MAX_VALUE));
                safe = Unroll.binary(fn, pre, BinOp.AND, safe, finiteK);
            }
            BasicBlock fast = kGuard;
            if (!aliases.pairs.isEmpty()) {
                // Retain the original nest as the fallback. Do not form any
                // source endpoints on the empty-k or wrapping paths.
                fast = new BasicBlock(fn.freshLabel("interchangeAlias"));
                safe = Unroll.binary(fn, pre, BinOp.AND, safe, aliases.emit(pre, fast, kGuard, fallback));
                fn.blocks().add(fast);
            }
            pre.setTerminator(new Inst.Branch(safe, fast.label(), fallback.label()));
            fallback.add(new Inst.Jump(head.label()));
            for (Inst.Phi phi : head.phis()) phi.renamePredecessor(pre.label(), fallback.label());
            guarded.put(fallback, head);
            fn.blocks().addAll(List.of(kGuard, fallback));
        }
        guarded.remove(pre);
        if (reduction != null && reduction.init() != null)
            kGuard = rowPass(fn, kGuard, j, reduction, guarded, true);
        if (total != null && !total.fold().init().equals(Operand.i32(total.identity()))) {
            // A nonidentity inner seed occurs once per original j, not once per k.
            BasicBlock init = new BasicBlock(fn.freshLabel("interchangeSeed"));
            Local acc = fn.freshReg(I32), combined = fn.freshReg(I32);
            Operand term = total.fold().init();
            if (total.update() instanceof Inst.Binary bin) init.add(new Inst.Binary(combined, bin.op(), acc, term));
            else {
                Operand cmp = Unroll.compare(fn, init, total.minMax(), acc, term);
                init.add(new Inst.Select(combined, cmp, acc, term));
            }
            init.addPhi(NaturalLoops.merge(acc, seed, kGuard, combined, init));
            kGuard = rowLoop(fn, kGuard, init, j, fn.freshReg(I32), guarded);
            seed = combined;
        }
        BasicBlock kPre = new BasicBlock(fn.freshLabel("interchangeKPre"));
        BasicBlock kHead = new BasicBlock(fn.freshLabel("interchangeK"));
        BasicBlock kLatch = new BasicBlock(fn.freshLabel("interchangeKLatch"));
        BasicBlock jPre = new BasicBlock(fn.freshLabel("interchangeJPre"));
        BasicBlock jBody = new BasicBlock(fn.freshLabel("interchangeJ"));
        BasicBlock done = new BasicBlock(fn.freshLabel("interchangeExit"));

        Operand enterK = Unroll.compare(fn, kGuard, k.predicate(), k.start(), k.bound());
        kGuard.setTerminator(new Inst.Branch(enterK, kPre.label(), done.label()));
        kPre.add(new Inst.Jump(kHead.label()));
        Local kIv = fn.freshReg(I32), jIv = fn.freshReg(I32);
        // The row expression can reuse the induction increment, e.g. (k + 1) * stride.
        Local kNext = Unroll.binary(fn, kHead, BinOp.ADD, kIv, Operand.i32(1));
        kHead.addPhi(NaturalLoops.merge(kIv, k.start(), kPre, kNext, kLatch));
        Operand enterJ = Unroll.compare(fn, kHead, j.predicate(), j.start(), j.bound());
        kHead.add(new Inst.Branch(enterJ, jPre.label(), kLatch.label()));
        jPre.add(new Inst.Jump(jBody.label()));

        Map<Operand, Operand> names = new HashMap<>();
        names.put(j.iv().def(), jIv);
        names.put(k.iv().def(), kIv);
        names.put(k.next().def(), kNext);
        Local ptr = null, jAcc = null;
        if (reduction != null) {
            ptr = targetAddress(fn, jBody, reduction, j.iv().def(), jIv);
            names.put(reduction.target().def(), ptr);
            if (reduction.fold() != null) {
                Local acc = fn.freshReg(I32);
                jBody.add(new Inst.Load(acc, ptr));
                names.put(reduction.fold().scalar().def(), acc);
            }
        } else if (total != null) {
            jAcc = fn.freshReg(I32);
            names.put(total.fold().scalar().def(), jAcc);
        }
        for (BasicBlock source : sources) {
            for (Inst inst : source.instructions()) {
                if (inst instanceof Inst.Phi || inst.isTerminator() || inst == k.next() || inst == k.test()) continue;
                if (reduction != null && (inst == reduction.target()
                        || source == head && inst instanceof Inst.Store)) continue;
                Local def = inst.def() == null ? null : fn.freshReg(inst.def().type());
                jBody.add(inst.copyWith(def, value -> names.getOrDefault(value, value), label -> label));
                if (def != null) names.put(inst.def(), def);
            }
        }
        if (reduction != null && reduction.fold() != null)
            jBody.add(new Inst.Store(names.get(reduction.fold().update().def()), ptr));
        if (total != null) {
            Local kAcc = fn.freshReg(I32), carried = fn.freshReg(I32), finalValue = fn.freshReg(I32);
            Operand updated = names.get(total.fold().update().def());
            kHead.addPhi(NaturalLoops.merge(kAcc, seed, kPre, carried, kLatch));
            jBody.addPhi(NaturalLoops.merge(jAcc, kAcc, jPre, updated, jBody));
            kLatch.addPhi(NaturalLoops.merge(carried, kAcc, kHead, updated, jBody));
            done.addPhi(NaturalLoops.merge(finalValue, seed, kGuard, carried, kLatch));
            BasicBlock merge = new BasicBlock(fn.freshLabel("interchangeTotal"));
            NaturalLoops.mergeEscapes(fn, region, latch, Map.of(), done,
                    Map.of(total.update().def(), finalValue), merge, exit);
            ((Inst.Branch) latch.terminator()).setFalseLabel(merge.label());
            merge.add(new Inst.Jump(exit.label()));
            fn.blocks().add(merge);
            exit = merge;
        }
        Local jNext = Unroll.binary(fn, jBody, BinOp.ADD, jIv, Operand.i32(1));
        jBody.addPhi(NaturalLoops.merge(jIv, j.start(), jPre, jNext, jBody));
        Operand moreJ = Unroll.compare(fn, jBody, j.predicate(), jNext, j.bound());
        jBody.add(new Inst.Branch(moreJ, jBody.label(), kLatch.label()));
        Operand moreK = Unroll.compare(fn, kLatch, k.predicate(), kNext, k.bound());
        kLatch.add(new Inst.Branch(moreK, kHead.label(), done.label()));
        BasicBlock end = done;
        if (reduction != null && !reduction.post().isEmpty())
            end = rowPass(fn, done, j, reduction, guarded, false);
        end.add(new Inst.Jump(exit.label()));
        if (total == null) {
            for (Inst.Phi phi : exit.phis())
                phi.incomings().add(new Inst.PhiIncoming(phi.valueFrom(latch.label()), end.label()));
        }
        fn.blocks().addAll(List.of(kPre, kHead, jPre, jBody, kLatch, done));
        guarded.put(kPre, kHead);
        guarded.put(jPre, jBody);
    }
}
