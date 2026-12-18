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
import impl.opt.loop.NaturalLoops.UnitCounter;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class LoopInterchange {
    private static final IrType I32 = IrType.I32.INSTANCE;

    private LoopInterchange() {}

    private record Reduction(Inst.Gep target, Operand init, Inst.Phi scalar, Inst.Binary update) {}

    static boolean tryInterchange(IrFunction fn, BasicBlock outerPre, BasicBlock head, BasicBlock latch,
                                  Set<String> region, Map<String, BasicBlock> blocks, Map<String, List<String>> preds,
                                  Map<BasicBlock, BasicBlock> guarded, Map<BasicBlock, BasicBlock> entries,
                                  Licm licm, Map<String, IrModule.StructDef> structs) {
        if (head == latch || !hasPredecessors(preds, head, outerPre, latch) || head.phis().size() != 1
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
                || body.phis().size() > 2 || !(body.terminator() instanceof Inst.Branch innerBr)) return false;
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

        Map<Operand, Set<Inst>> users = new HashMap<>();
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                for (Operand use : inst.uses()) {
                    if (!defs.containsKey(use)) continue;
                    if (!nest.contains(block)) return false;
                    users.computeIfAbsent(use, key -> new HashSet<>()).add(inst);
                }
            }
        }
        if (!users.getOrDefault(k.test().def(), Set.of()).equals(Set.of(body.terminator()))
                || !users.getOrDefault(k.next().def(), Set.of()).equals(Set.of(k.iv(), k.test()))) return false;

        Inst.Store initial = null, result = null;
        for (BasicBlock block : prefix) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Store store && block == head && initial == null) initial = store;
                else if (inst != j.iv() && !inst.isTerminator() && !safePure(inst)) return false;
            }
        }
        for (BasicBlock block : join == latch ? List.of(join) : List.of(join, latch)) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Store store && result == null) result = store;
                else if (inst != j.next() && inst != j.test() && !inst.isTerminator()
                        && !(inst instanceof Inst.Gep) && !(inst instanceof Inst.Phi && block == join)) return false;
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
        if (result != null) {
            if (initial != null || !stores.isEmpty() || body.phis().size() != 2
                    || !indexedBy(geps, result.address(), j.iv().def(), k.iv().def(), false, defs, structs))
                return false;
            for (Inst.Load load : loads)
                if (!NaturalLoops.distinctMemoryRoots(licm, geps, result.address(), load.address())) return false;
            reduction = scalarReduction(innerPre, body, guard, join, k, result, defs, users, geps);
            if (reduction == null) return false;
        } else {
            if (body.phis().size() != 1 || !join.phis().isEmpty() || stores.isEmpty()) return false;
            for (Inst.Store store : stores) {
                if (store.value().type() != I32
                        || !indexedBy(geps, store.address(), j.iv().def(), k.iv().def(), false, defs, structs)
                        || !directUpdate(store, stores, loads, geps, defs, users, licm)) return false;
            }
            if (initial != null) {
                Inst.Store store = stores.get(0);
                if (stores.size() != 1 || !initial.address().equals(store.address())
                        || !invariant(initial.value(), defs)
                        || !(defs.get(store.value()) instanceof Inst.Binary bin) || bin.op() != BinOp.ADD) return false;
                reduction = new Reduction(geps.get(store.address()), initial.value(), null, null);
            }
        }
        // The target GEP is cloned into both loops. Its base must dominate both.
        if (reduction != null && defs.containsKey(reduction.target().basePtr())) return false;
        prefix.add(body);
        rebuild(fn, outerPre, head, prefix, latch, blocks.get(outerBr.falseLabel()), guarded, j, k, reduction);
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

    private static Reduction scalarReduction(BasicBlock pre, BasicBlock body, BasicBlock guard, BasicBlock join,
                                             UnitCounter k, Inst.Store result, Map<Operand, Inst> defs,
                                             Map<Operand, Set<Inst>> users, Map<Operand, Inst.Gep> geps) {
        Inst.Phi scalar = body.phis().get(0) == k.iv() ? body.phis().get(1) : body.phis().get(0);
        Operand init = scalar.valueFrom(pre.label());
        if (!invariant(init, defs) || !(defs.get(scalar.valueFrom(body.label())) instanceof Inst.Binary add)
                || add.op() != BinOp.ADD || !body.instructions().contains(add)
                || !matchingUpdate(add, scalar.def(), defs, users)) return null;
        // Rotation joins the initial value on the zero-trip path with the last sum.
        Inst sink = result;
        if (join.phis().size() == 1) {
            Inst.Phi phi = join.phis().get(0);
            if (!phi.def().equals(result.value()) || !add.def().equals(phi.valueFrom(body.label()))
                    || guard != null && !init.equals(phi.valueFrom(guard.label()))
                    || !users.get(phi.def()).equals(Set.of(result))) return null;
            sink = phi;
        } else if (guard != null || !join.phis().isEmpty() || !add.def().equals(result.value())) return null;
        if (!users.get(add.def()).equals(Set.of(scalar, sink))) return null;
        return new Reduction(geps.get(result.address()), init, scalar, add);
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
                && (cmp.left().equals(counter.start()) && cmp.right().equals(counter.bound())
                && cmp.pred() == counter.predicate()
                || cmp.right().equals(counter.start()) && cmp.left().equals(counter.bound())
                && cmp.pred().swapOperands() == counter.predicate());
    }

    private static boolean directUpdate(Inst.Store store, List<Inst.Store> stores, List<Inst.Load> loads,
                                        Map<Operand, Inst.Gep> geps, Map<Operand, Inst> defs,
                                        Map<Operand, Set<Inst>> users, Licm licm) {
        Operand ptr = store.address();
        for (Inst.Store other : stores)
            if (store != other && !NaturalLoops.distinctMemoryRoots(licm, geps, ptr, other.address())) return false;
        Inst update = defs.get(store.value());
        if (update == null || !users.get(update.def()).equals(Set.of(store))) return false;
        int matches = 0;
        for (Inst.Load load : loads) {
            if (!ptr.equals(load.address())) {
                if (!NaturalLoops.distinctMemoryRoots(licm, geps, ptr, load.address())) return false;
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
        if (gep == null || gep.indices().isEmpty() || !NaturalLoops.isI32Element(gep, structs)
                || !gep.indices().get(gep.indices().size() - 1).equals(j)) return false;
        boolean hasK = false;
        int end = gep.indices().size() - 1;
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

    private static Local targetAddress(IrFunction fn, BasicBlock block, Reduction reduction, Operand j, Local iv) {
        Local ptr = fn.freshReg(IrType.Ptr.INSTANCE);
        block.add(reduction.target().copyWith(ptr, v -> v.equals(j) ? iv : v, label -> label));
        return ptr;
    }

    // The outgoing edge of the original j guard already guarantees one trip.
    // Run initialization even if k has zero trips.
    private static BasicBlock initialize(IrFunction fn, BasicBlock pre, UnitCounter j, Reduction reduction,
                                         Map<BasicBlock, BasicBlock> guarded) {
        BasicBlock init = new BasicBlock(fn.freshLabel("interchangeInit"));
        BasicBlock check = new BasicBlock(fn.freshLabel("interchangeKGuard"));
        pre.setTerminator(new Inst.Jump(init.label()));
        Local iv = fn.freshReg(I32);
        Local ptr = targetAddress(fn, init, reduction, j.iv().def(), iv);
        init.add(new Inst.Store(reduction.init(), ptr));
        Local next = Unroll.binary(fn, init, BinOp.ADD, iv, Operand.i32(1));
        init.addPhi(NaturalLoops.merge(iv, j.start(), pre, next, init));
        Operand more = Unroll.compare(fn, init, j.predicate(), next, j.bound());
        init.add(new Inst.Branch(more, init.label(), check.label()));
        fn.blocks().addAll(List.of(init, check));
        guarded.put(pre, init);
        return check;
    }

    private static void rebuild(IrFunction fn, BasicBlock pre, BasicBlock head, List<BasicBlock> sources,
                                BasicBlock latch, BasicBlock exit,
                                Map<BasicBlock, BasicBlock> guarded, UnitCounter j, UnitCounter k,
                                Reduction reduction) {
        boolean checkJ = j.predicate() == CmpPred.SLE && !(j.bound() instanceof Operand.IntConst);
        boolean checkK = k.predicate() == CmpPred.SLE && !(k.bound() instanceof Operand.IntConst);
        BasicBlock kGuard = pre;
        if (checkJ || checkK) {
            kGuard = new BasicBlock(fn.freshLabel("interchangeGuard"));
            BasicBlock fallback = new BasicBlock(fn.freshLabel("interchangeFallback"));
            Operand safe = null;
            if (checkJ) safe = Unroll.compare(fn, pre, CmpPred.NE, j.bound(), Operand.i32(Integer.MAX_VALUE));
            if (checkK) {
                Operand finiteK = Unroll.compare(fn, pre, CmpPred.NE, k.bound(), Operand.i32(Integer.MAX_VALUE));
                safe = safe == null ? finiteK : Unroll.binary(fn, pre, BinOp.AND, safe, finiteK);
            }
            pre.setTerminator(new Inst.Branch(safe, kGuard.label(), fallback.label()));
            fallback.add(new Inst.Jump(head.label()));
            j.iv().renamePredecessor(pre.label(), fallback.label());
            guarded.put(fallback, head);
            fn.blocks().addAll(List.of(kGuard, fallback));
        }
        guarded.remove(pre);
        if (reduction != null) kGuard = initialize(fn, kGuard, j, reduction, guarded);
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
        Local kNext = Unroll.binary(fn, kLatch, BinOp.ADD, kIv, Operand.i32(1));
        kHead.add(NaturalLoops.merge(kIv, k.start(), kPre, kNext, kLatch));
        Operand enterJ = Unroll.compare(fn, kHead, j.predicate(), j.start(), j.bound());
        kHead.add(new Inst.Branch(enterJ, jPre.label(), kLatch.label()));
        jPre.add(new Inst.Jump(jBody.label()));

        Map<Operand, Operand> names = new HashMap<>();
        names.put(j.iv().def(), jIv);
        names.put(k.iv().def(), kIv);
        Local ptr = null;
        if (reduction != null) {
            ptr = targetAddress(fn, jBody, reduction, j.iv().def(), jIv);
            names.put(reduction.target().def(), ptr);
            if (reduction.scalar() != null) {
                Local acc = fn.freshReg(I32);
                jBody.add(new Inst.Load(acc, ptr));
                names.put(reduction.scalar().def(), acc);
            }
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
        if (reduction != null && reduction.scalar() != null)
            jBody.add(new Inst.Store(names.get(reduction.update().def()), ptr));
        Local jNext = Unroll.binary(fn, jBody, BinOp.ADD, jIv, Operand.i32(1));
        jBody.addPhi(NaturalLoops.merge(jIv, j.start(), jPre, jNext, jBody));
        Operand moreJ = Unroll.compare(fn, jBody, j.predicate(), jNext, j.bound());
        jBody.add(new Inst.Branch(moreJ, jBody.label(), kLatch.label()));
        Operand moreK = Unroll.compare(fn, kLatch, k.predicate(), kNext, k.bound());
        kLatch.add(new Inst.Branch(moreK, kHead.label(), done.label()));
        done.add(new Inst.Jump(exit.label()));
        for (Inst.Phi phi : exit.phis())
            phi.incomings().add(new Inst.PhiIncoming(phi.valueFrom(latch.label()), done.label()));
        fn.blocks().addAll(List.of(kPre, kHead, jPre, jBody, kLatch, done));
        guarded.put(kPre, kHead);
        guarded.put(jPre, jBody);
    }
}
