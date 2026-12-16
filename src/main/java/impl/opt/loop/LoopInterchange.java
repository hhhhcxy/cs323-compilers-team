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

    static boolean tryInterchange(IrFunction fn, BasicBlock outerPre, BasicBlock head, BasicBlock latch,
                                  BasicBlock innerPre, BasicBlock body, Set<String> region,
                                  Map<String, BasicBlock> blocks, Map<String, List<String>> preds,
                                  Map<BasicBlock, BasicBlock> guarded, Licm licm,
                                  Map<String, IrModule.StructDef> structs) {
        if (head == latch || !hasPredecessors(preds, head, outerPre, latch)
                || !hasPredecessors(preds, innerPre, head)
                || !hasPredecessors(preds, body, innerPre, body)
                || !(innerPre.terminator() instanceof Inst.Jump enter) || !enter.targetLabel().equals(body.label())
                || head.phis().size() != 1 || body.phis().size() != 1
                || !(body.terminator() instanceof Inst.Branch innerBr)
                || !(latch.terminator() instanceof Inst.Branch outerBr)
                || region.contains(outerBr.falseLabel())) return false;
        BasicBlock join = blocks.get(innerBr.falseLabel());
        if (join == head || join == innerPre || join == body || !region.contains(join.label())) return false;
        Set<BasicBlock> nest = new HashSet<>(List.of(head, innerPre, body));
        BasicBlock cursor = join, previous = null;
        while (cursor != latch) {
            if (!region.contains(cursor.label()) || !nest.add(cursor) || cursor.instructions().size() != 1
                    || previous != null && !hasPredecessors(preds, cursor, previous)
                    || !(cursor.terminator() instanceof Inst.Jump jump)) return false;
            previous = cursor;
            cursor = blocks.get(jump.targetLabel());
        }
        if (!nest.add(latch) || nest.size() != region.size()) return false;
        if (previous != null && !hasPredecessors(preds, latch, previous)) return false;
        if (!(head.terminator() instanceof Inst.Jump jump && jump.targetLabel().equals(innerPre.label()))
                && !(head.terminator() instanceof Inst.Branch br && br.trueLabel().equals(innerPre.label())
                && br.falseLabel().equals(join.label()))) return false;
        if (head.terminator() instanceof Inst.Branch) {
            if (!hasPredecessors(preds, join, head, body)) return false;
        } else if (!hasPredecessors(preds, join, body)) return false;

        Map<Operand, Inst> defs = NaturalLoops.definitions(nest);
        UnitCounter j = NaturalLoops.unitCounter(head, outerPre, latch, defs);
        UnitCounter k = NaturalLoops.unitCounter(body, innerPre, body, defs);
        if (j == null || k == null || j.predicate() == CmpPred.NE || k.predicate() == CmpPred.NE
                || alwaysWraps(j) || alwaysWraps(k)
                || !latch.instructions().contains(j.next()) || !latch.instructions().contains(j.test())
                || latch.instructions().size() != 3
                || !matchesGuard(head, k, NaturalLoops.definitions(fn.blocks()))) return false;
        if (Unroll.smallConstantTrips(k.start(), k.bound(), k.predicate(), 1) > 0) return false;
        for (BasicBlock block : List.of(head, innerPre)) {
            for (Inst inst : block.instructions()) {
                if (!(inst instanceof Inst.Phi) && !inst.isTerminator() && !Licm.pure(inst)) return false;
            }
        }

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
                || !users.getOrDefault(k.next().def(), Set.of()).equals(Set.of(k.iv(), k.test()))
                || !memoryLegal(fn, body, defs, users, j.iv().def(), k.iv().def(), licm, structs)) return false;
        rebuild(fn, outerPre, head, innerPre, body, latch, blocks.get(outerBr.falseLabel()), guarded, j, k);
        return true;
    }

    private static boolean hasPredecessors(Map<String, List<String>> preds, BasicBlock block, BasicBlock... expected) {
        List<String> actual = preds.get(block.label());
        if (actual.size() != expected.length) return false;
        for (BasicBlock pred : expected) if (!actual.contains(pred.label())) return false;
        return true;
    }

    private static boolean matchesGuard(BasicBlock guard, UnitCounter counter, Map<Operand, Inst> defs) {
        if (guard.terminator() instanceof Inst.Jump)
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

    private static boolean memoryLegal(IrFunction fn, BasicBlock body, Map<Operand, Inst> defs,
                                       Map<Operand, Set<Inst>> users, Operand j, Operand k, Licm licm,
                                       Map<String, IrModule.StructDef> structs) {
        List<Inst.Load> loads = new ArrayList<>();
        List<Inst.Store> stores = new ArrayList<>();
        var geps = NaturalLoops.geps(fn);
        boolean profitable = false;
        for (Inst inst : body.instructions()) {
            if (inst instanceof Inst.Load load) {
                loads.add(load);
                profitable |= indexedBy(geps, load.address(), j, k, true, defs, structs);
            } else if (inst instanceof Inst.Store store) {
                if (store.value().type() != I32 || !indexedBy(geps, store.address(), j, k, false, defs, structs))
                    return false;
                stores.add(store);
            } else if (inst instanceof Inst.Call call) {
                if (!call.callee().equals("@__spl_pow")) return false;
            } else if (!(inst instanceof Inst.Phi) && !inst.isTerminator()
                    && (!Licm.pure(inst) || inst instanceof Inst.Binary bin && bin.op().mayTrap())) return false;
        }
        if (!profitable || stores.isEmpty()) return false;
        for (Inst.Store store : stores) {
            Operand ptr = store.address();
            for (Inst.Store other : stores)
                if (store != other && !NaturalLoops.distinctMemoryRoots(licm, geps, ptr, other.address())) return false;
            Inst update = defs.get(store.value());
            if (update == null || !users.getOrDefault(update.def(), Set.of()).equals(Set.of(store))) return false;
            int matches = 0;
            for (Inst.Load load : loads) {
                if (!ptr.equals(load.address())) {
                    if (!NaturalLoops.distinctMemoryRoots(licm, geps, ptr, load.address())) return false;
                    continue;
                }
                if (load.def().type() != I32 || !matchingUpdate(update, load.def(), defs, users)) return false;
                matches++;
            }
            if (matches != 1) return false;
        }
        return true;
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

    private static boolean alwaysWraps(UnitCounter counter) {
        return counter.predicate() == CmpPred.SLE && counter.bound().equals(Operand.i32(Integer.MAX_VALUE));
    }

    private static void rebuild(IrFunction fn, BasicBlock pre, BasicBlock head, BasicBlock innerPre,
                                BasicBlock body, BasicBlock latch, BasicBlock exit,
                                Map<BasicBlock, BasicBlock> guarded, UnitCounter j, UnitCounter k) {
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
        for (BasicBlock source : List.of(head, innerPre, body)) {
            for (Inst inst : source.instructions()) {
                if (inst instanceof Inst.Phi || inst.isTerminator() || inst == k.next() || inst == k.test()) continue;
                Local def = inst.def() == null ? null : fn.freshReg(inst.def().type());
                jBody.add(inst.copyWith(def, value -> names.getOrDefault(value, value), label -> label));
                if (def != null) names.put(inst.def(), def);
            }
        }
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
