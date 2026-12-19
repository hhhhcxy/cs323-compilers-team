package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.UnaryOperator;

final class NaturalLoops {
    private final IrFunction fn;
    private final Map<String, BasicBlock> blocks;
    private final Map<String, List<String>> preds;
    private final Map<BasicBlock, BasicBlock> guarded = new HashMap<>();

    NaturalLoops(IrFunction fn) {
        this.fn = fn;
        blocks = fn.blockMap();
        preds = CfgAnalysis.predecessors(fn);
    }

    // Keep only the backedges, not a copy of every enclosing loop's blocks.
    private record Loop(BasicBlock head, List<String> latches, int size) {}

    record UnitCounter(Inst.Phi iv, Operand start, Operand bound, Inst.Binary next,
                       Inst.ICmp test, Inst.CmpPred predicate) {}

    static UnitCounter unitCounter(BasicBlock head, BasicBlock pre, BasicBlock latch,
                                   Map<Operand, Inst> defs) {
        if (!(latch.terminator() instanceof Inst.Branch br) || !br.trueLabel().equals(head.label())
                || !(defs.get(br.condition()) instanceof Inst.ICmp cmp)) return null;
        for (Inst.Phi phi : head.phis()) {
            Operand start = phi.valueFrom(pre.label()), back = phi.valueFrom(latch.label());
            if (phi.def().type() != IrType.I32.INSTANCE || start == null || defs.containsKey(start)
                    || start instanceof Operand.Undef || !(defs.get(back) instanceof Inst.Binary next)
                    || next.op() != Inst.BinOp.ADD) continue;
            if (!(next.left().equals(phi.def()) && next.right().equals(Operand.i32(1))
                    || next.right().equals(phi.def()) && next.left().equals(Operand.i32(1)))) continue;
            boolean left = cmp.left().equals(back);
            if (!left && !cmp.right().equals(back)) continue;
            Operand bound = left ? cmp.right() : cmp.left();
            Inst.CmpPred pred = left ? cmp.pred() : cmp.pred().swapOperands();
            if (!defs.containsKey(bound) && !(bound instanceof Operand.Undef)
                    && (pred == Inst.CmpPred.SLT || pred == Inst.CmpPred.SLE || pred == Inst.CmpPred.NE))
                return new UnitCounter(phi, start, bound, next, cmp, pred);
        }
        return null;
    }

    static Map<Operand, Inst> definitions(Iterable<BasicBlock> region) {
        Map<Operand, Inst> defs = new HashMap<>();
        for (BasicBlock block : region)
            for (Inst inst : block.instructions())
                if (inst.def() != null) defs.put(inst.def(), inst);
        return defs;
    }

    // Normalize a signed min/max select to a comparison of the accumulator
    // against the other operand, with the accumulator on the true arm.
    static Inst.CmpPred minMax(Inst.Select select, Operand acc, Map<Operand, Inst> defs) {
        boolean first = acc.equals(select.trueValue());
        if (first == acc.equals(select.falseValue())
                || !(defs.get(select.condition()) instanceof Inst.ICmp cmp)) return null;
        Operand term = first ? select.falseValue() : select.trueValue();
        Inst.CmpPred pred;
        if (cmp.left().equals(acc) && cmp.right().equals(term)) pred = cmp.pred();
        else if (cmp.right().equals(acc) && cmp.left().equals(term)) pred = cmp.pred().swapOperands();
        else return null;
        if (!first) pred = pred.negate();
        return switch (pred) {
            case SLT, SLE -> Inst.CmpPred.SLT;
            case SGT, SGE -> Inst.CmpPred.SGT;
            default -> null;
        };
    }

    static Operand memoryRoot(Map<Operand, Inst.Gep> geps, Operand ptr) {
        while (geps.containsKey(ptr)) ptr = geps.get(ptr).basePtr();
        return ptr;
    }

    static boolean distinctMemoryRoots(Licm licm, Map<Operand, Inst.Gep> geps, Operand a, Operand b) {
        return !licm.mayAliasAddresses(memoryRoot(geps, a), IrType.I32.INSTANCE,
                memoryRoot(geps, b), IrType.I32.INSTANCE);
    }

    record PointerRange(Operand start, Operand end) {}

    static Local advanceI32(IrFunction fn, BasicBlock block, Operand ptr, Operand elements) {
        Local next = fn.freshReg(IrType.Ptr.INSTANCE);
        block.add(new Inst.Gep(next, IrType.I32.INSTANCE, ptr, List.of(elements)));
        return next;
    }

    static Local disjoint(IrFunction fn, BasicBlock block, PointerRange a, PointerRange b) {
        Local before = Unroll.compare(fn, block, Inst.CmpPred.ULE, a.end(), b.start());
        Local after = Unroll.compare(fn, block, Inst.CmpPred.ULE, b.end(), a.start());
        return Unroll.binary(fn, block, Inst.BinOp.OR, before, after);
    }

    static Map<Operand, Inst.Gep> geps(IrFunction fn) {
        Map<Operand, Inst.Gep> geps = new HashMap<>();
        for (BasicBlock block : fn.blocks())
            for (Inst inst : block.instructions())
                if (inst instanceof Inst.Gep gep) geps.put(gep.def(), gep);
        return geps;
    }

    static boolean isI32Element(Inst.Gep gep, Map<String, IrModule.StructDef> structs) {
        IrType type = gep.baseType();
        for (int i = 1; i < gep.indices().size(); i++) {
            if (type instanceof IrType.Array array) type = array.element();
            else if (type instanceof IrType.Struct struct
                    && gep.indices().get(i) instanceof Operand.IntConst field) {
                var def = structs.get(struct.name());
                if (def == null || field.value() < 0 || field.value() >= def.fields().size()) return false;
                type = def.fields().get(field.asI32());
            } else return false;
        }
        return type == IrType.I32.INSTANCE;
    }

    private Set<String> members(BasicBlock head, List<String> latches) {
        Set<String> result = new HashSet<>();
        result.add(head.label());
        var work = new ArrayDeque<>(latches);
        while (!work.isEmpty()) {
            String next = work.pop();
            if (result.add(next)) work.addAll(preds.get(next));
        }
        return result;
    }

    private List<Loop> discover(CfgAnalysis.DominatorTree dom) {
        Map<BasicBlock, List<String>> backEdges = new LinkedHashMap<>();
        for (BasicBlock block : fn.blocks()) {
            for (String dest : block.successors()) {
                if (dom.dominates(dest, block.label()))
                    backEdges.computeIfAbsent(blocks.get(dest), k -> new ArrayList<>()).add(block.label());
            }
        }
        List<Loop> loops = new ArrayList<>();
        backEdges.forEach((head, latches) -> loops.add(new Loop(head, latches, members(head, latches).size())));
        loops.sort(Comparator.comparingInt(Loop::size));
        return loops;
    }

    Map<BasicBlock,Integer> nesting() {
        Map<BasicBlock,Integer> depths = new HashMap<>();
        for (Loop loop : discover(CfgAnalysis.computeDominators(fn)))
            for (String name : members(loop.head(), loop.latches())) depths.merge(blocks.get(name), 1, Integer::sum);
        return depths;
    }

    boolean smallForInlining() {
        var loops = discover(CfgAnalysis.computeDominators(fn));
        if (loops.isEmpty()) return true;
        if (loops.size() != 1 || loops.get(0).latches().size() != 1) return false;
        Loop loop = loops.get(0);
        return members(loop.head(), loop.latches()).stream()
                .mapToInt(label -> blocks.get(label).instructions().size()).sum() <= 18;
    }

    void optimize(Map<String, IrModule.StructDef> structs) {
        var dom = CfgAnalysis.computeDominators(fn);
        List<Loop> loops = discover(dom);
        if (loops.isEmpty()) return;
        for (int count = 0; count < 2 && fn.blocks().size() < 200; count++) {
            boolean changed = false;
            for (Loop loop : loops) {
                if (loop.size() < 2 || loop.size() > 8) continue;
                List<String> entries = outside(loop);
                if (entries.size() != 1) continue;
                if (LoopUnswitch.tryUnswitch(fn, loop.head(), blocks.get(entries.get(0)),
                        members(loop.head(), loop.latches()), preds, dom)) {
                    changed = true;
                    break;
                }
            }
            if (!changed) break;
            refreshCfg();
            mergeLinearBlocks();
            dom = CfgAnalysis.computeDominators(fn);
            loops = discover(dom);
        }
        for (Loop loop : loops) rotate(loop);

        if (!guarded.isEmpty()) {
            refreshCfg();
            dom = CfgAnalysis.computeDominators(fn);
            loops = discover(dom);
        }
        Set<BasicBlock> processed = new HashSet<>();
        Set<BasicBlock> interchanged = new HashSet<>();
        while (optimizeLoops(structs, dom, loops, processed, interchanged)) {
            refreshCfg();
            mergeLinearBlocks();
            dom = CfgAnalysis.computeDominators(fn);
            loops = discover(dom);
        }
        if (!guarded.isEmpty()) {
            refreshCfg();
            reducePointers(discover(CfgAnalysis.computeDominators(fn)));
        }
    }

    private void reducePointers(List<Loop> loops) {
        for (Loop loop : loops) {
            if (loop.size() > 8 || loop.latches().size() != 1) continue;
            List<String> entries = outside(loop);
            if (entries.size() != 1) continue;
            BasicBlock pre = blocks.get(entries.get(0)), head = loop.head();
            if (guarded.get(pre) != head) continue;
            List<BasicBlock> region = members(head, loop.latches()).stream().sorted().map(blocks::get).toList();
            PointerLsr.reduce(fn, pre, head, blocks.get(loop.latches().get(0)), region);
        }
    }

    private boolean optimizeLoops(Map<String, IrModule.StructDef> structs, CfgAnalysis.DominatorTree dom,
                                  List<Loop> loops, Set<BasicBlock> processed, Set<BasicBlock> interchanged) {
        int beforeSplit = fn.blocks().size();
        Map<BasicBlock, BasicBlock> entries = new HashMap<>();
        for (Loop loop : loops) {
            if (processed.contains(loop.head())) continue;
            BasicBlock pre = preheader(loop);
            if (pre != null) entries.put(loop.head(), pre);
        }
        if (fn.blocks().size() != beforeSplit) dom = CfgAnalysis.computeDominators(fn);
        var licm = new Licm(fn, structs, dom);
        for (Loop loop : loops) {
            BasicBlock pre = entries.get(loop.head());
            if (pre == null) continue;
            var body = members(loop.head(), loop.latches());
            licm.hoist(body, pre, guarded.get(pre) == loop.head(), loop.latches());
        }
        for (Loop outer : loops) {
            BasicBlock head = outer.head(), pre = entries.get(head);
            if (outer.size() < 3 || outer.size() > 6 || outer.latches().size() != 1
                    || pre == null || guarded.get(pre) != head || interchanged.contains(head)) continue;
            if (LoopInterchange.tryInterchange(fn, pre, head, blocks.get(outer.latches().get(0)),
                    members(head, outer.latches()), blocks, preds, guarded, entries, licm, structs)) {
                interchanged.add(head);
                return true;
            }
        }
        for (Loop loop : loops) {
            BasicBlock pre = entries.get(loop.head());
            if (pre != null && loop.size() >= 2 && loop.size() <= 6 && loop.latches().size() == 1
                    && guarded.get(pre) == loop.head() && flatten(loop, pre)) {
                processed.add(loop.head());
                return true;
            }
        }
        boolean collapsed = false;
        for (Loop loop : loops) {
            BasicBlock head = loop.head(), pre = entries.get(head);
            if (pre == null || loop.size() != 1 || loop.latches().size() != 1
                    || preds.get(head.label()).size() != 2 || !(head.terminator() instanceof Inst.Branch br)
                    || !br.trueLabel().equals(head.label()) || br.falseLabel().equals(head.label())) continue;
            if (guarded.get(pre) == head) {
                promoteMemory(licm, pre, head, br);
                br = (Inst.Branch) head.terminator();
            }
            int before = fn.blocks().size();
            BasicBlock exit = blocks.get(br.falseLabel());
            normalizeReduction(head);
            if (LoopOptions.ARGMIN && guarded.get(pre) == head
                    && ArgExtremum.split(fn, pre, head, exit, guarded)) return true;
            if (guarded.get(pre) == head && AdjacentScan.exchange(fn, pre, head)) collapsed = true;
            else if (LoopVectorize.tryVectorize(fn, pre, head, exit, licm, structs)) collapsed = true;
            else if (ModularLoopOpt.tryExpand(fn, pre, head, exit)) collapsed = true;
            else {
                // Complete unrolling still wins for small constant loops. Keep
                // strided address candidates intact for the final pointer pass.
                boolean preferLsr = guarded.get(pre) == head && PointerLsr.hasCandidate(pre, head);
                collapsed |= Unroll.tryExpand(fn, pre, head, exit, br, preferLsr);
            }
            processed.add(head);
            if (fn.blocks().size() > before) {
                processed.addAll(fn.blocks().subList(before, fn.blocks().size()));
            }
        }
        if (collapsed) return true;
        for (Loop loop : loops) {
            BasicBlock head = loop.head();
            if (loop.size() < 2 || loop.size() > 3 || loop.latches().size() != 1
                    || !entries.containsKey(head) || !(head.terminator() instanceof Inst.Branch br)) continue;
            BasicBlock latch = blocks.get(loop.latches().get(0));
            if (!(latch.terminator() instanceof Inst.Jump)) continue;
            var labels = members(head, loop.latches());
            if (labels.contains(br.falseLabel()) || !labels.contains(br.trueLabel())) continue;
            List<BasicBlock> region = labels.stream().sorted().map(blocks::get).toList();
            if (region.stream().anyMatch(b -> b != head && (processed.contains(b) || !b.phis().isEmpty()
                    || preds.get(b.label()).size() != 1))) continue;
            if (Unroll.chain(fn, head, latch, region, blocks.get(br.falseLabel()), 4)) {
                processed.add(head);
                return true;
            }
        }
        return false;
    }

    // Keep the accumulator as the outermost add, just as for a masked
    // delta. In wrapping i32 arithmetic (acc + a) - b == acc + (a - b).
    private void normalizeReduction(BasicBlock head) {
        var code = head.instructions();
        if (code.size() > 80) return;
        var defs = definitions(List.of(head));
        for (Inst.Phi phi : head.phis()) {
            if (phi.def().type() != IrType.I32.INSTANCE) continue;
            Inst update = defs.get(phi.valueFrom(head.label()));
            if (update instanceof Inst.Select sel) {
                boolean onFalse = phi.def().equals(sel.falseValue());
                boolean onTrue = phi.def().equals(sel.trueValue());
                if (onFalse != onTrue) {
                    Operand other = onFalse ? sel.trueValue() : sel.falseValue();
                    if (defs.get(other) instanceof Inst.Binary add && add.op() == Inst.BinOp.ADD) {
                        Operand term = add.left().equals(phi.def()) ? add.right()
                                : add.right().equals(phi.def()) ? add.left() : null;
                        if (term != null && !term.equals(phi.def())
                                && fn.blocks().stream().flatMap(b -> b.instructions().stream())
                                    .noneMatch(i -> i != sel && i.uses().contains(add.def()))) {
                            code.remove(add);
                            int index = code.indexOf(sel);
                            Local delta = fn.freshReg(IrType.I32.INSTANCE);
                            code.set(index, new Inst.Binary(sel.def(), Inst.BinOp.ADD, phi.def(), delta));
                            code.add(index, new Inst.Select(delta, sel.condition(),
                                    onFalse ? term : Operand.i32(0), onFalse ? Operand.i32(0) : term));
                            defs.remove(sel.def());
                            defs.remove(add.def());
                            continue;
                        }
                    }
                }
            }
            if (!(update instanceof Inst.Binary sub) || sub.op() != Inst.BinOp.SUB
                    || !(defs.get(sub.left()) instanceof Inst.Binary add)
                    || add.op() != Inst.BinOp.ADD) continue;
            Operand term = add.left().equals(phi.def()) ? add.right()
                    : add.right().equals(phi.def()) ? add.left() : null;
            if (term == null || fn.blocks().stream().flatMap(b -> b.instructions().stream())
                    .anyMatch(i -> i != sub && i.uses().contains(add.def())) || sub.right().equals(add.def())) continue;
            code.remove(add);
            int index = code.indexOf(sub);
            code.set(index, new Inst.Binary(sub.def(), Inst.BinOp.ADD, phi.def(), add.def()));
            code.add(index, new Inst.Binary(add.def(), Inst.BinOp.SUB, term, sub.right()));
            defs.remove(sub.def());
            defs.remove(add.def());
        }
    }

    // Version only acyclic iteration bodies. The original loop remains the
    // fallback, including its short-circuit loads and every exit value.
    private boolean flatten(Loop loop, BasicBlock pre) {
        BasicBlock head = loop.head(), latch = blocks.get(loop.latches().get(0));
        Set<String> body = members(head, loop.latches());
        List<BasicBlock> order = new ArrayList<>();
        Set<String> seen = new HashSet<>();
        for (BasicBlock block : CfgAnalysis.reversePostOrder(fn)) {
            if (!body.contains(block.label())) continue;
            if (block != head && !seen.containsAll(preds.get(block.label()))) return false;
            if (block != latch && !body.containsAll(block.successors())) return false;
            seen.add(block.label());
            order.add(block);
        }
        if (order.size() != body.size() || !(latch.terminator() instanceof Inst.Branch br)
                || body.contains(br.falseLabel())) return false;
        var defs = definitions(order);
        UnitCounter counter = unitCounter(head, pre, latch, defs);
        if (counter == null || counter.predicate() == Inst.CmpPred.NE
                || Unroll.smallConstantTrips(counter.start(), counter.bound(), counter.predicate(), 1) > 0)
            return false;

        var geps = geps(fn);
        Set<Dimension> checks = new LinkedHashSet<>();
        Set<Operand> reads = new HashSet<>();
        boolean conditional = false, written = false;
        for (BasicBlock block : order) {
            for (Inst inst : block.instructions()) {
                if (inst.isTerminator()) continue;
                if (inst instanceof Inst.Call || inst.uses().stream().anyMatch(Operand.Undef.class::isInstance))
                    return false;
                if (inst instanceof Inst.Load load) {
                    if (load.def().type() != IrType.I32.INSTANCE || load.align() > 4
                            || !dimensions(load.address(), geps, defs, counter.iv().def(), checks)) return false;
                    reads.add(load.address());
                    conditional |= block != head && block != latch;
                } else if (inst instanceof Inst.Store store) {
                    if (written || !reads.contains(store.address()) || store.align() > 4
                            || store.value().type() != IrType.I32.INSTANCE) return false;
                    written = true;
                    conditional |= block != head && block != latch;
                } else if (inst instanceof Inst.Phi phi) {
                    if (phi.def().type() != IrType.I32.INSTANCE) return false;
                } else if (!Licm.pure(inst)) return false;
            }
        }
        if (!conditional || checks.isEmpty()) return false;

        BasicBlock fast = new BasicBlock(fn.freshLabel("flatPre"));
        BasicBlock flat = new BasicBlock(fn.freshLabel("flat"));
        BasicBlock join = new BasicBlock(fn.freshLabel("flatExit"));
        Map<Operand, Operand> values = new HashMap<>();
        for (BasicBlock block : order)
            for (Inst inst : block.instructions())
                if (inst.def() != null) values.put(inst.def(), fn.freshReg(inst.def().type()));
        Map<String, Map<String, Operand>> edges = new HashMap<>();
        Map<Operand, Operand> loaded = new HashMap<>();
        Set<Operand> carried = new HashSet<>();
        for (Inst.Phi phi : head.phis()) carried.add(phi.def());
        for (BasicBlock block : order) {
            Map<String, Operand> incoming = edges.get(block.label());
            Operand mask = Operand.i1(true);
            if (block != head && block != latch) {
                mask = null;
                for (String pred : preds.get(block.label())) {
                    Operand edge = incoming.get(pred);
                    mask = mask == null ? edge : Unroll.binary(fn, flat, Inst.BinOp.OR, mask, edge);
                }
            }
            for (Inst inst : block.instructions()) {
                Local dest = (Local) values.get(inst.def());
                if (inst.isTerminator()) break;
                if (inst instanceof Inst.Phi phi && block != head) {
                    foldMerge(flat, phi, incoming, values, defs, carried);
                } else if (inst instanceof Inst.Store store) {
                    Local result = fn.freshReg(IrType.I32.INSTANCE);
                    flat.add(new Inst.Select(result, mask, values.getOrDefault(store.value(), store.value()),
                            loaded.get(store.address())));
                    flat.add(new Inst.Store(result, values.getOrDefault(store.address(), store.address())));
                } else {
                    flat.add(inst.copyWith(dest, v -> values.getOrDefault(v, v),
                            s -> s.equals(pre.label()) ? fast.label() : flat.label()));
                    if (inst instanceof Inst.Load load) loaded.put(load.address(), dest);
                }
            }
            if (block == latch) break;
            for (String target : block.successors()) {
                Operand edge = mask;
                if (block.terminator() instanceof Inst.Branch test) {
                    Operand condition = values.getOrDefault(test.condition(), test.condition());
                    if (target.equals(test.falseLabel())) condition = invert(flat, condition);
                    edge = and(flat, mask, condition);
                }
                edges.computeIfAbsent(target, k -> new HashMap<>()).put(block.label(), edge);
            }
        }
        fast.add(new Inst.Jump(flat.label()));
        flat.add(new Inst.Branch(values.get(br.condition()), flat.label(), join.label()));
        BasicBlock exit = blocks.get(br.falseLabel());
        mergeEscapes(fn, body, latch, Map.of(), flat, values, join, exit);
        join.add(new Inst.Jump(exit.label()));
        // Drop dead arm arithmetic before the vectorizer counts accumulator uses.
        Set<Operand> needed = new HashSet<>();
        for (Inst inst : join.instructions()) needed.addAll(inst.uses());
        for (Inst.Phi phi : flat.phis()) needed.addAll(phi.uses());
        var it = flat.instructions().listIterator(flat.instructions().size());
        while (it.hasPrevious()) {
            Inst inst = it.previous();
            if (inst.def() != null && !(inst instanceof Inst.Phi) && !needed.contains(inst.def())) it.remove();
            else needed.addAll(inst.uses());
        }
        Operand safe = bounds(pre, counter, checks);
        pre.setTerminator(new Inst.Branch(safe, fast.label(), head.label()));
        br.setFalseLabel(join.label());
        fn.blocks().addAll(List.of(fast, flat, join));
        guarded.remove(pre);
        guarded.put(fast, flat);
        return true;
    }

    private Operand invert(BasicBlock block, Operand mask) {
        return Unroll.binary(fn, block, Inst.BinOp.XOR, mask, Operand.i1(true));
    }

    private Operand and(BasicBlock block, Operand a, Operand b) {
        return a.equals(Operand.i1(true)) ? b : Unroll.binary(fn, block, Inst.BinOp.AND, a, b);
    }

    private void foldMerge(BasicBlock flat, Inst.Phi phi, Map<String, Operand> edges,
                           Map<Operand, Operand> values, Map<Operand, Inst> defs, Set<Operand> carried) {
        Operand base = phi.incomings().get(0).value();
        for (var inc : phi.incomings()) if (carried.contains(inc.value())) base = inc.value();
        Operand result = values.getOrDefault(base, base);
        Local dest = (Local) values.get(phi.def());
        int count = 0;
        for (var inc : phi.incomings()) if (!inc.value().equals(base)) count++;
        if (count == 0) {
            flat.add(new Inst.Binary(dest, Inst.BinOp.ADD, result, Operand.i32(0)));
            return;
        }
        for (var inc : phi.incomings()) {
            Operand rhs = inc.value();
            if (rhs.equals(base)) continue;
            Operand mask = edges.get(inc.blockLabel());
            if (defs.get(rhs) instanceof Inst.Select sel
                    && (base.equals(sel.trueValue()) || base.equals(sel.falseValue()))) {
                boolean neg = base.equals(sel.trueValue());
                Operand condition = values.getOrDefault(sel.condition(), sel.condition());
                mask = and(flat, mask, neg ? invert(flat, condition) : condition);
                rhs = neg ? sel.falseValue() : sel.trueValue();
            }
            Local next = --count == 0 ? dest : fn.freshReg(dest.type());
            if (defs.get(rhs) instanceof Inst.Binary sum && sum.op() == Inst.BinOp.ADD
                    && (sum.left().equals(base) || sum.right().equals(base))) {
                Operand term = sum.left().equals(base) ? sum.right() : sum.left();
                Local delta = fn.freshReg(dest.type());
                flat.add(new Inst.Select(delta, mask, values.getOrDefault(term, term), Operand.i32(0)));
                flat.add(new Inst.Binary(next, Inst.BinOp.ADD, result, delta));
            } else flat.add(new Inst.Select(next, mask, values.getOrDefault(rhs, rhs), result));
            result = next;
        }
    }

    // A null fixed index denotes iv + offset. Require a typed, zero-rooted
    // GEP chain all the way back to the actual global allocation.
    private record Dimension(Operand fixed, long offset, long length) {}

    private static boolean dimensions(Operand address, Map<Operand, Inst.Gep> geps, Map<Operand, Inst> defs,
                                      Operand iv, Set<Dimension> checks) {
        var path = new ArrayDeque<Inst.Gep>();
        while (geps.containsKey(address)) {
            Inst.Gep g = geps.get(address);
            path.push(g);
            address = g.basePtr();
        }
        if (!(address instanceof Operand.Global global) || path.isEmpty()) return false;
        IrType type = global.valueType();
        for (Inst.Gep g : path) {
            if (!type.equals(g.baseType()) || g.indices().isEmpty()
                    || !g.indices().get(0).equals(Operand.i32(0))) return false;
            for (int i = 1; i < g.indices().size(); i++) {
                if (!(type instanceof IrType.Array arr)) return false;
                Operand index = g.indices().get(i);
                if (index.type() != IrType.I32.INSTANCE || index instanceof Operand.Undef) return false;
                long offset = 0;
                if (defs.get(index) instanceof Inst.Binary op) {
                    if (op.left().equals(iv) && op.right() instanceof Operand.IntConst c
                            && (op.op() == Inst.BinOp.ADD || op.op() == Inst.BinOp.SUB))
                        offset = op.op() == Inst.BinOp.ADD ? c.value() : -c.value();
                    else if (op.op() == Inst.BinOp.ADD && op.right().equals(iv)
                            && op.left() instanceof Operand.IntConst c) offset = c.value();
                    else return false;
                    index = iv;
                }
                if (!index.equals(iv) && defs.containsKey(index)) return false;
                checks.add(new Dimension(index.equals(iv) ? null : index, offset, arr.length()));
                type = arr.element();
            }
        }
        return type == IrType.I32.INSTANCE;
    }

    private Operand bounds(BasicBlock pre, UnitCounter c, Set<Dimension> checks) {
        Operand start = Unroll.wide(fn, pre, c.start()), end = Unroll.wide(fn, pre, c.bound());
        if (c.predicate() == Inst.CmpPred.SLT)
            end = Unroll.binary(fn, pre, Inst.BinOp.SUB, end, Operand.i64(1));
        Operand safe = Unroll.compare(fn, pre, Inst.CmpPred.SLE, start, end);
        safe = and(pre, safe, Unroll.compare(fn, pre, Inst.CmpPred.SLT, end, Operand.i64(Integer.MAX_VALUE)));
        for (Dimension d : checks) {
            Operand lo = start, hi = end;
            if (d.fixed() != null) lo = hi = Unroll.wide(fn, pre, d.fixed());
            // Compare before adding the offset. Both thresholds fit in i64.
            long max = Math.min(d.length() - 1L, Integer.MAX_VALUE);
            safe = and(pre, safe, Unroll.compare(fn, pre, Inst.CmpPred.SGE, lo, Operand.i64(-d.offset())));
            safe = and(pre, safe, Unroll.compare(fn, pre, Inst.CmpPred.SLE, hi, Operand.i64(max - d.offset())));
        }
        return safe;
    }

    private void refreshCfg() {
        CfgAnalysis.normalizeAndPruneUnreachable(fn);
        blocks.clear();
        blocks.putAll(fn.blockMap());
        preds.clear();
        preds.putAll(CfgAnalysis.predecessors(fn));
    }

    private void mergeLinearBlocks() {
        Map<Operand, Operand> replacements = new HashMap<>();
        for (BasicBlock block : CfgAnalysis.reversePostOrder(fn)) {
            if (!blocks.containsKey(block.label())) continue;
            while (block.terminator() instanceof Inst.Jump jump) {
                BasicBlock next = blocks.get(jump.targetLabel());
                if (next == block || next == fn.entryBlock() || preds.get(next.label()).size() != 1) break;
                for (Inst.Phi phi : next.phis())
                    replacements.put(phi.def(), phi.valueFrom(block.label()));
                for (String succ : next.successors()) {
                    List<String> incoming = preds.get(succ);
                    incoming.set(incoming.indexOf(next.label()), block.label());
                    for (Inst.Phi phi : blocks.get(succ).phis())
                        phi.renamePredecessor(next.label(), block.label());
                }
                var code = block.instructions();
                code.remove(code.size() - 1);
                for (Inst inst : next.instructions()) if (!(inst instanceof Inst.Phi)) code.add(inst);
                blocks.remove(next.label());
                preds.remove(next.label());
                BasicBlock guardedHead = guarded.remove(next);
                if (guardedHead != null) guarded.put(block, guardedHead);
            }
        }
        fn.blocks().removeIf(block -> !blocks.containsKey(block.label()));
        if (replacements.isEmpty()) return;
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                inst.replaceUses(value -> {
                    while (replacements.containsKey(value)) value = replacements.get(value);
                    return value;
                });
            }
        }
    }

    private record Access(Operand address, IrType type, Inst.Load load) {}

    private void promoteMemory(Licm licm, BasicBlock pre, BasicBlock loop, Inst.Branch br) {
        Set<Operand> varying = new HashSet<>();
        Set<Operand> candidates = new LinkedHashSet<>();
        List<Access> accesses = new ArrayList<>();
        for (Inst inst : loop.instructions()) {
            if (inst instanceof Inst.Call call && !call.callee().equals("@__spl_pow")) return;
            if (inst.def() != null) varying.add(inst.def());
            if (inst instanceof Inst.Load load) {
                accesses.add(new Access(load.address(), load.dest().type(), load));
            } else if (inst instanceof Inst.Store store) {
                accesses.add(new Access(store.address(), store.value().type(), null));
                if (store.value().type() instanceof IrType.I32) candidates.add(store.address());
            }
        }
        candidates.removeAll(varying);
        if (candidates.isEmpty()) return;

        Set<Operand> escapes = new HashSet<>();
        for (BasicBlock block : fn.blocks()) {
            if (block == loop) continue;
            for (Inst inst : block.instructions())
                for (Operand use : inst.uses())
                    if (varying.contains(use)) escapes.add(use);
        }
        List<Operand> promoted = new ArrayList<>();
        for (Operand ptr : candidates) {
            boolean safe = true;
            for (Access access : accesses) {
                if (ptr.equals(access.address())) {
                    if (!(access.type() instanceof IrType.I32)
                            || access.load() != null && escapes.contains(access.load().dest())) {
                        safe = false;
                        break;
                    }
                } else if (licm.mayAliasAddresses(access.address(), access.type(), ptr, IrType.I32.INSTANCE)) {
                    safe = false;
                    break;
                }
            }
            if (safe) promoted.add(ptr);
            if (promoted.size() == 4) break;
        }
        if (promoted.isEmpty()) return;

        BasicBlock exit = blocks.get(br.falseLabel());
        BasicBlock sink = new BasicBlock(fn.freshLabel("storeExit"));
        addBlock(sink);
        terminate(loop, new Inst.Branch(br.condition(), br.trueLabel(), sink.label()));
        terminate(sink, new Inst.Jump(exit.label()));
        for (Inst.Phi phi : exit.phis()) phi.renamePredecessor(loop.label(), sink.label());
        for (Operand ptr : promoted) promoteAddress(pre, loop, sink, ptr);
    }

    private void promoteAddress(BasicBlock pre, BasicBlock loop, BasicBlock sink, Operand ptr) {
        Operand initial = Operand.i32(0);
        Local phiReg = fn.freshReg(IrType.I32.INSTANCE);
        Operand current = phiReg;
        boolean stored = false;
        Map<Operand, Operand> forwarded = new HashMap<>();
        var it = loop.instructions().iterator();
        while (it.hasNext()) {
            Inst inst = it.next();
            if (inst instanceof Inst.Phi) continue;
            inst.replaceUses(v -> forwarded.getOrDefault(v, v));
            if (inst instanceof Inst.Load load && load.address().equals(ptr)) {
                if (!stored && initial instanceof Operand.IntConst) {
                    Local loaded = fn.freshReg(IrType.I32.INSTANCE);
                    pre.insertBeforeTerminator(new Inst.Load(loaded, ptr));
                    initial = loaded;
                }
                forwarded.put(load.dest(), current);
                it.remove();
            } else if (inst instanceof Inst.Store store && store.address().equals(ptr)) {
                stored = true;
                current = store.value();
                it.remove();
            }
        }
        // Backedge phi uses and earlier promotions' exit stores can read a
        // deleted load even when they precede it in the instruction walk.
        for (Inst.Phi phi : loop.phis()) phi.replaceUses(v -> forwarded.getOrDefault(v, v));
        for (Inst inst : sink.instructions()) inst.replaceUses(v -> forwarded.getOrDefault(v, v));
        loop.addPhi(merge(phiReg, initial, pre, current, loop));
        sink.insertBeforeTerminator(new Inst.Store(current, ptr));
    }

    private void addBlock(BasicBlock b) {
        fn.blocks().add(b);
        blocks.put(b.label(), b);
        preds.put(b.label(), new ArrayList<>());
    }

    private void terminate(BasicBlock block, Inst term) {
        for (String s : block.successors()) preds.get(s).remove(block.label());
        block.setTerminator(term);
        for (String s : block.successors()) preds.get(s).add(block.label());
    }

    private List<String> outside(Loop loop) {
        List<String> outside = new ArrayList<>(preds.get(loop.head().label()));
        outside.removeAll(loop.latches());
        return outside;
    }

    private BasicBlock preheader(Loop loop) {
        BasicBlock head = loop.head();
        List<String> outside = outside(loop);
        if (outside.isEmpty()) return null;
        if (outside.size() == 1) {
            BasicBlock pred = blocks.get(outside.get(0));
            if (pred.terminator() instanceof Inst.Jump) return pred;
        }
        BasicBlock pre = new BasicBlock(fn.freshLabel("preheader"));
        addBlock(pre);
        for (Inst.Phi phi : head.phis()) {
            List<Inst.PhiIncoming> inputs = new ArrayList<>();
            for (String label : outside) {
                inputs.add(new Inst.PhiIncoming(phi.valueFrom(label), label));
                phi.removePredecessor(label);
            }
            Operand value = inputs.get(0).value();
            if (inputs.size() > 1) {
                Local merged = fn.freshReg(phi.def().type());
                pre.add(new Inst.Phi(merged, inputs));
                value = merged;
            }
            phi.incomings().add(new Inst.PhiIncoming(value, pre.label()));
        }
        for (String label : outside) {
            BasicBlock b = blocks.get(label);
            terminate(b, b.terminator().copyWith(null, v -> v, s -> s.equals(head.label()) ? pre.label() : s));
        }
        terminate(pre, new Inst.Jump(head.label()));
        return pre;
    }

    private void rotate(Loop loop) {
        BasicBlock head = loop.head();
        if (loop.size() < 2 || loop.latches().size() != 1
                || !(head.terminator() instanceof Inst.Branch br)) return;
        List<String> outside = outside(loop);
        if (outside.size() != 1) return;
        BasicBlock latch = blocks.get(loop.latches().get(0));
        if (!(latch.terminator() instanceof Inst.Jump j) || !j.targetLabel().equals(head.label())) return;
        var body = members(head, loop.latches());
        BasicBlock first = blocks.get(br.trueLabel()), exit = blocks.get(br.falseLabel());
        if (!body.contains(first.label()) || body.contains(exit.label())
                || preds.get(first.label()).size() != 1 || !first.phis().isEmpty()) return;
        for (String label : body) {
            if (label.equals(head.label())) continue;
            for (String succ : blocks.get(label).successors()) if (!body.contains(succ)) return;
        }
        List<Inst.Phi> phis = head.phis();
        var code = head.instructions();
        if (code.size() - phis.size() - 1 > 12) return;
        List<Inst> tests = new ArrayList<>(code.subList(phis.size(), code.size() - 1));
        // A load here executes on exactly the same paths, including the last test.
        for (Inst inst : tests) if (!(inst instanceof Inst.Load) && !Licm.pure(inst)) return;

        BasicBlock pre = new BasicBlock(fn.freshLabel("preheader"));
        BasicBlock join = new BasicBlock(fn.freshLabel("loopExit"));
        Map<Operand, Operand> initial = new HashMap<>(), next = new HashMap<>();
        Set<Operand> temporaries = new HashSet<>(), needed = new HashSet<>();
        for (Inst inst : tests) temporaries.add(inst.def());
        for (Inst.Phi phi : phis) {
            initial.put(phi.def(), phi.valueFrom(outside.get(0)));
            next.put(phi.def(), phi.valueFrom(latch.label()));
            if (temporaries.contains(next.get(phi.def()))) needed.add(next.get(phi.def()));
        }
        for (String label : body) {
            if (needed.size() == temporaries.size()) break;
            if (label.equals(head.label())) continue;
            for (Inst inst : blocks.get(label).instructions())
                for (Operand op : inst.uses()) if (temporaries.contains(op)) needed.add(op);
        }

        // Reuse the old header as the guard. Each condition temporary used by
        // the body, like each old phi, represents the value of the current test.
        code.subList(0, code.size() - 1).clear();
        List<Inst.Phi> carried = new ArrayList<>();
        for (Inst inst : tests) {
            Local def = inst.def();
            Local start = fn.freshReg(def.type()), back = fn.freshReg(def.type());
            Inst guardTest = inst.copyWith(start, v -> initial.getOrDefault(v, v), s -> s);
            Operand startValue = start;
            if (def.equals(br.condition()) && guardTest instanceof Inst.ICmp cmp
                    && cmp.left() instanceof Operand.IntConst left && cmp.right() instanceof Operand.IntConst right)
                startValue = Operand.i1(Unroll.evalInt(cmp.pred(), left, right));
            else head.insertBeforeTerminator(guardTest);
            latch.insertBeforeTerminator(inst.copyWith(back, v -> next.getOrDefault(v, v), s -> s));
            initial.put(def, startValue);
            next.put(def, back);
            if (needed.contains(def)) carried.add(merge(def, startValue, pre, back, latch));
        }
        for (Inst.Phi phi : phis) {
            Local def = phi.def();
            carried.add(merge(def, initial.get(def), pre, next.get(def), latch));
        }
        first.instructions().addAll(0, carried);
        mergeEscapes(fn, body, head, initial, latch, next, join, exit);
        addBlock(pre);
        addBlock(join);
        terminate(pre, new Inst.Jump(first.label()));
        terminate(join, new Inst.Jump(exit.label()));
        Operand cond = initial.getOrDefault(br.condition(), br.condition());
        if (cond instanceof Operand.IntConst c) terminate(head, new Inst.Jump(c.asBool() ? pre.label() : join.label()));
        else terminate(head, new Inst.Branch(cond, pre.label(), join.label()));
        terminate(latch, new Inst.Branch(next.getOrDefault(br.condition(), br.condition()), first.label(), join.label()));
        guarded.put(pre, first);
    }

    static Inst.Phi merge(Local def, Operand a, BasicBlock fromA, Operand b, BasicBlock fromB) {
        return new Inst.Phi(def, List.of(new Inst.PhiIncoming(a, fromA.label()),
                new Inst.PhiIncoming(b, fromB.label())));
    }

    // Both transforms split a single exiting edge. A dedicated join also works
    // when the original exit has unrelated predecessors (and its own phis).
    static void mergeEscapes(IrFunction fn, Set<String> inside, BasicBlock oldSource,
                             Map<Operand, Operand> first, BasicBlock other, Map<Operand, Operand> second,
                             BasicBlock join, BasicBlock exit) {
        Map<Operand, Operand> merged = new HashMap<>();
        UnaryOperator<Operand> repair = v -> {
            if (!second.containsKey(v)) return v;
            return merged.computeIfAbsent(v, key -> {
                Local def = fn.freshReg(key.type());
                join.add(merge(def, first.getOrDefault(key, key), oldSource, second.get(key), other));
                return def;
            });
        };
        for (BasicBlock block : fn.blocks()) {
            if (!inside.contains(block.label()))
                for (Inst inst : block.instructions()) inst.replaceUses(repair);
        }
        for (Inst.Phi phi : exit.phis()) phi.renamePredecessor(oldSource.label(), join.label());
    }
}
