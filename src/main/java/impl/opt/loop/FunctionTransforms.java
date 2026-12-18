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
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class FunctionTransforms {
    private static final int MAX_CALLEE = 130;
    private static final int MAX_CALLER = 1200;
    private static final long MAX_CALLEE_STACK_BYTES = 1024;
    private static final long MAX_INLINED_STACK_BYTES = 8192;

    private FunctionTransforms() {}

    private static long typeBytes(IrType type, Map<String, IrModule.StructDef> structs, Map<String, Long> cache) {
        if (type instanceof IrType.I1) return 1L;
        if (type instanceof IrType.I32) return 4L;
        if (type instanceof IrType.I64 || type instanceof IrType.Ptr) return 8L;
        if (type instanceof IrType.Array arr) {
            long elem = typeBytes(arr.element(), structs, cache);
            return elem > MAX_INLINED_STACK_BYTES ? elem : Math.min(MAX_INLINED_STACK_BYTES + 1, arr.length() * elem);
        }
        if (type instanceof IrType.Struct st) {
            Long cached = cache.get(st.name());
            if (cached != null) return cached;
            IrModule.StructDef def = structs.get(st.name());
            if (def == null) return MAX_INLINED_STACK_BYTES + 1;
            long sum = 0L;
            for (IrType f : def.fields()) {
                sum += typeBytes(f, structs, cache);
                if (sum > MAX_INLINED_STACK_BYTES) {
                    sum = MAX_INLINED_STACK_BYTES + 1;
                    break;
                }
            }
            cache.put(st.name(), sum);
            return sum;
        }
        return 8L;
    }

    private static long functionStackBytes(IrFunction fn, Map<String, IrModule.StructDef> structs, Map<String, Long> cache) {
        long total = 0L;
        for (BasicBlock bb : fn.blocks()) {
            for (Inst inst : bb.instructions()) {
                if (inst instanceof Inst.Alloca a) {
                    total += typeBytes(a.allocatedType(), structs, cache);
                    if (total > MAX_INLINED_STACK_BYTES) return total;
                }
            }
        }
        return total;
    }

    private static boolean matches(Inst.Call call, IrFunction fn) {
        if (!fn.returnType().equals(call.returnType()) || call.args().size() != fn.parameters().size())
            return false;
        for (int i = 0; i < call.args().size(); i++) {
            if (!call.args().get(i).type().equals(fn.parameters().get(i).type())) return false;
        }
        return true;
    }

    private record Tail(Inst.Call call, Inst.Binary update) {}

    private static Tail tailResult(IrFunction fn, BasicBlock block, Operand value) {
        var code = block.instructions();
        int last = code.size() - 2;
        if (last < 0) return null;
        Inst.Binary update = null;
        if (fn.returnType() instanceof IrType.I32 && code.get(last) instanceof Inst.Binary bin
                && bin.def().equals(value) && bin.op().isCommutative()) {
            update = bin;
            last--;
        }
        if (last < 0 || !(code.get(last) instanceof Inst.Call call) || !call.callee().equals(fn.name())
                || call.def() == null || !matches(call, fn)) return null;
        if (update == null ? call.def().equals(value)
                : update.left().equals(call.def()) != update.right().equals(call.def())) {
            return new Tail(call, update);
        }
        return null;
    }

    private static void splitTailReturns(IrFunction fn) {
        var blocks = fn.blockMap();
        var it = fn.blocks().iterator();
        while (it.hasNext()) {
            BasicBlock block = it.next();
            var code = block.instructions();
            if (code.size() != 2 || !(code.get(0) instanceof Inst.Phi phi)
                    || !(block.terminator() instanceof Inst.Ret ret) || !phi.def().equals(ret.value())) continue;
            for (Inst.PhiIncoming incoming : List.copyOf(phi.incomings())) {
                BasicBlock pred = blocks.get(incoming.blockLabel());
                if (pred != null && pred != block && pred.terminator() instanceof Inst.Jump jump
                        && jump.targetLabel().equals(block.label()) && tailResult(fn, pred, incoming.value()) != null) {
                    pred.setTerminator(new Inst.Ret(incoming.value()));
                    phi.removePredecessor(pred.label());
                }
            }
            if (phi.incomings().isEmpty() && block != fn.entryBlock()) {
                it.remove();
                blocks.remove(block.label());
            }
        }
    }

    // A discarded last call can replace a constant return only when every
    // normal exit agrees. Follow jumps through empty return blocks only.
    private static void constantTails(IrFunction fn, Map<BasicBlock, Tail> tails) {
        Operand result = null;
        for (BasicBlock b : fn.blocks()) {
            if (!(b.terminator() instanceof Inst.Ret ret)) continue;
            if (!(ret.value() instanceof Operand.IntConst c) || result != null && !result.equals(c)) return;
            result = c;
        }
        if (result == null) return;
        var blocks = fn.blockMap();
        for (BasicBlock b : fn.blocks()) {
            int index = b.instructions().size() - 2;
            if (index < 0 || !(b.instructions().get(index) instanceof Inst.Call call)
                    || !call.callee().equals(fn.name()) || !matches(call, fn)) continue;
            BasicBlock end = b;
            for (int n = 0; n < fn.blocks().size() && end.terminator() instanceof Inst.Jump j; n++) {
                end = blocks.get(j.targetLabel());
                if (end.instructions().size() != 1) break;
            }
            if ((end == b || end.instructions().size() == 1) && end.terminator() instanceof Inst.Ret)
                tails.put(b, new Tail(call, null));
        }
    }

    static void eliminateTailCalls(IrFunction fn) {
        eliminateTailCalls(fn, false);
    }

    static void eliminateTailCalls(IrFunction fn, boolean partial) {
        splitTailReturns(fn);
        Map<BasicBlock, Tail> tails = new HashMap<>();
        Set<Operand> tailResults = new HashSet<>();
        Inst.BinOp accOp = null;
        for (BasicBlock block : fn.blocks()) {
            if (!(block.terminator() instanceof Inst.Ret ret)) continue;
            Tail tail = tailResult(fn, block, ret.value());
            if (tail == null) continue;
            if (tail.update() != null) {
                if (accOp != null && accOp != tail.update().op()) return;
                accOp = tail.update().op();
                tailResults.add(tail.update().def());
            }
            tails.put(block, tail);
            tailResults.add(tail.call().def());
        }
        if (partial && tails.isEmpty()) {
            constantTails(fn, tails);
            for (Tail tail : tails.values()) {
                if (tail.call().def() != null) tailResults.add(tail.call().def());
            }
        }
        if (tails.isEmpty() || !fn.entryBlock().phis().isEmpty()) return;

        Map<Operand, Operand> bases = new HashMap<>();
        List<Inst.Alloca> slots = new ArrayList<>();
        int recursive = 0;
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                // Each deleted definition must have exactly its expected use.
                for (Operand use : inst.uses()) {
                    if (tailResults.contains(use) && !expectedTailUse(tails.get(block), inst, use)) return;
                }
                if (inst instanceof Inst.Alloca slot) {
                    if (slot.allocatedType() instanceof IrType.Array) return;
                    slots.add(slot);
                } else if (inst instanceof Inst.Gep gep) {
                    bases.put(gep.def(), gep.basePtr());
                } else if (inst instanceof Inst.Call call && call.callee().equals(fn.name())) {
                    recursive++;
                }
            }
        }
        if (!partial && recursive != tails.size()) return;
        // For a tiny pair of recursive calls, inlining both base tests is
        // cheaper at -O0 than spilling two nested accumulator loops.
        if (partial && accOp != null && recursive == 2 && slots.isEmpty()
                && fn.blocks().stream().mapToInt(b -> b.instructions().size()).sum() <= 18
                && new NaturalLoops(fn).smallForInlining()) return;
        // Only external roots are safe across frame reuse. Unknown pointer provenance
        // (including a phi that might select an address in this frame) is unsafe.
        if (!slots.isEmpty()) {
            for (Tail tail : tails.values()) {
                for (Operand arg : tail.call().args()) {
                    if (!(arg.type() instanceof IrType.Ptr)) continue;
                    while (bases.containsKey(arg)) arg = bases.get(arg);
                    if (!(arg instanceof Operand.Global) && !fn.parameters().contains(arg)) return;
                }
            }
        }

        BasicBlock header = fn.entryBlock();
        BasicBlock entry = new BasicBlock(fn.freshLabel("preEntry"));
        entry.instructions().addAll(slots);
        entry.add(new Inst.Jump(header.label()));
        Map<Operand, Operand> args = new HashMap<>();
        List<Inst.Phi> phis = new ArrayList<>();
        for (Local param : fn.parameters()) {
            Local current = fn.freshReg(param.type());
            args.put(param, current);
            phis.add(new Inst.Phi(current, List.of(new Inst.PhiIncoming(param, entry.label()))));
        }
        Inst.Phi accumulator = null;
        if (accOp != null) {
            Operand identity = switch (accOp) {
                case ADD, XOR, OR -> Operand.i32(0);
                case MUL -> Operand.i32(1);
                case AND -> Operand.i32(-1);
                default -> throw new AssertionError(accOp);
            };
            accumulator = new Inst.Phi(fn.freshReg(IrType.I32.INSTANCE),
                    List.of(new Inst.PhiIncoming(identity, entry.label())));
        }
        // Keep initialization stores in the header. Rewrite recursive actuals too,
        // before taking snapshots for the simultaneous parameter assignment.
        for (BasicBlock block : fn.blocks()) {
            block.instructions().removeIf(i -> i instanceof Inst.Alloca);
            for (Inst inst : block.instructions()) inst.replaceUses(v -> args.getOrDefault(v, v));
        }
        for (BasicBlock block : fn.blocks()) {
            Tail tail = tails.get(block);
            if (tail == null) {
                if (accumulator != null && block.terminator() instanceof Inst.Ret ret) {
                    Local combined = fn.freshReg(IrType.I32.INSTANCE);
                    block.insertBeforeTerminator(new Inst.Binary(combined, accOp, accumulator.def(), ret.value()));
                    ret.setValue(combined);
                }
                continue;
            }
            Inst.Call call = tail.call();
            block.instructions().remove(call);
            for (int i = 0; i < phis.size(); i++)
                phis.get(i).incomings().add(new Inst.PhiIncoming(call.args().get(i), block.label()));
            if (accumulator != null) {
                Operand next = accumulator.def();
                Inst.Binary update = tail.update();
                if (update != null) {
                    Operand term = update.left().equals(call.def()) ? update.right() : update.left();
                    block.instructions().remove(update);
                    Local combined = fn.freshReg(IrType.I32.INSTANCE);
                    block.insertBeforeTerminator(new Inst.Binary(combined, accOp, next, term));
                    next = combined;
                }
                accumulator.incomings().add(new Inst.PhiIncoming(next, block.label()));
            }
            block.setTerminator(new Inst.Jump(header.label()));
        }
        header.instructions().addAll(0, phis);
        if (accumulator != null) header.addPhi(accumulator);
        fn.blocks().add(0, entry);
        if (partial) CfgAnalysis.normalizeAndPruneUnreachable(fn);
    }

    private static boolean expectedTailUse(Tail tail, Inst user, Operand value) {
        if (tail == null) return false;
        if (tail.update() == null) return user instanceof Inst.Ret && value.equals(tail.call().def());
        return user == tail.update() && value.equals(tail.call().def())
                || user instanceof Inst.Ret && value.equals(tail.update().def());
    }

    // Iterative Kosaraju. Reverse SCC order visits callees before their callers
    // even when a recursive component contains calls to small leaf functions.
    private record Frame(IrFunction fn, Iterator<IrFunction> children) {}

    static void inline(IrModule module) {
        var functions = module.functionMap();
        Map<String, Integer> callSiteCount = new HashMap<>();
        Map<IrFunction, List<IrFunction>> edges = new HashMap<>(), reverse = new HashMap<>();
        for (IrFunction fn : module.functions()) {
            edges.put(fn, new ArrayList<>());
            reverse.put(fn, new ArrayList<>());
        }
        for (IrFunction fn : module.functions()) {
            for (BasicBlock block : fn.blocks()) {
                for (Inst inst : block.instructions()) {
                    if (!(inst instanceof Inst.Call call)) continue;
                    callSiteCount.merge(call.callee(), 1, Integer::sum);
                    IrFunction target = functions.get(call.callee());
                    if (target == null) continue;
                    edges.get(fn).add(target);
                    reverse.get(target).add(fn);
                }
            }
        }
        Set<IrFunction> recursive = new HashSet<>();
        Map<String, Callee> eligible = new HashMap<>();
        var structs = module.structMap();
        Map<String, Long> byteCache = new HashMap<>();
        for (IrModule.StructDef def : module.structs()) {
            typeBytes(new IrType.Struct(def.name()), structs, byteCache);
        }
        for (IrFunction fn : bottomUp(module, edges, reverse, recursive)) {
            int size = 0;
            for (BasicBlock block : fn.blocks()) size += block.instructions().size();
            long stackBytes = functionStackBytes(fn, structs, byteCache);
            if (size < MAX_CALLER && !edges.get(fn).isEmpty()) {
                long[] state = {size, stackBytes};
                inlineCalls(fn, state, eligible);
                size = (int) state[0];
                stackBytes = state[1];
            }
            boolean extended = size <= 220 && (callSiteCount.getOrDefault(fn.name(), 0) == 1 || hasStructSignature(fn));
            if (size > MAX_CALLEE && !extended || stackBytes > MAX_CALLEE_STACK_BYTES
                    || recursive.contains(fn) || fn.name().equals("@main0")) continue;
            long returns = fn.blocks().stream().filter(b -> b.terminator() instanceof Inst.Ret).count();
            if (returns > 0) eligible.put(fn.name(), new Callee(fn, size, stackBytes, returns > 1));
        }
    }

    static void inlineSelf(IrFunction fn) {
        int size = 0, calls = 0, returns = 0;
        for (BasicBlock b : fn.blocks()) {
            size += b.instructions().size();
            if (size > 35) return;
            if (b.terminator() instanceof Inst.Ret) returns++;
            for (Inst inst : b.instructions()) {
                if (inst instanceof Inst.Alloca) return;
                if (inst instanceof Inst.Call c && c.callee().equals(fn.name())) calls++;
            }
        }
        if (returns == 0 || calls == 0 || calls > 2 || size + calls * (size + 1) > 140
                || !new NaturalLoops(fn).smallForInlining()) return;

        // splice mutates both the source block and its successors. Keep an
        // independent snapshot so the second call never sees the first clone.
        IrFunction snapshot = new IrFunction(fn.name(), fn.returnType(), fn.parameters());
        for (BasicBlock b : fn.blocks()) {
            BasicBlock copy = new BasicBlock(b.label());
            for (Inst inst : b.instructions()) copy.add(inst.copyWith(inst.def(), v -> v, s -> s));
            snapshot.blocks().add(copy);
        }
        inlineCalls(fn, new long[]{size, 0}, Map.of(fn.name(), new Callee(snapshot, size, 0, returns > 1)));
    }

    private static boolean hasStructSignature(IrFunction fn) {
        return fn.returnType() instanceof IrType.Struct
                || fn.parameters().stream().anyMatch(p -> p.type() instanceof IrType.Struct);
    }

    private static List<IrFunction> bottomUp(IrModule module, Map<IrFunction, List<IrFunction>> edges,
                                             Map<IrFunction, List<IrFunction>> reverse, Set<IrFunction> recursive) {
        List<IrFunction> post = new ArrayList<>();
        Set<IrFunction> seen = new HashSet<>();
        var stack = new ArrayDeque<Frame>();
        for (IrFunction fn : module.functions()) {
            if (!seen.add(fn)) continue;
            stack.push(new Frame(fn, edges.get(fn).iterator()));
            while (!stack.isEmpty()) {
                Frame top = stack.peek();
                if (top.children().hasNext()) {
                    IrFunction next = top.children().next();
                    if (seen.add(next)) stack.push(new Frame(next, edges.get(next).iterator()));
                } else post.add(stack.pop().fn());
            }
        }
        Collections.reverse(post);
        seen.clear();
        List<IrFunction> order = new ArrayList<>();
        for (IrFunction fn : post) {
            if (!seen.add(fn)) continue;
            int start = order.size();
            order.add(fn);
            for (int i = start; i < order.size(); i++)
                for (IrFunction parent : reverse.get(order.get(i)))
                    if (seen.add(parent)) order.add(parent);
            if (order.size() > start + 1 || edges.get(fn).contains(fn))
                recursive.addAll(order.subList(start, order.size()));
        }
        Collections.reverse(order);
        return order;
    }

    private record Callee(IrFunction fn, int size, long stackBytes, boolean multipleReturns) {}

    private static void inlineCalls(IrFunction caller, long[] state, Map<String, Callee> eligible) {
        var blocks = caller.blockMap();
        // Continue in the split suffix. Clones have already been optimized.
        for (BasicBlock original : List.copyOf(caller.blocks())) {
            BasicBlock block = original;
            for (int i = 0; i < block.instructions().size(); i++) {
                if (!(block.instructions().get(i) instanceof Inst.Call call)) continue;
                Callee target = eligible.get(call.callee());
                if (target == null || !matches(call, target.fn())) continue;
                // The call is replaced by a jump, each ret by a jump.
                int growth = target.size() + (target.multipleReturns() && call.def() != null ? 1 : 0);
                if (state[0] + growth > MAX_CALLER) continue;
                if (target.stackBytes() > 0 && state[1] + target.stackBytes() > MAX_INLINED_STACK_BYTES) continue;
                block = splice(caller, blocks, block, i, call, target.fn());
                state[0] += growth;
                state[1] += target.stackBytes();
                i = -1;
            }
        }
    }

    private static BasicBlock splice(IrFunction fn, Map<String, BasicBlock> blocks, BasicBlock block,
                                     int index, Inst.Call call, IrFunction target) {
        BasicBlock cont = new BasicBlock(fn.freshLabel("cont"));
        var code = block.instructions();
        cont.instructions().addAll(code.subList(index + 1, code.size()));
        code.subList(index, code.size()).clear();
        for (String label : cont.successors())
            for (Inst.Phi phi : blocks.get(label).phis()) phi.renamePredecessor(block.label(), cont.label());

        Map<String, String> labels = new HashMap<>();
        Map<Operand, Operand> values = new HashMap<>();
        for (int i = 0; i < call.args().size(); i++) values.put(target.parameters().get(i), call.args().get(i));
        for (BasicBlock src : target.blocks()) {
            labels.put(src.label(), fn.freshLabel("inline"));
            for (Inst inst : src.instructions())
                if (inst.def() != null) values.put(inst.def(), fn.freshReg(inst.def().type()));
        }
        block.add(new Inst.Jump(labels.get(target.entryBlock().label())));
        List<Inst.PhiIncoming> returns = new ArrayList<>();
        List<Inst> slots = new ArrayList<>();
        for (BasicBlock src : target.blocks()) {
            BasicBlock clone = new BasicBlock(labels.get(src.label()));
            for (Inst inst : src.instructions()) {
                Inst copy = inst.copyWith((Local) values.get(inst.def()), v -> values.getOrDefault(v, v), labels::get);
                if (copy instanceof Inst.Ret ret) {
                    returns.add(new Inst.PhiIncoming(ret.value(), clone.label()));
                    clone.add(new Inst.Jump(cont.label()));
                } else if (copy instanceof Inst.Alloca) slots.add(copy);
                else clone.add(copy);
            }
            fn.blocks().add(clone);
        }
        fn.entryBlock().instructions().addAll(0, slots);
        fn.blocks().add(cont);
        if (call.def() != null) {
            if (returns.size() == 1) {
                Operand result = returns.get(0).value();
                for (BasicBlock b : fn.blocks())
                    for (Inst inst : b.instructions()) inst.replaceOperand(call.def(), result);
            } else cont.addPhi(new Inst.Phi(call.def(), returns));
        }
        return cont;
    }
}
