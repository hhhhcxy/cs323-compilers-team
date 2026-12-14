package impl.opt.loop;

import impl.ir.BasicBlock;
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
    private static final int MAX_CALLEE = 45;
    private static final int MAX_CALLER = 500;
    private static final long MAX_CALLEE_STACK_BYTES = 512;
    private static final long MAX_INLINED_STACK_BYTES = 4096;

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

    static void eliminateTailCalls(IrFunction fn) {
        List<BasicBlock> tails = new ArrayList<>();
        for (BasicBlock block : fn.blocks()) {
            var code = block.instructions();
            if (code.size() >= 2 && block.terminator() instanceof Inst.Ret ret
                    && code.get(code.size() - 2) instanceof Inst.Call call
                    && call.callee().equals(fn.name()) && ret.value().equals(call.def()) && matches(call, fn))
                tails.add(block);
        }
        if (tails.isEmpty()) return;

        List<Inst.Call> recursive = new ArrayList<>();
        Map<Operand, Operand> bases = new HashMap<>();
        List<Inst.Alloca> slots = new ArrayList<>();
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Alloca slot) {
                    if (slot.allocatedType() instanceof IrType.Array) return;
                    slots.add(slot);
                } else if (inst instanceof Inst.Gep gep) {
                    bases.put(gep.def(), gep.basePtr());
                } else if (inst instanceof Inst.Call call && call.callee().equals(fn.name())) {
                    recursive.add(call);
                }
            }
        }
        // Only external roots are safe across frame reuse. Unknown pointer provenance
        // (including a phi that might select an address in this frame) is unsafe.
        if (!slots.isEmpty()) {
            for (Inst.Call call : recursive) {
                for (Operand arg : call.args()) {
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
        // Keep initialization stores in the header. Rewrite recursive actuals too,
        // before taking snapshots for the simultaneous parameter assignment.
        for (BasicBlock block : fn.blocks()) {
            block.instructions().removeIf(i -> i instanceof Inst.Alloca);
            for (Inst inst : block.instructions()) inst.replaceUses(v -> args.getOrDefault(v, v));
        }
        for (BasicBlock tail : tails) {
            var code = tail.instructions();
            Inst.Call call = (Inst.Call) code.remove(code.size() - 2);
            for (int i = 0; i < phis.size(); i++)
                phis.get(i).incomings().add(new Inst.PhiIncoming(call.args().get(i), tail.label()));
            tail.setTerminator(new Inst.Jump(header.label()));
        }
        header.instructions().addAll(0, phis);
        fn.blocks().add(0, entry);
    }

    // Iterative Kosaraju. Reverse SCC order visits callees before their callers
    // even when a recursive component contains calls to small leaf functions.
    private record Frame(IrFunction fn, Iterator<IrFunction> children) {}

    static void inline(IrModule module) {
        var functions = module.functionMap();
        Map<IrFunction, List<IrFunction>> edges = new HashMap<>(), reverse = new HashMap<>();
        for (IrFunction fn : module.functions()) {
            edges.put(fn, new ArrayList<>());
            reverse.put(fn, new ArrayList<>());
        }
        for (IrFunction fn : module.functions()) {
            for (BasicBlock block : fn.blocks()) {
                for (Inst inst : block.instructions()) {
                    if (!(inst instanceof Inst.Call call)) continue;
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
            if (size > MAX_CALLEE || stackBytes > MAX_CALLEE_STACK_BYTES
                    || recursive.contains(fn) || fn.name().equals("@main0")) continue;
            long returns = fn.blocks().stream().filter(b -> b.terminator() instanceof Inst.Ret).count();
            if (returns > 0) eligible.put(fn.name(), new Callee(fn, size, stackBytes, returns > 1));
        }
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
