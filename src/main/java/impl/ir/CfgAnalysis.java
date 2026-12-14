package impl.ir;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

public final class CfgAnalysis {
    private CfgAnalysis() {}

    public static void normalizeAndPruneUnreachable(IrFunction fn) {
        if (fn.blocks().isEmpty()) return;
        Map<String, BasicBlock> byLabel = fn.blockMap();

        // 1. Fold br i1 %c, label %L, label %L -> br label %L and deduplicate duplicate phi entries.
        for (BasicBlock bb : fn.blocks()) {
            if (bb.terminator() instanceof Inst.Branch br && br.trueLabel().equals(br.falseLabel())) {
                String target = br.trueLabel();
                bb.setTerminator(new Inst.Jump(target));
                BasicBlock succ = byLabel.get(target);
                if (succ != null) {
                    for (Inst.Phi phi : succ.phis()) {
                        boolean seen = false;
                        var it = phi.incomings().iterator();
                        while (it.hasNext()) {
                            Inst.PhiIncoming inc = it.next();
                            if (inc.blockLabel().equals(bb.label())) {
                                if (seen) it.remove();
                                else seen = true;
                            }
                        }
                    }
                }
            }
        }

        // 2. Compute reachable blocks from entry.
        Set<String> reachable = reachableLabels(fn);
        if (reachable.size() < fn.blocks().size()) {
            fn.blocks().removeIf(bb -> !reachable.contains(bb.label()));
        }

        // 3. Prune phi incoming edges whose predecessor no longer branches to the block.
        Map<String, List<String>> preds = predecessors(fn);
        for (BasicBlock bb : fn.blocks()) {
            Set<String> validPreds = new LinkedHashSet<>(preds.getOrDefault(bb.label(), List.of()));
            for (Inst.Phi phi : bb.phis()) {
                phi.incomings().removeIf(inc -> !validPreds.contains(inc.blockLabel()));
            }
        }
    }

    public static Set<String> reachableLabels(IrFunction fn) {
        if (fn.blocks().isEmpty()) return Set.of();
        Map<String, BasicBlock> byLabel = fn.blockMap();
        Set<String> visited = new LinkedHashSet<>();
        Deque<String> work = new ArrayDeque<>();
        String entry = fn.entryBlock().label();
        visited.add(entry);
        work.add(entry);
        while (!work.isEmpty()) {
            String cur = work.poll();
            BasicBlock bb = byLabel.get(cur);
            if (bb == null) continue;
            for (String succ : bb.successors()) {
                if (byLabel.containsKey(succ) && visited.add(succ)) {
                    work.add(succ);
                }
            }
        }
        return visited;
    }

    public static List<BasicBlock> reversePostOrder(IrFunction fn) {
        if (fn.blocks().isEmpty()) return List.of();
        Map<String, BasicBlock> byLabel = fn.blockMap();
        Set<String> visited = new LinkedHashSet<>();
        List<BasicBlock> post = new ArrayList<>();
        dfsPostOrder(fn.entryBlock(), byLabel, visited, post);
        Collections.reverse(post);
        return post;
    }

    private static void dfsPostOrder(BasicBlock start,
                                     Map<String, BasicBlock> byLabel,
                                     Set<String> visited,
                                     List<BasicBlock> post) {
        record Frame(BasicBlock block, List<String> succs, int index) {}
        Deque<Frame> stack = new ArrayDeque<>();
        visited.add(start.label());
        stack.push(new Frame(start, start.successors(), 0));
        while (!stack.isEmpty()) {
            Frame top = stack.pop();
            if (top.index() < top.succs().size()) {
                stack.push(new Frame(top.block(), top.succs(), top.index() + 1));
                String succLabel = top.succs().get(top.index());
                BasicBlock succ = byLabel.get(succLabel);
                if (succ != null && visited.add(succLabel)) {
                    stack.push(new Frame(succ, succ.successors(), 0));
                }
            } else {
                post.add(top.block());
            }
        }
    }

    public static Map<String, List<String>> predecessors(IrFunction fn) {
        Map<String, List<String>> preds = new LinkedHashMap<>();
        for (BasicBlock bb : fn.blocks()) {
            preds.put(bb.label(), new ArrayList<>());
        }
        for (BasicBlock bb : fn.blocks()) {
            for (String succ : bb.successors()) {
                List<String> list = preds.get(succ);
                if (list != null) list.add(bb.label());
            }
        }
        return preds;
    }

    public static final class DominatorTree {
        private final List<BasicBlock> rpo;
        private final Map<String, String> idom;
        private final Map<String, List<String>> treeChildren;
        private final Map<String, Set<String>> dominanceFrontier;
        private final Map<String, Integer> domIn;
        private final Map<String, Integer> domOut;

        private DominatorTree(List<BasicBlock> rpo,
                              Map<String, String> idom,
                              Map<String, List<String>> treeChildren,
                              Map<String, Set<String>> dominanceFrontier,
                              Map<String, Integer> domIn,
                              Map<String, Integer> domOut) {
            this.rpo = rpo;
            this.idom = idom;
            this.treeChildren = treeChildren;
            this.dominanceFrontier = dominanceFrontier;
            this.domIn = domIn;
            this.domOut = domOut;
        }

        public List<BasicBlock> rpo() { return rpo; }
        public String idom(String label) { return idom.get(label); }
        public List<String> children(String label) {
            return treeChildren.getOrDefault(label, List.of());
        }
        public Set<String> frontier(String label) {
            return dominanceFrontier.getOrDefault(label, Set.of());
        }

        public boolean dominates(String domLabel, String nodeLabel) {
            Integer inA = domIn.get(domLabel), outA = domOut.get(domLabel);
            Integer inB = domIn.get(nodeLabel);
            if (inA == null || outA == null || inB == null) return false;
            return inA <= inB && inB <= outA;
        }

        public boolean strictlyDominates(String domLabel, String nodeLabel) {
            return !domLabel.equals(nodeLabel) && dominates(domLabel, nodeLabel);
        }
    }

    public static DominatorTree computeDominators(IrFunction fn) {
        List<BasicBlock> rpo = reversePostOrder(fn);
        int n = rpo.size();
        Map<String, Integer> rpoIdx = new LinkedHashMap<>(n * 2);
        for (int i = 0; i < n; i++) {
            rpoIdx.put(rpo.get(i).label(), i);
        }
        Map<String, List<String>> preds = predecessors(fn);
        int[] idomArr = new int[n];
        for (int i = 0; i < n; i++) idomArr[i] = -1;
        if (n > 0) idomArr[0] = 0;

        boolean changed = true;
        while (changed) {
            changed = false;
            for (int i = 1; i < n; i++) {
                String b = rpo.get(i).label();
                int newIdom = -1;
                for (String p : preds.getOrDefault(b, List.of())) {
                    Integer pIdx = rpoIdx.get(p);
                    if (pIdx == null || idomArr[pIdx] == -1) continue;
                    newIdom = (newIdom == -1) ? pIdx : intersect(pIdx, newIdom, idomArr);
                }
                if (newIdom != -1 && idomArr[i] != newIdom) {
                    idomArr[i] = newIdom;
                    changed = true;
                }
            }
        }

        Map<String, String> idom = new LinkedHashMap<>();
        Map<String, List<String>> children = new LinkedHashMap<>();
        Map<String, Set<String>> frontier = new LinkedHashMap<>();
        for (BasicBlock bb : rpo) {
            children.put(bb.label(), new ArrayList<>());
            frontier.put(bb.label(), new LinkedHashSet<>());
        }
        for (int i = 0; i < n; i++) {
            String lbl = rpo.get(i).label();
            if (i == 0) {
                idom.put(lbl, null);
            } else {
                String parent = rpo.get(idomArr[i]).label();
                idom.put(lbl, parent);
                children.get(parent).add(lbl);
            }
        }

        for (int i = 0; i < n; i++) {
            String b = rpo.get(i).label();
            List<String> bPreds = preds.getOrDefault(b, List.of());
            if (bPreds.size() < 2) continue;
            String bIdom = idom.get(b);
            for (String p : bPreds) {
                if (!rpoIdx.containsKey(p)) continue;
                String runner = p;
                while (runner != null && !runner.equals(bIdom)) {
                    frontier.get(runner).add(b);
                    runner = idom.get(runner);
                }
            }
        }

        // Euler tour timestamps for O(1) dominance queries.
        Map<String, Integer> domIn = new LinkedHashMap<>();
        Map<String, Integer> domOut = new LinkedHashMap<>();
        if (n > 0) {
            int[] timer = {0};
            eulerDom(rpo.get(0).label(), children, domIn, domOut, timer);
        }

        return new DominatorTree(rpo, idom, children, frontier, domIn, domOut);
    }

    private static void eulerDom(String root,
                                 Map<String, List<String>> children,
                                 Map<String, Integer> domIn,
                                 Map<String, Integer> domOut,
                                 int[] timer) {
        record NodeFrame(String label, List<String> kids, int idx) {}
        Deque<NodeFrame> stack = new ArrayDeque<>();
        domIn.put(root, ++timer[0]);
        stack.push(new NodeFrame(root, children.getOrDefault(root, List.of()), 0));
        while (!stack.isEmpty()) {
            NodeFrame top = stack.pop();
            if (top.idx() < top.kids().size()) {
                stack.push(new NodeFrame(top.label(), top.kids(), top.idx() + 1));
                String child = top.kids().get(top.idx());
                domIn.put(child, ++timer[0]);
                stack.push(new NodeFrame(child, children.getOrDefault(child, List.of()), 0));
            } else {
                domOut.put(top.label(), ++timer[0]);
            }
        }
    }

    private static int intersect(int f1, int f2, int[] idom) {
        while (f1 != f2) {
            while (f1 > f2) f1 = idom[f1];
            while (f2 > f1) f2 = idom[f2];
        }
        return f1;
    }
}
