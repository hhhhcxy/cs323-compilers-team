package impl.ir;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

public final class BasicBlock {
    private String label;
    private final List<Inst> instructions = new ArrayList<>();

    public BasicBlock(String label) {
        this.label = Objects.requireNonNull(label, "label");
    }

    public String label() { return label; }
    public void setLabel(String label) { this.label = Objects.requireNonNull(label); }
    public List<Inst> instructions() { return instructions; }

    public void add(Inst inst) {
        if (isTerminated()) {
            throw new IllegalStateException("BasicBlock " + label + " already terminated");
        }
        instructions.add(Objects.requireNonNull(inst));
    }

    public void insertBeforeTerminator(Inst inst) {
        Objects.requireNonNull(inst);
        if (isTerminated()) {
            instructions.add(instructions.size() - 1, inst);
        } else {
            instructions.add(inst);
        }
    }

    public void addPhi(Inst.Phi phi) {
        int idx = 0;
        while (idx < instructions.size() && instructions.get(idx) instanceof Inst.Phi) {
            idx++;
        }
        instructions.add(idx, Objects.requireNonNull(phi));
    }

    public boolean isTerminated() {
        return !instructions.isEmpty() && instructions.get(instructions.size() - 1).isTerminator();
    }

    public Inst terminator() {
        if (!isTerminated()) return null;
        return instructions.get(instructions.size() - 1);
    }

    public void setTerminator(Inst newTerminator) {
        if (!newTerminator.isTerminator()) {
            throw new IllegalArgumentException("Expected terminator instruction: " + newTerminator);
        }
        if (isTerminated()) {
            instructions.set(instructions.size() - 1, newTerminator);
        } else {
            instructions.add(newTerminator);
        }
    }

    public List<String> successors() {
        Inst term = terminator();
        if (term instanceof Inst.Jump jmp) {
            return List.of(jmp.targetLabel());
        }
        if (term instanceof Inst.Branch br) {
            if (br.trueLabel().equals(br.falseLabel())) {
                return List.of(br.trueLabel());
            }
            return List.of(br.trueLabel(), br.falseLabel());
        }
        return List.of();
    }

    public List<Inst.Phi> phis() {
        List<Inst.Phi> result = new ArrayList<>();
        for (Inst inst : instructions) {
            if (inst instanceof Inst.Phi phi) result.add(phi);
            else break;
        }
        return result;
    }
}
