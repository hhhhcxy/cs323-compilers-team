package impl;

final class IrBuilder {
    private final StringBuilder text = new StringBuilder();
    private final StringBuilder entrySlots = new StringBuilder();
    private int entryOffset;
    private int serial;
    private String block;
    private boolean terminated;

    void moduleLine(String line) { text.append(line).append('\n'); }
    String freshLabel() { return "bb." + serial++; }
    String currentBlock() { return block; }
    boolean terminated() { return terminated; }

    void beginFunction(String header) {
        if (block != null) throw new IllegalStateException("Function still open");
        moduleLine(header + " {");
        serial = 0;
        startBlock("entry");
        entryOffset = text.length();
        entrySlots.setLength(0);
    }

    void startBlock(String label) {
        if (block != null && !terminated) throw new IllegalStateException("Missing terminator in " + block);
        block = label;
        terminated = false;
        moduleLine(label + ":");
    }

    void instruction(String line) {
        if (block == null || terminated) throw new IllegalStateException("No open block");
        moduleLine("  " + line);
    }

    // Only the allocation moves to entry. Initializers stay at the declaration.
    Address allocate(Type type) {
        if (block == null) throw new IllegalStateException("Allocation outside function");
        String name = "%slot." + serial++;
        entrySlots.append("  ").append(name).append(" = alloca ").append(type.llvm()).append('\n');
        return new Address(type, name);
    }

    String result(String operation) {
        String name = "%v." + serial++;
        instruction(name + " = " + operation);
        return name;
    }

    private void terminate(String line) {
        instruction(line);
        terminated = true;
    }
    void jump(String label) { terminate("br label %" + label); }
    void branch(String i1, String yes, String no) {
        terminate("br i1 " + i1 + ", label %" + yes + ", label %" + no);
    }
    void ret(Value value) { terminate("ret " + value.typed()); }
    void endFunction() {
        if (!terminated) throw new IllegalStateException("Missing return or branch");
        text.insert(entryOffset, entrySlots);
        moduleLine("}");
        block = null;
    }
    String render() { return text.toString(); }
}
