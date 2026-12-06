package impl;

final class IrBuilder {
    private final StringBuilder text = new StringBuilder();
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
        moduleLine("}");
        block = null;
    }
    String render() { return text.toString(); }
}
