package impl.ir;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.StringJoiner;

public final class IrModule {
    public record StructDef(String name, List<IrType> fields) {
        public StructDef {
            Objects.requireNonNull(name);
            fields = List.copyOf(fields);
        }
    }

    public record GlobalVar(Operand.Global symbol, IrType valueType) {
        public GlobalVar {
            Objects.requireNonNull(symbol);
            Objects.requireNonNull(valueType);
        }
    }

    private final List<String> declarations = new ArrayList<>();
    private final List<StructDef> structs = new ArrayList<>();
    private final List<GlobalVar> globals = new ArrayList<>();
    private final List<IrFunction> functions = new ArrayList<>();

    public List<String> declarations() { return declarations; }
    public List<StructDef> structs() { return structs; }
    public List<GlobalVar> globals() { return globals; }
    public List<IrFunction> functions() { return functions; }

    public void addDeclaration(String declLine) {
        declarations.add(Objects.requireNonNull(declLine));
    }

    public void addStruct(String name, List<IrType> fields) {
        structs.add(new StructDef(name, fields));
    }

    public void addGlobal(Operand.Global symbol, IrType valueType) {
        globals.add(new GlobalVar(symbol, valueType));
    }

    public void addFunction(IrFunction fn) {
        functions.add(Objects.requireNonNull(fn));
    }

    public Map<String, StructDef> structMap() {
        Map<String, StructDef> map = new LinkedHashMap<>();
        for (StructDef s : structs) map.put(s.name(), s);
        return map;
    }

    public Map<String, IrFunction> functionMap() {
        Map<String, IrFunction> map = new LinkedHashMap<>();
        for (IrFunction fn : functions) map.put(fn.name(), fn);
        return map;
    }

    public String render() {
        StringBuilder sb = new StringBuilder();
        var declared = new HashSet<String>();
        for (String decl : declarations) {
            sb.append(decl).append('\n');
            int name = decl.indexOf('@'), args = decl.indexOf('(', name);
            if (name >= 0 && args > name) declared.add(decl.substring(name, args).trim());
        }
        for (IrFunction fn : functions()) {
            for (BasicBlock block : fn.blocks()) {
                for (Inst inst : block.instructions()) {
                    if (!(inst instanceof Inst.Call call) || !call.isPureIntrinsic()
                            || !declared.add(call.callee())) continue;
                    StringJoiner args = new StringJoiner(", ");
                    for (Operand arg : call.args()) args.add(arg.type().llvm());
                    sb.append("declare ").append(call.returnType().llvm()).append(' ')
                      .append(call.callee()).append('(').append(args).append(")\n");
                }
            }
        }
        for (StructDef s : structs) {
            StringJoiner fields = new StringJoiner(", ");
            for (IrType f : s.fields()) fields.add(f.llvm());
            sb.append("%struct.").append(s.name()).append(" = type { ").append(fields).append(" }\n");
        }
        for (GlobalVar g : globals) {
            sb.append(g.symbol().llvm()).append(" = internal global ")
              .append(g.valueType().llvm()).append(" zeroinitializer\n");
        }
        for (IrFunction fn : functions) {
            sb.append(fn.render());
        }
        return sb.toString();
    }
}
