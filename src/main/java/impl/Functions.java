package impl;

import generated.Splc;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.StringJoiner;

final class Functions {
    private final Generation g;
    private final Map<String, Signature> signatures = new HashMap<>();

    Functions(Generation g) {
        this.g = g;
        signatures.put("read", new Signature(Type.Int.INSTANCE, List.of()));
        signatures.put("write", new Signature(Type.Int.INSTANCE, List.of(Type.Int.INSTANCE)));
    }

    Signature signature(String name) {
        return Objects.requireNonNull(signatures.get(name), "Unknown function " + name);
    }

    static String llvmSymbol(String name) {
        // Keep user functions distinct from symbols in the linked runtime.
        return switch (name) {
            case "main0", "read", "write" -> "@" + name;
            default -> "@spl." + name;
        };
    }

    void define(Splc.FunctionDefContext ctx) {
        // 从 SPL 函数定义节点读出函数名、返回类型和形参列表。
        String name = ctx.Identifier().getText();
        Type returnType = g.storage.type(ctx.type());
        var parameterList = ctx.parameterList();
        // 有形参是返回形参节点列表，无形参时返回空列表
        List<Splc.ParameterContext> parameters = parameterList == null
                ? List.of() : parameterList.parameter();
        List<Type> parameterTypes = new ArrayList<>(parameters.size());
        // 按声明顺序组装 LLVM 函数头的形参，并用 %arg.N 为传入值命名。
        StringJoiner headerParameters = new StringJoiner(", ");
        for (int i = 0; i < parameters.size(); i++) {
            // 获取形参列表里第i个形参的类型
            Type type = g.storage.declaredType(parameters.get(i).variableDecl());
            // SPL 签名保留数组维度，LLVM 用 ptr 传递数组地址。
            parameterTypes.add(type);
            String llvmType = type instanceof Type.Array ? "ptr" : type.llvm();
            headerParameters.add(llvmType + " %arg." + i);
        }

        // 先登记签名，生成函数体时的递归调用就能查到当前函数。
        signatures.put(name, new Signature(returnType, parameterTypes));
        // beginFunction 写出 define 函数头，再用 startBlock("entry") 开启入口基本块。
        g.ir.beginFunction("define " + returnType.llvm() + " " + llvmSymbol(name)
                + "(" + headerParameters + ")");

        // 形参和函数体最外层的局部变量共用同一作用域
        // 在作用域栈上开一层
        g.storage.enter();
        for (int i = 0; i < parameters.size(); i++) {
            String parameterName = parameters.get(i).variableDecl().Identifier().getText();
            // 将每个形参与%arg.N绑定，并处理是否开槽/绑定ptr
            g.storage.bindParameter(parameterName, parameterTypes.get(i), "%arg." + i);
        }
        // 取出SPL函数体的语法树节点，按源码顺序翻译其中的语句。
        emitStatements(ctx.block());
        g.storage.leave();

        if (!g.ir.terminated()) {
            // 到达函数末尾补一条 ret，返回声明类型的零值。若中间return则不会到这
            g.ir.ret(new Value(returnType, "zeroinitializer"));
        }
        // 把暂存的 alloca 插入 entry 开头，再写出函数结束的右花括号。
        g.ir.endFunction();
    }

    private void emitScopedBlock(Splc.BlockContext block) {
        g.storage.enter();
        emitStatements(block);
        g.storage.leave();
    }

    private void emitStatements(Splc.BlockContext block) {
        for (var statement : block.statement()) {
            // 当前路径已终结时，跳过后续不可达语句。
            if (g.ir.terminated()) break;
            if (statement.localVarDef() != null) {
                // 局部变量声明分配栈槽、绑定名字，并在有初值时生成初始化。
                g.storage.local(statement.localVarDef());
            } else if (statement.expressionStatement() != null) {
                // 生成赋值、函数调用等表达式的指令，语句本身丢弃所得的值。
                g.expressions.emitValue(statement.expressionStatement().expression());
            } else if (statement.returnStatement() != null) {
                // 先生成返回表达式的值，再用 ret 终结当前基本块。
                g.ir.ret(g.expressions.emitValue(statement.returnStatement().expression()));
            } else if (statement.block() != null) {
                // 遇到内层 { ... } 就开启子作用域，递归处理里面的语句。
                emitScopedBlock(statement.block());
            } else if (statement.ifStatement() != null) {
                // 生成 if/else 的条件跳转，根据分支是否终结决定是否汇合。
                emitIf(statement.ifStatement());
            } else if (statement.whileStatement() != null) {
                // 生成条件块、循环体和退出块，循环体正常结束时跳回条件入口。
                emitWhile(statement.whileStatement());
            } else {
                // 报告生成器遇到的未知语句节点。
                throw new IllegalStateException("Unexpected SPL statement: " + statement.getText());
            }
        }
    }

    private void emitIf(Splc.IfStatementContext statement) {
        // 取出判断条件
        String condition = g.expressions.emitTruth(statement.expression());
        String thenLabel = g.ir.freshLabel();
        String mergeLabel = g.ir.freshLabel();
        boolean hasElse = statement.ELSE() != null;
        String elseLabel = hasElse ? g.ir.freshLabel() : mergeLabel;
        g.ir.branch(condition, thenLabel, elseLabel);

        // Without an else, the false edge goes directly to the merge block.
        boolean reachesMerge = !hasElse;
        g.ir.startBlock(thenLabel);
        emitScopedBlock(statement.block(0));
        if (!g.ir.terminated()) {
            g.ir.jump(mergeLabel);
            reachesMerge = true;
        }

        if (hasElse) {
            g.ir.startBlock(elseLabel);
            emitScopedBlock(statement.block(1));
            if (!g.ir.terminated()) {
                g.ir.jump(mergeLabel);
                reachesMerge = true;
            }
        }

        // 两支都返回时保留终结状态，外层据此跳过后续语句。
        if (reachesMerge) g.ir.startBlock(mergeLabel);
    }

    private void emitWhile(Splc.WhileStatementContext statement) {
        String conditionLabel = g.ir.freshLabel();
        String bodyLabel = g.ir.freshLabel();
        String exitLabel = g.ir.freshLabel();

        g.ir.jump(conditionLabel);
        g.ir.startBlock(conditionLabel);
        String condition = g.expressions.emitTruth(statement.expression());
        // 短路求值可能切换基本块，分支从求值结束的块发出。
        g.ir.branch(condition, bodyLabel, exitLabel);

        g.ir.startBlock(bodyLabel);
        emitScopedBlock(statement.block());
        // 循环体正常结束才跳回条件入口，重新求值。
        if (!g.ir.terminated()) g.ir.jump(conditionLabel);

        g.ir.startBlock(exitLabel);
    }
}
