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
        String name = ctx.Identifier().getText();
        Type returnType = g.storage.type(ctx.type());
        var parameterList = ctx.parameterList();
        List<Splc.ParameterContext> parameters = parameterList == null
                ? List.of() : parameterList.parameter();
        List<Type> parameterTypes = new ArrayList<>(parameters.size());
        StringJoiner headerParameters = new StringJoiner(", ");
        for (int i = 0; i < parameters.size(); i++) {
            Type type = g.storage.declaredType(parameters.get(i).variableDecl());
            // SPL 签名保留数组维度，LLVM 用 ptr 传递数组地址。
            parameterTypes.add(type);
            String llvmType = type instanceof Type.Array ? "ptr" : type.llvm();
            headerParameters.add(llvmType + " %arg." + i);
        }

        // A recursive call needs the signature while this body is still being emitted.
        signatures.put(name, new Signature(returnType, parameterTypes));
        g.ir.beginFunction("define " + returnType.llvm() + " " + llvmSymbol(name)
                + "(" + headerParameters + ")");

        // Parameters and the outermost body share a scope.
        g.storage.enter();
        for (int i = 0; i < parameters.size(); i++) {
            String parameterName = parameters.get(i).variableDecl().Identifier().getText();
            // 整数和结构体各有本地副本，数组形参指向调用方的存储。
            g.storage.bindParameter(parameterName, parameterTypes.get(i), "%arg." + i);
        }
        emitStatements(ctx.block());
        g.storage.leave();

        if (!g.ir.terminated()) {
            // Falling through returns a zero value of the declared type.
            g.ir.ret(new Value(returnType, "zeroinitializer"));
        }
        g.ir.endFunction();
    }

    private void emitScopedBlock(Splc.BlockContext block) {
        g.storage.enter();
        emitStatements(block);
        g.storage.leave();
    }

    private void emitStatements(Splc.BlockContext block) {
        for (var statement : block.statement()) {
            if (g.ir.terminated()) break;
            if (statement.localVarDef() != null) {
                g.storage.local(statement.localVarDef());
            } else if (statement.expressionStatement() != null) {
                g.expressions.emitValue(statement.expressionStatement().expression());
            } else if (statement.returnStatement() != null) {
                g.ir.ret(g.expressions.emitValue(statement.returnStatement().expression()));
            } else if (statement.block() != null) {
                emitScopedBlock(statement.block());
            } else if (statement.ifStatement() != null) {
                emitIf(statement.ifStatement());
            } else if (statement.whileStatement() != null) {
                emitWhile(statement.whileStatement());
            } else {
                throw new IllegalStateException("Unexpected SPL statement: " + statement.getText());
            }
        }
    }

    private void emitIf(Splc.IfStatementContext statement) {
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
