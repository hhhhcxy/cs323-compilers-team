package impl.opt.scalar;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;

import java.util.HashMap;
import java.util.Map;

final class InterprocConstProp {
    private static final String ENTRY = "@main0";

    private static final class Arguments {
        private final IrFunction function;
        private final Operand[] constants;
        private final boolean[] varying;
        private final boolean[] seenExternal;

        Arguments(IrFunction function) {
            this.function = function;
            constants = new Operand[function.parameters().size()];
            varying = new boolean[constants.length];
            seenExternal = new boolean[constants.length];
        }

        void observe(IrFunction caller, Inst.Call call) {
            for (int i = 0; i < constants.length; i++) {
                Operand.Local param = function.parameters().get(i);
                if (varying[i]) continue;
                Operand arg = call.args().get(i);
                if (caller == function && param.equals(arg)) continue;
                boolean compatible = arg instanceof Operand.IntConst && param.type().equals(arg.type())
                        || param.type() instanceof IrType.Ptr && arg instanceof Operand.Global;
                if (compatible && (constants[i] == null || constants[i].equals(arg))) {
                    constants[i] = arg;
                    seenExternal[i] |= caller != function;
                } else {
                    varying[i] = true;
                }
            }
        }

        void rewrite() {
            Map<Operand, Operand> replacements = new HashMap<>();
            for (int i = 0; i < constants.length; i++) {
                if (!varying[i] && seenExternal[i]) {
                    replacements.put(function.parameters().get(i), constants[i]);
                }
            }
            replaceUses(function, replacements);
        }
    }

    private static final class GlobalInit {
        private boolean loadedBeforeStore;
        private Inst.Store store;

        Operand constant() {
            return store == null ? Operand.i32(0) : store.value();
        }
    }

    private InterprocConstProp() {}

    static void run(IrModule module) {
        Map<String, Arguments> arguments = new HashMap<>();
        for (IrFunction fn : module.functions()) {
            if (!fn.name().equals(ENTRY) && !fn.parameters().isEmpty() && !fn.blocks().isEmpty()) {
                arguments.put(fn.name(), new Arguments(fn));
            }
        }
        boolean entryCalled = false;
        for (IrFunction fn : module.functions()) {
            for (BasicBlock block : fn.blocks()) {
                for (Inst inst : block.instructions()) {
                    if (!(inst instanceof Inst.Call call)) continue;
                    entryCalled |= call.callee().equals(ENTRY);
                    Arguments args = arguments.get(call.callee());
                    if (args != null) args.observe(fn, call);
                }
            }
        }
        arguments.values().forEach(Arguments::rewrite);
        propagateGlobals(module, entryCalled);
    }

    private static void propagateGlobals(IrModule module, boolean entryCalled) {
        Map<Operand, GlobalInit> globals = new HashMap<>();
        for (IrModule.GlobalVar global : module.globals()) {
            if (global.valueType() instanceof IrType.I32) globals.put(global.symbol(), new GlobalInit());
        }
        if (globals.isEmpty()) return;

        for (IrFunction fn : module.functions()) {
            for (BasicBlock block : fn.blocks()) {
                boolean entry = fn.name().equals(ENTRY) && block == fn.entryBlock();
                boolean sawCall = false;
                for (Inst inst : block.instructions()) {
                    sawCall |= inst instanceof Inst.Call;
                    for (Operand use : inst.uses()) {
                        GlobalInit init = globals.get(use);
                        if (init == null) continue;
                        if (inst instanceof Inst.Load load && load.dest().type() instanceof IrType.I32) {
                            if (entry && init.store == null) init.loadedBeforeStore = true;
                        } else if (inst instanceof Inst.Store store && store.address().equals(use)
                                && store.value() instanceof Operand.IntConst constant
                                && constant.type() instanceof IrType.I32 && init.store == null
                                && entry && !entryCalled && !sawCall && !init.loadedBeforeStore) {
                            init.store = store;
                        } else {
                            globals.remove(use);
                        }
                    }
                }
            }
        }
        if (globals.isEmpty()) return;

        for (IrFunction fn : module.functions()) {
            Map<Operand, Operand> replacements = new HashMap<>();
            for (BasicBlock block : fn.blocks()) {
                block.instructions().removeIf(inst -> {
                    if (inst instanceof Inst.Load load) {
                        GlobalInit init = globals.get(load.address());
                        if (init != null) {
                            replacements.put(load.dest(), init.constant());
                            return true;
                        }
                    }
                    return inst instanceof Inst.Store store && globals.containsKey(store.address());
                });
            }
            replaceUses(fn, replacements);
        }
    }

    private static void replaceUses(IrFunction fn, Map<Operand, Operand> replacements) {
        if (replacements.isEmpty()) return;
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) inst.replaceUses(op -> replacements.getOrDefault(op, op));
        }
    }
}
