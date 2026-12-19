package impl.opt.loop;

/** Local ablation switches. OJ uses these defaults without any environment setup. */
final class LoopOptions {
    private LoopOptions() {}

    private static boolean enabled(String key) {
        return !"0".equals(System.getenv("P6_" + key));
    }

    static final boolean DUAL = enabled("COLUMN_DUAL");
    static final boolean TRANSPOSE = enabled("TRANSPOSE");
    static final boolean MULTI = enabled("COLUMN_MULTI");
    static final boolean OFFSET = enabled("COLUMN_OFFSET");
    static final boolean TAIL = enabled("COLUMN_TAIL");
    static final boolean ARGMIN = enabled("ARGMIN");
    static final boolean REVERSE = enabled("REVERSE_SCAN");
    static final boolean FIXED = enabled("FIXED_SWAP");
}
