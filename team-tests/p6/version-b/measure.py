"""Repeat Version B differential and timing checks from the repository root."""
import argparse
import csv
import json
import os
import random
import statistics
import subprocess
import sys
import tempfile
import zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
import bench
from compare import snapshot
from mixed import cases

# Each Single build enables only the named option over A.
PROBES = {
    "argcol": (300, "COLUMN_DUAL"), "carry": (300, "TRANSPOSE"),
    "paired": (300, "COLUMN_MULTI"), "offset": (300, "COLUMN_OFFSET"),
    "plain": (320, "COLUMN_TAIL"), "argpoint": (2400, "ARGMIN"),
    "reverse": (4500, "REVERSE_SCAN"), "exchange": (4500, "FIXED_SWAP"),
    "eachmod": (320, "COLUMN_TAIL"), "tri": (300, "TRANSPOSE"),
    "cross": (300, "TRANSPOSE"), "masks": (300, "TRANSPOSE"),
    "linear": (300, "TRANSPOSE"), "bias": (300, "TRANSPOSE"),
}
OFF = {"P6_" + key: "0" for _, key in PROBES.values()}
SEEDS = (41, 67)


def build(item):
    name, n, src, option = item
    p = Path("results") / name
    p.mkdir(parents=True)
    (p / "test.spl").write_text(src)
    ref = src
    for power in ("(i%6)", "5", "2"):
        ref = ref.replace("t^" + power, "__spl_pow(t," + power + ")")
    if "^" in ref:
        raise ValueError(name)
    (p / "test.c").write_text("int read(void); int write(int); int __spl_pow(int,int);\n" + ref)
    runtime = ROOT / "runtime/runtime.c"
    bench.run("clang-19", "-O0", "-fwrapv", p/"test.c", runtime, "-o", p/"C")
    versions = ["C", "R7", "A", "B"]
    if option:
        versions.append("Single")
    for label in versions[1:] + ["Off"]:
        home = Path(label) if label in ("A", "R7") else ROOT
        env = os.environ.copy()
        if label in ("Off", "Single"):
            env.update(OFF)
        if label == "Single":
            env["P6_" + option] = "1"
        ir = subprocess.check_output([
            "java", "-XX:-UsePerfData", "-Xmx128m", "-cp", str(home/"target/project.jar") + ":" + bench.antlr,
            "Main", "--emit-ir", p/"test.spl"], env=env, timeout=30)
        path = p/(label + ".ll")
        path.write_bytes(ir)
        if label == "Off":
            if ir != (p/"A.ll").read_bytes():
                raise ValueError((name, "all disabled differs from A"))
            continue
        bench.run("opt-19", "-passes=verify", "-disable-output", path)
        bench.run("clang-19", "-O0", "-Wno-override-module", path, runtime, "-o", p/label)
    for seed in SEEDS:
        data = f"{n} {seed}\n".encode()
        if len({bench.run(p/v, data=data) for v in versions}) != 1:
            raise ValueError((name, seed))
    changed = (p/"B.ll").read_bytes() != (p/"A.ll").read_bytes()
    print(name, "changed" if changed else "same", flush=True)
    return (name, n, option, versions) if option or changed else None


def measure(job, writer):
    name, n, option, versions = job
    p = Path("results") / name
    rng = random.Random(31)
    for seed in SEEDS:
        data = f"{n} {seed}\n".encode()
        expected = bench.run(p/"C", data=data)
        order = versions.copy()
        times = {v: [] for v in order}
        for i in range(7):
            if i % 2:
                order.reverse()
            else:
                rng.shuffle(order)
            for v in order:
                start = bench.cpu()
                got = bench.run(p/v, data=data)
                times[v].append(bench.cpu() - start)
                if got != expected:
                    raise ValueError((name, seed, v))
        (p/f"{seed}.json").write_text(json.dumps(times))
        med = {v: statistics.median(t) for v, t in times.items()}
        saved = round(100 * (1 - med["B"] / med["A"]), 2)
        writer.writerow([name, n, seed, option, *[round(med[v], 3) for v in versions], *([] if option else [""]), saved])
        print(name, seed, saved, "% saved", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", action="store_true", help="also verify the 70 mixed programs and time changed IR")
    parser.add_argument("--stress", action="store_true", help="run only presorted and short-tail probes")
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    args = parser.parse_args()
    for key in OFF:
        os.environ.pop(key, None)
    tmp = Path(tempfile.mkdtemp(prefix="p6-version-b-"))
    print(tmp, flush=True)
    os.chdir(tmp)
    for label, revision in [("R7", "af33cfb"), ("A", "600e7dd")]:
        snapshot(tmp/label, revision)
        if label == "A":
            bench.run("python3", ROOT/"scripts/install_submission.py", HERE/"version-a.zip", tmp/label)
        bench.run("make", "-s", "-C", label, "build", "ANTLR_JAR=" + bench.antlr)
    with zipfile.ZipFile(HERE/"B01-options.zip") as z:
        jobs = [(key, n, z.read(f"res/{key}/orig.spl").decode(), opt) for key, (n, opt) in PROBES.items()]
        if args.stress:
            jobs = [(key + "_sorted", n, src.replace("a[i]=x;", "a[i]=i;"), opt)
                    for key, n, src, opt in jobs if key in ("reverse", "exchange")]
            plain = z.read("res/plain/orig.spl").decode()
            # Repeat a shallow reduction so initialization and startup are
            # not the only costs measured when comparing short tails.
            short = plain.replace("i=0;while(i<n){", "int reps=0;i=0;while(reps<20000){").replace(
                "\n   i=i+1;", "\n   reps=reps+1;")
            assert "reps=reps+1" in short
            jobs.extend((f"tail_{n}", n, short, "COLUMN_TAIL") for n in (21, 22, 31, 32, 33, 38))
    if args.suite:
        jobs.extend(("suite_" + key, n, src, None) for key, (n, src) in cases.items())
    with ThreadPoolExecutor(3) as pool:
        timed = list(pool.map(build, jobs))
    print("verified", len(jobs), "programs", flush=True)
    os.sched_setaffinity(0, {args.cpu})
    with open("medians.csv", "w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow("case n seed option C_ms R7_ms A_ms B_ms Single_ms B_saved_vs_A_pct".split())
        for job in timed:
            if job:
                measure(job, writer)
                out.flush()
