"""Build isolated P6 snapshots, compare outputs before timing, keep results in /tmp."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
BASE = 'e56bd8f8d36104912a8ced431af934e200434914'
LEAN = '7b215f9609b1a3c5b6cc0b7e884719df956b9758'
SMOKE = 'dot points bubble state_field matpow queens cond_branch stencil'.split()
sys.dont_write_bytecode = True


def run(*args, **kw):
    subprocess.run(args, check=True, **kw)


def snapshot(dest, rev):
    dest.mkdir()
    with tempfile.TemporaryFile() as archive:
        run('git', '-C', REPO, 'archive', rev, 'src', 'Makefile', 'runtime',
            'Splc.g4', 'SplLexer.g4', stdout=archive)
        archive.seek(0)
        run('tar', '-xf', '-', cwd=dest, stdin=archive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', nargs='*', help='case IDs, default is a small smoke suite')
    parser.add_argument('--all', action='store_true', help='compare all 70 programs and input variants')
    parser.add_argument('--list', action='store_true')
    parser.add_argument('--verify', action='store_true', help='run course fixtures, edge cases and NTT oracle instead')
    parser.add_argument('--aggressive', action='store_true', help='also build and test the archived trial6 snapshot')
    parser.add_argument('--removal', action='store_true', help='include lean before removal and default to three targeted checks')
    parser.add_argument('--rounds', type=int, default=6)
    parser.add_argument('--seed', type=int, default=41, help='second SPL input, in 0..1000')
    parser.add_argument('--cpu', type=int, help='optional Linux CPU affinity')
    args = parser.parse_args()
    if args.rounds < 1 or not 0 <= args.seed <= 1000:
        parser.error('need positive rounds and seed in 0..1000')
    if (args.all and args.cases) or (args.verify and (args.cases or args.all)):
        parser.error('choose --verify, --all or case names')
    versions = ['e56bd8f']
    if args.removal:
        versions.append('7b215f9')
    versions.append('current')
    if args.aggressive:
        versions.append('trial6')
    os.environ.update(VERSIONS=' '.join(versions), ROUNDS=str(args.rounds), SEED=str(args.seed),
                      RAW='timings.jsonl', PYTHONDONTWRITEBYTECODE='1')
    if not os.getenv('ANTLR_JAR'):
        jars = [Path('/usr/local/share/antlr/antlr.jar'),
                Path.home()/'Labs/CS323-Compilers-2026F-Labs/libs/antlr-4.13.2-complete.jar']
        os.environ['ANTLR_JAR'] = str(next((p for p in jars if p.is_file()), jars[-1]))
    from mixed import cases
    from suite import suite
    default_names = SMOKE
    if args.removal and not args.all:
        cases['public_sample'] = (1000000, (REPO/'examples/sample.spl').read_text())
        for name in ('dot_store', 'column_acc'):
            cases[name] = (300, (HERE/'evidence/removal'/f'{name}.spl').read_text())
        default_names = ['public_sample', 'dot_store', 'column_acc']
    if args.list:
        print(*cases, sep='\n')
        return
    names = list(cases) if args.all else args.cases or default_names
    unknown = set(names) - cases.keys()
    if unknown:
        parser.error('unknown cases: ' + ', '.join(sorted(unknown)))
    if not Path(os.environ['ANTLR_JAR']).is_file():
        parser.error('set ANTLR_JAR to the ANTLR complete jar')
    if sys.flags.optimize:
        parser.error('do not use python -O; correctness checks use assert')
    if args.cpu is not None:
        if args.cpu not in os.sched_getaffinity(0):
            parser.error('CPU not available in current affinity set')
        os.sched_setaffinity(0, {args.cpu})
    work = Path(tempfile.mkdtemp(prefix='cs323-p6-', dir='/tmp'))
    print('Results:', work, flush=True)
    os.chdir(work)
    for version in versions:
        dest = work/version
        if version == 'current':
            dest.mkdir()
            for part in ('src', 'runtime'):
                shutil.copytree(REPO/part, dest/part)
            for part in ('Makefile', 'Splc.g4', 'SplLexer.g4'):
                shutil.copy2(REPO/part, dest/part)
        else:
            snapshot(dest, LEAN if version == '7b215f9' else BASE)
            if version == 'trial6':
                run('git', 'apply', HERE/'reference/trial6.diff', cwd=dest)
        run('make', '-s', 'build', cwd=dest)
    if args.verify:
        for version in versions[1:]:
            run(sys.executable, HERE/'verify.py', REPO, version)
        for file in ('edge.py', 'ntt_check.py'):
            run(sys.executable, HERE/file, *versions[1:])
    else:
        suite(names)


if __name__ == '__main__':
    main()
