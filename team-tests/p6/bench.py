"""Build and time executables in the scratch directory created by compare.py."""
from pathlib import Path
import os, subprocess as sp, resource
from cases import cases

antlr=os.environ.get('ANTLR_JAR',str(Path.home()/'Labs/CS323-Compilers-2026F-Labs/libs/antlr-4.13.2-complete.jar'))
versions=os.environ.get('VERSIONS','e56bd8f current').split()
rounds=int(os.environ.get('ROUNDS','6'))
def run(*argv,data=None):
    return sp.run(argv, input=data, stdout=sp.PIPE,check=True,timeout=30).stdout
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return (r.ru_utime+r.ru_stime)*1000

def build(name,source):
    out=Path('results')/name
    out.mkdir(exist_ok=True,parents=True)
    src=out/'test.spl'
    src.write_text(source)
    c=out/'test.c'
    # SPL ^ is power. Use exactly the course runtime on the C side.
    ref=source
    for exponent in ('(i%6)','5','2'):
        ref=ref.replace('t^'+exponent,'__spl_pow(t,'+exponent+')')
    if '^' in ref: raise ValueError('unmapped SPL power')
    c.write_text('int read(void); int write(int); int __spl_pow(int,int);\n'+ref)
    runtime='e56bd8f/runtime/runtime.c'
    exe={'C':out/'ref'}
    run('clang-19','-O0',c,runtime,'-o',exe['C'])
    for v in versions:
        ir=out/(v+'.ll')
        ir.write_bytes(run('java','-Xmx128m','-Dp6.opt.mode=all','-cp',v+'/target/project.jar:'+antlr,'Main','--emit-ir',src))
        run('opt-19','-passes=verify','-disable-output',ir)
        exe[v]=out/v
        run('clang-19','-O0','-Wno-override-module',ir,runtime,'-o',exe[v])
    return exe
