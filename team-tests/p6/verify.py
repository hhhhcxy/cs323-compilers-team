"""Verify a temporary compiler build with course fixtures and additional inputs."""
import sys
from pathlib import Path
import bench
from cases import cases
repo=Path(sys.argv[1]).resolve()
build_name=sys.argv[2] if len(sys.argv)>2 else 'current'
sys.path.insert(0,str(repo/'scripts'))
sys.dont_write_bytecode=True
from caseio import unpack,unpack_output

def fixture(name,srcin,srcout):
    src,inputs=unpack(srcin)
    answers=unpack_output(srcout)
    assert len(inputs)==len(answers)
    folder=Path('results')/name
    folder.mkdir(parents=True,exist_ok=True)
    spl=folder/'test.spl'
    spl.write_bytes(src)
    ir=folder/(build_name+'.ll')
    ir.write_bytes(bench.run('java','-Xmx128m','-Dp6.opt.mode=all','-cp',build_name+'/target/project.jar:'+bench.antlr,'Main','--emit-ir',spl))
    bench.run('opt-19','-passes=verify','-disable-output',ir)
    exe=folder/build_name
    bench.run('clang-19','-O0','-Wno-override-module',ir,build_name+'/runtime/runtime.c','-o',exe)
    for i,(data,want) in enumerate(zip(inputs,answers)):
        assert bench.run(exe,data=data)==want,(name,i)
    print(name,len(inputs),'pass')
for key in ['001','002','005']:
    def read(folder):
        return bench.run('git','-C',repo,'show',f'p5-final:testcases/project5/{folder}/{key}.{folder}')
    fixture('p5-'+key,read('in'),read('out'))
for name,stem1,stem2 in [('public','testcases/project6/in/001.in','testcases/project6/out/001.out'),
                         ('team','team-tests/optimization.in','team-tests/optimization.out')]:
    fixture(name,(repo/stem1).read_bytes(),(repo/stem2).read_bytes())
bench.versions=['e56bd8f',build_name]
for name in ('dot','bubble','points'):
    exe=bench.build('small-'+name,cases[name][1])
    checks=0
    for seed in (1,7,41,810):
        for n in (0,1,2,3,4,5,7,8,9,15,16,17,31,32,33,127):
            assert len({bench.run(v,data=f'{n} {seed}\n'.encode()) for v in exe.values()})==1,(name,n,seed)
            checks+=1
    print(name,checks,'pass')
