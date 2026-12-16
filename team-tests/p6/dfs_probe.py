"""Same search tree, different input formulations. All indices valid for n<=16."""
from bench import run, cpu, build
from cases import cases
import bench, statistics
from pathlib import Path
bench.versions=['e56bd8f']
source=cases['queens'][1]
cond='!col[j] && !diag[r+j] && !anti[r-j+n]'
forms={'short':cond,'reverse':'!anti[r-j+n] && !diag[r+j] && !col[j]',
       'eager':'(!col[j])+(!diag[r+j])+(!anti[r-j+n])==3',
       'sum01':'col[j]+diag[r+j]+anti[r-j+n]==0',
       'pair':'col[j]+diag[r+j]==0 && !anti[r-j+n]'}
exes={}
for tag,expr in forms.items():
    exe=build('q_'+tag,source.replace(cond,expr))
    if tag=='short':exes['ref']=exe['C']
    exes[tag]=exe['e56bd8f']
print('n',*exes,flush=True)
for n,expected in [(8,92),(11,2680),(12,14200),(13,73712)]:
    tt={key:[] for key in exes}
    for i in range(7):
        for name in (list(exes) if i%2==0 else list(exes)[::-1]):
            t=cpu()
            answer=run(exes[name],data=f'{n} 41\n'.encode())
            tt[name].append(cpu()-t)
            assert int(answer)==expected
    print(n,*(round(statistics.median(t[1:]),3) for t in tt.values()),flush=True)
counts=source.replace('int col[32];','int calls; int tested; int passed1; int passed2; int col[32];')
counts=counts.replace('if(r==n)', 'calls=calls+1; if(r==n)').replace('if('+cond+')','tested=tested+1; if(!col[j]) {passed1=passed1+1; if(!diag[r+j]) {passed2=passed2+1;}} if('+cond+')').replace('write(x);','write(x); write(calls); write(tested); write(passed1); write(passed2);')
inst=build('q_count',counts)
data=b'13 41\n'
assert run(inst['C'],data=data)==run(inst['e56bd8f'],data=data)
print('solutions calls attempts past1 past2',*run(inst['C'],data=data).decode().split())
