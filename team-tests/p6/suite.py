"""Measure two or more compiler builds. Run in a prepared scratch directory."""
import bench,sys,statistics as stats,json,os
from pathlib import Path
from more import cases,algorithms
def test(name,versions,rounds,seed=41):
    bench.versions=versions
    n,src=cases[name]
    exe=bench.build(name,src)
    data=f'{n} {seed}\n'.encode()
    times={v:[] for v in exe}
    want=bench.run(exe['C'],data=data)
    for v in versions:
        if bench.run(exe[v],data=data)!=want: raise ValueError((name,v,'warmup mismatch'))
    order=list(exe)
    for i in range(rounds):
        if i%2==0: order=order[1:]+order[:1]
        for v in (order if i%2==0 else order[::-1]):
            start=bench.cpu()
            actual=bench.run(exe[v],data=data)
            times[v].append(bench.cpu()-start)
            if actual!=want: raise ValueError((name,v,'mismatch'))
    med={v:stats.median(values) for v,values in times.items()}
    changed=[v for v in versions[1:] if exe[v].with_suffix('.ll').read_bytes()!=exe[versions[0]].with_suffix('.ll').read_bytes()]
    print(name,*(f'{m:.3f}' for m in med.values()),*(f"{med['C']/med[v]:.3f}" for v in versions),','.join(changed) or '-',flush=True)
    return dict(size=n,seed=seed,answer=want.decode().strip(),time_ms=times,ir_changed=changed)
def suite(names):
    versions=bench.versions
    print('case C_ms',*(v+'_ms' for v in versions),*(v+'_speedup' for v in versions),'changed',flush=True)
    failures=[]
    raw=Path(os.getenv('RAW','timings.jsonl'))
    with raw.open('w') as fp:
        for name in names:
            try:
                result=test(name,versions,bench.rounds,int(os.getenv('SEED','41')))
                print(json.dumps({'case':name,**result}),file=fp,flush=True)
            except Exception as err:
                print('FAIL',name,str(err),flush=True)
                failures.append(name)
    if failures: raise RuntimeError(failures)
if __name__=='__main__':suite(sys.argv[1:] or algorithms)
