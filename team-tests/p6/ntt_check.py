"""Independent integer oracle. Compare every coefficient, not only a checksum."""
from more import nttcode,cases
import bench
p,g=12289,11
assert all(p%i for i in range(2,112))
assert pow(g,p-1,p)==1 and all(pow(g,(p-1)//q,p)!=1 for q in (2,3))
import sys
bench.versions=['e56bd8f']+(sys.argv[1:] or ['current'])
print('prime, root, max product',p,g,(p-1)**2)
ops="""
int b[4096];
int main0(){
    int n=read(); int op=read(); int i=0;
    while(i<n){a[i]=read(); i=i+1;}
    transform(n,0);
    if(op==2){
        i=0; while(i<n){b[i]=a[i]; a[i]=read(); i=i+1;}
        transform(n,0);
        i=0; while(i<n){a[i]=a[i]*b[i]%12289; i=i+1;}
    }
    if(op!=0){transform(n,1);}
    i=0; while(i<n){write(a[i]); i=i+1;}
    return 0;
}
"""
for name in ['ntt','ntt_rem']:
    code=cases[name][1].split('int main0()')[0]+ops
    exes=bench.build('verify_'+name,code)
    count=0
    for n in [1,2,4,8,16,32,64,128,256,1024,4096]:
        for seed in (0,41,12288):
            a=[(seed+13*j*j+j*9)%p for j in range(n)]
            b=[(p-1-3*j+seed*7)%p for j in range(n)]
            tasks={1:a}
            if n<=256:
                w=pow(g,(p-1)//n,p)
                tasks[0]=[sum(a[j]*pow(w,j*k,p) for j in range(n))%p for k in range(n)]
                tasks[2]=[sum(a[j]*b[(k-j)%n] for j in range(n))%p for k in range(n)]
            else:
                # Independently test a sparse shifted impulse, even at the largest size.
                b=[0]*n; b[3]=p-1; b[n-5]=3
                tasks[2]=[(-a[(k-3)%n]+3*a[(k+5)%n])%p for k in range(n)]
            for op,expect in tasks.items():
                data=(' '.join(map(str,[n,op]+a+b))+'\n').encode()
                for v,exe in exes.items():
                    out=list(map(int,bench.run(exe,data=data).split()))
                    assert out==expect,(name,n,seed,op,v)
                count+=1
    print(name,count,'inputs passed for each executable',*exes)
