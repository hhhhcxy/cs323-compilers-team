"""Differential probes for the new loop paths. Run from a scratch directory.
Usage: ANTLR_JAR=... python3 path/to/r7_edges.py candidate-build-dir
"""
import concurrent.futures, os, random, subprocess, sys
from pathlib import Path
root = Path(sys.argv[1]).resolve()
rng = random.Random(323)
sizes = [0,1,2,7,15,16,17,18,30,31,32,33,34,47,48,49,63,64,65,79,80,81,95,96]
limits = [-2147483648,2147483647,-1,0,0,1,-17,17]
def arrays():
    for n in sizes:
        for values in ([0]*n, list(range(n)), list(range(n,0,-1)),
                       rng.choices(limits,k=n), [rng.randrange(-2**31,2**31) for _ in range(n)]):
            yield [n, *values]
def data():
    for n in sizes:
        for k in [0,1,2,17,33,70]:
            yield [n,k,rng.randrange(-999,1000)]
def check(task):
    label, src, inputs, marker = task
    d = Path("r7-edges")/label
    d.mkdir(parents=True,exist_ok=True)
    def run(*argv, **kw):
        return subprocess.run(argv,check=True,stdout=subprocess.PIPE,timeout=30,**kw).stdout
    (d/"test.c").write_text("int read(void); int write(int);\n"+src)
    (d/"test.spl").write_text(src)
    run("clang-19","-O0","-fwrapv",d/"test.c",root/"runtime/runtime.c","-o",d/"ref")
    for isa in ["avx512","avx2"]:
        ll = d/(isa+".ll")
        ir = run("java","-Xmx128m","-Dp6.vec.isa="+isa,"-cp",str(root/"target/project.jar")+":"+os.environ["ANTLR_JAR"],
                 "Main","--emit-ir",d/"test.spl")
        ll.write_bytes(ir)
        run("opt-19","-passes=verify","-disable-output",ll)
        run("clang-19","-O0","-Wno-override-module",ll,root/"runtime/runtime.c","-o",d/isa)
        if marker and (marker.lstrip("!").encode() in ir) == marker.startswith("!"):
            raise ValueError((label,"unexpected path",marker))
    count = 0
    for row in inputs:
        raw = (" ".join(map(str,row))+"\n").encode()
        want = run(d/"ref",input=raw)
        got = run(d/"avx2",input=raw)
        if got != want: raise ValueError((label,row,got,want))
        count += 1
    print(label,count,flush=True)
    return count

arr = """int a[96];
int main0(){int n=read(); int i=0; while(i<n){a[i]=read();i=i+1;}
BODY
i=0;while(i<n){write(a[i]);i=i+1;} return 0;}"""
tasks=[]
for op in [">","<="]:
    for plus in [False,True]:
        left,right,start,end = ("j","j+1","0","n-1") if plus else ("j-1","j","1","n")
        src=f"""int j={start};while(j<{end}){{
            if(a[{left}]{op}a[{right}]){{int t=a[{left}];a[{left}]=a[{right}];a[{right}]=t;}}
            j=j+1;}}"""
        tasks.append(("pair"+str(len(tasks)),arr.replace("BODY",src),arrays(),"prefixScan"))
for op in [">","<=",">=","!="]:
    src=f"""i=1;while(i<n){{int key=a[i]; int j=i;
        while(j>0 && a[j-1]{op}key){{a[j]=a[j-1];j=j-1;}}
        a[j]=key;i=i+1;}}"""
    tasks.append(("copy"+str(len(tasks)),arr.replace("BODY",src),arrays(),"!shiftScan"))
src="""int j=1;while(j<n){if(a[j-1]>a[j]){int t=a[j-1];a[j-1]=a[j];a[j]=t;}
a[j]=a[j]+1;j=j+1;}"""
tasks.append(("extraWrite",arr.replace("BODY",src),arrays(),"!prefixScan"))
src="""int j=n-1;while(j>0 && a[j-1]>0){a[j]=a[j-1]+1;j=j-1;}"""
tasks.append(("extraAdd",arr.replace("BODY",src),arrays(),"!shiftScan"))

columns="""int b[72][96]; int a[72]; int out[96];
int main0(){int n=read();int m=read();int x=read(); int i=0;
while(i<m){a[i]=i-13; int c=0;while(c<n){b[i][c]=(x+i*37-c*123)%257;c=c+1;}i=i+1;}
int j=0;while(j<n){int k=0;int s=-7;while(k<m){UPDATE k=k+1;}POST j=j+1;}
write(x);i=0;while(i<n){write(out[i]);i=i+1;}return 0;}"""
for name,update,post in [
    ("transpose","s=s+b[k][j];","out[n-1-j]=s;"),
    ("rem","s=(s+a[k]*b[k][j])%97;","out[j]=s;"),
    ("fold","s=s+a[k]*b[k][j];","x=x*13+s;"),
    ("idx","s=s+b[k][j]*k;","out[j]=s%107;"),
    ("signed","s=s+b[k][j]/(-3);","out[j]=s%107;"),
    ("min","if(b[k][j]<s){s=b[k][j];}","out[j]=s;"),
    ("bool","s=s+(b[k][j]>0);","out[j]=s%97;"),
    ("offset","s=s+b[k][j];","out[j]=s%97;"),
    ("alias","s=s+b[k][j];","b[0][n-1-j]=s;out[j]=s;"),
    ("carry","s=s+b[k][j]+x;","x=s%331;out[j]=s;"),
    ("write","s=s+b[k][j];b[k][j]=s;","out[j]=s%17;"),
]:
    src=columns.replace("UPDATE",update).replace("POST",post)
    if name=="offset": src=src.replace("int j=0;", "int j=3;").replace("int k=0;","int k=2;")
    marker="!columnK" if name in ("alias","carry","write") else ("interchange" if name in ("min","idx","bool","offset") else "columnK")
    tasks.append((name,src,data(),marker))
tasks=[(label,src,list(inputs),marker) for label,src,inputs,marker in tasks]
with concurrent.futures.ThreadPoolExecutor(3) as pool:
    print("verified",sum(pool.map(check,tasks)),"reference outputs")
