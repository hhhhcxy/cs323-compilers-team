"""Differential probes for the new loop paths. Run from a scratch directory.
Usage: ANTLR_JAR=... python3 path/to/b01_edges.py candidate-build-dir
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
        for isa in ("avx2","avx512"):
            got = run(d/isa,input=raw)
            if got != want: raise ValueError((label,isa,row,got,want))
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

# A runtime divisor may guard the whole pack only if it is loop-invariant.
# Keep the checksum serial, including across the last partial group of columns.
checksum = columns.replace("UPDATE", "s=s+a[k]*b[k][j];")
dynamic = checksum.replace("int x=read();", "int x=read();int mod=read();")
mod_inputs = [[n,m,41,d] for n in sizes for m in (0,1,33)
              for d in (-2147483648,-97,-1,1,97,2147483647)]
mod_inputs.append([0,1,41,0])  # No columns, so no remainder is evaluated.
tasks.append(("dynamicMod", dynamic.replace("POST", "x=(x+s)%mod;"), mod_inputs, "columnK"))
tasks.append(("varyingMod", checksum.replace("POST", "x=(x+s)%(j+1);"), data(), "!columnK"))
# Version B. Cover both comparison directions, equal keys, and fixed pivots
# before, inside (must fall back) and after the moving range.
for op in (">", "<="):
    for start, end, left, right in [("n-1", "0", "j-1", "j"), ("n-2", "-1", "j+1", "j")]:
        body=f"""int j={start};while(j>{end}){{
            if(a[{left}]{op}a[{right}]){{int t=a[{left}];a[{left}]=a[{right}];a[{right}]=t;}}
            j=j-1;}}"""
        tasks.append(("reverse"+str(len(tasks)),arr.replace("BODY",body),arrays(),"prefixScan"))
    body=f"""int pivot=read();int j=1;while(j<n-1){{
        if(a[j]{op}a[pivot]){{int t=a[pivot];a[pivot]=a[j];a[j]=t;}}
        j=j+1;}}"""
    rows=[row+[p] for row in arrays() for p in (0,row[0]//2,row[0]-1)]
    tasks.append(("fixed"+str(len(tasks)),arr.replace("BODY",body),rows,"prefixScan"))

for cond in ("t<best","t<=best","t>best","t>=best","t>0 && t<best","t<0 && t>best"):
    body=f"""int j=0;int pos=-3;int best=read();while(j<n){{
        int t=a[j];if({cond}){{best=t;pos=j;}}j=j+1;}}
        write(best);write(pos);"""
    rows=[row+[seed] for row in arrays() for seed in (-2147483648,0,2147483647)]
    tasks.append(("extreme"+str(len(tasks)),arr.replace("BODY",body),rows,"argScan"))
    if cond=="t<best":
        tasks.append(("dependent",arr.replace("BODY",body.replace("t=a[j]", "t=a[j]+pos")),rows,"!argScan"))

for op in ("+", "-"):
    # In both cases j runs over n columns with a runtime, nonzero start.
    src=columns.replace("UPDATE",f"s=s+a[k]*b[k][j{op}delta];").replace("POST","x=x*13+s;")
    src=src.replace("int j=0;while(j<n)", "int delta=read();int j=start;while(j<=n-1+start)")
    src=src.replace("int j=start", "int start="+("0-delta" if op=="+" else "delta")+";int j=start")
    src=src.replace("while(k<m)", "while(k<=m-1)")
    rows=[r+[d] for r in data() for d in (0,3,19)]
    tasks.append(("offset"+str(len(tasks)),src,rows,"columnK"))

for count in (3,4):
    terms=["s","t","u","v"][:count]
    src=columns.replace("int s=-7;","".join(f"int {t}={j};" for j,t in enumerate(terms)))
    src=src.replace("UPDATE","".join(f"{t}={t}+b[k][j]*{f};" for t,f in zip(terms,["a[k]","1","k","b[k][j]"])))
    src=src.replace("POST","x=(x+"+"+".join(terms)+")%971;")
    tasks.append(("folds"+str(count),src,data(),"columnK"))

# Use rectangular storage so the winning layout is visible in the IR.
rect=columns.replace("int j=0;", "int rep=0;while(rep<3){int j=0;").replace("int s=-7;", "int s=x;")
rect=rect.replace("UPDATE","s=s+a[k]*b[k][j];").replace("POST","x=s%331;out[j]=x;")
rect=rect.replace("write(x);","rep=rep+1;}write(x);")
tasks.append(("rect",rect,data(),"[96 x [72 x i32]]"))
local=rect.replace("int b[72][96];","").replace("int main0(){","int main0(){int b[72][96];")
tasks.append(("local",local,data(),"[96 x [72 x i32]]"))

# Two ordered outer states. An inner seed depending on either state and
# an epilogue write aliasing an input must both prevent packing.
dual="""int b[72][96]; int out[96];
int main0(){
 int n=read(); int m=read(); int start=read(); int x=read(); int y=read();
 int i=0;while(i<m){int c=0;while(c<n){b[i][c]=read();c=c+1;}i=i+1;}
 int j=start;while(j<n){int k=0;int s=0;while(k<m){s=s+b[k][j];k=k+1;}
 BODY j=j+1;}
 write(x);write(y);i=0;while(i<n){write(out[i]);i=i+1;}return 0;}"""
dual_rng=random.Random(444)
rows=[]
for n in [0,1,2,15,16,17,18,30,31,32,33,34,47,48,49,63,64,65,80,81,95,96]:
    for m in [0,1,2,17,72]:
        for start in [0,1,4]:
            vals=dual_rng.choices([-2147483648,2147483647,-1,0,1,2,0,0],k=n*m)
            rows.append([n,m,start,-2147483648,4]+vals)
for label, body in [
    ("first","if(s>x){x=s;y=j;}"), ("last","if(s>=x){x=s;y=j;}"),
    ("mix","x=(x+s)%97;y=(y+x)%101;"), ("swap","int old=x;x=y;y=old+s;"),
    ("store","x=(x+s)%97;y=(y+x)%107;out[j]=x-y;"),
    ("dep","if(s>x){x=s;y=j;}"), ("alias","x=x+s;y=y+x;b[0][n-1-j]=x+y;"),
]:
    src=dual.replace("BODY",body)
    if label=="dep":
        src=src.replace("int s=0;", "int s=y;")
    tasks.append(("dual_"+label,src,rows,"!columnK" if label in ("dep","alias") else "columnK"))

tasks=[(label,src,list(inputs),marker) for label,src,inputs,marker in tasks]
with concurrent.futures.ThreadPoolExecutor(3) as pool:
    print("verified",sum(pool.map(check,tasks)),"reference outputs")
