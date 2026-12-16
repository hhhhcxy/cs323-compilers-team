"""Independent answers for short-circuit effects, delayed loads, struct copies and aliasing."""
import bench,sys
from cases import cases
bench.versions=['e56bd8f']+(sys.argv[1:] or ['current'])
def check(name,source,inputs):
    exe=bench.build('edge_'+name,source)
    n=0
    for args,results in inputs:
        data=(' '.join(map(str,args))+'\n').encode()
        for version,path in exe.items():
            got=list(map(int,bench.run(path,data=data).split()))
            if got!=results: raise ValueError((name,version,args,results,got))
        n+=1
    print(name,n,'passed',flush=True)
def guards():
    for i in [-2147483648,-100,-1,0,1,2,3,4,12000,2147483647]:
        for x in [-2,0,1,3]:
            for y in [-1,0,7]:
                v=[x,y,-x,x+y]
                valid=0<=i<4
                a=int(valid and not v[i] and not v[3-i])
                b=int(not valid or v[i] or v[3-i]!=0) if not valid else int(bool(v[i] or v[3-i]))
                hits=int(bool(valid and not v[i]))
                yield (i,x,y),[a,b,a,a,b,hits,13 if valid and not v[i] else 0]
check('guards',"""
int a[4]; int count;
int touch(int v){count=count+1;return v;}
int main0(){
    int i=read(); int x=read(); int y=read();
    a[0]=x; a[1]=y; a[2]=-x; a[3]=x+y;
    int bad=i<0 || i>=4;
    int c=0; int assigned=0;
    if(!bad && !a[i] && !a[3-i]){c=1;}
    write(c);
    if(bad || a[i] || a[3-i]){write(1);}else{write(0);}
    write(!bad && !a[i] && !a[3-i]);
    write(!bad && !a[i] && !touch(a[3-i]));
    write(bad || a[i] || a[3-i]);
    write(count);
    if(!bad && !a[i] && (assigned=13)){c=2;}
    write(assigned);
    return 0;
}
""",guards())
check('effects',"""
int main0(){
    int i=read(); int t=0;
    write(i!=0 && 40/i>1);
    write(i==0 || (t=read()));
    write(t); write(read());
    return 0;
}
""",[((i,5,7),[int(i!=0 and int(40/i)>1),1,5 if i else 0,7 if i else 5]) for i in [-1,0,1,20,21,80]])
check('alias',"""
int f(int a[3],int b[3]){
    a[0]=a[0]+b[1]; b[1]=a[0]-b[1]; return b[0]+a[1];
}
int main0(){
    int x=read(); int y=read();
    int a[3]; a[0]=x; a[1]=y; a[2]=0;
    int r=f(a,a); write(r); write(a[0]); write(a[1]);
    return 0;
}
""",[((x,y),[x+x+y,x+y,x]) for x in range(-4,5) for y in range(-2,3)])
check('nested',"""
struct Item {int data[3];};
struct Box {struct Item items[2]; int y;};
struct Box change(struct Box a){
    a.items[0].data[1]=a.items[1].data[2]+a.y;
    a.items[1]=a.items[0];
    return a;
}
int main0(){
    struct Box a; a.y=read();
    int i=0;
    while(i<2){
        int j=0; while(j<3){a.items[i].data[j]=0; j=j+1;} i=i+1;
    }
    a.items[1].data[2]=read();
    struct Box b=change(a);
    write(a.items[0].data[1]); write(a.items[1].data[2]);
    write(b.items[0].data[1]); write(b.items[1].data[1]); write(b.items[1].data[2]);
    return 0;
}
""",[((x,y),[0,y,x+y,x+y,0]) for x in range(-3,4) for y in range(4)])
check('dynamic',"""
int main0(){
    int a[4]; int x=read(); int i=read();
    a[0]=x; a[1]=1; a[2]=2; a[3]=3;
    a[i]=a[0]+a[i]; write(a[i]); write(a[0]); return 0;
}
""",[((x,i),[x+i if i else 2*x,x if i else 2*x]) for x in range(-6,7) for i in range(4)])
check('queens',cases['queens'][1],[((n,41),[v]) for n,v in enumerate([1,1,0,0,2,10,4,40,92,352,724,2680,14200,73712])])
