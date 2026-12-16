"""Mixed algorithm + language cases, plus condition predictability checks."""
from modules import cases,add
from suite import suite
import sys
orig=set(cases)
add('tribonacci',13000000,'',"""
    int a[3]; a[0]=x; a[1]=1; a[2]=2; int i=0;
    while(i<n){
        int t=(a[0]+a[1]+a[2])%100003;
        a[0]=a[1]; a[1]=a[2]; a[2]=t; i=i+1;
    }
    x=a[2];
""")
add('matpow',170000,"""
struct M {int v[4];};
struct M times(struct M a,struct M b){
    struct M c;
    c.v[0]=(a.v[0]*b.v[0]+a.v[1]*b.v[2])%10007;
    c.v[1]=(a.v[0]*b.v[1]+a.v[1]*b.v[3])%10007;
    c.v[2]=(a.v[2]*b.v[0]+a.v[3]*b.v[2])%10007;
    c.v[3]=(a.v[2]*b.v[1]+a.v[3]*b.v[3])%10007;
    return c;
}
""","""
    int k=0;
    while(k<n){
        int e=k+1;
        struct M b; b.v[0]=1; b.v[1]=1; b.v[2]=1; b.v[3]=0;
        struct M s; s.v[0]=1; s.v[1]=0; s.v[2]=0; s.v[3]=1;
        while(e>0){
            if(e%2){s=times(s,b);}
            e=e/2; b=times(b,b);
        }
        x=(x+s.v[1])%1000003;
        k=k+1;
    }
""")
add('particle',13000000,"""
struct P {int pos[2]; int vel[2];};
struct P move(struct P p){
    p.pos[0]=p.pos[0]+p.vel[0];
    p.pos[1]=p.pos[1]+p.vel[1];
    if(p.pos[0]>1000 || p.pos[0]<0){p.vel[0]=-p.vel[0];}
    if(p.pos[1]>1000 || p.pos[1]<0){p.vel[1]=-p.vel[1];}
    return p;
}
""","""
    int i=0;
    struct P p; p.pos[0]=0; p.pos[1]=x; p.vel[0]=7; p.vel[1]=3;
    while(i<n){p=move(p); i=i+1;}
    x=p.pos[0]+p.pos[1];
""")
add('horner',9000000,'int f(int a[4],int t){return ((a[3]*t+a[2])*t+a[1])*t+a[0];}',"""
    int a[4]; a[0]=7; a[1]=13; a[2]=19; a[3]=x;
    int i=0;
    while(i<n){x=(x+f(a,i%11))%1000003; i=i+1;}
""")
add('stockdp',9000000,'',"""
    int d[2]; d[0]=0; d[1]=-100000;
    int i=0;
    while(i<n){
        int price=(i*71+13)%97;
        int t=d[0];
        if(d[1]+price>d[0]){d[0]=d[1]+price;}
        if(t-price>d[1]){d[1]=t-price;}
        i=i+1;
    }
    x=d[0];
""")
for label,val in [('zero','0'),('one','1'),('rare','x%101'),('sparse','x%101==1')]:
    size,code=cases['cond_branch']
    cases['cond_'+label]=(size,code.replace('a[i]=x%2;',f'a[i]={val};'))
for label,val in [('perm_small',8),('queen_small',11),('queen_med',12)]:
    cases[label]=(val,cases['perm' if label.startswith('perm') else 'queens'][1])
mixed=[name for name in cases if name not in orig]
if __name__=='__main__':suite(sys.argv[1:] or mixed)
