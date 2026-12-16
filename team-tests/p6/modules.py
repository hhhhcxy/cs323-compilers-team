"""Module-focused SPL probes. Each family keeps its result constant across implementations."""
from more import cases,add
before=set(cases)
step="""int u=p.u; int v=p.v;
        p.u=v; p.v=u-v;
        if(p.v<0){p.v=p.v+1000003;}
"""
point='struct Point {int u; int v;};\n'
def state(name,defs,decl,action,ref1='p.u',ref2='p.v'):
    add(name,16000000,defs,f"""
    {decl}
    {ref1}=x; {ref2}=117;
    int i=0;
    while(i<n){{
        {action}
        i=i+1;
    }}
    x={ref1}+{ref2};
""")
state('state_scalar','','int a; int b;',step.replace('p.u','a').replace('p.v','b'),'a','b')
state('state_global','int a; int b;','',step.replace('p.u','a').replace('p.v','b'),'a','b')
state('state_struct',point,'struct Point p;',step)
state('state_nested',point+'struct Body {struct Point loc; int spare;};','struct Body body;',step.replace('p.','body.loc.'),'body.loc.u','body.loc.v')
state('state_value',point+'struct Point next(struct Point p){'+step+'return p;}','struct Point p;','p=next(p);')
arrstep=step.replace('p.u','a[0]').replace('p.v','a[1]')
state('state_array','','int a[2];',arrstep,'a[0]','a[1]')
state('state_param','int next(int a[2]){'+arrstep+'return 0;}','int a[2];','next(a);','a[0]','a[1]')
state('state_field','struct Body {int a[2];};','struct Body p;',arrstep.replace('a[','p.a['),'p.a[0]','p.a[1]')
state('state_fieldval','struct Body {int a[2];}; struct Body next(struct Body p){'+arrstep.replace('a[','p.a[')+'return p;}','struct Body p;','p=next(p);','p.a[0]','p.a[1]')
state('state_structs',point,'struct Point a[1];',step.replace('p.','a[0].'),'a[0].u','a[0].v')
# Separate conditional branches, boolean values, nested ifs, and observable side effects.
flags="""
int a[32768]; int b[32768]; int c[32768];
"""
init="""
    int i=0;
    while(i<32768){
        x=(x*173+17)%1000003;
        a[i]=x%2; b[i]=(x/5)%2; c[i]=(x/11)%2; i=i+1;
    }
    int r=0; x=0;
    while(r<n){
        i=0;
        while(i<32768){
"""
end="""
            i=i+1;
        }
        r=r+1;
    }
"""
for name,expr in [
    ('branch','if(!a[i] && !b[i] && !c[i]){x=x+1;}'),
    ('bool','x=x+(!a[i] && !b[i] && !c[i]);'),
    ('nested','if(!a[i]){if(!b[i]){if(!c[i]){x=x+1;}}}'),
    ('explicit','if(a[i]==0 && b[i]==0 && c[i]==0){x=x+1;}'),
    ('eager','int u=a[i]; int v=b[i]; int w=c[i]; if(!u && !v && !w){x=x+1;}'),
    ('side','if(!a[i] && !mark(b[i]) && !c[i]){x=x+1;}'),
    ('unsafe','if(i>0 && !b[i-1] && !c[i]){x=x+1;}')]:
    extra='int hits; int mark(int v){hits=hits+1;return v;}' if name=='side' else ''
    add('cond_'+name,180,flags+extra,init+expr+end+('write(hits);' if extra else ''))
# Same linear scan with constant trip count vs input stride, and with a helper.
for name,expr in [('body','s=s+a[i]*b[i];'),('inline','s=s+mul(a[i],b[i]);'),
                  ('reverse','s=s+a[32767-i]*b[32767-i];')]:
    add('loop_'+name,1100,flags+'int mul(int u,int v){return u*v;}',init.replace('int r=0;', 'int s=0; int r=0;')+expr+end+'x=s;')
add('loop_stride',1100,flags,init.replace('int r=0;', 'int s=0; int r=0;')+'s=s+a[i]*b[i];'+end.replace('i=i+1','i=i+2')+'x=s;')
add('loop_nested',1000,flags,init+"""
    int k=0; int t=0;
    while(k<3){t=t+a[(i+k)%32768]; k=k+1;}
    x=x+t;
"""+end)
for name,expr in [('constant','t^5'),('variable','t^(i%6)'),('square','t^2'),('mul','t*t')]:
    add('pow_'+name,5000000,'',"""
    int i=0; x=0;
    while(i<n){int t=i%4; x=x+("""+expr+"""); i=i+1;}
""")
modules=[name for name in cases if name not in before]
if __name__=='__main__':
    from suite import suite
    import sys
    suite(sys.argv[1:] or modules)
