"""Additional programs in the common C / SPL subset. Sizes are specific to each case."""
from cases import cases, add, fill, check
old=set(cases)
nttcode="""
int a[4096];
int modpow(int x,int e){
    int r=1;
    while(e>0){
        if(e%2==1){ r=r*x%12289; }
        x=x*x%12289;
        e=e/2;
    }
    return r;
}
int transform(int n,int inv){
    int j=0; int i=1;
    while(i<n){
        int bit=n/2;
        while(j>=bit){ j=j-bit; bit=bit/2; }
        j=j+bit;
        if(i<j){int t=a[i]; a[i]=a[j]; a[j]=t;}
        i=i+1;
    }
    int len=2;
    while(len<=n){
        int half=len/2;
        int step=modpow(11,12288/len);
        if(inv){step=modpow(step,12287);}
        i=0;
        while(i<n){
            int w=1;
            int k=i;
            while(k<i+half){
                int u=a[k]; int v=a[k+half]*w%12289;
                int s=u+v;
                if(s>=12289){s=s-12289;}
                int d=u-v;
                if(d<0){d=d+12289;}
                a[k]=s; a[k+half]=d;
                w=w*step%12289;
                k=k+1;
            }
            i=i+len;
        }
        len=len*2;
    }
    if(inv){
        int scale=modpow(n,12287);
        i=0;
        while(i<n){a[i]=a[i]*scale%12289; i=i+1;}
    }
    return 0;
}
"""
nttinit=fill.replace('a[i]=x;', 'a[i]=x%12289;')
nttrun="""
    int r=0;
    while(r<160){ transform(n,0); r=r+1; }
"""
add('ntt',4096,nttcode,nttinit+nttrun+check)
add('ntt_rem',4096,nttcode.replace('int s=u+v;','int s=(u+v)%12289;').replace('if(s>=12289){s=s-12289;}','').replace('int d=u-v;','int d=(u-v+12289)%12289;').replace('if(d<0){d=d+12289;}',''),nttinit+nttrun+check)
add('convolution',4096,nttcode+'int b[4096];',nttinit+"""
    i=0; while(i<n){b[i]=(i*13+41)%12289; i=i+1;}
    int r=0;
    while(r<48){
        transform(n,0);
        i=0; while(i<n){int t=a[i]; a[i]=b[i]; b[i]=t; i=i+1;}
        transform(n,0);
        i=0; while(i<n){a[i]=a[i]*b[i]%12289; b[i]=(i*13+41+r)%12289; i=i+1;}
        transform(n,1);
        r=r+1;
    }
"""+check)
add('modpow',200000,nttcode.split('int transform')[0],"""
    int i=0;
    while(i<n){x=modpow((x+i)%12289,10000003+i); i=i+1;}
""")
add('sieve',4000000,'int composite[4000001];',"""
    int i=2;
    while(i*i<=n){
        if(!composite[i]){
            int j=i*i;
            while(j<=n){composite[j]=1; j=j+i;}
        }
        i=i+1;
    }
    i=2; x=0;
    while(i<=n){x=x+1-composite[i];i=i+1;}
""")
add('perm',10,"""
int used[12];
int dfs(int k,int n){
    if(k==n){return 1;}
    int i=0; int s=0;
    while(i<n){
        if(!used[i]){used[i]=1; s=s+dfs(k+1,n); used[i]=0;}
        i=i+1;
    }
    return s;
}
""","x=dfs(0,n);")
add('paths',15,"""
int seen[32];
int dfs(int pos,int left){
    if(left==0){return 1;}
    int d=1; int s=0;
    while(d<=4){
        int v=(pos+d)%19;
        if(!seen[v]){seen[v]=1; s=s+dfs(v,left-1); seen[v]=0;}
        d=d+1;
    }
    return s;
}
""","seen[0]=1; x=dfs(0,n);")
add('subset',23,"""
int dfs(int k,int s,int goal){
    if(s>goal){return 0;}
    if(k==0){return s==goal;}
    return dfs(k-1,s,goal)+dfs(k-1,s+k,goal);
}
""","x=dfs(n,0,n*(n+1)/4);")
add('hanoi',23,"""
int visit(int h,int a,int b,int c){
    if(h==0){return 0;}
    int s=visit(h-1,a,c,b);
    return s+a*3+b+visit(h-1,c,b,a);
}
""","x=visit(n,1,2,3);")
add('tree',500000,"""
int data[500001];
int sum(int i,int n){
    if(i>n){return 0;}
    return data[i]+sum(i*2,n)+sum(i*2+1,n);
}
""","""
    int i=1;
    while(i<=n){ data[i]=i%71; i=i+1;}
    i=0;
    while(i<18){ data[i+1]=i; x=(x+sum(1,n))%1000003; i=i+1; }
""")

add('merge',270000,"""
int a[300000]; int b[300000];
int sort(int l,int r){
    if(r-l<2){return 0;}
    int m=(l+r)/2; sort(l,m); sort(m,r);
    int i=l; int j=m; int k=l;
    while(k<r){
        if(j==r || (i<m && a[i]<=a[j])){b[k]=a[i]; i=i+1;}
        else{b[k]=a[j]; j=j+1;}
        k=k+1;
    }
    k=l; while(k<r){a[k]=b[k]; k=k+1;}
    return 0;
}
""",fill+'sort(0,n);'+check)
add('shell',170000,'int a[180000];',fill+"""
    int g=n/2;
    while(g>0){
        i=g;
        while(i<n){
            int k=i; int v=a[k];
            while(k>=g && a[k-g]>v){a[k]=a[k-g]; k=k-g;}
            a[k]=v;
            i=i+1;
        }
        g=g/2;
    }
"""+check)
add('dijkstra',2200,'int w[2200][2200]; int done[2200]; int dist[2200];',"""
    int i=0;
    while(i<n){
        int j=0;
        while(j<n){x=(x*173+17)%1000003; w[i][j]=x%2000+1; j=j+1;}
        dist[i]=10000000; i=i+1;
    }
    int r=0;
    while(r<3){
        i=0; while(i<n){done[i]=0; dist[i]=10000000; i=i+1;}
        dist[r%n]=0; i=0;
        while(i<n){
            int u=0; int best=10000001; int j=0;
            while(j<n){
                if(!done[j] && dist[j]<best){u=j; best=dist[j];}
                j=j+1;
            }
            done[u]=1;
            j=0;
            while(j<n){
                int v=best+w[u][j];
                if(v<dist[j]){dist[j]=v;}
                j=j+1;
            }
            x=(x+best)%1000003;
            i=i+1;
        }
        r=r+1;
    }
""")
add('bfs',250000,'int q[250000]; int dist[250000];',"""
    int t=0;
    while(t<15){
        int i=0;
        while(i<n){dist[i]=0; i=i+1;}
        int l=0; int r=1; q[0]=t%n; dist[q[0]]=1;
        while(l<r){
            int u=q[l]; l=l+1;
            int j=0;
            while(j<3){
                int v=(u*3+j)%n;
                if(!dist[v]){dist[v]=dist[u]+1; q[r]=v; r=r+1;}
                j=j+1;
            }
            x=(x+dist[u])%1000003;
        }
        t=t+1;
    }
""")
add('dsu',150000,"""
int p[150001];
int root(int a){
    if(p[a]==a){return a;}
    p[a]=root(p[a]); return p[a];
}
""","""
    int i=0;
    while(i<n){p[i]=i; i=i+1;}
    i=0;
    while(i<3000000){
        x=(x*173+17)%1000003; int u=root(x%n);
        x=(x*173+17)%1000003; int v=root(x%n);
        if(u<v){p[v]=u;}else{p[u]=v;}
        i=i+1;
    }
    i=0; while(i<n){x=(x+root(i))%1000003; i=i+1;}
""")
add('kmp',1000000,'int a[1000000]; int pat[110]; int fail[110];',"""
    int i=0;
    while(i<100){pat[i]=i%3; i=i+1;}
    pat[99]=4;
    i=0;
    while(i<n){x=(x*173+17)%1000003; a[i]=x%3; i=i+1;}
    i=1; int j=0;
    while(i<100){
        while(j>0 && pat[i]!=pat[j]){j=fail[j-1];}
        if(pat[i]==pat[j]){j=j+1;}
        fail[i]=j; i=i+1;
    }
    int r=0; x=0;
    while(r<8){
        i=0; j=0;
        while(i<n){
            while(j>0 && a[i]!=pat[j]){j=fail[j-1];}
            if(a[i]==pat[j]){j=j+1;}
            if(j==100){x=x+1; j=fail[j-1];}
            x=x+j; i=i+1;
        }
        r=r+1;
    }
""")
add('lis',5300,'int a[5400]; int dp[5400];',fill+"""
    int best=0; i=0;
    while(i<n){
        int j=0; int t=1;
        while(j<i){
            if(a[j]<a[i] && dp[j]+1>t){t=dp[j]+1;}
            j=j+1;
        }
        dp[i]=t; if(t>best){best=t;} i=i+1;
    }
    x=best;
""")
add('stencil',256,'int a[260][260]; int b[260][260]; int w[3][3];',"""
    int i=0;
    while(i<3){int j=0; while(j<3){w[i][j]=i+j+1; j=j+1;} i=i+1;}
    i=0;
    while(i<n+2){
        int j=0;
        while(j<n+2){x=(x*173+17)%1000003; a[i][j]=x%256; j=j+1;}
        i=i+1;
    }
    int t=0;
    while(t<60){
        i=0;
        while(i<n){
            int j=0;
            while(j<n){
                int s=0; int k=0;
                while(k<3){
                    int h=0;
                    while(h<3){s=s+w[k][h]*a[i+k][j+h]; h=h+1;}
                    k=k+1;
                }
                b[i][j]=s/27; j=j+1;
            }
            i=i+1;
        }
        i=0;
        while(i<n){int j=0; while(j<n){a[i+1][j+1]=b[i][j]; j=j+1;} i=i+1;}
        t=t+1;
    }
    x=a[n/2][n/2];
""")
algorithms=[name for name in cases if name not in old]
