"""SPL and C common subset. Arguments: size and seed. No signed C overflow."""
cases = {}
def add(name,n,defs,body):
    cases[name] = (n, defs + """
int main0() {
    int n=read();
    int x=read();
""" + body + """
    write(x);
    return 0;
}
""")

add('gcd', 550000, """
int gcd(int a,int b) {
    if (b==0) {return a;}
    return gcd(b,a%b);
}
""","""
    int i=1;
    while(i<=n) {
        x=x+gcd(i,100003+i%73);
        i=i+1;
    }
""")
add('mod', 8000000, '', """
    int i=0;
    while(i<n) {
        x=(x*17+i%97)%100003;
        i=i+1;
    }
""")
add('trial', 190000, '', """
    int i=2;
    while(i<n) {
        int j=2;
        while(j*j<=i && i%j!=0) {j=j+1;}
        if(j*j>i) {x=x+1;}
        i=i+1;
    }
""")
add('queens',13,"""
int col[32]; int diag[64]; int anti[64];
int solve(int r,int n){
    if(r==n){return 1;}
    int s=0; int j=0;
    while(j<n){
        if(!col[j] && !diag[r+j] && !anti[r-j+n]){
            col[j]=1; diag[r+j]=1; anti[r-j+n]=1;
            s=s+solve(r+1,n);
            col[j]=0; diag[r+j]=0; anti[r-j+n]=0;
        }
        j=j+1;
    }
    return s;
}
""","x=solve(0,n);")
fill="""
    int i=0;
    while(i<n){
        x=(x*173+17)%1000003;
        a[i]=x;
        i=i+1;
    }
"""
check="""
    i=0;
    while(i<n){ x=(x*13+a[i])%1000003; i=i+1; }
"""
add('qsort',350000,'int a[360000];'+"""
int sort(int l,int r){
    int i=l; int j=r; int p=a[(l+r)/2];
    while(i<=j){
        while(a[i]<p){i=i+1;}
        while(a[j]>p){j=j-1;}
        if(i<=j){int t=a[i]; a[i]=a[j]; a[j]=t; i=i+1; j=j-1;}
    }
    if(l<j){sort(l,j);}
    if(i<r){sort(i,r);}
    return 0;
}
""",fill+'sort(0,n-1);'+check)
add('insert',10500,'int a[12000];',fill+"""
    i=1;
    while(i<n){
        int v=a[i]; int j=i;
        while(j>0 && a[j-1]>v){ a[j]=a[j-1]; j=j-1; }
        a[j]=v; i=i+1;
    }
"""+check)
add('bubble',4500,'int a[5000];',fill+"""
    i=n;
    while(i>1){
        int j=1;
        while(j<i){
            if(a[j-1]>a[j]){int v=a[j-1]; a[j-1]=a[j]; a[j]=v;}
            j=j+1;
        }
        i=i-1;
    }
"""+check)
add('binary',450000,'int a[524288];',"""
    int i=0;
    while(i<524288){a[i]=i*2; i=i+1;}
    i=0; int total=0;
    while(i<n){
        x=(x*173+17)%1000003;
        int l=0; int r=524288;
        while(l<r){
            int m=(l+r)/2;
            if(a[m]<x){l=m+1;}else{r=m;}
        }
        total=(total+l)%1000003; i=i+1;
    }
    x=total;
""")
add('knapsack',40000,'int dp[40001];',"""
    int i=0;
    while(i<650){
        x=(x*173+17)%1000003;
        int w=x%1000+1; int v=x%733;
        int j=n;
        while(j>=w){
            int t=dp[j-w]+v;
            if(t>dp[j]){dp[j]=t;}
            j=j-1;
        }
        i=i+1;
    }
    x=dp[n];
""")
add('lcs',3400,'int a[3500]; int b[3500]; int d[3501][3501];',fill+"""
    i=0;
    while(i<n){a[i]=a[i]%8; b[i]=(i*7+3)%8; i=i+1;}
    i=1;
    while(i<=n){
        int j=1;
        while(j<=n){
            if(a[i-1]==b[j-1]){d[i][j]=d[i-1][j-1]+1;}
            else{
                int t=d[i-1][j];
                if(d[i][j-1]>t){ t=d[i][j-1]; }
                d[i][j]=t;
            }
            j=j+1;
        }
        i=i+1;
    }
    x=d[n][n];
""")
matinit="""
    int i=0;
    while(i<n){
        int j=0;
        while(j<n){
            x=(x*173+17)%1000003;
            a[i][j]=x%53;
            b[i][j]=x%97;
            j=j+1;
        }
        i=i+1;
    }
"""
mats='int a[320][320]; int b[320][320]; int c[320][320];'
matsum="""
    i=0;
    while(i<n){
        int j=0;
        while(j<n){ x=(x+c[i][j])%1000003; j=j+1; }
        i=i+1;
    }
"""
add('dot',300,mats,matinit+"""
    i=0;
    while(i<n){
        int j=0;
        while(j<n){
            int k=0; int s=0;
            while(k<n){s=s+a[i][k]*b[k][j]; k=k+1;}
            c[i][j]=s; j=j+1;
        }
        i=i+1;
    }
"""+matsum)
add('ikj',300,mats,matinit+"""
    i=0;
    while(i<n){
        int k=0;
        while(k<n){
            int j=0;
            while(j<n){c[i][j]=c[i][j]+a[i][k]*b[k][j]; j=j+1;}
            k=k+1;
        }
        i=i+1;
    }
"""+matsum)
add('floyd',300,mats,matinit+"""
    int k=0;
    while(k<n){
        i=0;
        while(i<n){
            int j=0;
            while(j<n){
                int t=a[i][k]+a[k][j];
                if(t<a[i][j]){a[i][j]=t;}
                j=j+1;
            }
            i=i+1;
        }
        k=k+1;
    }
"""+matsum.replace('c[','a['))
add('points',2400,"""
struct Point {int u; int v;};
struct Point p[2500];
int dist(struct Point a,struct Point b){
    int dx=a.u-b.u; int dy=a.v-b.v;
    return dx*dx+dy*dy;
}
""","""
    int i=0;
    while(i<n){
        x=(x*173+17)%1000003;
        p[i].u=x%2000; p[i].v=x/2000; i=i+1;
    }
    i=0;
    while(i<n){
        int j=0; int best=100000000;
        while(j<n){
            int t=dist(p[i],p[j]);
            if(t>0 && t<best){best=t;}
            j=j+1;
        }
        x=(x+best)%1000003;
        i=i+1;
    }
""")
