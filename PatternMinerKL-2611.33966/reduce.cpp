// reduce.cpp -- mu-reduction of candidate pairs via Warrington's relations:
//   Fact 7 (Lascoux-Schutzenberger moves R_k, L_k preserve mu[.,.]),
//   Fact 8 (compression at naked capitols preserves P),
//   Fact 5 (non-extremal, non-cover => mu=0), incomparable => mu[.,.]=0, cover => mu=1.
// For every input pair (x,w) we BFS its LS-class.  Outcomes:
//   Z    : mu = 0            (some member incomparable or non-extremal non-cover)
//   O    : mu = 1            (some member is a cover)
//   C... : mu = mu(compressed pair) in S_{n-1}; we recurse on the compressed pair
//   I    : irreducible: whole class is odd, extremal, uncompressible, comparable -> needs the KL engine
//   B    : class larger than cap (treated as needs-engine)
// Since M(m) = {1} for m <= 9 (Warrington), a reduction landing in S_m, m<=9, gives mu<=1 ("L").
// Output line: x w d c conn  RESULT  [x' w' (pair whose mu equals mu(x,w), for I/B)]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <atomic>
#include <omp.h>
typedef uint64_t u64;
static inline int pg(u64 p,int i){return (int)((p>>(4*i))&15);}
static inline u64 ps(u64 p,int i,int v){return (p&~(15ULL<<(4*i)))|((u64)v<<(4*i));}
static inline u64 psw(u64 p,int i,int j){int a=pg(p,i),b=pg(p,j);p=ps(p,i,b);return ps(p,j,a);}
static inline u64 pinv(u64 p,int n){u64 r=0;for(int i=0;i<n;i++)r|=(u64)i<<(4*pg(p,i));return r;}
static inline int plen(u64 p,int n){int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)c+=(pg(p,i)>pg(p,j));return c;}
static inline bool leq(u64 x,u64 w,int n){ int cx[17]={0},cw[17]={0};
    for(int i=0;i<n;i++){int a=pg(x,i),b=pg(w,i); for(int j=0;j<=a;j++)cx[j]++; for(int j=0;j<=b;j++)cw[j]++; for(int j=1;j<n;j++) if(cx[j]>cw[j]) return false;} return true; }
static inline bool extremal(u64 x,u64 w,int n){ u64 xi=pinv(x,n),wi=pinv(w,n);
    for(int s=0;s+1<n;s++){ if(pg(w,s)>pg(w,s+1) && !(pg(x,s)>pg(x,s+1))) return false; if(pg(wi,s)>pg(wi,s+1) && !(pg(xi,s)>pg(xi,s+1))) return false; } return true; }
// returns index of a naked capitol or -1
static inline int naked(u64 x,u64 w,int n){
    for(int i=0;i<n;i++){int j=pg(x,i); if(pg(w,i)!=j) continue; int D=0; for(int k=0;k<i;k++){D+=(pg(w,k)>=j);D-=(pg(x,k)>=j);} if(D==0) return i;} return -1; }
static inline u64 delpos(u64 p,int n,int i){ int j=pg(p,i); u64 r=0; int t=0; for(int k=0;k<n;k++) if(k!=i){ int v=pg(p,k); r|=(u64)(v-(v>j))<<(4*t); t++; } return r; }
// R_k on positions k,k+1,k+2 ; returns 0-flag false if not in R_k
static inline bool inR(u64 p,int k){ int a=pg(p,k),b=pg(p,k+1),c=pg(p,k+2); return !((a<b&&b<c)||(a>b&&b>c)); }
static inline u64 applyR(u64 p,int k){ u64 q=psw(p,k,k+1); if(inR(q,k)) return q; return psw(p,k+1,k+2); }
struct HS{ std::vector<u64> a,b; u64 m; size_t c;
  void init(size_t cap){size_t s=64;while(s<cap*2)s<<=1;a.assign(s,~0ULL);b.assign(s,0);m=s-1;c=0;}
  static inline u64 h(u64 x,u64 y){u64 k=x*0x9E3779B97F4A7C15ULL^(y+0x632BE59BD9B4E019ULL+(x<<6)+(x>>2));k^=k>>31;k*=0xBF58476D1CE4E5B9ULL;k^=k>>29;return k;}
  bool ins(u64 x,u64 y){ if((c+1)*2>a.size()) grow(); u64 i=h(x,y)&m; while(a[i]!=~0ULL){ if(a[i]==x&&b[i]==y) return false; i=(i+1)&m;} a[i]=x;b[i]=y;c++; return true;}
  void grow(){auto oa=a,ob=b; init(oa.size()); for(size_t i=0;i<oa.size();i++) if(oa[i]!=~0ULL) ins(oa[i],ob[i]);}
};
struct Res{ char code; int n; u64 x,w; size_t cls; };
static size_t CAP=2000000;
// classify one pair in S_n (x,w comparable not required)
static Res classify(int n,u64 x,u64 w){
    HS hs; hs.init(256);
    std::vector<std::pair<u64,u64>> q; q.push_back({x,w}); hs.ins(x,w);
    for(size_t h=0;h<q.size();h++){
        u64 u=q[h].first, v=q[h].second;
        // orient
        if(!leq(u,v,n)){ if(leq(v,u,n)) std::swap(u,v); else return {'Z',n,0,0,q.size()}; }
        int d=plen(v,n)-plen(u,n);
        if(d==1) return {'O',n,0,0,q.size()};
        if(d==0) return {'Z',n,0,0,q.size()}; // should not happen
        if(!extremal(u,v,n)) return {'Z',n,0,0,q.size()};
        int i=naked(u,v,n);
        if(i>=0){ // compress fully
            int m=n; u64 a=u,b=v;
            while((i=naked(a,b,m))>=0){ a=delpos(a,m,i); b=delpos(b,m,i); m--; }
            return {'C',m,a,b,q.size()};
        }
        u64 ui=pinv(q[h].first,n), vi=pinv(q[h].second,n);
        u64 U=q[h].first, V=q[h].second;
        for(int k=0;k+2<n;k++){
            if(inR(U,k)&&inR(V,k)){ u64 a=applyR(U,k), b=applyR(V,k); if(hs.ins(a,b)) q.push_back({a,b}); }
            if(inR(ui,k)&&inR(vi,k)){ u64 a=pinv(applyR(ui,k),n), b=pinv(applyR(vi,k),n); if(hs.ins(a,b)) q.push_back({a,b}); }
        }
        if(q.size()>CAP) return {'B',n,x,w,q.size()};
    }
    return {'I',n,x,w,q.size()};
}
static u64 parse(const char*s,int&n){n=(int)strlen(s);u64 p=0;for(int i=0;i<n;i++){char c=s[i];int v=(c>='0'&&c<='9')?c-'0':c-'a'+10;p|=(u64)v<<(4*i);}return p;}
static void fmt(char*b,u64 p,int n){for(int i=0;i<n;i++)b[i]="0123456789abcdef"[pg(p,i)];b[n]=0;}
int main(int argc,char**argv){
    const char*in=argv[1]; const char*out=argv[2]; int lowN=argc>3?atoi(argv[3]):9; if(argc>4) CAP=atol(argv[4]);
    FILE*fi=fopen(in,"r"); std::vector<std::string> lines; char buf[256];
    while(fgets(buf,sizeof buf,fi)){ size_t L=strlen(buf); while(L&&(buf[L-1]=='\n'||buf[L-1]=='\r'))buf[--L]=0; lines.emplace_back(buf);} fclose(fi);
    fprintf(stderr,"read %zu lines\n",lines.size());
    std::vector<std::string> res(lines.size());
    std::atomic<long long> cnt[8]; for(auto&c:cnt)c=0; std::atomic<long long> done(0);
    #pragma omp parallel for schedule(dynamic,256)
    for(long long li=0;li<(long long)lines.size();li++){
        char xs[32],ws[32]; int d,c,conn; sscanf(lines[li].c_str(),"%s %s %d %d %d",xs,ws,&d,&c,&conn);
        int n; u64 x=parse(xs,n),w; int n2; w=parse(ws,n2);
        std::string tag; int m=n; u64 a=x,b=w; char code;
        std::string path;
        while(true){
            Res r=classify(m,a,b);
            code=r.code;
            if(r.code=='C'){ path+="C"+std::to_string(r.n); m=r.n; a=r.x; b=r.w; if(m<=lowN){ code='L'; break;} continue; }
            break;
        }
        char o1[32],o2[32]; fmt(o1,a,m); fmt(o2,b,m);
        std::string s=lines[li]+" "+code+(path.empty()?"":":"+path);
        if(code=='I'||code=='B') s+=std::string(" ")+o1+" "+o2;
        res[li]=s;
        int ci= code=='Z'?0: code=='O'?1: code=='L'?2: code=='I'?3: code=='B'?4:5; cnt[ci]++;
        long long dd=++done; if(dd%200000==0) fprintf(stderr,"  %lld done\n",dd);
    }
    FILE*fo=fopen(out,"w"); for(auto&s:res){fputs(s.c_str(),fo);fputc('\n',fo);} fclose(fo);
    fprintf(stderr,"Z(mu=0)=%lld O(mu=1)=%lld L(reduces to S_<=%d, mu<=1)=%lld I(irreducible)=%lld B(big)=%lld other=%lld\n",
        (long long)cnt[0],(long long)cnt[1],lowN,(long long)cnt[2],(long long)cnt[3],(long long)cnt[4],(long long)cnt[5]);
}
