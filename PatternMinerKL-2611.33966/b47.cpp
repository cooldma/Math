// b47.cpp -- memory-lean, length-restricted enumerator for PatternMiner Conj. B.4.7 / B.6.1 classes,
// fused with the LS-class mu-reduction of reduce.cpp.
//   b47 n d out [lowN=9] [cap=2000000]
// Enumerates canonical (8-group) reps of pairs x<w in S_n with l(w)-l(x)=d (odd), c(x^{-1}w)=d-n+2,
// uncompressible, extremal (descent-cell join), connected transposition graph (G=0), then classifies
// each by BFS over its Lascoux-Schutzenberger class (Facts 5,7,8 of Warrington):
//   Z: mu=0   O: mu=1   L: reduces into S_{<=lowN} => mu<=1   I/B: needs exact mu (rep printed)
// Only I/B lines are written:  x w d c conn CODE[:path] m x' w'   (mu(x,w)=mu(x',w'), x',w' in S_m)
// Memory: S_n stored once, bucketed in place (two-pass counting): 9 bytes/perm (4.3 GB for n=12).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <mutex>
#include <shared_mutex>
#include <unordered_map>
#include <omp.h>
typedef uint64_t u64; typedef uint32_t u32;
static inline int pg(u64 p,int i){return (int)((p>>(4*i))&15);}
static inline u64 ps(u64 p,int i,int v){return (p&~(15ULL<<(4*i)))|((u64)v<<(4*i));}
static inline u64 psw(u64 p,int i,int j){int a=pg(p,i),b=pg(p,j);p=ps(p,i,b);return ps(p,j,a);}
static inline u64 pinv(u64 p,int n){u64 r=0;for(int i=0;i<n;i++)r|=(u64)i<<(4*pg(p,i));return r;}
static inline u64 mul(u64 a,u64 b,int n){u64 r=0;for(int i=0;i<n;i++)r|=(u64)pg(a,pg(b,i))<<(4*i);return r;}
static inline int plen(u64 p,int n){int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)c+=(pg(p,i)>pg(p,j));return c;}
static inline int ncyc(u64 p,int n){int seen=0,c=0;for(int i=0;i<n;i++)if(!(seen>>i&1)){c++;int j=i;while(!(seen>>j&1)){seen|=1<<j;j=pg(p,j);}}return c;}
static inline bool leq(u64 x,u64 w,int n){ int cx[17]={0},cw[17]={0};
    for(int i=0;i<n;i++){int a=pg(x,i),b=pg(w,i); for(int j=0;j<=a;j++)cx[j]++; for(int j=0;j<=b;j++)cw[j]++; for(int j=1;j<n;j++) if(cx[j]>cw[j]) return false;} return true; }
static inline bool extremal(u64 x,u64 w,int n){ u64 xi=pinv(x,n),wi=pinv(w,n);
    for(int s=0;s+1<n;s++){ if(pg(w,s)>pg(w,s+1) && !(pg(x,s)>pg(x,s+1))) return false; if(pg(wi,s)>pg(wi,s+1) && !(pg(xi,s)>pg(xi,s+1))) return false; } return true; }
static inline int naked(u64 x,u64 w,int n){
    for(int i=0;i<n;i++){int j=pg(x,i); if(pg(w,i)!=j) continue; int D=0; for(int k=0;k<i;k++){D+=(pg(w,k)>=j);D-=(pg(x,k)>=j);} if(D==0) return i;} return -1; }
static inline u64 delpos(u64 p,int n,int i){ int j=pg(p,i); u64 r=0; int t=0; for(int k=0;k<n;k++) if(k!=i){ int v=pg(p,k); r|=(u64)(v-(v>j))<<(4*t); t++; } return r; }
static inline bool inR(u64 p,int k){ int a=pg(p,k),b=pg(p,k+1),c=pg(p,k+2); return !((a<b&&b<c)||(a>b&&b>c)); }
static inline u64 applyR(u64 p,int k){ u64 q=psw(p,k,k+1); if(inR(q,k)) return q; return psw(p,k+1,k+2); }
static bool connected_graph(u64 x,u64 w,int d,int n){
    int par[16]; for(int i=0;i<n;i++)par[i]=i;
    auto f=[&](int a){while(par[a]!=a)a=par[a]=par[par[a]];return a;};
    u64 u=x;
    for(int s=0;s<d;s++){
        bool ok=false;
        for(int i=0;i<n&&!ok;i++){int mn=99; for(int j=i+1;j<n;j++){int ui=pg(u,i),uj=pg(u,j); if(uj>ui&&uj<mn){mn=uj; u64 v=psw(u,i,j); if(leq(v,w,n)){u=v; par[f(i)]=f(j); ok=true; break;}}}}
        if(!ok){fprintf(stderr,"chain fail\n");exit(1);}
    }
    int r=f(0); for(int i=1;i<n;i++) if(f(i)!=r) return false; return true;
}
struct HS{ std::vector<u64> a,b; u64 m; size_t c;
  void init(size_t cap){size_t s=64;while(s<cap*2)s<<=1;a.assign(s,~0ULL);b.assign(s,0);m=s-1;c=0;}
  static inline u64 h(u64 x,u64 y){u64 k=x*0x9E3779B97F4A7C15ULL^(y+0x632BE59BD9B4E019ULL+(x<<6)+(x>>2));k^=k>>31;k*=0xBF58476D1CE4E5B9ULL;k^=k>>29;return k;}
  bool ins(u64 x,u64 y){ if((c+1)*2>a.size()) grow(); u64 i=h(x,y)&m; while(a[i]!=~0ULL){ if(a[i]==x&&b[i]==y) return false; i=(i+1)&m;} a[i]=x;b[i]=y;c++; return true;}
  void grow(){auto oa=a,ob=b; init(oa.size()); for(size_t i=0;i<oa.size();i++) if(oa[i]!=~0ULL) ins(oa[i],ob[i]);}
};
// ---- global cache of fully-enumerated irreducible classes: member -> rep index
struct PK{u64 x,w; bool operator==(const PK&o)const{return x==o.x&&w==o.w;}};
struct PKH{size_t operator()(const PK&p)const{return HS::h(p.x,p.w);}};
static std::unordered_map<PK,u32,PKH> gcache; static std::shared_mutex gmu;
struct Rep{int m; u64 x,w; char code;}; static std::vector<Rep> reps;
static size_t CAP=2000000;
struct Res{ char code; int n; u64 x,w; };
// keys carry the level m in the top nibbles (48 bits used for m<=12)
static inline u64 tag(u64 p,int m){return p|((u64)m<<56);}
static Res classify(int n,u64 x,u64 w){
    { std::shared_lock<std::shared_mutex> lk(gmu); auto it=gcache.find({tag(x,n),w}); if(it!=gcache.end()){ Rep&r=reps[it->second]; return {r.code,r.m,r.x,r.w}; } }
    HS hs; hs.init(256);
    std::vector<std::pair<u64,u64>> q; q.push_back({x,w}); hs.ins(x,w);
    for(size_t h=0;h<q.size();h++){
        u64 u=q[h].first, v=q[h].second;
        if(!leq(u,v,n)){ if(leq(v,u,n)) std::swap(u,v); else return {'Z',n,0,0}; }
        int d=plen(v,n)-plen(u,n);
        if(d==1) return {'O',n,0,0};
        if(d==0) return {'Z',n,0,0};
        if(!extremal(u,v,n)) return {'Z',n,0,0};
        int i=naked(u,v,n);
        if(i>=0){ int m=n; u64 a=u,b=v; while((i=naked(a,b,m))>=0){ a=delpos(a,m,i); b=delpos(b,m,i); m--; } return {'C',m,a,b}; }
        u64 U=q[h].first, V=q[h].second; u64 ui=pinv(U,n), vi=pinv(V,n);
        for(int k=0;k+2<n;k++){
            if(inR(U,k)&&inR(V,k)){ u64 a=applyR(U,k), b=applyR(V,k); if(hs.ins(a,b)) q.push_back({a,b}); }
            if(inR(ui,k)&&inR(vi,k)){ u64 a=pinv(applyR(ui,k),n), b=pinv(applyR(vi,k),n); if(hs.ins(a,b)) q.push_back({a,b}); }
        }
        if(q.size()>CAP) return {'B',n,x,w};
    }
    // irreducible: cache every member
    { std::unique_lock<std::shared_mutex> lk(gmu);
      auto it=gcache.find({tag(x,n),w}); if(it!=gcache.end()){ Rep&r=reps[it->second]; return {r.code,r.m,r.x,r.w}; }
      u32 id=(u32)reps.size(); reps.push_back({n,x,w,'I'});
      for(auto&p:q) gcache[{tag(p.first,n),p.second}]=id; }
    return {'I',n,x,w};
}
static void fmt(char*b,u64 p,int n){for(int i=0;i<n;i++)b[i]="0123456789abcdef"[pg(p,i)];b[n]=0;}
// diff mode:  b47 diff n in out [lowN]
//   in lines: x w mu   (pairs in S_n with known mu(x,w))
//   for each of the 8 symmetry images (x',w') that satisfies the B.4.7 hypotheses and each common right
//   descent s of (x',w'), reduce (x's,w's) through its LS-class and print
//   x w mu img s x's w's CODE m x'' w''   (mu(x's,w's) = 0 for Z/'-', else = mu(x'',w'') in S_m)
//   (lowN defaults to 1: no "L" shortcut, so every nonzero mu(x's,w's) gets an explicit pair to evaluate)
static int diff_main(int argc,char**argv){
    int n=atoi(argv[2]); FILE*fi=fopen(argv[3],"r"); FILE*fo=fopen(argv[4],"w"); int lowN=argc>5?atoi(argv[5]):1;
    u64 W0=0; for(int i=0;i<n;i++) W0=ps(W0,i,n-1-i);
    auto parse=[&](const char*s){u64 p=0;for(int i=0;i<n;i++){char c=s[i];int v=(c>='0'&&c<='9')?c-'0':c-'a'+10;p|=(u64)v<<(4*i);}return p;};
    char xs[64],ws[64]; int mu; long long nimg=0,nhyp=0,ns=0;
    while(fscanf(fi,"%s %s %d",xs,ws,&mu)==3){
        u64 x=parse(xs),w=parse(ws);
        std::pair<u64,u64> cs[8]={{x,w},{pinv(x,n),pinv(w,n)},{mul(W0,w,n),mul(W0,x,n)},{mul(w,W0,n),mul(x,W0,n)},{0,0},{0,0},{mul(mul(W0,x,n),W0,n),mul(mul(W0,w,n),W0,n)},{0,0}};
        cs[4]={pinv(cs[2].first,n),pinv(cs[2].second,n)}; cs[5]={pinv(cs[3].first,n),pinv(cs[3].second,n)}; cs[7]={pinv(cs[6].first,n),pinv(cs[6].second,n)};
        for(int g=0;g<8;g++){ u64 a=cs[g].first,b=cs[g].second; nimg++;
            int d=plen(b,n)-plen(a,n);
            bool hyp= leq(a,b,n) && naked(a,b,n)<0 && ncyc(mul(pinv(a,n),b,n),n)==d-n+2 && connected_graph(a,b,d,n);
            if(!hyp){ fprintf(stderr,"image %d of %s %s fails hypotheses\n",g,xs,ws); continue; } nhyp++;
            for(int s=0;s+1<n;s++){
                if(!(pg(a,s)>pg(a,s+1) && pg(b,s)>pg(b,s+1))) continue; ns++;
                u64 as=psw(a,s,s+1), bs=psw(b,s,s+1);
                int m=n; u64 p=as,q=bs; char code;
                while(true){ Res r=classify(m,p,q); code=r.code;
                    if(r.code=='C'){ m=r.n; p=r.x; q=r.w; if(m<=lowN){code='L';break;} continue; }
                    if(r.code=='I'||r.code=='B'){ m=r.n; p=r.x; q=r.w; }
                    break; }
                char o[6][32]; fmt(o[2],as,n); fmt(o[3],bs,n); fmt(o[4],p,m); fmt(o[5],q,m);
                bool triv=(code=='Z'||code=='O');
                fprintf(fo,"%s %s %d %d %d %s %s %c %d %s %s\n",xs,ws,mu,g,s,o[2],o[3],code,m,triv?"-":o[4],triv?"-":o[5]);
            }
        }
    }
    fclose(fo); fprintf(stderr,"images=%lld satisfying hypotheses=%lld (image,s) pairs=%lld\n",nimg,nhyp,ns); return 0;
}
int main(int argc,char**argv){
    if(argc>1 && !strcmp(argv[1],"diff")) return diff_main(argc,argv);
    if(argc<4){fprintf(stderr,"usage: b47 n d out [lowN] [cap]\n");return 1;}
    const int n=atoi(argv[1]), D=atoi(argv[2]); const char*out=argv[3]; const int lowN=argc>4?atoi(argv[4]):9; if(argc>5) CAP=atol(argv[5]);
    auto T0=std::chrono::steady_clock::now();
    auto el=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-T0).count();};
    u64 W0=0; for(int i=0;i<n;i++) W0=ps(W0,i,n-1-i);
    auto isrep=[&](u64 x){ u64 a=pinv(x,n), b=mul(mul(W0,x,n),W0,n), c=pinv(b,n); return x<=a&&x<=b&&x<=c; };
    const int NB=n-1; const u32 NC=1u<<(2*NB);
    u64 N=1; for(int i=2;i<=n;i++) N*=i;
    // tasks = ordered prefixes (f0,f1)
    std::vector<std::pair<int,int>> tasks; for(int a=0;a<n;a++)for(int b=0;b<n;b++) if(a!=b) tasks.push_back({a,b});
    auto gen=[&](auto&&body){
        #pragma omp parallel for schedule(dynamic,1)
        for(int t=0;t<(int)tasks.size();t++){
            int a[16]; a[0]=tasks[t].first; a[1]=tasks[t].second; int k=2; for(int i=0;i<n;i++) if(i!=a[0]&&i!=a[1]) a[k++]=i;
            do{ u64 p=0; for(int i=0;i<n;i++) p|=(u64)a[i]<<(4*i);
                int L=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) L+=(a[i]>a[j]);
                int pos[16]; for(int i=0;i<n;i++) pos[a[i]]=i;
                u32 dr=0,dl=0; for(int s=0;s<n-1;s++){ if(a[s]>a[s+1]) dr|=1u<<s; if(pos[s]>pos[s+1]) dl|=1u<<s; }
                body(p,L,dr|(dl<<NB));
            }while(std::next_permutation(a+2,a+n));
        }
    };
    std::vector<u64> coff(NC+1,0);
    gen([&](u64,int,u32 c){ __atomic_fetch_add(&coff[c+1],1,__ATOMIC_RELAXED); });
    for(u32 c=0;c<NC;c++) coff[c+1]+=coff[c];
    fprintf(stderr,"[%.1fs] counted %llu perms\n",el(),(unsigned long long)coff[NC]);
    std::vector<u64> sp(N); std::vector<uint8_t> sl(N);
    { std::vector<u64> fill(coff.begin(),coff.end()-1);
      gen([&](u64 p,int L,u32 c){ u64 at=__atomic_fetch_add(&fill[c],1,__ATOMIC_RELAXED); sp[at]=p; sl[at]=(uint8_t)L; }); }
    #pragma omp parallel for schedule(dynamic,256)
    for(long long c=0;c<(long long)NC;c++){
        u64 a=coff[c],b=coff[c+1]; if(b-a<2) continue;
        std::vector<std::pair<uint8_t,u64>> tmp(b-a); for(u64 i=a;i<b;i++) tmp[i-a]={sl[i],sp[i]};
        std::sort(tmp.begin(),tmp.end());
        for(u64 i=a;i<b;i++){ sl[i]=tmp[i-a].first; sp[i]=tmp[i-a].second; }
    }
    std::vector<uint8_t> cmin(NC,255),cmax(NC,0);
    for(u32 c=0;c<NC;c++) if(coff[c+1]>coff[c]){ cmin[c]=sl[coff[c]]; cmax[c]=sl[coff[c+1]-1]; }
    fprintf(stderr,"[%.1fs] bucketed\n",el());
    std::vector<u32> xcells; for(u32 c=0;c<NC;c++) if(coff[c+1]>coff[c]) xcells.push_back(c);
    std::sort(xcells.begin(),xcells.end(),[&](u32 a,u32 b){return __builtin_popcount(a)>__builtin_popcount(b);});
    std::atomic<long long> cnt[8]; for(auto&c:cnt)c=0; std::atomic<long long> ncand(0),nconn(0),cellsDone(0);
    FILE*fo=fopen(out,"w"); std::mutex fmu;
    const u32 MASK=(1u<<NB)-1;
    #pragma omp parallel
    {
        std::vector<u64> xr; std::vector<int> xl; std::vector<std::string> lines; char buf[256];
        #pragma omp for schedule(dynamic,1)
        for(long long ci=0;ci<(long long)xcells.size();ci++){
            u32 c=xcells[ci]; u32 A=c&MASK, B=c>>NB;
            xr.clear(); xl.clear();
            for(u64 i=coff[c];i<coff[c+1];i++) if(isrep(sp[i])){ xr.push_back(sp[i]); xl.push_back(sl[i]); }
            if(!xr.empty()){
            int wlo=xl.front()+D, whi=xl.back()+D;
            for(u32 a2=A;;a2=(a2-1)&A){
                for(u32 b2=B;;b2=(b2-1)&B){
                    u32 c2=a2|(b2<<NB);
                    if(coff[c2+1]>coff[c2] && cmax[c2]>=wlo && cmin[c2]<=whi){
                        u64 base=coff[c2], end=coff[c2+1];
                        for(size_t k=0;k<xr.size();k++){
                            u64 x=xr[k]; int lw=xl[k]+D; if(lw<cmin[c2]||lw>cmax[c2]) continue;
                            u64 s=std::lower_bound(sl.begin()+base,sl.begin()+end,(uint8_t)lw)-sl.begin();
                            u64 xinv=pinv(x,n);
                            for(u64 t=s;t<end && sl[t]==lw;t++){
                                u64 w=sp[t];
                                if(ncyc(mul(xinv,w,n),n)!=D-n+2) continue;
                                if(naked(x,w,n)>=0) continue;
                                if(!leq(x,w,n)) continue;
                                std::pair<u64,u64> P0={x,w};
                                u64 xI=pinv(x,n), wI=pinv(w,n);
                                std::pair<u64,u64> cs[8]={P0,{xI,wI},{mul(W0,w,n),mul(W0,x,n)},{mul(w,W0,n),mul(x,W0,n)},{0,0},{0,0},{mul(mul(W0,x,n),W0,n),mul(mul(W0,w,n),W0,n)},{0,0}};
                                cs[4]={pinv(cs[2].first,n),pinv(cs[2].second,n)}; cs[5]={pinv(cs[3].first,n),pinv(cs[3].second,n)}; cs[7]={pinv(cs[6].first,n),pinv(cs[6].second,n)};
                                bool canon=true; for(auto&q:cs) if(isrep(q.first) && q<P0){canon=false;break;}
                                if(!canon) continue;
                                ncand++;
                                if(!connected_graph(x,w,D,n)) continue;
                                nconn++;
                                // classify (recursing through compressions)
                                int m=n; u64 a=x,b=w; char code; std::string path;
                                while(true){ Res r=classify(m,a,b); code=r.code;
                                    if(r.code=='C'){ path+="C"+std::to_string(r.n); m=r.n; a=r.x; b=r.w; if(m<=lowN){code='L';break;} continue; }
                                    if(r.code=='I'||r.code=='B'){ m=r.n; a=r.x; b=r.w; }
                                    break; }
                                int cix= code=='Z'?0: code=='O'?1: code=='L'?2: code=='I'?3: code=='B'?4:5; cnt[cix]++;
                                if(code=='I'||code=='B'){
                                    char o1[32],o2[32],o3[32],o4[32]; fmt(o1,x,n); fmt(o2,w,n); fmt(o3,a,m); fmt(o4,b,m);
                                    snprintf(buf,sizeof buf,"%s %s %d %d 1 %c%s%s %d %s %s",o1,o2,D,D-n+2,code,path.empty()?"":":",path.c_str(),m,o3,o4);
                                    lines.emplace_back(buf);
                                }
                            }
                        }
                    }
                    if(b2==0) break;
                }
                if(a2==0) break;
            }
            }
            long long cd=++cellsDone;
            if(cd%100000==0){ std::lock_guard<std::mutex> lk(fmu);
                fprintf(stderr,"[%.1fs] cells %lld/%zu cand=%lld conn=%lld Z=%lld L=%lld I=%lld B=%lld classes=%zu\n",el(),cd,xcells.size(),
                    (long long)ncand,(long long)nconn,(long long)cnt[0],(long long)cnt[2],(long long)cnt[3],(long long)cnt[4],reps.size()); }
            if(lines.size()>1024){ std::lock_guard<std::mutex> lk(fmu); for(auto&s:lines){fputs(s.c_str(),fo);fputc('\n',fo);} fflush(fo); lines.clear(); }
        }
        std::lock_guard<std::mutex> lk(fmu); for(auto&s:lines){fputs(s.c_str(),fo);fputc('\n',fo);}
    }
    fclose(fo);
    fprintf(stderr,"[%.1fs] done n=%d d=%d: candidates=%lld connected=%lld  Z=%lld O=%lld L(S<=%d)=%lld I=%lld B=%lld other=%lld  irreducible classes cached=%zu\n",
        el(),n,D,(long long)ncand,(long long)nconn,(long long)cnt[0],(long long)cnt[1],lowN,(long long)cnt[2],(long long)cnt[3],(long long)cnt[4],(long long)cnt[5],reps.size());
}
