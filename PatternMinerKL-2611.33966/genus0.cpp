// genus0.cpp -- enumerate all pairs x<w in S_n with
//   * connected transposition graph on all n positions,
//   * G(x,w) = (d - n - c + 2)/2 = 0  (genus-0 factorization; c = #cycles of x^{-1}w),
//   * d = l(w)-l(x) odd >= 3,
//   * uncompressible (no common entry x(i)=w(i)=j with D_{x,w}(i,j)=0),
//   * extremal: rds(w) subset rds(x), lds(w) subset lds(x)  (otherwise mu(x,w)=0, Warrington Fact 5)
// i.e. exactly the pairs PatternMiner Conjecture B.6.1 (arXiv 2611.33966) speaks about with possibly mu>0.
// Output: canonical representatives under the 8-element symmetry group
//   (x,w)->(x^-1,w^-1), (w0 w, w0 x), (w w0, x w0)   (mu and G are invariant).
//
// Method: for every x (orbit reps under inverse & w0-conjugation), BFS upward through Bruhat covers
// w -> w t.  The genus is monotone along chains (G(a,b) <= G(x,w)), and one cover step raises it by
// one exactly when t joins two different cycles of x^{-1}w lying in the same graph component.  So
// genus-0 pairs are exactly those reachable by genus-preserving covers; we prune everything else.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <atomic>
#include <omp.h>
typedef uint64_t u64;
static int n;
static inline int pg(u64 p,int i){return (int)((p>>(4*i))&15);}
static inline u64 ps(u64 p,int i,int v){return (p&~(15ULL<<(4*i)))|((u64)v<<(4*i));}
static inline u64 psw(u64 p,int i,int j){int a=pg(p,i),b=pg(p,j);p=ps(p,i,b);return ps(p,j,a);}
static u64 pinv(u64 p){u64 r=0;for(int i=0;i<n;i++)r=ps(r,pg(p,i),i);return r;}
static int plen(u64 p){int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(pg(p,i)>pg(p,j))c++;return c;}
static u64 W0;
static u64 mul(u64 a,u64 b){u64 r=0;for(int i=0;i<n;i++)r=ps(r,i,pg(a,pg(b,i)));return r;} // (a b)(i)=a(b(i))
static bool isrep(u64 x){ u64 a=pinv(x), b=mul(mul(W0,x),W0), c=pinv(b); return x<=a&&x<=b&&x<=c; }
static int ncyc(u64 p){int seen=0,c=0;for(int i=0;i<n;i++)if(!(seen>>i&1)){c++;int j=i;while(!(seen>>j&1)){seen|=1<<j;j=pg(p,j);}}return c;}
static bool uncompressible(u64 x,u64 w){
    for(int i=0;i<n;i++){int j=pg(x,i); if(pg(w,i)!=j) continue; int D=0; for(int k=0;k<i;k++){D+=(pg(w,k)>=j);D-=(pg(x,k)>=j);} if(D==0) return false;}
    return true;
}
static bool extremal(u64 x,u64 w){
    u64 xi=pinv(x),wi=pinv(w);
    for(int s=0;s+1<n;s++){
        if(pg(w,s)>pg(w,s+1) && !(pg(x,s)>pg(x,s+1))) return false;
        if(pg(wi,s)>pg(wi,s+1) && !(pg(xi,s)>pg(xi,s+1))) return false;
    }
    return true;
}
struct HSet{ std::vector<u64> k; std::vector<u64> v; u64 m; size_t c;
  void init(size_t cap){size_t s=64;while(s<cap*2)s<<=1;k.assign(s,~0ULL);v.assign(s,0);m=s-1;c=0;}
  static inline u64 h(u64 a){a^=a>>31;a*=0x9E3779B97F4A7C15ULL;a^=a>>29;return a;}
  bool insert(u64 key,u64 val){ if((c+1)*2>k.size()) grow(); u64 i=h(key)&m; while(k[i]!=~0ULL){ if(k[i]==key) return false; i=(i+1)&m;} k[i]=key; v[i]=val; c++; return true; }
  void grow(){ auto ok=k; auto ov=v; init(ok.size()); for(size_t i=0;i<ok.size();i++) if(ok[i]!=~0ULL) insert(ok[i],ov[i]); }
};
int main(int argc,char**argv){
    n=atoi(argv[1]); const char*out=argc>2?argv[2]:nullptr;
    int dmax_user = argc>3?atoi(argv[3]):1000;
    W0=0; for(int i=0;i<n;i++) W0=ps(W0,i,n-1-i);
    // all permutations
    std::vector<u64> all; {int a[16];for(int i=0;i<n;i++)a[i]=i; do{u64 p=0;for(int i=0;i<n;i++)p=ps(p,i,a[i]);all.push_back(p);}while(std::next_permutation(a,a+n));}
    // x orbit reps under inverse and w0-conjugation
    std::vector<u64> xs; for(u64 x:all) if(isrep(x)) xs.push_back(x);
    fprintf(stderr,"n=%d  |S_n|=%zu  x-reps=%zu\n",n,all.size(),xs.size());
    int dmax=std::min(2*n-3,dmax_user);
    std::atomic<long long> totalPairs(0), totalStates(0), nout(0);
    std::vector<long long> byd(64,0), byc(64,0);
    FILE*fo= out? fopen(out,"w"):nullptr;
    long long done=0;
    #pragma omp parallel
    {
        std::vector<u64> curW,curC,nxtW,nxtC; HSet hs; hs.init(1<<10);
        std::vector<long long> lbyd(64,0), lbyc(64,0);
        std::vector<std::pair<u64,u64>> lout;
        #pragma omp for schedule(dynamic,64)
        for(long long xi_=0;xi_<(long long)xs.size();xi_++){
            u64 x=xs[xi_]; u64 xinv=pinv(x);
            // comp labels packed: comp[i] = representative label (min index) in 4 bits
            u64 comp0=0; for(int i=0;i<n;i++) comp0=ps(comp0,i,i);
            curW.assign(1,x); curC.assign(1,comp0);
            for(int L=0;L<dmax;L++){
                nxtW.clear(); nxtC.clear(); hs.init(curW.size()*4+16);
                for(size_t a=0;a<curW.size();a++){
                    u64 w=curW[a], cp=curC[a];
                    u64 pi=mul(xinv,w); // x^{-1} w
                    // cycle label of each position
                    int cyc[16]; {int seen=0;for(int i=0;i<n;i++)if(!(seen>>i&1)){int j=i;while(!(seen>>j&1)){seen|=1<<j;cyc[j]=i;j=pg(pi,j);}}}
                    int wv[16]; for(int i=0;i<n;i++) wv[i]=pg(w,i);
                    for(int i=0;i<n;i++){ int mn=99;
                        for(int j=i+1;j<n;j++) if(wv[j]>wv[i] && wv[j]<mn){ mn=wv[j];
                            int ci=pg(cp,i), cj=pg(cp,j);
                            if(ci==cj && cyc[i]!=cyc[j]) continue; // genus would increase
                            u64 w2=psw(w,i,j);
                            u64 cp2=cp; if(ci!=cj){ int lo=std::min(ci,cj),hi=std::max(ci,cj); for(int k=0;k<n;k++) if(pg(cp2,k)==hi) cp2=ps(cp2,k,lo); }
                            if(hs.insert(w2,cp2)){ nxtW.push_back(w2); nxtC.push_back(cp2); }
                        }
                    }
                }
                std::swap(curW,nxtW); std::swap(curC,nxtC);
                totalStates+= curW.size();
                int d=L+1;
                if(d>=3 && (d&1)){
                    for(size_t a=0;a<curW.size();a++){
                        u64 w=curW[a], cp=curC[a];
                        bool conn=true; for(int k=0;k<n;k++) if(pg(cp,k)!=0){conn=false;break;}
                        if(!conn) continue;
                        if(!uncompressible(x,w)) continue;
                        if(!extremal(x,w)) continue;
                        // canonical under 8-group
                        u64 xI=pinv(x), wI=pinv(w);
                        std::pair<u64,u64> P0={x,w}, c1={xI,wI}, c2={mul(W0,w),mul(W0,x)}, c3={mul(w,W0),mul(x,W0)};
                        std::pair<u64,u64> c4={pinv(c2.first),pinv(c2.second)}, c5={pinv(c3.first),pinv(c3.second)};
                        std::pair<u64,u64> c6={mul(mul(W0,x),W0),mul(mul(W0,w),W0)}, c7={pinv(c6.first),pinv(c6.second)};
                        std::pair<u64,u64> cand[8]={P0,c1,c2,c3,c4,c5,c6,c7};
                        std::pair<u64,u64> m={~0ULL,~0ULL};
                        for(auto&q:cand) if(isrep(q.first) && q<m) m=q;
                        if(m!=P0) continue;
                        int c=ncyc(mul(xinv,w));
                        lbyd[d]++; lbyc[c]++;
                        lout.push_back(P0);
                    }
                }
                if(curW.empty()) break;
            }
            #pragma omp atomic
            done++;
        }
        #pragma omp critical
        {
            for(int i=0;i<64;i++){byd[i]+=lbyd[i];byc[i]+=lbyc[i];}
            if(fo){ for(auto&p:lout){ for(int i=0;i<n;i++)fputc("0123456789abcdef"[pg(p.first,i)],fo); fputc(' ',fo); for(int i=0;i<n;i++)fputc("0123456789abcdef"[pg(p.second,i)],fo); fputc('\n',fo);} }
            nout+=lout.size();
        }
    }
    if(fo) fclose(fo);
    fprintf(stderr,"BFS states=%lld  candidates (canonical)=%lld\n",(long long)totalStates,(long long)nout);
    for(int d=0;d<64;d++) if(byd[d]) fprintf(stderr,"  d=%d: %lld\n",d,byd[d]);
    for(int c=0;c<64;c++) if(byc[c]) fprintf(stderr,"  c=%d: %lld\n",c,byc[c]);
}
