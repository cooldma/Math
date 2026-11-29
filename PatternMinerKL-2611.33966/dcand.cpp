// dcand.cpp -- fast enumeration of PatternMiner Conj. B.6.1 candidates in S_n (n<=12):
//   pairs x<w with d=l(w)-l(x) odd>=3, d = n + c(x^{-1}w) - 2, uncompressible, extremal.
// (With mu>0 and uncompressible, Lemma B.4.3 forces a connected transposition graph, and then
//  d=n+c-2 is exactly G=0.  Pairs with d=n+c-2 but k>=2 components have G=k-1>0; they are
//  flagged by the connectivity column and ignored downstream.)
// Extremality rds(w)<=rds(x), lds(w)<=lds(x) means w lies in a cell (A',B') with A'<=A, B'<=B
// where (A,B) is x's cell; we join cells via submask enumeration and length windows
// [l(x)+n-1, l(x)+2n-3].  All of S_n is held in RAM, bucketed by (DesR,DesL) then length.
// Output: canonical representatives under the 8-element symmetry group, one per line:
//   x w d c conn
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <atomic>
#include <string>
#include <chrono>
#include <omp.h>
typedef uint64_t u64; typedef uint32_t u32;
static int n;
static inline int pg(u64 p,int i){return (int)((p>>(4*i))&15);}
static inline u64 ps(u64 p,int i,int v){return (p&~(15ULL<<(4*i)))|((u64)v<<(4*i));}
static inline u64 psw(u64 p,int i,int j){int a=pg(p,i),b=pg(p,j);p=ps(p,i,b);return ps(p,j,a);}
static inline u64 pinv(u64 p){u64 r=0;for(int i=0;i<n;i++)r|=(u64)i<<(4*pg(p,i));return r;}
static inline u64 mul(u64 a,u64 b){u64 r=0;for(int i=0;i<n;i++)r|=(u64)pg(a,pg(b,i))<<(4*i);return r;}
static u64 W0;
static inline bool isrep(u64 x){ u64 a=pinv(x), b=mul(mul(W0,x),W0), c=pinv(b); return x<=a&&x<=b&&x<=c; }
static inline int ncyc(u64 p){int seen=0,c=0;for(int i=0;i<n;i++)if(!(seen>>i&1)){c++;int j=i;while(!(seen>>j&1)){seen|=1<<j;j=pg(p,j);}}return c;}
static inline bool leq(u64 x,u64 w){ int cx[17]={0},cw[17]={0};
    for(int i=0;i<n;i++){int a=pg(x,i),b=pg(w,i); for(int j=0;j<=a;j++)cx[j]++; for(int j=0;j<=b;j++)cw[j]++; for(int j=1;j<n;j++) if(cx[j]>cw[j]) return false;} return true; }
static inline bool uncompressible(u64 x,u64 w){
    for(int i=0;i<n;i++){int j=pg(x,i); if(pg(w,i)!=j) continue; int D=0; for(int k=0;k<i;k++){D+=(pg(w,k)>=j);D-=(pg(x,k)>=j);} if(D==0) return false;} return true; }
static int plen(u64 p){int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(pg(p,i)>pg(p,j))c++;return c;}
// connectivity of transposition graph via a greedy saturated chain x -> w
static bool connected_graph(u64 x,u64 w,int d){
    int par[16]; for(int i=0;i<n;i++)par[i]=i;
    auto f=[&](int a){while(par[a]!=a)a=par[a]=par[par[a]];return a;};
    u64 u=x;
    for(int s=0;s<d;s++){
        bool ok=false;
        for(int i=0;i<n&&!ok;i++){int mn=99; for(int j=i+1;j<n;j++){int ui=pg(u,i),uj=pg(u,j); if(uj>ui&&uj<mn){mn=uj; u64 v=psw(u,i,j); if(leq(v,w)){u=v; par[f(i)]=f(j); ok=true; break;}}}}
        if(!ok){fprintf(stderr,"chain fail\n");exit(1);}
    }
    int r=f(0); for(int i=1;i<n;i++) if(f(i)!=r) return false; return true;
}
int main(int argc,char**argv){
    n=atoi(argv[1]); const char*out=argv[2];
    auto T0=std::chrono::steady_clock::now();
    auto el=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-T0).count();};
    W0=0; for(int i=0;i<n;i++) W0=ps(W0,i,n-1-i);
    const int NB=n-1; const u32 NC=1u<<(2*NB); const int M=n*(n-1)/2+1;
    // count permutations
    u64 N=1; for(int i=2;i<=n;i++) N*=i;
    std::vector<u64> perm(N); std::vector<uint8_t> len(N); std::vector<u32> cell(N);
    // generate in parallel by first element blocks: lexicographic generation with next_permutation per prefix
    {
        u64 blk=N/n;
        #pragma omp parallel for schedule(static)
        for(int f=0;f<n;f++){
            int a[16]; a[0]=f; int k=1; for(int i=0;i<n;i++) if(i!=f) a[k++]=i;
            u64 idx=(u64)f*blk;
            do{ u64 p=0; for(int i=0;i<n;i++) p|=(u64)a[i]<<(4*i); perm[idx]=p;
                int L=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) L+=(a[i]>a[j]); len[idx]=(uint8_t)L;
                int pos[16]; for(int i=0;i<n;i++) pos[a[i]]=i;
                u32 dr=0,dl=0; for(int s=0;s<n-1;s++){ if(a[s]>a[s+1]) dr|=1u<<s; if(pos[s]>pos[s+1]) dl|=1u<<s; }
                cell[idx]=dr|(dl<<NB); idx++;
            }while(std::next_permutation(a+1,a+n));
        }
    }
    fprintf(stderr,"[%.1fs] generated %llu perms\n",el(),(unsigned long long)N);
    // bucket by cell then length (counting sort by key=cell*M+len would be big for n=12: use two-pass)
    std::vector<u64> coff(NC+1,0);
    for(u64 i=0;i<N;i++) coff[cell[i]+1]++;
    for(u32 c=0;c<NC;c++) coff[c+1]+=coff[c];
    std::vector<u64> sp(N); std::vector<uint8_t> sl(N);
    { std::vector<u64> fill(coff.begin(),coff.end()-1); for(u64 i=0;i<N;i++){ u64 at=fill[cell[i]]++; sp[at]=perm[i]; sl[at]=len[i]; } }
    std::vector<u64>().swap(perm); std::vector<uint8_t>().swap(len); std::vector<u32>().swap(cell);
    // sort each cell by length (stable counting sort inside)
    #pragma omp parallel for schedule(dynamic,256)
    for(long long c=0;c<(long long)NC;c++){
        u64 a=coff[c],b=coff[c+1]; if(b-a<2) continue;
        std::vector<std::pair<uint8_t,u64>> tmp(b-a); for(u64 i=a;i<b;i++) tmp[i-a]={sl[i],sp[i]};
        std::sort(tmp.begin(),tmp.end());
        for(u64 i=a;i<b;i++){ sl[i]=tmp[i-a].first; sp[i]=tmp[i-a].second; }
    }
    std::vector<uint8_t> cmin(NC,255),cmax(NC,0);
    for(u32 c=0;c<NC;c++) if(coff[c+1]>coff[c]){ cmin[c]=sl[coff[c]]; cmax[c]=sl[coff[c+1]-1]; }
    fprintf(stderr,"[%.1fs] bucketed into cells\n",el());
    // list of x-cells
    std::vector<u32> xcells; for(u32 c=0;c<NC;c++) if(coff[c+1]>coff[c]) xcells.push_back(c);
    // heavy cells first for load balance: sort by popcount desc
    std::sort(xcells.begin(),xcells.end(),[&](u32 a,u32 b){return __builtin_popcount(a)>__builtin_popcount(b);});
    std::atomic<long long> checks(0), ncand(0), nconn(0), submasks(0);
    FILE*fo=fopen(out,"w");
    const u32 MASK=(1u<<NB)-1;
    std::atomic<long long> cellsDone(0);
    #pragma omp parallel
    {
        std::vector<u64> xr; std::vector<int> xl; char buf[128];
        long long lchecks=0,lsub=0; std::vector<std::string> lines;
        #pragma omp for schedule(dynamic,1)
        for(long long ci=0;ci<(long long)xcells.size();ci++){
            u32 c=xcells[ci]; u32 A=c&MASK, B=c>>NB;
            xr.clear(); xl.clear();
            for(u64 i=coff[c];i<coff[c+1];i++) if(isrep(sp[i])){ xr.push_back(sp[i]); xl.push_back(sl[i]); }
            if(xr.empty()) continue;
            int xlmin=xl.front(), xlmax=xl.back();
            int wlo=xlmin+n-1, whi=xlmax+2*n-3;
            // submasks A'<=A, B'<=B
            for(u32 a2=A;;a2=(a2-1)&A){
                for(u32 b2=B;;b2=(b2-1)&B){
                    u32 c2=a2|(b2<<NB); lsub++;
                    if(coff[c2+1]>coff[c2] && cmax[c2]>=wlo && cmin[c2]<=whi){
                        u64 base=coff[c2], end=coff[c2+1];
                        for(size_t k=0;k<xr.size();k++){
                            u64 x=xr[k]; int lx=xl[k];
                            int lo=lx+n-1, hi=lx+2*n-3;
                            // binary search lengths
                            u64 s=std::lower_bound(sl.begin()+base,sl.begin()+end,(uint8_t)lo)-sl.begin();
                            u64 xinv=pinv(x);
                            for(u64 t=s;t<end && sl[t]<=hi;t++){
                                int d=sl[t]-lx; if(!(d&1)) continue;
                                u64 w=sp[t]; lchecks++;
                                if(ncyc(mul(xinv,w))!=d-n+2) continue;
                                if(!uncompressible(x,w)) continue;
                                if(!leq(x,w)) continue;
                                // canonical under 8-group (lower element must be an x-rep)
                                std::pair<u64,u64> P0={x,w};
                                u64 xI=pinv(x), wI=pinv(w);
                                std::pair<u64,u64> cs[8]={P0,{xI,wI},{mul(W0,w),mul(W0,x)},{mul(w,W0),mul(x,W0)},{0,0},{0,0},{mul(mul(W0,x),W0),mul(mul(W0,w),W0)},{0,0}};
                                cs[4]={pinv(cs[2].first),pinv(cs[2].second)}; cs[5]={pinv(cs[3].first),pinv(cs[3].second)}; cs[7]={pinv(cs[6].first),pinv(cs[6].second)};
                                bool canon=true; for(auto&q:cs) if(isrep(q.first) && q<P0){canon=false;break;}
                                if(!canon) continue;
                                bool conn=connected_graph(x,w,d);
                                int p=0; for(int i=0;i<n;i++)buf[p++]="0123456789abcdef"[pg(x,i)]; buf[p++]=' ';
                                for(int i=0;i<n;i++)buf[p++]="0123456789abcdef"[pg(w,i)];
                                p+=sprintf(buf+p," %d %d %d",d,d-n+2,conn?1:0); buf[p]=0;
                                lines.emplace_back(buf);
                            }
                        }
                    }
                    if(b2==0) break;
                }
                if(a2==0) break;
            }
            long long cd=++cellsDone;
            if(cd%20000==0){
                #pragma omp critical
                fprintf(stderr,"[%.1fs] cells %lld/%zu\n",el(),cd,xcells.size());
            }
            if(lines.size()>4096){
                #pragma omp critical
                { for(auto&s:lines){fputs(s.c_str(),fo);fputc('\n',fo);} ncand+=lines.size(); }
                lines.clear();
            }
        }
        #pragma omp critical
        { for(auto&s:lines){fputs(s.c_str(),fo);fputc('\n',fo);} ncand+=lines.size(); checks+=lchecks; submasks+=lsub; }
    }
    fclose(fo);
    fprintf(stderr,"[%.1fs] done: submask-cells=%lld pair-checks=%lld candidates=%lld\n",el(),(long long)submasks,(long long)checks,(long long)ncand);
}
