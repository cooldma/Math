// klr.cpp -- INDEPENDENT second implementation of P_{x,w} (S_n, n<=12) for verification.
// Differs from klint.cpp in every step:
//   * interval [x,w] found by brute force: scan all of S_n, test x<=u<=w with the tableau criterion
//   * R-polynomials by the classical recursion (Humphreys 7.5 / Bjorner-Brenti 5.1):
//       R_{u,v}=0 if u!<=v, 1 if u=v; pick s in rds(v):
//       us<u : R_{u,v}=R_{us,vs};   us>u : R_{u,v}=(q-1)R_{u,vs}+q R_{us,vs}
//     memoised, exact signed 64-bit with overflow traps
//   * KL inversion  q^{l(w)-l(u)} P_{u,w}(1/q) = sum_{u<=z<=w} R_{u,z} P_{z,w}, solved for every u in [x,w]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <algorithm>
typedef uint64_t u64; typedef int64_t i64;
static int n;
static int pg(u64 p,int i){return (int)((p>>(4*i))&15);}
static u64 sw(u64 p,int i,int j){int a=pg(p,i),b=pg(p,j);p&=~(15ULL<<(4*i));p&=~(15ULL<<(4*j));return p|((u64)b<<(4*i))|((u64)a<<(4*j));}
static int L(u64 p){int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)c+=pg(p,i)>pg(p,j);return c;}
static bool tab(u64 x,u64 w){ // tableau criterion
    for(int k=1;k<n;k++){int a[16],b[16];for(int i=0;i<k;i++){a[i]=pg(x,i);b[i]=pg(w,i);} std::sort(a,a+k);std::sort(b,b+k); for(int i=0;i<k;i++) if(a[i]>b[i]) return false;}
    return true;
}
typedef std::vector<i64> Poly;
static i64 ad(i64 a,i64 b){i64 r; if(__builtin_add_overflow(a,b,&r)){fprintf(stderr,"overflow\n");exit(2);} return r;}
static i64 ml(i64 a,i64 b){i64 r; if(__builtin_mul_overflow(a,b,&r)){fprintf(stderr,"overflow\n");exit(2);} return r;}
struct H{size_t operator()(const std::pair<u64,u64>&p)const{return p.first*0x9E3779B97F4A7C15ULL ^ (p.second+0x7F4A7C15ULL+(p.first<<7));}};
static std::unordered_map<std::pair<u64,u64>,Poly,H> memo;
static const Poly& R(u64 u,u64 v){
    static const Poly ZERO={}, ONE={1};
    if(u==v) return ONE;
    auto key=std::make_pair(u,v); auto it=memo.find(key); if(it!=memo.end()) return it->second;
    Poly res;
    if(L(v)<=L(u) || !tab(u,v)) { res={}; }
    else{
        int s=0; while(!(pg(v,s)>pg(v,s+1))) s++;
        u64 us=sw(u,s,s+1), vs=sw(v,s,s+1);
        if(pg(u,s)>pg(u,s+1)) res=R(us,vs);
        else{
            Poly a=R(u,vs), b=R(us,vs); // (q-1)a + q b
            res.assign(std::max(a.size()+1,b.size()+1),0);
            for(size_t i=0;i<a.size();i++){ res[i+1]=ad(res[i+1],a[i]); res[i]=ad(res[i],-a[i]); }
            for(size_t i=0;i<b.size();i++) res[i+1]=ad(res[i+1],b[i]);
            while(!res.empty()&&res.back()==0) res.pop_back();
        }
    }
    return memo.emplace(key,res).first->second;
}
int main(int argc,char**argv){
    auto parse=[&](const char*s){n=strlen(s);u64 p=0;for(int i=0;i<n;i++){char c=s[i];int v=c<='9'?c-'0':c-'a'+10;p|=(u64)v<<(4*i);}return p;};
    u64 x=parse(argv[1]), w=parse(argv[2]);
    // brute-force interval
    std::vector<u64> I; int a[16]; for(int i=0;i<n;i++)a[i]=i;
    do{ u64 p=0; for(int i=0;i<n;i++) p|=(u64)a[i]<<(4*i); if(tab(x,p)&&tab(p,w)) I.push_back(p);}while(std::next_permutation(a,a+n));
    std::sort(I.begin(),I.end(),[&](u64 p,u64 q){return L(p)>L(q);}); // decreasing length
    int lw=L(w);
    std::unordered_map<u64,Poly> P; P[w]={1};
    for(u64 u:I){ if(u==w) continue;
        int d=lw-L(u);
        // S(q)=sum_{u<z<=w} R_{u,z} P_{z,w};  P_{u,w} = -(S truncated to deg <= (d-1)/2)
        Poly S(d+2,0);
        for(u64 z:I){ if(z==u || L(z)<=L(u)) continue; const Poly&r=R(u,z); if(r.empty()) continue; const Poly&pz=P[z];
            for(size_t i=0;i<r.size();i++) for(size_t j=0;j<pz.size();j++) if(i+j<S.size()) S[i+j]=ad(S[i+j],ml(r[i],pz[j])); }
        Poly pu; for(int t=0;t<=(d-1)/2;t++) pu.push_back(-S[t]);
        // consistency: q^d pu(1/q) - pu(q) must equal S exactly (all degrees)
        Poly chk(d+2,0); for(size_t t=0;t<pu.size();t++){ chk[d-t]=ad(chk[d-t],pu[t]); chk[t]=ad(chk[t],-pu[t]); }
        for(int t=0;t<=d;t++) if(chk[t]!=S[t]){fprintf(stderr,"inversion inconsistency at u, degree %d\n",t);exit(3);}
        while(pu.size()>1&&pu.back()==0) pu.pop_back();
        P[u]=pu;
    }
    Poly&px=P[x]; printf("|[x,w]|=%zu  memo=%zu  P_{x,w}=",I.size(),memo.size());
    for(size_t i=0;i<px.size();i++) printf("%s%lld",i?",":"",(long long)px[i]); printf("\n");
}
