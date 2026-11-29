// klint.cpp -- exact Kazhdan-Lusztig polynomial P_{x,w} for type A_{n-1} (S_n, n<=16),
// computed entirely inside the Bruhat interval [x,w]:
//   * enumerate I=[x,w] by upward covers from x (hash-indexed, packed 4-bit perms)
//   * Bruhat graph inside I, edges labelled by transposition (i,j) in lex order (a reflection order)
//   * Dyer: R~_{u,z}(t) = sum over label-increasing paths u->z of t^{len}
//     R_{u,z}(q) = sum_k r_k q^{(d-k)/2} (q-1)^k
//   * KL inversion: P_{u,w} = - low_{deg<=(d-1)/2}( sum_{u<z<=w} R_{u,z} P_{z,w} )
//   * only "extremal" u (rds(w) subset rds(u), lds(w) subset lds(u)) are solved;
//     others use P_{u,w}=P_{us,w} / P_{su,w}.
// Arithmetic is in Z/2^64 (ring ops only) -> exact since true coefficients are < 2^63.
//
// Library use: #include and call kl_interval(n,x,w,P,&stats). CLI: klint x w  (digits 0-9a-f, 0-indexed one-line).
#ifndef KLINT_LIB
#define KLINT_MAIN
#endif
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>

typedef uint64_t u64;
typedef uint32_t u32;

static inline int pget(u64 p,int i){return (int)((p>>(4*i))&15);}
static inline u64 pset(u64 p,int i,int v){return (p&~(15ULL<<(4*i)))|((u64)v<<(4*i));}
static inline u64 pswap(u64 p,int i,int j){int a=pget(p,i),b=pget(p,j);p=pset(p,i,b);return pset(p,j,a);}
static int plen(u64 p,int n){int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(pget(p,i)>pget(p,j))c++;return c;}
static u64 pinv(u64 p,int n){u64 r=0;for(int i=0;i<n;i++)r=pset(r,pget(p,i),i);return r;}

// Bruhat order: x<=w iff for all i,j: #{k<=i: x(k)>=j} <= #{k<=i: w(k)>=j}
static bool bruhat_leq(u64 x,u64 w,int n){
    int cx[17]={0},cw[17]={0}; // cumulative counts of values >= j among prefix
    for(int i=0;i<n;i++){
        int a=pget(x,i),b=pget(w,i);
        for(int j=0;j<=a;j++)cx[j]++;
        for(int j=0;j<=b;j++)cw[j]++;
        for(int j=1;j<n;j++) if(cx[j]>cw[j]) return false;
    }
    return true;
}

// simple open-addressing hash map u64 -> u32
struct HMap{
    std::vector<u64> keys; std::vector<u32> vals; u64 mask; size_t cnt=0;
    void init(size_t cap){size_t c=16;while(c<cap*2)c<<=1;keys.assign(c,~0ULL);vals.assign(c,0);mask=c-1;cnt=0;}
    static inline u64 h(u64 k){k^=k>>33;k*=0xff51afd7ed558ccdULL;k^=k>>33;k*=0xc4ceb9fe1a85ec53ULL;k^=k>>33;return k;}
    inline int64_t get(u64 k)const{u64 i=h(k)&mask;while(true){if(keys[i]==k)return vals[i];if(keys[i]==~0ULL)return -1;i=(i+1)&mask;}}
    inline bool put(u64 k,u32 v){ if((cnt+1)*2>keys.size()) grow(); u64 i=h(k)&mask;while(true){if(keys[i]==k)return false;if(keys[i]==~0ULL){keys[i]=k;vals[i]=v;cnt++;return true;}i=(i+1)&mask;}}
    void grow(){std::vector<u64> ok=keys;std::vector<u32> ov=vals;init(ok.size());for(size_t i=0;i<ok.size();i++)if(ok[i]!=~0ULL)put(ok[i],ov[i]);}
};

struct KLStats{ size_t N=0, E=0, extremal=0; double secs=0; };

// returns P_{x,w} coefficients (empty vector if x !<= w)
static std::vector<long long> kl_interval(int n,u64 x,u64 w,KLStats*st=nullptr){
    auto t0=std::chrono::steady_clock::now();
    std::vector<long long> res;
    if(!bruhat_leq(x,w,n)) return res;
    int lx=plen(x,n), lw=plen(w,n); int D=lw-lx;
    // label index for transposition (i,j), i<j, lex order
    int lab[16][16]; {int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)lab[i][j]=c++;}
    // ---- enumerate interval by levels
    std::vector<u64> el; std::vector<int> lev; HMap hm; hm.init(1024);
    el.push_back(x); lev.push_back(0); hm.put(x,0);
    std::vector<size_t> levStart={0};
    size_t cur=0;
    for(int L=0;L<D;L++){
        size_t a=levStart[L], b=el.size();
        levStart.push_back(b);
        for(size_t idx=a;idx<b;idx++){
            u64 u=el[idx];
            int uv[16];for(int i=0;i<n;i++)uv[i]=pget(u,i);
            for(int i=0;i<n;i++){
                int mn=16; // covers: u(i)<u(j), no k in (i,j) with u(i)<u(k)<u(j)
                for(int j=i+1;j<n;j++){
                    if(uv[j]>uv[i] && uv[j]<mn){
                        mn=uv[j];
                        u64 v=pswap(u,i,j);
                        if(hm.get(v)>=0) continue;
                        if(!bruhat_leq(v,w,n)) continue;
                        hm.put(v,(u32)el.size()); el.push_back(v); lev.push_back(L+1);
                    }
                }
            }
        }
    }
    levStart.push_back(el.size());
    size_t N=el.size();
    int64_t wi=hm.get(w); if(wi<0){fprintf(stderr,"internal: w not reached\n");exit(1);}
    // ---- Bruhat graph up-edges inside I (CSR), edges sorted by label
    std::vector<u32> eoff(N+1,0); std::vector<u32> eto; std::vector<uint8_t> elab;
    eto.reserve(N*8); elab.reserve(N*8);
    for(size_t a=0;a<N;a++){
        eoff[a]=(u32)eto.size();
        u64 u=el[a]; int uv[16];for(int i=0;i<n;i++)uv[i]=pget(u,i);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(uv[i]<uv[j]){
            u64 v=pswap(u,i,j); int64_t b=hm.get(v); if(b<0) continue;
            eto.push_back((u32)b); elab.push_back((uint8_t)lab[i][j]);
        }
    }
    eoff[N]=(u32)eto.size();
    size_t E=eto.size();
    // in-edges (CSR) sorted by label: store edge ids
    std::vector<u32> ioff(N+1,0), iedge(E);
    for(size_t e=0;e<E;e++) ioff[eto[e]+1]++;
    for(size_t a=0;a<N;a++) ioff[a+1]+=ioff[a];
    {std::vector<u32> fill(ioff.begin(),ioff.end()-1); for(size_t a=0;a<N;a++) for(u32 e=eoff[a];e<eoff[a+1];e++) iedge[fill[eto[e]]++]=e;}
    for(size_t a=0;a<N;a++) std::sort(iedge.begin()+ioff[a],iedge.begin()+ioff[a+1],[&](u32 p,u32 q){return elab[p]<elab[q];});
    // ---- descent data of w
    std::vector<int> rdw, ldw; {u64 wv=w, wiv=pinv(w,n); for(int s=0;s+1<n;s++){ if(pget(wv,s)>pget(wv,s+1)) rdw.push_back(s); if(pget(wiv,s)>pget(wiv,s+1)) ldw.push_back(s);} }
    // representative: rep[a] = index of extremal element with same P_{.,w}
    std::vector<int64_t> rep(N,-1);
    // process from top level down
    int H=(D-1)/2; int PL=H+1; // P has degree <= H for u<w
    std::vector<u64> Pc(N*(size_t)(PL),0); // P_{u,w} coefficients (mod 2^64)
    std::vector<uint8_t> done(N,0);
    // P_{w,w}=1
    Pc[(size_t)wi*PL+0]=1; done[wi]=1; rep[wi]=wi;
    // scratch for DP: per edge vector of length (D+1)
    std::vector<u64> ev(E*(size_t)(D+1));
    std::vector<int> touchedLev;
    size_t nextremal=0;
    // A[k][L] accum polys
    std::vector<u64> A((size_t)(D+1)*(D+1)*PL);
    // binomials for (q-1)^k
    std::vector<std::vector<long long>> binom(D+2,std::vector<long long>(D+2,0));
    for(int i=0;i<=D+1;i++){binom[i][0]=1;for(int j=1;j<=i;j++)binom[i][j]=binom[i-1][j-1]+(j<=i-1?binom[i-1][j]:0);}
    std::vector<u64> pref(D+1);
    std::vector<uint8_t> reach(N,0);
    std::vector<u32> esrc(E); for(size_t s2=0;s2<N;s2++) for(u32 e=eoff[s2];e<eoff[s2+1];e++) esrc[e]=(u32)s2;
    for(int L=D-1;L>=0;L--){
        for(size_t a=levStart[L];a<levStart[L+1];a++){
            u64 u=el[a]; u64 ui=pinv(u,n);
            // extremal reduction
            int64_t up=-1;
            for(int s:rdw) if(pget(u,s)<pget(u,s+1)){ up=hm.get(pswap(u,s,s+1)); break; }
            if(up<0) for(int s:ldw) if(pget(ui,s)<pget(ui,s+1)){ // s u: swap values s,s+1
                u64 v=u; int ps=pget(ui,s), ps1=pget(ui,s+1); v=pset(v,ps,s+1); v=pset(v,ps1,s); up=hm.get(v); break; }
            if(up>=0){ rep[a]=rep[up]; continue; } // upper level already done
            rep[a]=a; nextremal++;
            // DP over increasing paths from a (Dyer), levels L+1..D
            std::fill(A.begin(),A.end(),0);
            std::fill(reach.begin(),reach.end(),0);
            reach[a]=1;
            for(u32 e=eoff[a];e<eoff[a+1];e++){ u64*v=&ev[(size_t)e*(D+1)]; std::fill(v,v+D+1,0); v[1]=1; reach[eto[e]]=1; }
            {
                for(int L2=L+1;L2<=D;L2++){
                    for(size_t z=levStart[L2];z<levStart[L2+1];z++){
                        if(!reach[z]) continue;
                        u32 i0=ioff[z],i1=ioff[z+1];
                        u64 rk[64]; for(int k=0;k<=D;k++)rk[k]=0;
                        for(u32 ii=i0;ii<i1;ii++){ u32 e=iedge[ii]; if(!reach[esrc[e]]) continue; const u64*v=&ev[(size_t)e*(D+1)]; for(int k=1;k<=L2-L;k++) rk[k]+=v[k]; }
                        // accumulate into A: sum_k r_k * P_{z,w} at (k, L2)
                        int64_t rz=rep[z]; const u64*pz=&Pc[(size_t)rz*PL];
                        int degz = (z==(size_t)wi)?0:H;
                        for(int k=1;k<=L2-L;k++) if(rk[k]){ u64*Ak=&A[((size_t)k*(D+1)+L2)*PL]; for(int t=0;t<=degz;t++) Ak[t]+=rk[k]*pz[t]; }
                        if(L2==D) continue;
                        // forward: out-edges of z with label t' get sum of in-edge vectors (reachable) with label < t'
                        u32 o0=eoff[z],o1=eoff[z+1];
                        if(o0==o1) continue;
                        // merge in-edges sorted by label with out-edges (out-edges are generated in lex label order already)
                        for(int k=0;k<=D;k++)pref[k]=0;
                        u32 ii=i0;
                        for(u32 e=o0;e<o1;e++){
                            int tl=elab[e];
                            while(ii<i1 && elab[iedge[ii]]<tl){ u32 ie=iedge[ii]; if(reach[esrc[ie]]){ const u64*v=&ev[(size_t)ie*(D+1)]; for(int k=1;k<=L2-L;k++) pref[k]+=v[k]; } ii++; }
                            u64*v=&ev[(size_t)e*(D+1)];
                            v[0]=0; for(int k=1;k<=D;k++) v[k]= (k>=2 && k-1<=L2-L)? pref[k-1]:0;
                            reach[eto[e]]=1;
                        }
                        reach[z]=2; // mark processed (still reachable)
                    }
                }
                // S(q) = sum_{k,L2} q^{(L2-L-k)/2} (q-1)^k A[k][L2](q)
                std::vector<u64> S(D+H+2,0);
                for(int k=1;k<=D-L;k++) for(int L2=L+1;L2<=D;L2++){
                    int dd=L2-L; if(((dd-k)&1)||k>dd) continue;
                    const u64*Ak=&A[((size_t)k*(D+1)+L2)*PL];
                    bool nz=false; for(int t=0;t<PL;t++) if(Ak[t]){nz=true;break;}
                    if(!nz) continue;
                    int sh=(dd-k)/2;
                    // only need degrees <= hL=(D-L-1)/2
                    for(int j=0;j<=k;j++){ long long c=binom[k][j]*(((k-j)&1)?-1:1); // (q-1)^k = sum_j C(k,j) q^j (-1)^{k-j}
                        for(int t=0;t<PL;t++) if(Ak[t]){ int deg=sh+j+t; if(deg<(int)S.size()) S[deg]+= (u64)c*Ak[t]; } }
                }
                int hL=(D-L-1)/2;
                u64*pa=&Pc[(size_t)a*PL];
                for(int t=0;t<=hL && t<PL;t++) pa[t]=(u64)0-S[t];
            }
        }
    }
    int64_t rx=rep[0];
    const u64*px=&Pc[(size_t)rx*PL];
    if(D==0){res.push_back(1);}
    else { for(int t=0;t<=H;t++) res.push_back((long long)px[t]); while(res.size()>1&&res.back()==0)res.pop_back(); }
    if(st){st->N=N;st->E=E;st->extremal=nextremal;st->secs=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();}
    return res;
}

static u64 parse_perm(const char*s,int&n){ n=(int)strlen(s); u64 p=0; for(int i=0;i<n;i++){ char c=s[i]; int v=(c>='0'&&c<='9')?c-'0':c-'a'+10; p=pset(p,i,v);} return p; }

#ifdef KLINT_MAIN
int main(int argc,char**argv){
    if(argc<3){fprintf(stderr,"usage: klint x w [x w ...]\n");return 1;}
    for(int a=1;a+1<argc;a+=2){
        int n1,n2; u64 x=parse_perm(argv[a],n1), w=parse_perm(argv[a+1],n2);
        if(n1!=n2){fprintf(stderr,"length mismatch\n");return 1;}
        KLStats st; auto P=kl_interval(n1,x,w,&st);
        printf("%s %s d=%d N=%zu E=%zu ext=%zu t=%.3fs P=",argv[a],argv[a+1],plen(w,n1)-plen(x,n1),st.N,st.E,st.extremal,st.secs);
        if(P.empty())printf("(x !<= w)");
        for(size_t i=0;i<P.size();i++)printf("%s%lld",i?",":"",P[i]);
        printf("\n");
    }
}
#endif
