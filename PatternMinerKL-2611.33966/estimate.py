import numpy as np, itertools, sys
n=int(sys.argv[1])
P=np.array(list(itertools.permutations(range(n))),dtype=np.int8)
N=len(P)
inv=np.zeros(N,dtype=np.int32)
for i in range(n):
    for j in range(i+1,n): inv+= (P[:,i]>P[:,j])
Pi=np.argsort(P,axis=1).astype(np.int8)
dr=np.zeros(N,dtype=np.int32); dl=np.zeros(N,dtype=np.int32)
for s in range(n-1):
    dr|= ((P[:,s]>P[:,s+1]).astype(np.int32)<<s)
    dl|= ((Pi[:,s]>Pi[:,s+1]).astype(np.int32)<<s)
M=n*(n-1)//2+1; B=1<<(n-1)
cnt=np.zeros((B,B,M),dtype=np.int64)
np.add.at(cnt,(dr,dl,inv),1)
# zeta transform over subsets in both coordinates
for b in range(n-1):
    m=1<<b
    idx=np.arange(B); hi=idx[(idx&m)!=0]
    cnt[hi,:,:]+=cnt[hi^m,:,:]
    cnt[:,hi,:]+=cnt[:,hi^m,:]
cs=np.cumsum(cnt,axis=2)
lo=inv+n-1; hi=np.minimum(inv+2*n-3,M-1)
tot=0
for a in range(0,N,200000):
    sl=slice(a,a+200000)
    A=dr[sl];Bv=dl[sl];l=lo[sl];h=hi[sl]
    v=cs[A,Bv,h]-np.where(l>0,cs[A,Bv,np.minimum(l-1,M-1)],0)
    v=np.where(l<=M-1,v,0)
    tot+=int(v.sum())
print(f"n={n} |S_n|={N}  sum_x #w(descent-compatible, length window) = {tot:.3e}  per x={tot/N:.1f}")
