# reference: full KL table for S_n via standard recursion (Humphreys 7.11)
import itertools,sys,random,subprocess
n=int(sys.argv[1])
perms=list(itertools.permutations(range(n)))
def L(p): return sum(1 for i in range(n) for j in range(i+1,n) if p[i]>p[j])
def leq(x,w):
    for i in range(1,n+1):
        for j in range(n):
            if sum(1 for k in range(i) if w[k]>=j) < sum(1 for k in range(i) if x[k]>=j): return False
    return True
idx={p:i for i,p in enumerate(perms)}
ln=[L(p) for p in perms]
order=sorted(range(len(perms)),key=lambda i:ln[i])
LEQ={}
def le(a,b):
    k=(a,b)
    if k not in LEQ: LEQ[k]=leq(perms[a],perms[b])
    return LEQ[k]
def rs(p,s): q=list(p); q[s],q[s+1]=q[s+1],q[s]; return tuple(q)
P={}
def padd(a,b):
    m=max(len(a),len(b)); return [ (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(m)]
def pshift(a,k): return [0]*k+a
def pscale(a,c): return [c*v for v in a]
def mu(z,v):
    d=ln[v]-ln[z]
    if d%2==0: return 0
    p=P.get((z,v),[0]); h=(d-1)//2
    return p[h] if h<len(p) else 0
for wi in order:
    w=perms[wi]
    for xi in order:
        if not le(xi,wi): continue
        if xi==wi: P[(xi,wi)]=[1]; continue
        s=next(s for s in range(n-1) if w[s]>w[s+1])
        v=idx[rs(w,s)]; x=perms[xi]; xs=idx[rs(x,s)]
        c=1 if x[s]>x[s+1] else 0
        def g(a,b): return P.get((a,b),[0]) if le(a,b) else [0]
        r=padd(pshift(g(xi,v),c), pshift(g(xs,v),1-c))
        for zi in range(len(perms)):
            z=perms[zi]
            if z[s]>z[s+1] and le(xi,zi) and le(zi,v):
                m=mu(zi,v)
                if m: r=padd(r, pscale(pshift(g(xi,zi),(ln[wi]-ln[zi])//2),-m))
        while len(r)>1 and r[-1]==0: r.pop()
        P[(xi,wi)]=r
D='0123456789abcdef'
pairs=[(a,b) for (a,b) in P if a!=b]
random.seed(1)
sample=pairs if len(pairs)<=3000 else random.sample(pairs,3000)
args=[]
for a,b in sample: args+= [''.join(D[v] for v in perms[a]), ''.join(D[v] for v in perms[b])]
bad=0;nontriv=0
for k in range(0,len(args),400):
    out=subprocess.run(['./klint.exe']+args[k:k+400],capture_output=True,text=True).stdout.strip().split('\n')
    for line in out:
        f=line.split(); x,w=f[0],f[1]; got=f[-1][2:]
        exp=','.join(map(str,P[(idx[tuple(D.index(c) for c in x)],idx[tuple(D.index(c) for c in w)])]))
        if exp!='1': nontriv+=1
        if got!=exp: bad+=1; print('MISMATCH',x,w,got,exp)
print(f"S_{n}: checked {len(sample)} pairs ({nontriv} nontrivial), mismatches={bad}")
