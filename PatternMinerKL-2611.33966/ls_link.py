"""BFS the class of a pair under Lascoux-Schutzenberger moves R_k, L_k (Kazhdan-Lusztig / Warrington Fact 7)
and the symmetries of Fact 6 (inverse, w0-left, w0-right), all of which preserve mu[.,.].
Report whether a target pair (published mu-value) lies in the same class."""
import sys
def P(s): return tuple("0123456789abcdef".index(c) for c in s)
def S(p): return "".join("0123456789abcdef"[v] for v in p)
def inv(p):
    q=[0]*len(p)
    for i,v in enumerate(p): q[v]=i
    return tuple(q)
def inR(p,k):
    a,b,c=p[k],p[k+1],p[k+2]; return not ((a<b<c) or (a>b>c))
def sw(p,i,j): q=list(p); q[i],q[j]=q[j],q[i]; return tuple(q)
def R(p,k):
    q=sw(p,k,k+1)
    return q if inR(q,k) else sw(p,k+1,k+2)
def moves(x,w):
    n=len(x); w0=tuple(range(n-1,-1,-1))
    out=[]
    for k in range(n-2):
        if inR(x,k) and inR(w,k): out.append((R(x,k),R(w,k)))
        xi,wi=inv(x),inv(w)
        if inR(xi,k) and inR(wi,k): out.append((inv(R(xi,k)),inv(R(wi,k))))
    out.append((inv(x),inv(w)))
    out.append((tuple(w0[v] for v in w),tuple(w0[v] for v in x)))      # (w0 w, w0 x)
    out.append((tuple(w[n-1-i] for i in range(n)),tuple(x[n-1-i] for i in range(n))))  # (w w0, x w0)
    # mu[.,.] is symmetric in its two arguments by definition (7), so also identify (a,b)~(b,a)
    return out
def norm(a,b): return min((a,b),(b,a))
start=norm(P(sys.argv[1]),P(sys.argv[2])); target=norm(P(sys.argv[3]),P(sys.argv[4]))
seen={start}; q=[start]; path={start:None}
for cur in q:
    if cur==target: break
    for m in moves(*cur):
        m=norm(*m)
        if m not in seen: seen.add(m); path[m]=cur; q.append(m)
    if len(seen)>5_000_000: break
print("class size explored:",len(seen),"| target reached:",target in seen)
if target in seen:
    chain=[]; c=target
    while c is not None: chain.append(c); c=path[c]
    print("chain length:",len(chain)-1)
    for a,b in reversed(chain): print("  ",S(a),S(b))
