# Check Warrington (arXiv 1010.3961) Table 2 pairs against PatternMiner (arXiv 2611.33966) Conjecture B.6.1
D='0123456789abc'
def P(s): return [D.index(ch) for ch in s]
def inv(p): return sum(1 for i in range(len(p)) for j in range(i+1,len(p)) if p[i]>p[j])
def leq(x,w):
    n=len(x)
    for i in range(1,n+1):
        for j in range(n):
            if sum(1 for k in range(i) if w[k]>=j) < sum(1 for k in range(i) if x[k]>=j): return False
    return True
def cycles(p):
    n=len(p);seen=[0]*n;c=0
    for i in range(n):
        if not seen[i]:
            c+=1;j=i
            while not seen[j]: seen[j]=1;j=p[j]
    return c
def rel(x,w):  # x^{-1} w
    xi=[0]*len(x)
    for i,v in enumerate(x): xi[v]=i
    return [xi[v] for v in w]
def compress_once(x,w):
    n=len(x)
    for i in range(n):
        if x[i]==w[i]:
            j=x[i]
            Dv=sum(1 for k in range(i) if w[k]>=j)-sum(1 for k in range(i) if x[k]>=j)
            if Dv==0:
                f=lambda p:[v-(v>j) for k,v in enumerate(p) if k!=i]
                return f(x),f(w)
    return None
def compress(x,w):
    while True:
        r=compress_once(x,w)
        if r is None: return x,w
        x,w=r
def tgraph_connected(x,w):
    # components of transposition graph = components of the "support" structure; use cycles of x^{-1}w
    # merged with overlap; computed exactly later in C engine. Here: union of cycle supports is a lower bound.
    return None
rows=[(1,'01','10'),(4,'0432187659','4678091235'),(5,'2106543987','5678901234'),
(3,'108765432a9','789a4560123'),(18,'21076543a98','792a4560813'),(24,'1065432a987','689a1345702'),(28,'21076543a98','6789a123450'),
(6,'107654328ba9','b6789a123450'),(7,'21076543ba98','b6789a501234'),(8,'054321ba9876','9ab834567012'),
(23,'543210ba9876','9ab345678012'),(25,'10765432ba98','9ab345678012'),(26,'10765432ba98','789ab1234560'),
(27,'10765432ba98','b6789a012345'),(158,'210876543ba9','b6789a123450'),(163,'21076543ba98','b6789a123450'),
(796,'321087654cba9','c789ab1234560')]
for mu,xs,ws in rows:
    x,w=P(xs),P(ws)
    ok=leq(x,w); d=inv(w)-inv(x)
    xc,wc=compress(x,w); m=len(xc); c=cycles(rel(xc,wc)); dc=inv(wc)-inv(xc)
    G=(dc-m-c+2)/2
    print(f"mu={mu:4d} x={xs:14s} w={ws:14s} x<=w:{ok} d={d} m(after compress)={m} c={c} G={G}")
