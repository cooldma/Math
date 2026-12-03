"""Independent exact verification of three candidate corpus refutations.
Only Python standard library. No numerical eigenvalue/rank routines.
This audit does not establish worldwide novelty.
"""
import csv,json,math
from pathlib import Path
from fractions import Fraction as F
BASE=Path(__file__).parent

def mat(n,edges):
    a=[[0]*n for _ in range(n)]
    for u,v in edges:
        assert 0<=u<v<n
        a[u][v]=a[v][u]=1
    return a

def rank_mod(a,p=101):
    b=[r.copy() for r in a];r=0
    for c in range(len(b[0])):
        j=next((j for j in range(r,len(b)) if b[j][c]%p),None)
        if j is None:continue
        b[r],b[j]=b[j],b[r]
        inv=pow(b[r][c]%p,-1,p)
        b[r]=[(v*inv)%p for v in b[r]]
        for j in range(r+1,len(b)):
            q=b[j][c]%p
            b[j]=[(u-q*v)%p for u,v in zip(b[j],b[r])]
        r+=1
        if r==len(b):break
    return r

def radius_diameter(a):
    ecc=[]
    for root in range(len(a)):
        d={root:0};front=[root]
        while front:
            u=front.pop(0)
            for v,x in enumerate(a[u]):
                if x and v not in d:d[v]=d[u]+1;front.append(v)
        assert len(d)==len(a)
        ecc.append(max(d.values()))
    return min(ecc),max(ecc)

def mv(a,x):return [sum(u*v for u,v in zip(r,x)) for r in a]

def determinant(a):
    """Exact Bareiss elimination, including row-pivoting."""
    b=[r.copy() for r in a];n=len(b);den=1;sgn=1
    for k in range(n-1):
        if not b[k][k]:
            p=next((i for i in range(k+1,n) if b[i][k]),None)
            if p is None:return 0
            b[k],b[p]=b[p],b[k];sgn=-sgn
        pivot=b[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=b[i][j]*pivot-b[i][k]*b[k][j]
                assert num%den==0
                b[i][j]=num//den
        for i in range(k+1,n):b[i][k]=0
        den=pivot
    return sgn*b[-1][-1]

def charpoly_check(a,formula):
    """Two polynomials of degree<=n agreeing at n+1 distinct integers coincide."""
    n=len(a)
    for t in range(n+1):
        b=[[(t if i==j else 0)-a[i][j] for j in range(n)] for i in range(n)]
        assert determinant(b)==formula(t)

def verify():
    rows={r['id']:r for r in csv.DictReader((BASE/'source_claims.csv').open(encoding='utf-8'))}
    expected={'1128':'<= rank Adj * IndRand Adj + 1 2',
              '1053896':'<= large-2 eigen Adj * large eigen Adj log dia Adj',
              '1055221':'<= large-2 eigen Adj - ^ rank Adj rad Adj 1'}
    for cid,prefix in expected.items():
        assert rows[cid]['statut']=='ouverte'
        assert rows[cid]['formule_prefixe']==prefix
    results=[]
    # 1. Corona of K30. A=[[J-I,I],[I,0]] is invertible since A(x,y)=0 -> x=y=0.
    k=30;n=2*k
    edges={(u,v) for u in range(k) for v in range(u+1,k)}|{(u,u+k) for u in range(k)}
    a=mat(n,edges);assert rank_mod(a)==n;rad,dia=radius_diameter(a)
    deg=[sum(r) for r in a];assert deg==[k]*k+[1]*k
    # R=(k-1)/2+sqrt(k). Strict rank>3R equivalent to k+3>6sqrtk.
    assert k+3>0 and (k+3)**2>36*k
    results.append(dict(id='1128',vertices=n,edges=len(edges),rank=n,randic='29/2+sqrt(30)',squared_margin=(k+3)**2-36*k))
    # 2. Two K6's sharing a single vertex, vertex 0.
    n=11;groups=[list(range(1,6)),list(range(6,11))]
    edges={(0,v) for v in range(1,n)}
    for g in groups:edges|={(u,v) for u in g for v in g if u<v}
    a=mat(n,edges);assert radius_diameter(a)==(1,2)
    charpoly_check(a,lambda t:(t+1)**8*(t-4)*(t*t-4*t-10))
    x=[0]+[1]*5+[-1]*5;assert mv(a,x)==[4*v for v in x]
    # Remaining eigenvalues: -1 (mult8) and 2+-sqrt14 (two-dimensional equitable quotient).
    # sqrt14<15/4 and log2<139/200, latter certified by exp Taylor lower bound.
    assert F(15,4)**2>14
    q=F(139,200);exp_lower=sum((q**j/F(math.factorial(j)) for j in range(5)),F())
    assert exp_lower>2
    upper=F(23,4)*q;assert upper<4
    results.append(dict(id='1053896',vertices=n,edges=len(edges),diameter=2,lambda2=4,lambda1='2+sqrt(14)',log2_upper=str(q),exponential_taylor_lower=str(exp_lower),rhs_upper=str(upper)))
    # 3. A universal vertex over two disjoint K5,5's.
    k=5;n=1+4*k
    groups=[list(range(1+i*k,1+(i+1)*k)) for i in range(4)]
    edges={(0,v) for v in range(1,n)}
    for i,j in [(0,1),(2,3)]:edges|={(u,v) for u in groups[i] for v in groups[j]}
    a=mat(n,edges);assert radius_diameter(a)==(1,2)
    charpoly_check(a,lambda t:t**16*(t-5)*(t+5)**2*(t*t-5*t-20))
    assert len(set(map(tuple,a)))==5 and rank_mod(a)==5 # Q-rank sandwiched at5.
    x=[0]+[1]*(2*k)+[-1]*(2*k);assert mv(a,x)==[k*v for v in x]
    # Quotient eigenvalues: -5,-5,5,(5+-sqrt105)/2; remaining16 eigenvalues zero.
    assert k>5**1-1
    results.append(dict(id='1055221',vertices=n,edges=len(edges),radius=1,rank=5,lambda2=5,rhs=4))
    return results

if __name__=='__main__':
    r=verify();print(json.dumps(r,indent=2))
