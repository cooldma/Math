"""Independent check (pure Python, different algorithms from the C++ engines) of the hypotheses of
PatternMiner (arXiv 2611.33966) Conjecture B.6.1 for a pair (x,w), in 1-indexed one-line notation:
  x <= w in Bruhat order (tableau criterion), odd length difference d,
  uncompressible (no i with x(i)=w(i)=j and D_{x,w}(i,j)=0, D as in the paper, App. B.4.3),
  connected transposition graph (from several random saturated chains -> also checks chain independence),
  G(x,w) = (d - m - c + 2)/2 with c = #cycles of x^{-1}w (fixed points included).
"""
import random, sys

def inv(p): return sum(1 for i in range(len(p)) for j in range(i+1, len(p)) if p[i] > p[j])

def bruhat_tableau(x, w):
    # Ehresmann tableau criterion: for each k, sorted(x[:k]) <= sorted(w[:k]) entrywise
    for k in range(1, len(x)):
        if any(a > b for a, b in zip(sorted(x[:k]), sorted(w[:k]))): return False
    return True

def cycles(p):  # p 1-indexed tuple
    n = len(p); seen = [False]*(n+1); c = 0
    for i in range(1, n+1):
        if not seen[i]:
            c += 1; j = i
            while not seen[j]: seen[j] = True; j = p[j-1]
    return c

def compose(a, b):  # (a b)(i) = a(b(i))
    return tuple(a[b[i]-1] for i in range(len(b)))

def inverse(p):
    q = [0]*len(p)
    for i, v in enumerate(p, 1): q[v-1] = i
    return tuple(q)

def D(x, w, i, j):  # 1-indexed i, j
    return sum(1 for k in range(1, i) if w[k-1] >= j) - sum(1 for k in range(1, i) if x[k-1] >= j)

def uncompressible(x, w):
    return all(not (x[i-1] == w[i-1] and D(x, w, i, x[i-1]) == 0) for i in range(1, len(x)+1))

def random_chain_graph(x, w, rng):
    """random saturated chain x=u0 < u1 < ... < ud = w by covers u -> u.(a b); return edge set."""
    n = len(x); u = list(x); edges = []
    while tuple(u) != tuple(w):
        opts = []
        for a in range(n):
            for b in range(a+1, n):
                if u[a] < u[b] and not any(u[a] < u[k] < u[b] for k in range(a+1, b)):
                    v = u[:]; v[a], v[b] = v[b], v[a]
                    if bruhat_tableau(v, w): opts.append((a, b, v))
        a, b, v = rng.choice(opts); edges.append((a+1, b+1)); u = v
    return edges

def components(n, edges):
    par = list(range(n+1))
    def f(a):
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    for a, b in edges: par[f(a)] = f(b)
    return len({f(i) for i in range(1, n+1)}), frozenset(frozenset(i for i in range(1, n+1) if f(i) == r) for r in {f(i) for i in range(1, n+1)})

def extremal(x, w):
    n = len(x); xi, wi = inverse(x), inverse(w)
    rd = lambda p: {s for s in range(1, n) if p[s-1] > p[s]}
    return rd(w) <= rd(x) and rd(wi) <= rd(xi)

def check(xs, ws, label=""):
    x = tuple(xs); w = tuple(ws); n = len(x)
    d = inv(w) - inv(x)
    c = cycles(compose(inverse(x), w))
    rng = random.Random(12345)
    comps = set(); ks = set()
    for _ in range(6):
        k, cs = components(n, random_chain_graph(x, w, rng)); comps.add(cs); ks.add(k)
    k = ks.pop() if len(ks) == 1 else None
    G = (d - n - c + 2*(k or 1)) / 2
    print(f"{label} x={x}\n   w={w}")
    print(f"   Bruhat x<=w: {bruhat_tableau(x, w)}   d={d} (odd: {d % 2 == 1})   m={n}   c(x^-1 w)={c}")
    print(f"   uncompressible: {uncompressible(x, w)}   extremal: {extremal(x, w)}")
    print(f"   transposition-graph components over 6 random chains: {k if k else 'INCONSISTENT'} (chain-independent: {len(comps) == 1})")
    print(f"   G = (d-m-c+2)/2 = {(d - n - c + 2)/2}")

def from0(s):  # 0-indexed hex-ish one-line -> 1-indexed tuple
    return tuple("0123456789abcdef".index(ch) + 1 for ch in s)

if __name__ == "__main__":
    # PatternMiner Table 20 (even length, their reported: d=10, c=2, connected, G=0)
    check((1,5,4,3,2,9,8,7,6,10), (5,7,8,1,9,10,2,3,4,6), "[Table 20 sanity]")
    for a in sys.argv[1:]:
        xs, ws = a.split(":")
        check(from0(xs), from0(ws), "[candidate]")
