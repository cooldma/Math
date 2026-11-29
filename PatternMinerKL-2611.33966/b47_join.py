"""Join b47 diff output with klint results: delta = mu(x',w') - mu(x's,w's) for every hypothesis-satisfying
image (x',w') of each input pair and every common right descent s.  Usage: b47_join.py diff.txt klint_out.txt"""
import sys, collections
mu = {}
for line in open(sys.argv[2]):
    f = line.split()
    d = int(next(t for t in f if t.startswith('d='))[2:]); P = [int(c) for c in next(t for t in f if t.startswith('P='))[2:].split(',')]
    k = (d - 1) // 2
    mu[(f[0], f[1])] = P[k] if d % 2 == 1 and k < len(P) else 0
dist = collections.Counter(); worst = None; missing = 0
for line in open(sys.argv[1]):
    x, w, m, g, s, xs, ws, code, lev, a, b = line.split()
    if code == 'Z': ms = 0
    elif code == 'O': ms = 1
    elif (a, b) in mu: ms = mu[(a, b)]
    else: missing += 1; continue
    dl = int(m) - ms; dist[(int(m), ms)] += 1
    if worst is None or dl > worst[0]: worst = (dl, x, w, g, s, xs, ws, ms)
print("(mu(x,w), mu(xs,ws)) counts:", dict(sorted(dist.items())))
print("missing mu:", missing)
print("max delta:", worst)
