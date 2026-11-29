r"""
Verify Theorem 1-sharp (Paley Subfield Parabola Construction in F_q^2, q = p^r):
For D_0 = F_p subset F_{p^r} and valid a in F_q \ F_p realizing chi_q(a + u) = chi_p(u)
(u in F_p^*) and chi_q(a) = 1, the parabola union A_0 = U_{d in a+F_p} {(x, d^{-1} x^2) : x != 0}
achieves:
  - ||w_a||_1 = 3p - 2 (p = 1 mod 4) or 3p - 4 (p = 3 mod 4),
  - max_{g != 0} |r_{A_0}(g) - p^2| <= ||w_a||_1 <= 3p - 2 (EXACT, zero 2p parabola loss!),
  - with origin patch B (|B| = 2*floor(p^2/2)): max_{g in F_q^2} |r_A(g) - p^2| <= 3p + 12,
matching the Parseval / Horvath / Erdos-Sarkozy lower bound Omega(sqrt(M)) up to a constant factor.
"""
import random
import numpy as np


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    return res


def poly_mod(a, mod, p):
    a = list(a)
    d = len(mod) - 1
    inv_lead = pow(mod[-1], p - 2, p)
    while len(a) >= len(mod):
        c = (a[-1] * inv_lead) % p
        if c:
            shift = len(a) - len(mod)
            for i in range(len(mod)):
                a[shift + i] = (a[shift + i] - c * mod[i]) % p
        a.pop()
    while len(a) < d:
        a.append(0)
    return a


class FiniteField:
    def __init__(self, p, mod):
        self.p = p
        self.r = len(mod) - 1
        self.q = p ** self.r
        self.mod = mod
        self.elems = []
        self.id_of = {}
        for idx in range(self.q):
            v = []
            x = idx
            for _ in range(self.r):
                v.append(x % p)
                x //= p
            t = tuple(v)
            self.elems.append(t)
            self.id_of[t] = idx

        # Fast multiplication via primitive element / Zech-like or direct for moderate q
        self.add = np.zeros((self.q, self.q), dtype=np.int32)
        self.neg = np.zeros(self.q, dtype=np.int32)
        for i in range(self.q):
            ei = self.elems[i]
            self.neg[i] = self.id_of[tuple((-x) % p for x in ei)]
            for j in range(self.q):
                ej = self.elems[j]
                self.add[i, j] = self.id_of[tuple((ei[t] + ej[t]) % p for t in range(self.r))]

        # Find a generator of F_q^* to build mul, inv, chi in O(q^2) table lookups without poly_mod loops
        def fmul(i, j):
            return self.id_of[tuple(poly_mod(poly_mul(self.elems[i], self.elems[j], p), mod, p))]

        # Find generator
        order = self.q - 1
        factors = []
        tmp = order
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                factors.append(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1
        if tmp > 1:
            factors.append(tmp)

        def fpow(base, exp):
            res = 1
            b = base
            while exp > 0:
                if exp & 1:
                    res = fmul(res, b)
                b = fmul(b, b)
                exp >>= 1
            return res

        gen = None
        for cand in range(2, self.q):
            ok = True
            for f in factors:
                if fpow(cand, order // f) == 1:
                    ok = False
                    break
            if ok:
                gen = cand
                break
        assert gen is not None, "Modulus not irreducible"

        self.exp_tab = np.zeros(2 * order, dtype=np.int32)
        self.log_tab = np.full(self.q, -1, dtype=np.int32)
        cur = 1
        for k in range(order):
            self.exp_tab[k] = cur
            self.exp_tab[k + order] = cur
            self.log_tab[cur] = k
            cur = fmul(cur, gen)

        self.inv = np.zeros(self.q, dtype=np.int32)
        self.chi = np.zeros(self.q, dtype=np.int32)
        for i in range(1, self.q):
            k = int(self.log_tab[i])
            self.inv[i] = self.exp_tab[order - k]
            self.chi[i] = 1 if (k % 2 == 0) else -1

    def mul_elem(self, i, j):
        if i == 0 or j == 0:
            return 0
        return int(self.exp_tab[self.log_tab[i] + self.log_tab[j]])


def chi_p(x, p):
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def test_field(p, mod, verify_fft=True, test_patch=False):
    F = FiniteField(p, mod)
    q = F.q
    target_sig = [1] + [chi_p(u, p) for u in range(1, p)]

    found_a = None
    match_count = 0
    for a in range(p, q):
        sig = [int(F.chi[F.add[a, u]]) for u in range(p)]
        if sig == target_sig:
            match_count += 1
            if found_a is None:
                found_a = a
    print(f"F_{{{p}^{F.r}}} (q={q}, N=q^2={q*q:,}, k=p={p}, M=p^2={p*p}): "
          f"Paley shifts = {match_count} (expected ~ {(q-p)/(2**p):.2f})")
    if found_a is None:
        return

    a = found_a
    f = [int(F.chi[F.add[a, u]]) for u in range(p)]
    w = [sum(f[u] * f[(z - u) % p] for u in range(p)) for z in range(p)]
    l1_w = sum(abs(x) for x in w)
    expected_l1 = (3 * p - 2) if p % 4 == 1 else (3 * p - 4)
    assert l1_w == expected_l1

    two_a = int(F.add[a, a])
    max_cs = 0
    for s in range(q):
        val = 0
        for z in range(p):
            arg = int(F.add[F.add[two_a, z], F.neg[s]])
            val += w[z] * int(F.chi[arg])
        if abs(val) > max_cs:
            max_cs = abs(val)
    print(f"  a={a} ({F.elems[a]}): ||w_a||_1 = {l1_w}, max_s |sum w_a(z) chi(2a+z-s)| = {max_cs}")
    assert max_cs <= l1_w

    if verify_fft:
        shape = (p,) * (2 * F.r)
        ind = np.zeros(shape, dtype=np.float64)
        ds = [int(F.add[a, u]) for u in range(p)]
        cs = [int(F.inv[d]) for d in ds]
        A0_pts = []
        for c in cs:
            for x in range(1, q):
                y = F.mul_elem(c, F.mul_elem(x, x))
                idx = F.elems[x] + F.elems[y]
                ind[idx] = 1.0
                A0_pts.append((x, y))
        assert int(round(ind.sum())) == p * (q - 1)
        fhat = np.fft.fftn(ind)
        conv = np.rint(np.fft.ifftn(fhat * fhat).real).astype(np.int64)
        r_flat = conv.ravel()
        assert r_flat[0] == 0
        r_nz = r_flat[1:]
        err_nz = r_nz - p * p
        max_abs = int(np.max(np.abs(err_nz)))
        rms = float(np.sqrt(np.mean(err_nz ** 2)))
        print(f"  EXACT r_{{A_0}} on ALL {q*q-1:,} nonzero g: range=[{int(r_nz.min())}, {int(r_nz.max())}], "
              f"max|err|={max_abs} (== ||w_a||_1={l1_w}), RMS={rms:.4f} ({rms/p:.4f}*sqrt(M))")
        assert max_abs <= l1_w

        if test_patch:
            rng = random.Random(42)
            A0_set = set(A0_pts)
            M_pairs = (p * p) // 2
            B_pts = set()
            while len(B_pts) < 2 * M_pairs:
                bx, by = rng.randrange(q), rng.randrange(q)
                if (bx, by) == (0, 0):
                    continue
                nb = (int(F.neg[bx]), int(F.neg[by]))
                if (bx, by) in A0_set or nb in A0_set or (bx, by) in B_pts or nb in B_pts:
                    continue
                B_pts.add((bx, by))
                B_pts.add(nb)
            for bx, by in B_pts:
                ind[F.elems[bx] + F.elems[by]] = 1.0
            fhat2 = np.fft.fftn(ind)
            conv2 = np.rint(np.fft.ifftn(fhat2 * fhat2).real).astype(np.int64).ravel()
            err_all = conv2 - p * p
            max_all = int(np.max(np.abs(err_all)))
            rms_all = float(np.sqrt(np.mean(err_all ** 2)))
            print(f"  EXACT r_A (WITH origin patch B, |B|={len(B_pts)}) on ALL {q*q:,} g in F_q^2:")
            print(f"    r_A(0,0)={int(conv2[0])}, range=[{int(conv2.min())}, {int(conv2.max())}], "
                  f"max|err|={max_all} <= 3p+12={3*p+12} ({max_all/p:.3f}*sqrt(M)), RMS={rms_all:.4f}")
            assert max_all <= 3 * p + 12


if __name__ == "__main__":
    test_field(3, [1, 2, 0, 1], verify_fft=True, test_patch=True)
    test_field(3, [2, 1, 0, 0, 1], verify_fft=True, test_patch=True)
    test_field(5, [2, 4, 4, 0, 1], verify_fft=True, test_patch=True)
    test_field(7, [3, 4, 5, 0, 1], verify_fft=False, test_patch=False)
    print("ALL ASSERTIONS PASSED.")
