"""
Test two constructive ideas:
(1) Deterministic smooth sequences a_m = floor(kappa * m^2 / log(m+2)) (+ variants)
    evaluating r_A(n) / log(n) over dyadic shells [N/2, N].
(2) Singer difference set dilates A = U_j c_j D in Z/(q^2+q+1)Z.
"""
import math
import numpy as np


def test_smooth_floor(c_target=2.0, N=200000):
    kappa = math.pi / (4.0 * c_target)
    print(f"=== Smooth floor sequences (c_target={c_target}, N={N}) ===")
    variants = [
        ("m^2/log(m)", lambda m: kappa * m * m / math.log(m + 2.0)),
        ("m^2/log(m) + sqrt(2)*m", lambda m: kappa * m * m / math.log(m + 2.0) + math.sqrt(2.0) * m),
        ("m^2/log(m) + phi*m^1.3", lambda m: kappa * m * m / math.log(m + 2.0) + 1.6180339887 * (m ** 1.3)),
        ("m^2/log(m) + rand[0,m^0.5]", None),
    ]
    rng = np.random.default_rng(42)
    for name, fn in variants:
        A = []
        m = 1
        while True:
            if fn is not None:
                val = int(math.floor(fn(m)))
            else:
                val = int(math.floor(kappa * m * m / math.log(m + 2.0) + rng.uniform(0, math.sqrt(m))))
            if val > N:
                break
            if val >= 1:
                A.append(val)
            m += 1
        A = sorted(set(A))
        ind = np.zeros(N + 1, dtype=np.float64)
        ind[A] = 1.0
        # FFT linear convolution
        L = 1
        while L <= 2 * N:
            L <<= 1
        F = np.fft.rfft(ind, n=L)
        r = np.rint(np.fft.irfft(F * F, n=L)[: N + 1]).astype(np.int64)
        print(f"Variant: {name} (|A|={len(A)})")
        for shell in [10000, 40000, 100000, 200000]:
            lo, hi = shell // 2, shell
            ns = np.arange(lo, hi + 1, dtype=np.float64)
            ratios = r[lo : hi + 1] / np.log(ns)
            print(
                f"  [{lo:6d},{hi:6d}]: min={ratios.min():.3f} p05={np.percentile(ratios,5):.3f} "
                f"mean={ratios.mean():.3f} p95={np.percentile(ratios,95):.3f} max={ratios.max():.3f}"
            )


def build_singer_set(q: int):
    """Build Singer difference set in Z/(q^2+q+1)Z for prime q using F_{q^3}."""
    # Find irreducible cubic x^3 + a x + b over F_q
    N = q * q + q + 1
    poly = None
    for a in range(q):
        for b in range(1, q):
            # Check no root in F_q
            if all((x * x * x + a * x + b) % q != 0 for x in range(q)):
                poly = (a, b)
                break
        if poly:
            break
    a, b = poly

    def mul(u, v):
        # Multiply polynomials of deg <= 2 mod (x^3 + a x + b, q)
        c = [0] * 5
        for i in range(3):
            for j in range(3):
                c[i + j] = (c[i + j] + u[i] * v[j]) % q
        # Reduce x^4 -> -a x^2 - b x, x^3 -> -a x - b
        c[2] = (c[2] - a * c[4]) % q
        c[1] = (c[1] - b * c[4] - a * c[3]) % q
        c[0] = (c[0] - b * c[3]) % q
        return (c[0], c[1], c[2])

    # Find generator of F_{q^3}^* / F_q^* (order N)
    # Try x + t
    gen = None
    for t in range(q):
        cand = (t, 1, 0)
        cur = (1, 0, 0)
        seen = set()
        ok = True
        for step in range(N):
            # Normalize projective coordinates (first nonzero = 1)
            nz = next(i for i in range(2, -1, -1) if cur[i] != 0)
            inv = pow(cur[nz], -1, q)
            proj = tuple((c_i * inv) % q for c_i in cur)
            if proj in seen:
                ok = False
                break
            seen.add(proj)
            cur = mul(cur, cand)
        if ok:
            gen = cand
            break

    # D = {i in [0, N-1] : coeff of x^2 in gen^i is 0} (hyperplane in F_{q^3})
    D = []
    cur = (1, 0, 0)
    for i in range(N):
        if cur[2] == 0:
            D.append(i)
        cur = mul(cur, gen)
    return N, D


def test_singer_dilates():
    print("\n=== Singer difference set dilates & shifts in Z/(q^2+q+1)Z ===")
    rng = np.random.default_rng(7)
    for q, k in [(23, 4), (47, 6), (89, 8)]:
        N, D = build_singer_set(q)
        # Test 1: k consecutive dilates c_j = 1..k (coprime to N)
        # Test 2: k random dilates coprime to N
        # Test 3: k random shifts D + t_j
        coprimes = [c for c in range(1, N) if math.gcd(c, N) == 1]
        for label, mode in [("consec_dilates", 1), ("rand_dilates", 2), ("rand_shifts", 3)]:
            ind = np.zeros(N, dtype=np.int64)
            if mode == 1:
                cs = coprimes[:k]
                for cj in cs:
                    for d in D:
                        ind[(cj * d) % N] = 1
            elif mode == 2:
                cs = rng.choice(coprimes, size=k, replace=False)
                for cj in cs:
                    for d in D:
                        ind[(int(cj) * d) % N] = 1
            else:
                ts = rng.choice(N, size=k, replace=False)
                for tj in ts:
                    for d in D:
                        ind[(d + int(tj)) % N] = 1
            F = np.fft.rfft(ind)
            r = np.rint(np.fft.irfft(F * F, n=N)).astype(np.int64)
            mu = float(ind.sum()) ** 2 / N
            mx = float(np.max(np.abs(r - mu)))
            rms = float(np.sqrt(np.mean((r - mu) ** 2)))
            print(
                f"q={q:2d} N={N:4d} k={k} {label:14s}: |A|={int(ind.sum()):3d} mu={mu:5.2f} "
                f"[{r.min():2d},{r.max():3d}] max/mu={mx/mu:.3f} rms/sq={rms/math.sqrt(mu):.3f}"
            )


if __name__ == "__main__":
    test_smooth_floor(c_target=2.0, N=200000)
    test_singer_dilates()
