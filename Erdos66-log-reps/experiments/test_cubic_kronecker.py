"""
Test two brand-new mechanisms:
1. Cubic-field Kronecker strips: A = {a : ||a*beta|| <= delta(a)/2}, B = {b : ||b*alpha|| <= delta(b)/2}
   with totally real cubic field K = Q(2 cos(2*pi/7)), checking (1_A * 1_B)(n) vs c * log(n) across ALL scales!
2. Continuous 2-torus cross-convolution (1_{W_p1} * 1_{W_p2})(z) for two Theorem-1 sets with distinct primes p1, p2.
"""

import math
import numpy as np


def test_cubic_kronecker_bipartite(N: int = 200000, c: float = 4.0):
    alpha = 2.0 * math.cos(2.0 * math.pi / 7.0)  # root of x^3 + x^2 - 2x - 1 = 0
    beta = alpha * alpha
    # Actually better: use dual-norm-aligned coordinates from the 3 embeddings of O_K,
    # or first test raw (alpha, beta)!
    a_idx = np.arange(1, N + 1, dtype=np.float64)
    delta = np.minimum(1.0, np.sqrt(c * np.log(np.maximum(a_idx, 2.0)) / (math.pi * a_idx)))
    # Fractional distance to nearest integer ||x||
    fa = (a_idx * alpha) % 1.0
    da = np.minimum(fa, 1.0 - fa)
    fb = (a_idx * beta) % 1.0
    db = np.minimum(fb, 1.0 - fb)

    inA = (db <= 0.5 * delta).astype(np.float64)
    inB = (da <= 0.5 * delta).astype(np.float64)
    inA[0] = 0.0
    inB[0] = 0.0

    # Compute 1_A * 1_B via FFT
    nfft = 1
    while nfft < 2 * N + 2:
        nfft <<= 1
    FA = np.fft.rfft(inA, nfft)
    FB = np.fft.rfft(inB, nfft)
    rAB = np.rint(np.fft.irfft(FA * FB, nfft)).astype(np.int64)[: N + 1]

    print(f"=== Cubic-Field Kronecker Bipartite (1_A * 1_B)(n), N={N}, c={c} ===")
    print(f"|A|={int(inA.sum())}, |B|={int(inB.sum())}, Tauberian={2/math.sqrt(math.pi)*math.sqrt(c*N*math.log(N)):.1f}")
    for lo, hi in [(1000, 2000), (5000, 10000), (20000, 50000), (50000, 100000), (100000, N)]:
        ns = np.arange(lo, hi + 1, dtype=np.float64)
        vals = rAB[lo : hi + 1]
        target = c * np.log(ns)
        err = vals - target
        rel = np.abs(err) / target
        print(
            f"  [{lo:6d}, {hi:6d}]: min(r/log)={np.min(vals/np.log(ns)):.3f}, "
            f"max(r/log)={np.max(vals/np.log(ns)):.3f}, "
            f"max|e|/targ={np.max(rel):.3f}, RMS|e|={np.sqrt(np.mean(err**2)):.3f}, "
            f"RMS/sqrt(targ)={np.sqrt(np.mean(err**2 / target)):.3f}"
        )


def test_torus_cross_primes(p1: int = 101, p2: int = 199, k: int = 10):
    # Build Rudin-Shapiro or best-Weil parabola unions on F_p1^2 and F_p2^2,
    # rasterize onto fine grid M x M on T^2 (or compute exact discrete overlap on grid M = lcm or 2*p2)
    def legendre(p):
        chi = np.zeros(p, dtype=np.int8)
        for x in range(1, p):
            chi[(x * x) % p] = 1
        for x in range(1, p):
            if chi[x] == 0:
                chi[x] = -1
        return chi

    def build_A(p, k):
        chi = legendre(p)
        best_a, best_l1 = 1, 10**9
        for a in range(1, p):
            if any((a + u) % p == 0 for u in range(k)):
                continue
            if any((2 * a + z) % p == 0 for z in range(2 * k - 1)):
                continue
            sig = np.array([int(chi[(a + u) % p]) for u in range(k)])
            w = np.convolve(sig, sig)
            l1 = int(np.sum(np.abs(w)))
            if l1 < best_l1:
                best_l1 = l1
                best_a = a
        pts = set()
        for u in range(k):
            cj = pow((best_a + u) % p, p - 2, p)
            for x in range(1, p):
                pts.add((x, (cj * x * x) % p))
        return pts, best_a, best_l1

    A1, a1, l1_1 = build_A(p1, k)
    A2, a2, l1_2 = build_A(p2, k)

    # Sample G x G grid on T^2 (G = 512)
    G = 512
    W1 = np.zeros((G, G), dtype=np.float64)
    W2 = np.zeros((G, G), dtype=np.float64)
    # Put pixel indicator using cell center mapping
    xs = (np.arange(G) + 0.5) / G
    ix1 = np.floor(xs * p1).astype(np.int64)
    ix2 = np.floor(xs * p2).astype(np.int64)
    mask1 = np.zeros((p1, p1), dtype=np.float64)
    for x, y in A1:
        mask1[x, y] = 1.0
    mask2 = np.zeros((p2, p2), dtype=np.float64)
    for x, y in A2:
        mask2[x, y] = 1.0
    W1 = mask1[ix1[:, None], ix1[None, :]]
    W2 = mask2[ix2[:, None], ix2[None, :]]

    # Circular 2D convolution normalized by G^2
    F1 = np.fft.rfft2(W1)
    F2 = np.fft.rfft2(W2)
    conv11 = np.fft.irfft2(F1 * F1, s=(G, G)) / (G * G)
    conv12 = np.fft.irfft2(F1 * F2, s=(G, G)) / (G * G)

    mean11 = float(np.mean(conv11))
    mean12 = float(np.mean(conv12))
    print(f"\n=== 2-Torus Pixel Convolution p1={p1}, p2={p2}, k={k} (G={G}) ===")
    print(
        f"  W1 * W1: mean={mean11:.6e}, min/mean={conv11.min()/mean11:.3f}, "
        f"max/mean={conv11.max()/mean11:.3f}, RMS/mean={np.std(conv11)/mean11:.3f}"
    )
    print(
        f"  W1 * W2: mean={mean12:.6e}, min/mean={conv12.min()/mean12:.3f}, "
        f"max/mean={conv12.max()/mean12:.3f}, RMS/mean={np.std(conv12)/mean12:.3f}"
    )


if __name__ == "__main__":
    test_cubic_kronecker_bipartite()
    test_torus_cross_primes(101, 199, 10)
    test_torus_cross_primes(101, 103, 10)
