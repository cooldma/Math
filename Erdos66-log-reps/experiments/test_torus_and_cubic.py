"""
Test 1: Does (1_{W_p1} * 1_{W_p2})(z) in T^2 stay sub-Poisson as p1, p2 grow at FIXED k=4 (or k=6)?
        Compare against true Poisson(k^2) max over p1*p2 pixels AND against random pixel sets of same density!
Test 2: Cubic-field Kronecker bipartite (1_A * 1_B)(n) centered around exact integral mean (p * p)(n)
        to see true scaling of max|e(n)| and RMS|e(n)| vs log(n)!
"""

import math
import numpy as np


def legendre(p):
    chi = np.zeros(p, dtype=np.int8)
    for x in range(1, p):
        chi[(x * x) % p] = 1
    for x in range(1, p):
        if chi[x] == 0:
            chi[x] = -1
    return chi


def build_parabolas(p, k):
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
    mask = np.zeros((p, p), dtype=np.float64)
    for u in range(k):
        cj = pow((best_a + u) % p, p - 2, p)
        for x in range(1, p):
            mask[x, (cj * x * x) % p] = 1.0
    return mask


def test_w1_w2_scaling():
    print("=== Test 1: W1 * W2 scaling on T^2 at FIXED k=4 (mean ~ k^2 = 16) ===")
    k = 4
    rng = np.random.default_rng(42)
    for p1, p2, G in [(53, 101, 512), (101, 199, 1024), (211, 401, 2048)]:
        m1 = build_parabolas(p1, k)
        m2 = build_parabolas(p2, k)
        # Random masks of exact same cardinality for control
        r1 = np.zeros(p1 * p1, dtype=np.float64)
        r1[rng.choice(p1 * p1, int(m1.sum()), replace=False)] = 1.0
        r1 = r1.reshape(p1, p1)
        r2 = np.zeros(p2 * p2, dtype=np.float64)
        r2[rng.choice(p2 * p2, int(m2.sum()), replace=False)] = 1.0
        r2 = r2.reshape(p2, p2)

        xs = (np.arange(G) + 0.5) / G
        ix1 = np.floor(xs * p1).astype(np.int64)
        ix2 = np.floor(xs * p2).astype(np.int64)

        def eval_conv(A, B):
            W1 = A[ix1[:, None], ix1[None, :]]
            W2 = B[ix2[:, None], ix2[None, :]]
            F1 = np.fft.rfft2(W1)
            F2 = np.fft.rfft2(W2)
            conv = np.fft.irfft2(F1 * F2, s=(G, G)) / (G * G)
            mu = float(np.mean(conv))
            return conv.min() / mu, conv.max() / mu, float(np.std(conv)) / mu

        p_min, p_max, p_rms = eval_conv(m1, m2)
        r_min, r_max, r_rms = eval_conv(r1, r2)
        print(
            f"  (p1={p1:3d}, p2={p2:3d}, G={G:4d}) | "
            f"PARABOLAS: [{p_min:.3f}, {p_max:.3f}] rms={p_rms:.4f} | "
            f"RANDOM: [{r_min:.3f}, {r_max:.3f}] rms={r_rms:.4f}"
        )


def test_cubic_kronecker_centered(N: int = 500000, c: float = 4.0):
    # Use the exact 3 real embeddings of O_K for K = Q(2 cos(2*pi/7))
    # alpha = 2 cos(2*pi/7), beta = alpha^2
    alpha = 2.0 * math.cos(2.0 * math.pi / 7.0)
    beta = alpha * alpha
    a_idx = np.arange(1, N + 1, dtype=np.float64)
    delta = np.minimum(1.0, np.sqrt(c * np.log(np.maximum(a_idx, 2.0)) / (math.pi * a_idx)))
    delta[0] = 0.0

    fa = (a_idx * alpha) % 1.0
    da = np.minimum(fa, 1.0 - fa)
    fb = (a_idx * beta) % 1.0
    db = np.minimum(fb, 1.0 - fb)

    inA = (db <= 0.5 * delta).astype(np.float64)
    inB = (da <= 0.5 * delta).astype(np.float64)

    nfft = 1
    while nfft < 2 * N + 2:
        nfft <<= 1
    FA = np.fft.rfft(inA, nfft)
    FB = np.fft.rfft(inB, nfft)
    rAB = np.rint(np.fft.irfft(FA * FB, nfft)).astype(np.int64)[: N + 1]

    # Exact fractional convolution (delta * delta)(n)
    FD = np.fft.rfft(delta, nfft)
    mu_exact = np.fft.irfft(FD * FD, nfft)[: N + 1]

    print(f"\n=== Test 2: Cubic-Field Kronecker Bipartite vs exact (delta*delta)(n), N={N}, c={c} ===")
    for lo, hi in [(1000, 2000), (5000, 10000), (20000, 50000), (100000, 200000), (250000, N)]:
        err = rAB[lo : hi + 1] - mu_exact[lo : hi + 1]
        mu = mu_exact[lo : hi + 1]
        print(
            f"  [{lo:6d}, {hi:6d}]: mu~{np.mean(mu):5.2f} | "
            f"min(e)={np.min(err):+6.2f}, max(e)={np.max(err):+6.2f}, "
            f"max|e|/mu={np.max(np.abs(err)/mu):.4f}, RMS(e)={np.sqrt(np.mean(err**2)):.3f}"
        )


if __name__ == "__main__":
    test_w1_w2_scaling()
    test_cubic_kronecker_centered()
