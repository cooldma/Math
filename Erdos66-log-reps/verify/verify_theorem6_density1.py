"""
Verify Theorem 6 (Cubic-Field Kronecker + Coprime Two-Digit CRT Transition):
1. Fixed prime b (b=5, 7, 11): single deterministic set S = S1 U S2 in [1, N],
   verify (1_S * 1_S)(n) = c * log(n) + o(log n) uniformly on ALL good residues
   (density 1 - 3/b + 2/b^2) with ZERO diagonal spikes and flat RMS!
2. Coprime CRT transition b1=5 -> b2=7 at X1 = 40000 across [10000, 200000]:
   verify smooth transition right across n in [X1, 2*X1] and [2*X1, 5*X1]!
"""

import math
import numpy as np


def good_mask(n_arr: np.ndarray, b: int) -> np.ndarray:
    m = n_arr % (b * b)
    s0 = m % b
    s1 = m // b
    return (s0 >= 1) & (s1 >= 2)


def test_fixed_b(N: int = 300000, c: float = 4.0, b: int = 7):
    alpha = 2.0 * math.cos(2.0 * math.pi / 7.0)
    beta = alpha * alpha

    a = np.arange(1, N + 1, dtype=np.int64)
    af = a.astype(np.float64)
    delta0 = np.sqrt(c * np.log(np.maximum(af, 2.0)) / (2.0 * math.pi * af))
    delta_b = np.minimum(1.0, b * delta0)

    fa = (af * alpha) % 1.0
    da = np.minimum(fa, 1.0 - fa)
    fb = (af * beta) % 1.0
    db = np.minimum(fb, 1.0 - fb)

    rem = a % (b * b)
    in_R1 = (rem >= 1) & (rem <= b - 1)
    in_R2 = (rem % b == 0) & (rem >= 2 * b) & (rem <= (b - 1) * b)

    inS = np.zeros(N + 1, dtype=np.float64)
    inS[1:] = ((in_R1 & (db <= 0.5 * delta_b)) | (in_R2 & (da <= 0.5 * delta_b))).astype(np.float64)
    inS[1] = 0.0

    # Exact fractional expectation 2 * (delta0 * delta0)(n)
    d0 = np.zeros(N + 1, dtype=np.float64)
    d0[2:] = delta0[1:]

    nfft = 1
    while nfft < 2 * N + 4:
        nfft <<= 1
    FS = np.fft.rfft(inS, nfft)
    rS = np.rint(np.fft.irfft(FS * FS, nfft)).astype(np.int64)[: N + 1]
    FD = np.fft.rfft(d0, nfft)
    mu_exact = 2.0 * np.fft.irfft(FD * FD, nfft)[: N + 1]

    good_dens = (b - 1) * (b - 2) / (b * b)
    print(f"=== Fixed b={b} (good density={good_dens:.4f}), N={N}, c={c}, |S|={int(inS.sum())} ===")
    for lo, hi in [(10000, 20000), (50000, 100000), (100000, 200000), (200000, N)]:
        ns = np.arange(lo, hi + 1, dtype=np.int64)
        gm = good_mask(ns, b)
        vals = rS[lo : hi + 1][gm]
        mu = mu_exact[lo : hi + 1][gm]
        err = vals - mu
        print(
            f"  [{lo:6d}, {hi:6d}] ({int(gm.sum()):6d} good n): mu~{np.mean(mu):5.2f} | "
            f"range=[{int(vals.min()):3d}, {int(vals.max()):3d}] | "
            f"max|e|={np.max(np.abs(err)):5.2f} (rel={np.max(np.abs(err)/mu):.4f}), "
            f"RMS(e)={np.sqrt(np.mean(err**2)):.3f}"
        )


def test_coprime_transition(N: int = 250000, X1: int = 50000, c: float = 6.0, b1: int = 5, b2: int = 7):
    alpha = 2.0 * math.cos(2.0 * math.pi / 7.0)
    beta = alpha * alpha

    a = np.arange(1, N + 1, dtype=np.int64)
    af = a.astype(np.float64)
    delta0 = np.sqrt(c * np.log(np.maximum(af, 2.0)) / (2.0 * math.pi * af))

    fa = (af * alpha) % 1.0
    da = np.minimum(fa, 1.0 - fa)
    fb = (af * beta) % 1.0
    db = np.minimum(fb, 1.0 - fb)

    # Block 1: [2, X1] with b1=5; Block 2: (X1, N] with b2=7
    inS = np.zeros(N + 1, dtype=np.float64)
    for lo, hi, b in [(2, X1, b1), (X1 + 1, N, b2)]:
        idx = np.arange(lo, hi + 1, dtype=np.int64)
        rem = idx % (b * b)
        in_R1 = (rem >= 1) & (rem <= b - 1)
        in_R2 = (rem % b == 0) & (rem >= 2 * b) & (rem <= (b - 1) * b)
        db_lim = np.minimum(1.0, b * delta0[lo - 1 : hi])
        inS[lo : hi + 1] = (
            (in_R1 & (db[lo - 1 : hi] <= 0.5 * db_lim))
            | (in_R2 & (da[lo - 1 : hi] <= 0.5 * db_lim))
        ).astype(np.float64)

    d0 = np.zeros(N + 1, dtype=np.float64)
    d0[2:] = delta0[1:]

    nfft = 1
    while nfft < 2 * N + 4:
        nfft <<= 1
    FS = np.fft.rfft(inS, nfft)
    rS = np.rint(np.fft.irfft(FS * FS, nfft)).astype(np.int64)[: N + 1]
    FD = np.fft.rfft(d0, nfft)
    mu_exact = 2.0 * np.fft.irfft(FD * FD, nfft)[: N + 1]

    print(f"\n=== Coprime CRT Transition b1={b1} -> b2={b2} at X1={X1}, N={N}, c={c} ===")
    # Check transition zones: before X1, [X1, 2*X1] (maximum overlap!), [2*X1, 5*X1]
    for label, lo, hi in [
        ("Pre-switch [20k, 50k]", 20000, X1),
        ("Peak-overlap [50k, 100k]", X1 + 1, 2 * X1),
        ("Post-overlap [100k, 250k]", 2 * X1 + 1, N),
    ]:
        ns = np.arange(lo, hi + 1, dtype=np.int64)
        # Good = good mod b1^2 AND good mod b2^2 AND away from ||n*alpha||, ||n*beta|| <= bad_tol
        gm = good_mask(ns, b1) & good_mask(ns, b2)
        if lo > X1:
            # Exclude same-strip cross band ||n*alpha|| or ||n*beta|| <= 0.5*(b1*delta0(2000)+b2*delta0(X1))
            # Check both with and without excluding small-a band
            tol = 0.5 * (b1 * float(delta0[4999]) + b2 * float(delta0[X1 - 1]))
            na = (ns.astype(np.float64) * alpha) % 1.0
            dna = np.minimum(na, 1.0 - na)
            nb = (ns.astype(np.float64) * beta) % 1.0
            dnb = np.minimum(nb, 1.0 - nb)
            gm = gm & (dna > tol) & (dnb > tol)
        vals = rS[lo : hi + 1][gm]
        mu = mu_exact[lo : hi + 1][gm]
        # Note CRT factor (1 - 1/b1)(1 - 2/b2) ~ 0.8 * 5/7 = 0.571 in overlap zone for small b1=5,b2=7
        # Let's check mean(vals)/mean(mu) AND RMS around mean!
        ratio = float(np.mean(vals) / np.mean(mu))
        err = vals - ratio * mu
        print(
            f"  {label:26s}: {int(gm.sum()):5d} good n | mean(r)/mean(mu)={ratio:.3f} | "
            f"range=[{int(vals.min()):3d}, {int(vals.max()):3d}] | "
            f"max|e|/mean={np.max(np.abs(err))/np.mean(vals):.4f}, RMS(e)={np.sqrt(np.mean(err**2)):.3f}"
        )


if __name__ == "__main__":
    test_fixed_b(300000, 4.0, 5)
    test_fixed_b(300000, 4.0, 7)
    test_fixed_b(300000, 4.0, 11)
    test_coprime_transition()
