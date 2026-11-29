"""
Verify Theorem 2A-sharp (5-digit single-parabola linear-curvature lift, ZERO origin patch)
in both Z/(M_0 Z) and next prime Z/(P Z), where M_0 = L1 * L2 * L3 * p^2.

Construction:
  A = { (x + j1*p) + ((c(j3) * x^2) mod p) * (L1*p) + j2 * (L1*p^2) + j3 * (L1*L2*p^2)
        : x in [0, p-1], j1 in [0, L1-1], j2 in [0, L2-1], j3 in [0, L3-1] }
  where c(j3) = (a + j3)^{-1} mod p, with a in F_p chosen so that:
    - a + j3 != 0 mod p for all 0 <= j3 < L3
    - 2a + t != 0 mod p for all 0 <= t <= 2*L3 - 2
    - max_{0 <= t <= 2*L3 - 2} |S_t(a)| is minimized, where
      S_t(a) = sum_{j3 + j3' = t} chi(a + j3) * chi(a + j3').

Target representation count in Z/M_0 Z and Z/P Z:
  M = L1 * L2 * L3  (since each j1, j2, j3 contributes a factor L_i after tent-folding,
                     Wait: check exact constant! Let's compute exact folded tent!)
"""

import math
import numpy as np


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def next_prime(n: int) -> int:
    x = n
    if x % 2 == 0:
        x += 1
    while not is_prime(x):
        x += 2
    return x


def legendre_table(p: int) -> np.ndarray:
    chi = np.zeros(p, dtype=np.int8)
    for x in range(1, p):
        chi[(x * x) % p] = 1
    for x in range(1, p):
        if chi[x] == 0:
            chi[x] = -1
    return chi


def find_best_shift(p: int, L3: int):
    chi = legendre_table(p)
    best_a = None
    best_maxS = 10**9
    for a in range(1, p):
        # Check validity: a + j != 0 and 2a + t != 0 mod p
        valid = True
        for j in range(L3):
            if (a + j) % p == 0:
                valid = False
                break
        if not valid:
            continue
        for t in range(2 * L3 - 1):
            if (2 * a + t) % p == 0:
                valid = False
                break
        if not valid:
            continue
        sig = np.array([int(chi[(a + j) % p]) for j in range(L3)], dtype=np.int64)
        # Self-convolution of sig gives S_t for t = 0..2*L3-2
        S = np.convolve(sig, sig)
        maxS = int(np.max(np.abs(S)))
        if maxS < best_maxS:
            best_maxS = maxS
            best_a = a
    return best_a, best_maxS


def build_and_verify(p: int, L1: int, L2: int, L3: int):
    M0 = L1 * L2 * L3 * p * p
    P = next_prime(M0)
    a, maxS = find_best_shift(p, L3)
    assert a is not None, f"No valid shift a for p={p}, L3={L3}"

    # Build set A
    x_arr = np.arange(p, dtype=np.int64)
    x2_arr = (x_arr * x_arr) % p
    j1_arr = np.arange(L1, dtype=np.int64)
    j2_arr = np.arange(L2, dtype=np.int64)

    ind = np.zeros(M0, dtype=np.float64)
    total_pts = 0
    for j3 in range(L3):
        c_j3 = pow((a + j3) % p, p - 2, p)
        y_arr = (c_j3 * x2_arr) % p  # length p
        # base_xy = x + y * L1 * p, for each x in [0, p-1]
        base_xy = x_arr + y_arr * (L1 * p)  # length p
        # Add j1 * p
        blk1 = (base_xy[:, None] + (j1_arr * p)[None, :]).ravel()  # length p * L1
        # Add j2 * L1 * p^2 + j3 * L1 * L2 * p^2
        base_j3 = j3 * (L1 * L2 * p * p)
        for j2 in j2_arr:
            pts = blk1 + j2 * (L1 * p * p) + base_j3
            ind[pts] += 1.0
            total_pts += len(pts)

    assert np.all((ind == 0.0) | (ind == 1.0)), "Collision inside A!"
    assert int(np.sum(ind)) == L1 * L2 * L3 * p, "Cardinality mismatch!"

    # Compute exact integer self-convolution via FFT (length >= 2*M0)
    nfft = 1
    while nfft < 2 * M0:
        nfft <<= 1
    F = np.fft.rfft(ind, nfft)
    rZ_full = np.rint(np.fft.irfft(F * F, nfft)).astype(np.int64)
    rZ = rZ_full[: 2 * M0]

    # Sanity check total sum
    assert int(np.sum(rZ)) == (L1 * L2 * L3 * p) ** 2, "Convolution sum mismatch!"

    # Fold modulo M0 and modulo P
    rM0 = rZ[:M0] + rZ[M0 : 2 * M0]
    rP = np.zeros(P, dtype=np.int64)
    rP[:M0] += rZ[:M0]
    rem = 2 * M0 - P
    if rem > 0:
        rP[:rem] += rZ[P : 2 * M0]
    rP[M0:P] += rZ[M0:P]

    # Exact average = |A|^2 / M0 = (L1*L2*L3*p)^2 / (L1*L2*L3*p^2) = L1*L2*L3
    target = L1 * L2 * L3
    # Wait: check folded tent! j1 gives factor L1 (no tent, wraps modulo L1!),
    # j2 gives factor L2 (wait: DOES j2 wrap into j3? YES! j2 carries into j3!),
    # and ONLY j3 has the tent function Lambda(m / M0) which folds to 1 in Z/M0 Z!
    # So target = L1 * L2 * L3!
    err_M0 = np.abs(rM0 - target)
    err_P = np.abs(rP - target)

    mean_M0 = float(np.mean(rM0))
    rms_M0 = float(np.sqrt(np.mean((rM0 - target) ** 2)))
    max_M0 = int(np.max(err_M0))
    min_M0, hi_M0 = int(np.min(rM0)), int(np.max(rM0))

    max_P = int(np.max(err_P))
    min_P, hi_P = int(np.min(rP)), int(np.max(rP))

    print(
        f"p={p:3d}, L=({L1},{L2},{L3:2d}), M0={M0:9d}, P={P:9d} (d={P-M0:2d}) | "
        f"a={a:3d}, max|S_t|={maxS:2d} | target={target:4d} (mean={mean_M0:.1f})"
    )
    print(
        f"  Z/M0 Z: range=[{min_M0:4d}, {hi_M0:4d}], max|e|={max_M0:4d} "
        f"(rel={max_M0/target:.4f}), RMS/sqrt(targ)={rms_M0/math.sqrt(target):.3f}"
    )
    print(
        f"  Z/P  Z: range=[{min_P:4d}, {hi_P:4d}], max|e|={max_P:4d} "
        f"(rel={max_P/target:.4f})"
    )


if __name__ == "__main__":
    cases = [
        (37, 2, 2, 6),
        (53, 3, 3, 8),
        (71, 4, 4, 12),
        (89, 5, 5, 16),
    ]
    for p, L1, L2, L3 in cases:
        build_and_verify(p, L1, L2, L3)
