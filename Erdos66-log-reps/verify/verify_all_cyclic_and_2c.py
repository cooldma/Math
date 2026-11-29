"""
Verify TWO major new theorems:
1. Theorem 2A (ALL cyclic groups Z/NZ, including PRIME P):
   Embed A subset [0, L^2 p^2 - 1] directly into Z/PZ where P >= L^2 p^2 is a nearby prime!
2. Theorem 2C (Super-polynomial-ratio integer interval via B1 + M1 * J2):
   Verify exact formula for r_A(n) on [N1, X] with self-convolution 1_A *_Z 1_A!
"""
import math
import numpy as np
from verify_cyclic_l2p2 import build_A0


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0:
            return False
    return True


def next_prime(n: int) -> int:
    while not is_prime(n):
        n += 1
    return n


def verify_prime_cyclic():
    print("=== Theorem 2A: PRIME Cyclic Groups Z/PZ (A subset [0, L^2 p^2 - 1] mod P) ===")
    for p, k, L in [(101, 4, 4), (199, 6, 5), (307, 8, 6)]:
        rng = np.random.default_rng(42)
        M = L * L * p * p
        P = next_prime(M + 1)  # First prime strictly larger than M!
        A0 = build_A0(p, k, rng)
        ind = np.zeros(P, dtype=np.float64)
        for x, y in A0:
            for j1 in range(L):
                low = x + j1 * p
                for j2 in range(L):
                    ind[low + (y + j2 * p) * (L * p)] = 1.0
        # Circular convolution mod PRIME P!
        # Use power-of-2 padded linear conv then fold mod P (fast even for prime P!)
        sz = 1
        while sz < 2 * P:
            sz <<= 1
        F = np.fft.rfft(ind, n=sz)
        lin = np.rint(np.fft.irfft(F * F, n=sz)[: 2 * P - 1]).astype(np.int64)
        rP = lin[:P].copy()
        rP[: P - 1] += lin[P : 2 * P - 1]

        targ = L * L * k * k
        mx = int(np.max(np.abs(rP - targ)))
        rms = float(np.sqrt(np.mean((rP - targ) ** 2)))
        print(
            f"PRIME Z/{P:7d}Z (M={M:7d}, d={P-M:3d}, p={p:3d}, k={k}, L={L}) | "
            f"targ={targ:4d} [{rP.min():4d},{rP.max():4d}] max/targ={mx/targ:.3f} rms/sq={rms/math.sqrt(targ):.2f}"
        )


def verify_theorem2c_self_conv():
    print("\n=== Theorem 2C: Pure Self-Convolution 1_A *_Z 1_A via B1 + M1 * J2 ===")
    rng = np.random.default_rng(101)
    p, k, L1 = 67, 6, 4
    M1 = L1 * L1 * p * p  # 71824
    L2 = 40
    # Dense enough J2 on [0, L2-1] with w_j ~ sqrt(T / (pi * j)) to be flat on [12, 38]
    # Actually test constant-density random J2 on [0, L2-1] vs sqrt(1/j) density:
    # For a quick exact verification of the factorization r_A(m*M1 + u) ~ r_{J2}(m) * r_{B1}(u):
    A0 = build_A0(p, k, rng)
    B1 = []
    for x, y in A0:
        for j1 in range(L1):
            for j2 in range(L1):
                B1.append(x + j1 * p + (y + j2 * p) * (L1 * p))
    B1 = sorted(B1)
    # Build B1 cyclic conv mod M1
    indB = np.zeros(M1, dtype=np.float64)
    indB[B1] = 1.0
    FB = np.fft.rfft(indB)
    rB = np.rint(np.fft.irfft(FB * FB, n=M1)).astype(np.int64)

    # Pick J2 subset [0, L2-1] with p_j = min(1, sqrt(T / (pi * max(1, j)))) for T = 10
    T = 10.0
    best_J2 = None
    best_jerr = 1e9
    for _ in range(300):
        J2 = [j for j in range(1, L2) if rng.random() < min(1.0, math.sqrt(T / (math.pi * j)))]
        indJ = np.zeros(L2, dtype=np.int64)
        indJ[J2] = 1
        rJ = np.convolve(indJ, indJ)
        sub = rJ[15:L2]
        e = float(np.max(np.abs(sub - T)))
        if e < best_jerr:
            best_jerr = e
            best_J2 = J2
    indJ = np.zeros(L2, dtype=np.int64)
    indJ[best_J2] = 1
    rJ = np.convolve(indJ, indJ)

    # Build A = B1 + M1 * J2 subset [0, L2 * M1]
    X = L2 * M1
    indA = np.zeros(X, dtype=np.float64)
    for j in best_J2:
        off = j * M1
        for b in B1:
            indA[b + off] = 1.0
    sz = 1
    while sz < 2 * X:
        sz <<= 1
    FA = np.fft.rfft(indA, n=sz)
    rA = np.rint(np.fft.irfft(FA * FA, n=sz)[:X]).astype(np.int64)

    # Verify on [15*M1, L2*M1 - 1]
    lo, hi = 15 * M1, X - 1
    subA = rA[lo:hi]
    targ = T * L1 * L1 * k * k
    # Check exact factorization: for each m in [15, L2-1], rA[m*M1 + u] is bounded between
    # min(rJ[m], rJ[m-1])*rB[u] and max(rJ[m], rJ[m-1])*rB[u]
    viol = 0
    for m in range(15, L2):
        lo_j = min(int(rJ[m]), int(rJ[m - 1]))
        hi_j = max(int(rJ[m]), int(rJ[m - 1]))
        seg = rA[m * M1 : (m + 1) * M1]
        if np.any(seg < lo_j * rB) or np.any(seg > hi_j * rB):
            viol += 1
    print(
        f"X={X} (M1={M1}, L2={L2}, |J2|={len(best_J2)}, T={T:.1f}) | "
        f"rJ on [15..{L2-1}]: [{rJ[15:L2].min()},{rJ[15:L2].max()}] | "
        f"rA on [{lo}..{hi}]: [{subA.min()},{subA.max()}] mean={subA.mean():.1f} targ={targ:.1f} | "
        f"exact sandwich violations={viol}"
    )
    assert viol == 0, "Sandwich inequality violated!"


if __name__ == "__main__":
    verify_prime_cyclic()
    verify_theorem2c_self_conv()
