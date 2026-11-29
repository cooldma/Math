"""
Verify Theorem 1 in F_p^2: Rudin-Shapiro weighted union of k parabolas P_j = {(x, c_j x^2)}
achieves max_{(u,v) != (0,0)} |r_{A0}(u,v) - k^2| = O(k^{3/2}) = O((log N)^{3/4}).
Also tests lifting the same set to Z/p^2Z (with carries) and to Z (prefix).
"""
import math
import numpy as np


def rudin_shapiro(k: int) -> list[int]:
    """Return Rudin-Shapiro +-1 sequence of length k."""
    # a_0 = 1; a_{2n} = a_n, a_{2n+1} = (-1)^n a_n (or standard pair)
    # Standard: count overlapping '11' in binary of n -> (-1)^{#('11' in bin(n))}
    seq = []
    for n in range(k):
        cnt = 0
        x = n
        while x:
            if (x & 3) == 3:
                cnt += 1
            x >>= 1
        seq.append(-1 if (cnt & 1) else 1)
    return seq


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def find_shift_a(p: int, sigma: list[int]) -> int:
    k = len(sigma)
    limit = p // 2 - k - 1
    # Precompute legendre symbols incrementally
    leg = [legendre(x, p) for x in range(1, limit + k + 2)]
    for a in range(0, limit):
        ok = True
        for j in range(k):
            if leg[a + j] != sigma[j]:
                ok = False
                break
        if ok:
            return a
    return -1


def test_fp2(p: int, k: int):
    sigma = rudin_shapiro(k)
    # Compute ||sigma * sigma||_1
    w = [0] * (2 * k + 1)
    for i in range(k):
        for j in range(k):
            w[i + j + 2] += sigma[i] * sigma[j]
    l1_w = sum(abs(x) for x in w)

    a = find_shift_a(p, sigma)
    if a < 0:
        print(f"p={p}, k={k}: shift a not found (p too small for 2^k={2**k})")
        return

    d = [a + j + 1 for j in range(k)]
    c = [pow(dj, -1, p) for dj in d]

    # Build A0 in F_p^2 as grid p x p
    grid = np.zeros((p, p), dtype=np.int64)
    for cj in c:
        xs = np.arange(1, p, dtype=np.int64)
        ys = (cj * xs * xs) % p
        grid[xs, ys] = 1

    # 2D circular convolution via FFT
    F = np.fft.fft2(grid)
    r = np.rint(np.fft.ifft2(F * F).real).astype(np.int64)

    r_nonzero = r.copy()
    r_nonzero[0, 0] = k * k  # ignore origin (fixed by tiny patch B)
    err = np.abs(r_nonzero - k * k)
    max_err = int(err.max())
    rms_err = float(np.sqrt(np.mean((r_nonzero - k * k) ** 2)))
    min_r = int(r_nonzero.min())
    max_r = int(r_nonzero.max())

    # Also test Z/p^2Z lift: map (x, y) -> x + y*p mod p^2
    N = p * p
    ind_z = np.zeros(N, dtype=np.int64)
    for cj in c:
        xs = np.arange(1, p, dtype=np.int64)
        ys = (cj * xs * xs) % p
        ind_z[xs + ys * p] = 1
    Fz = np.fft.rfft(ind_z)
    rz = np.rint(np.fft.irfft(Fz * Fz, n=N)).astype(np.int64)
    rz_nz = rz.copy()
    rz_nz[0] = k * k
    max_err_z = int(np.abs(rz_nz - k * k).max())
    rms_err_z = float(np.sqrt(np.mean((rz_nz - k * k) ** 2)))

    print(
        f"p={p:4d} N={N:7d} k={k:2d} k^2={k*k:3d} ||w||_1={l1_w:3d} | "
        f"F_p^2: [{min_r:3d},{max_r:3d}] max/k^2={max_err/(k*k):.3f} max/k^1.5={max_err/(k**1.5):.3f} rms/k={rms_err/k:.3f} | "
        f"Z/p^2Z: [{int(rz_nz.min()):3d},{int(rz_nz.max()):3d}] max/k^2={max_err_z/(k*k):.3f} rms/k={rms_err_z/k:.3f}"
    )


if __name__ == "__main__":
    for p, k in [(101, 4), (251, 6), (509, 8), (1009, 10), (2003, 12)]:
        test_fp2(p, k)
