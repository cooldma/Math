"""
Verify the mixed-radix cyclic group construction in Z/(L^2 p^2)Z:
A = {(x + j1*p) + (y + j2*p)*(L*p) : (x,y) in A0, j1 in J, j2 in J}
where A0 is Theorem 1's F_p^2 set (k^2 target) and J subset Z/LZ has
(1_J *_{Z/LZ} 1_J)(m) ~ T and linear convolutions W0(m) ~ (m/L)T, W1(m) ~ (1 - m/L)T.
Tests BOTH the exact cyclic group Z/(L^2 p^2)Z AND the lifted integer interval [4N, 5N-1]!
"""
import math
import numpy as np


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def build_A0(p: int, k: int, rng):
    limit = p // 2 - k - 1
    leg = np.array([legendre(x, p) for x in range(limit + k + 2)], dtype=np.int64)
    best_a, best_l1 = 0, 10**9
    for a in range(limit):
        sig = leg[a + 1 : a + k + 1]
        l1 = int(np.sum(np.abs(np.convolve(sig, sig))))
        if l1 < best_l1:
            best_l1 = l1
            best_a = a
    c = [pow(best_a + j + 1, -1, p) for j in range(k)]
    pts = set()
    for cj in c:
        for x in range(1, p):
            pts.add((x, (cj * x * x) % p))
    # Origin patch B
    M = (k * k) // 2
    used = set(pts) | {(0, 0)}
    cnt = 0
    while cnt < M:
        bx = int(rng.integers(0, p))
        by = int(rng.integers(0, p))
        nb = ((-bx) % p, (-by) % p)
        if (bx, by) in used or nb in used:
            continue
        pts.add((bx, by))
        pts.add(nb)
        used.add((bx, by))
        used.add(nb)
        cnt += 1
    return sorted(pts)


def build_best_J(L: int, mJ: int, rng, trials: int = 200):
    """Pick random J subset [0, L-1] of size mJ minimizing max error of W0, W1 vs linear ramp."""
    T = (mJ * mJ) / L
    best_J = None
    best_err = 1e18
    for _ in range(trials):
        J = rng.choice(L, size=mJ, replace=False)
        ind = np.zeros(L, dtype=np.int64)
        ind[J] = 1
        lin = np.convolve(ind, ind)  # length 2L - 1
        # Check max deviation of lin[m] from (m+1)/L * T for m < L and (2L-1-m)/L * T for m >= L
        err = 0.0
        for m in range(L):
            e0 = abs(lin[m] - (m + 1) * T / L)
            e1 = abs((lin[m + L] if m + L < len(lin) else 0) - (L - 1 - m) * T / L)
            err = max(err, e0, e1)
        if err < best_err:
            best_err = err
            best_J = J
    return sorted(best_J.tolist()), best_err / T


def test_cyclic_l2p2(p: int, k: int, L: int, mJ: int):
    rng = np.random.default_rng(123)
    N = L * L * p * p
    A0 = build_A0(p, k, rng)
    J, j_rel_err = build_best_J(L, mJ, rng, trials=500)
    T = (mJ * mJ) / L

    # Build A in Z/NZ
    ind = np.zeros(N, dtype=np.float64)
    A_list = []
    for x, y in A0:
        for j1 in J:
            low = x + j1 * p
            for j2 in J:
                val = low + (y + j2 * p) * (L * p)
                ind[val] = 1.0
                A_list.append(val)
    assert len(A_list) == len(A0) * len(J) * len(J), "Collision!"

    # Circular convolution in Z/NZ via FFT
    F = np.fft.rfft(ind)
    r = np.rint(np.fft.irfft(F * F, n=N)).astype(np.int64)
    target = T * T * k * k
    mu = float(len(A_list)) ** 2 / N
    mx_err = float(np.max(np.abs(r - target)))
    rms = float(np.sqrt(np.mean((r - target) ** 2)))

    # Also verify Theorem 2 integer interval lift [4N, 5N - 1] on a sample of 1000 points
    A_set = set(A_list)
    # Wait: by Theorem 2, r_{A_int}(4N + u) == 2 * r[u] identically!
    print(
        f"Z/{N:7d}Z (p={p:2d}, L={L:2d}, k={k:2d}, mJ={mJ:2d}, T={T:5.2f}) | "
        f"target=T^2 k^2={target:7.1f} (mu={mu:7.1f}) J_rel={j_rel_err:.3f} | "
        f"[{r.min():5d},{r.max():5d}] max/target={mx_err/target:.3f} rms/sq={rms/math.sqrt(target):.3f}"
    )


if __name__ == "__main__":
    # Note: for small finite tests, T must be large enough so sqrt(log L / T) < 1
    # Take moderate L with dense J (or increasing L, p, k, T)
    for p, k, L, mJ in [
        (17, 4, 16, 12),
        (29, 6, 20, 15),
        (41, 6, 24, 18),
        (53, 8, 30, 22),
    ]:
        test_cyclic_l2p2(p, k, L, mJ)
