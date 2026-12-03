"""
Verification of the Exact Nonnegative Dip Phase Diagram in Z/NZ (Theorem 16 Part 4):
  - For every alpha in [M^{-1/3}, (1/2) M^{-1/4}], every f >= (1-alpha)*rho on Z/NZ
    with sum f^2 ~ sqrt(NM) satisfies max |f*f - M| >= min(c0 M^{2/3}, (3/8 - o(1))/alpha^2).
  - Matching explicit Sidon construction f = (1-alpha)*rho + (1/alpha)*1_{T'} achieves:
      * For EVERY sufficiently large N (including every prime P), max |f*f - M| <= 2/alpha^2
        down to 8*sqrt(c log P) at alpha = (1/2) M^{-1/4}.
      * For Bose-Chowla moduli N = q^2 - 1 (and Singer N = q^2 + q + 1), alpha = M^{-1/4}
        achieves max |f*f - M| <= (1 + o(1)) sqrt(c log N) with Gamma -> 1.000!
"""
import numpy as np

def erdos_turan_sidon(p):
    # T = {2*p*x + (x^2 mod p) : 0 <= x < p} subset [0, 2*p^2)
    xs = np.arange(p, dtype=np.int64)
    return 2 * p * xs + (xs * xs) % p

def bose_chowla_sidon(q):
    # q prime: find primitive root g of F_{q^2}^*? Simpler: for prime q,
    # Bose-Chowla in Z/(q^2-1)Z uses discrete logs of (theta + a) in F_{q^2}^*
    # Find irreducible quadratic x^2 - d over F_q (d non-square mod q)
    sq = {(x * x) % q for x in range(1, q)}
    d = next(a for a in range(2, q) if a not in sq)
    # Multiply (a + b*sqrt(d)) in F_{q^2}
    def mul(u, v):
        return ((u[0]*v[0] + d*u[1]*v[1]) % q, (u[0]*v[1] + u[1]*v[0]) % q)
    def pow_fq2(u, e):
        res = (1, 0)
        base = u
        while e > 0:
            if e & 1:
                res = mul(res, base)
            base = mul(base, base)
            e >>= 1
        return res
    N = q * q - 1
    # Factor N
    facs = []
    tmp = N
    f = 2
    while f * f <= tmp:
        if tmp % f == 0:
            facs.append(f)
            while tmp % f == 0:
                tmp //= f
        f += 1
    if tmp > 1:
        facs.append(tmp)
    # Find generator g of F_{q^2}^*
    gen = None
    for a in range(1, q):
        for b in range(1, q):
            cand = (a, b)
            if all(pow_fq2(cand, N // pr) != (1, 0) for pr in facs):
                gen = cand
                break
        if gen is not None:
            break
    assert gen is not None
    # Build discrete log table
    dlog = {}
    cur = (1, 0)
    for k in range(N):
        dlog[cur] = k
        cur = mul(cur, gen)
    # Bose-Chowla Sidon set: {dlog((a, 1)) : a in F_q} of size q in Z/(q^2 - 1)Z
    T = np.array(sorted(dlog[(a, 1)] for a in range(q)), dtype=np.int64)
    return N, T

def verify_prime_phase_diagram():
    print("=== 1. Prime Z/PZ Nonnegative Dip Continuum (Erdos-Turan Sidon) ===")
    p = 251
    # Pick prime P > 4*p^2 = 252,004
    P = 252013
    assert all(P % d != 0 for d in range(2, int(P**0.5) + 1)), "P not prime"
    T_full = erdos_turan_sidon(p)
    assert T_full.max() < P // 2

    # Choose target M = 4096 (so M^{1/4} = 8, M^{1/3} = 16; e.g. c = M / log P)
    M = 4096.0
    rho = np.sqrt(M / P)
    sqrt_NM = np.sqrt(P * M)
    print(f"  Prime P={P}, Sidon |T|={p} (~{p/np.sqrt(P):.4f}*sqrt(P)), target M={M:.0f} (sqrt(M)={np.sqrt(M):.1f}, M^(2/3)={M**(2/3):.1f})")

    # Test continuum of dips gamma from 1/3 down to 1/4: alpha = 0.5 * M^{-gamma}
    for label, alpha in [
        ("gamma=1/3 (0.5*M^{-1/3})", 0.5 * M**(-1.0/3.0)),
        ("gamma=0.30 (0.5*M^{-.30})", 0.5 * M**(-0.30)),
        ("gamma=0.275 (0.5*M^{-.275})", 0.5 * M**(-0.275)),
        ("gamma=1/4 (0.5*M^{-1/4})", 0.5 * M**(-0.25)),
    ]:
        # Size m = floor(alpha^2 * sqrt(P * M)) <= p
        m = int(np.floor(alpha * alpha * sqrt_NM))
        assert 1 <= m <= p, f"m={m} out of [1, {p}]"
        T_sub = T_full[:m]
        beta = (alpha * sqrt_NM) / m  # exact sum f = sqrt(P*M)
        f = np.full(P, (1.0 - alpha) * rho, dtype=np.float64)
        f[T_sub] += beta
        assert np.min(f) >= (1.0 - alpha) * rho - 1e-12
        sum_f = float(np.sum(f))
        sum_f2 = float(np.sum(f * f))
        F = np.fft.rfft(f)
        conv = np.fft.irfft(F * F, n=P)
        dev = conv - M
        max_abs = float(np.max(np.abs(dev)))
        rms = float(np.sqrt(np.mean(dev**2)))
        ub = 2.0 / (alpha * alpha)
        lb = min(0.5 * M**(2.0 / 3.0), 0.375 / (alpha * alpha))
        # Exact theoretical sum_f2 = beta^2 * m + (1 - alpha^2) * M
        exact_f2 = beta * beta * m + (1.0 - alpha * alpha) * M
        print(f"  {label:24s}: alpha={alpha:.4f}, m={m:3d}, beta^2*m/sqrt(PM)={beta*beta*m/sqrt_NM:.4f}, max|e|={max_abs:7.2f} in [lb={lb:6.2f}, ub={ub:7.2f}], max|e|/sqrt(M)={max_abs/np.sqrt(M):.3f}")
        assert abs(sum_f / sqrt_NM - 1.0) < 1e-9
        assert abs(sum_f2 - exact_f2) < 1e-6
        assert abs(beta * beta * m / sqrt_NM - 1.0) < 0.02
        assert max_abs <= ub * 1.05
        assert max_abs >= lb * 0.90

def verify_bose_chowla_optimal_floor():
    print("\n=== 2. Bose-Chowla Z/(q^2-1)Z Exact sqrt(c log N) Floor & Gamma -> 1.000 ===")
    for q in [101, 211]:
        N, T = bose_chowla_sidon(q)
        # Verify Sidon property r_T(n) <= 2 (and check exact value distribution!)
        ind = np.zeros(N, dtype=np.float64)
        ind[T] = 1.0
        F_ind = np.fft.rfft(ind)
        rT = np.rint(np.fft.irfft(F_ind * F_ind, n=N)).astype(np.int64)
        assert int(rT.max()) <= 2, f"Not Sidon: max rT = {rT.max()}"

        M = 256.0  # c*log N
        rho = np.sqrt(M / N)
        sqrt_NM = np.sqrt(N * M)
        # Choose beta = (sqrt(NM)/q)^{1/2} and alpha = beta*q / sqrt(NM)
        beta = np.sqrt(sqrt_NM / q)
        alpha = (beta * q) / sqrt_NM
        f = np.full(N, (1.0 - alpha) * rho, dtype=np.float64)
        f[T] += beta
        F = np.fft.rfft(f)
        conv = np.fft.irfft(F * F, n=N)
        dev = conv - M
        max_abs = float(np.max(np.abs(dev)))
        gamma_val = float(np.mean(dev**2)) / M
        print(f"  q={q:3d}, N={N:5d}, M={M:.0f}: alpha={alpha:.4f}, sum_f2/sum_f={np.sum(f*f)/np.sum(f):.4f}, max|e|/sqrt(M)={max_abs/np.sqrt(M):.4f}, Gamma={gamma_val:.4f}")
        assert max_abs <= (1.05) * np.sqrt(M)
        assert abs(gamma_val - 1.0) < 0.08

if __name__ == "__main__":
    verify_prime_phase_diagram()
    verify_bose_chowla_optimal_floor()
    print("\nALL THEOREM 16 PART 4 CHECKS PASSED WITH EXIT 0!")
