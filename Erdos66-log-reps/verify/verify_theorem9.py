"""
Verify all analytic constants, identities, and numerical sanity checks for Theorem 9
(Unconditional L^2 and L^infty strict improvement over the Erdos-Sarkozy / Horvath constant 1:
Gamma >= 1.0162, sqrt(Gamma) >= 1.00806).
"""
import math
import numpy as np


def verify_analytic_constants():
    # 1. Exact series for I_{1/2}(alpha) = (1/(2pi)) int_0^{2pi} (1 - alpha cos u)^{-1/2} du
    #    = sum_{j>=0} [C(4j, 2j) * C(2j, j) / 64^j] * alpha^{2j}
    alpha = 0.875  # 7/8
    N_terms = 30
    partial = 0.0
    for j in range(N_terms):
        c_j = math.comb(4 * j, 2 * j) * math.comb(2 * j, j) / (64 ** j)
        partial += c_j * (alpha ** (2 * j))
    # Coefficient ratio c_{j+1}/c_j = (4j+1)(4j+3)/(16(j+1)^2) < 1 for all j >= 0
    c_N = math.comb(4 * N_terms, 2 * N_terms) * math.comb(2 * N_terms, N_terms) / (64 ** N_terms)
    tail_ub = c_N * (alpha ** (2 * N_terms)) / (1.0 - alpha * alpha)
    I_ub = partial + tail_ub

    us = np.linspace(0, 2 * math.pi, 100001)
    I_quad = float(np.trapezoid(1.0 / np.sqrt(1.0 - alpha * np.cos(us)), us) / (2 * math.pi))
    assert I_quad < I_ub < 1.2906, f"Bound failed: {I_quad} < {I_ub}"
    print(f"I_{{1/2}}(7/8): quadrature={I_quad:.10f}, rigorous upper bound={I_ub:.10f} < 1.2906")

    # 2. Verify coupled-p contradiction at Gamma = 1.0162 (so sqrt(Gamma) >= 1.008067):
    #    For every p in [0, 1], E[Delta_0^-] <= p*sqrt(1-p^2)*eta*Sigma, ||Delta_0^-||_2 = p*eta*Sigma,
    #    giving 3/4 - Gamma/2 <= 4 * max_{p in [0,1]} [ c_a * p*sqrt(1-p^2)*eta + (p*I_ub + p^2)*eta^2 / a^2 ].
    Gamma = 1.0162
    eta = math.sqrt(Gamma - 1.0)
    ca = (I_ub - 1.0) / (alpha * alpha)
    # Rigorous upper bound over ALL p in [0, 1] by splitting [0, 1] into 10,000 subintervals
    # and bounding each monotone/Lipschitz piece on each subinterval [p_i, p_{i+1}]!
    M_grid = 10000
    max_rhs_ub = 0.0
    for i in range(M_grid):
        p0 = i / M_grid
        p1 = (i + 1) / M_grid
        # Upper bound on p*sqrt(1-p^2) on [p0, p1]: peak is at 1/sqrt(2)
        s0 = p0 * math.sqrt(1.0 - p0 * p0)
        s1 = p1 * math.sqrt(1.0 - p1 * p1)
        if p0 <= math.sqrt(0.5) <= p1:
            s_ub = 0.5
        else:
            s_ub = max(s0, s1)
        # p*I_ub + p^2 is strictly increasing in p, so upper bound at p1
        quad_ub = (p1 * I_ub + p1 * p1) * (eta * eta) / (alpha * alpha)
        val_ub = 4.0 * (ca * s_ub * eta + quad_ub)
        if val_ub > max_rhs_ub:
            max_rhs_ub = val_ub
    lhs = 0.75 - 0.5 * Gamma
    assert lhs > max_rhs_ub, f"Expected contradiction LHS > max_rhs_ub, got {lhs} <= {max_rhs_ub}"
    print(f"Rigorous contradiction at Gamma={Gamma} (sqrt(Gamma)={math.sqrt(Gamma):.6f}): "
          f"LHS={lhs:.6f} > max_p RHS_ub={max_rhs_ub:.6f}")

    # 3. Verify exact second-difference kernel identity:
    for b in [0.5, 0.8, 0.95]:
        ts = np.linspace(-b, b, 100001)
        val = float(np.trapezoid((b - np.abs(ts)) * 2.0 / ((1.0 + ts) ** 3), ts))
        exact = 2.0 * b * b / (1.0 - b * b)
        assert abs(val - exact) < 1e-4
    print("Second-difference kernel identity verified.")

    # 4. Verify circle Leibniz identity 4*|F|^2*|zF'|^2 == |zM' + zE'|^2 on random set A
    rng = np.random.default_rng(123)
    c = 4.0
    M_max = 40000
    N = 3000.0
    r = math.exp(-1.0 / N)
    ns = np.arange(M_max)
    ps = np.zeros(M_max)
    ps[2:] = np.minimum(1.0, np.sqrt(c * np.log(ns[2:]) / (math.pi * ns[2:])))
    A_ind = (rng.random(M_max) < ps).astype(np.float64)
    L = 1 << 17
    fa = np.fft.rfft(A_ind, n=L)
    rA_full = np.rint(np.fft.irfft(fa * fa, n=L))[:2 * M_max - 1]
    ns_full = np.arange(2 * M_max - 1)
    targ_full = np.zeros(2 * M_max - 1)
    targ_full[2:] = c * np.log(ns_full[2:])
    e_full = rA_full - targ_full
    rn = r ** ns
    rn_full = r ** ns_full
    F_v = np.fft.fft(A_ind * rn, n=L)
    zFp_v = np.fft.fft(ns * A_ind * rn, n=L)
    zEp_v = np.fft.fft(ns_full * e_full * rn_full, n=L)
    zMp_v = np.fft.fft(ns_full * targ_full * rn_full, n=L)
    th = 2 * math.pi * np.arange(L) / L
    th = np.where(th > math.pi, th - 2 * math.pi, th)
    mask = np.abs(th) >= 2 * (math.log(N) ** 2) / N
    lhs_num = float(np.mean(4.0 * (np.abs(F_v[mask]) ** 2) * (np.abs(zFp_v[mask]) ** 2)))
    rhs_num = float(np.mean(np.abs(zMp_v[mask] + zEp_v[mask]) ** 2))
    rel_err = abs(lhs_num - rhs_num) / lhs_num
    assert rel_err < 1e-12, f"Circle identity mismatch: {rel_err}"
    print(f"Circle Leibniz identity verified on random set A: rel_err={rel_err:.2e}")
    print("ALL THEOREM 9 ASSERTIONS PASSED.")


if __name__ == "__main__":
    verify_analytic_constants()
