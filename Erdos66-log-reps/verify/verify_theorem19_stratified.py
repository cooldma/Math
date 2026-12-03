"""
Independent verification of Theorem 19 (Impossibility of Arbitrary Block-Hypergeometric
and Stratified Random Sets with Unbounded Dependence Range):
  1. 4-line Rolle/Leibniz real-rootedness of Hypergeometric PGFs -> independent Bernoulli sum
  2. Exact exponential-tilt inequalities: e^{-t} Var(Z) <= psi''(t) <= e^t Var(Z) and KL <= (e/2) beta^2 Var(Z)
  3. Exact empirical upper-tail overshoot of 1-per-block stratified and dyadic-block hypergeometric sets
"""
import math
import numpy as np

def verify_hypergeometric_real_roots_and_tilt():
    print("=== 1. Hypergeometric Real-Rootedness & Exponential Tilt Inequalities ===")
    for N, k, m in [(10, 4, 5), (20, 7, 11), (35, 12, 15), (50, 10, 20)]:
        # Exact hypergeometric pmf
        r = min(k, m)
        denom = math.comb(N, m)
        pmf = np.array([math.comb(k, t) * math.comb(N - k, m - t) / denom for t in range(r + 1)], dtype=np.float64)
        assert abs(np.sum(pmf) - 1.0) < 1e-13
        # Roots of P_Z(z) = sum pmf[t] z^t (highest degree first for np.roots)
        coeffs = pmf[::-1]
        # Trim leading zeros (if any)
        nz = np.flatnonzero(coeffs > 0)
        roots = np.roots(coeffs[nz[0]:])
        # All roots must be real and <= 0!
        max_imag = float(np.max(np.abs(roots.imag)))
        max_real = float(np.max(roots.real))
        assert max_imag < 1e-9, f"Complex root found: max_imag={max_imag}"
        assert max_real <= 1e-9, f"Positive root found: max_real={max_real}"
        # Recover Bernoulli probs pi_i = 1 / (1 - root_i) in (0, 1]
        pis = 1.0 / (1.0 - roots.real)
        assert np.all(pis > 0.0) and np.all(pis <= 1.0 + 1e-9)
        mu = k * m / N
        var = (k * m / N) * (1.0 - k / N) * (N - m) / (N - 1)
        assert abs(np.sum(pis) - mu) < 1e-10
        assert abs(np.sum(pis * (1.0 - pis)) - var) < 1e-10

        # Check exponential tilt for beta in (0, 1]
        ts = np.arange(r + 1, dtype=np.float64)
        for beta in [0.1, 0.3, 0.7, 1.0]:
            # Exact log MGF psi(beta), mean_Q, var_Q, KL(Q || P)
            w = pmf * np.exp(beta * ts)
            Z_beta = float(np.sum(w))
            q = w / Z_beta
            mu_q = float(np.sum(q * ts))
            var_q = float(np.sum(q * (ts - mu_q)**2))
            kl = float(beta * mu_q - math.log(Z_beta))
            assert var_q >= math.exp(-beta) * var - 1e-11
            assert var_q <= math.exp(beta) * var + 1e-11
            assert mu_q >= mu + (beta / math.e) * var - 1e-11
            assert kl <= 0.5 * math.e * (beta**2) * var + 1e-11
        print(f"  Hyp(N={N:2d}, k={k:2d}, m={m:2d}): max|Im(root)|={max_imag:.2e}, max Re(root)={max_real:.3f}, pi in [{pis.min():.3f},{pis.max():.3f}], tilt bounds exact!")

def verify_stratified_and_dyadic_hypergeometric():
    print("\n=== 2. Empirical Overshoot of 1-per-Block Stratified & Dyadic-Hypergeometric Sets ===")
    rng = np.random.default_rng(202612)
    c = 4.0
    M_max = 1 << 18  # 262,144
    n_idx = np.arange(M_max, dtype=np.float64)
    rho = np.zeros(M_max, dtype=np.float64)
    rho[2:] = np.minimum(0.5, np.sqrt(c * np.log(n_idx[2:]) / (np.pi * n_idx[2:])))

    # Model A: 1-per-block stratified random set (exact O(1) counting function!)
    ind_strat = np.zeros(M_max, dtype=np.float64)
    cum = 0.0
    start = 2
    for a in range(2, M_max):
        cum += rho[a]
        if cum >= 1.0:
            pick = int(rng.integers(start, a + 1))
            ind_strat[pick] = 1.0
            cum -= 1.0
            start = a + 1

    # Model B: Dyadic-block hypergeometric (exact deterministic count in every [2^j, 2^{j+1})!)
    ind_dyad = np.zeros(M_max, dtype=np.float64)
    for j in range(1, 18):
        lo, hi = 1 << j, 1 << (j + 1)
        kj = int(round(float(np.sum(rho[lo:hi]))))
        kj = min(kj, (hi - lo) // 2)
        picks = rng.choice(np.arange(lo, hi), size=kj, replace=False)
        ind_dyad[picks] = 1.0

    fft_len = 1 << 19
    for label, ind in [("1-per-block stratified", ind_strat), ("Dyadic-block hypergeometric", ind_dyad)]:
        F = np.fft.rfft(ind, n=fft_len)
        rA = np.rint(np.fft.irfft(F * F, n=fft_len)[:M_max]).astype(np.int64)
        # Check ratios on [M_max/2, M_max)
        sl = slice(M_max // 2, M_max)
        target = c * np.log(n_idx[sl])
        ratios = rA[sl] / target
        cnt_err = abs(float(np.sum(ind)) - float(np.sum(rho)))
        print(f"  {label:28s}: |A|={int(np.sum(ind)):5d} (|count err|={cnt_err:5.1f}), r_A/(c log n) on [N/2,N): min={ratios.min():.3f}, max={ratios.max():.3f}, mean={ratios.mean():.4f}")
        assert ratios.max() > 1.35, f"Expected clear upper overshoot for {label}"
        assert ratios.min() < 0.65, f"Expected clear lower undershoot for {label}"

if __name__ == "__main__":
    verify_hypergeometric_real_roots_and_tilt()
    verify_stratified_and_dyadic_hypergeometric()
    print("\nALL THEOREM 19 CHECKS PASSED WITH EXIT 0!")
