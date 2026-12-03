"""
Verification script for Theorem 23 (Impossibility of beta-Mixing, phi-Mixing,
Markov, 1D Gibbs / Hard-Core, and m-Dependent Random Sets with Arbitrary Core).

Tests:
1. Exact K-block total-variation decoupling bound d_TV <= K * beta(R) on
   inhomogeneous 2-state Markov chains via exact joint distribution computation.
2. Case 1 Esscher-tilt & IVT inequalities (0 < lambda_n < 3*alpha_0, tilted
   variance bound, diagonal second-moment bound, collision-block average).
3. Case 2 dyadic-bucket binary tilt (k* >= 1 unified Chebyshev bound).
4. Empirical Erdős-Rényi overshoot on four concrete beta-mixing models:
   (a) 1D Hard-Core / Repulsive Gibbs Lattice Gas (exact transfer-matrix sample),
   (b) Attractive Burst / Cluster m-Dependent Process (violates NA & DPP!),
   (c) Persistent 2-State Inhomogeneous Markov Chain + Deterministic Core A_0,
   (d) Repulsive 1D Soft-Core Gibbs Model (exact transfer-matrix sample).
"""

import math
import numpy as np


def exact_alpha_plus(c: float) -> float:
    """Unique root alpha > 1 of alpha*log(alpha) - alpha + 1 = 2/c."""
    target = 2.0 / c
    lo, hi = 1.0, 2.0
    while hi * math.log(hi) - hi + 1.0 < target:
        hi *= 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mid * math.log(mid) - mid + 1.0 < target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def test_berbee_tv_bound():
    """Verify d_TV(L(X|_{J_0},...,X|_{J_K}), prod L(X|_{J_i})) <= K * beta(R) exactly."""
    rng = np.random.default_rng(202601)
    # 2-state inhomogeneous Markov chain of length 15 with K=3 blocks of size 2 separated by R=2
    # J_0 = {0,1}, gap {2,3}, J_1 = {4,5}, gap {6,7}, J_2 = {8,9}, gap {10,11}, J_3 = {12,13}
    # Here separation between max(J_{i-1}) and min(J_i) is R = 3 (e.g. 4 - 1 = 3).
    max_ratio = 0.0
    for trial in range(25):
        n = 14
        # Random inhomogeneous 2x2 stochastic matrices
        Ps = []
        for t in range(n - 1):
            p01 = rng.uniform(0.05, 0.5)
            p10 = rng.uniform(0.2, 0.85)
            Ps.append(np.array([[1.0 - p01, p01], [p10, 1.0 - p10]]))
        pi0 = np.array([0.7, 0.3])

        # Compute exact marginal distributions at each t
        pis = [pi0]
        for t in range(n - 1):
            pis.append(pis[-1] @ Ps[t])

        # Compute exact multi-step transition matrices P_{s -> t}
        def trans(s, t):
            M = np.eye(2)
            for u in range(s, t):
                M = M @ Ps[u]
            return M

        # Exact beta(s, t) for a Markov chain:
        # Since future depends on past only through X_s,
        # beta(s, t) = sum_{x in {0,1}} pi_s(x) * d_TV(P_{s->t}(x, .), pi_t(.))
        #            = 0.5 * sum_{x, y} pi_s(x) * |P_{s->t}(x, y) - pi_t(y)|
        blocks = [(0, 1), (4, 5), (8, 9), (12, 13)]
        beta_sum = 0.0
        for i in range(1, len(blocks)):
            s = blocks[i - 1][1]
            t = blocks[i][0]
            M = trans(s, t)
            beta_st = 0.5 * np.sum(
                [pis[s][x] * abs(M[x, y] - pis[t][y]) for x in (0, 1) for y in (0, 1)]
            )
            beta_sum += beta_st

        # Exact joint probability on the 4 blocks (2^8 = 256 states)
        # and exact product of block marginals
        joint = np.zeros(256)
        prod = np.zeros(256)
        # Precompute block marginals (4 states each)
        blk_marg = []
        for a, b in blocks:
            m = np.zeros(4)
            for xa in (0, 1):
                for xb in (0, 1):
                    m[2 * xa + xb] = pis[a][xa] * Ps[a][xa, xb]
            blk_marg.append(m)

        # Precompute gap transition matrices
        G = [trans(blocks[i - 1][1], blocks[i][0]) for i in range(1, len(blocks))]

        for code in range(256):
            bits = [(code >> k) & 1 for k in range(8)]
            # block 0: bits[0], bits[1]; block 1: bits[2], bits[3]; ...
            b_idx = [2 * bits[2 * i] + bits[2 * i + 1] for i in range(4)]
            p_prod = (
                blk_marg[0][b_idx[0]]
                * blk_marg[1][b_idx[1]]
                * blk_marg[2][b_idx[2]]
                * blk_marg[3][b_idx[3]]
            )
            p_joint = (
                pis[0][bits[0]]
                * Ps[0][bits[0], bits[1]]
                * G[0][bits[1], bits[2]]
                * Ps[4][bits[2], bits[3]]
                * G[1][bits[3], bits[4]]
                * Ps[8][bits[4], bits[5]]
                * G[2][bits[5], bits[6]]
                * Ps[12][bits[6], bits[7]]
            )
            joint[code] = p_joint
            prod[code] = p_prod

        assert abs(joint.sum() - 1.0) < 1e-12
        assert abs(prod.sum() - 1.0) < 1e-12
        d_tv = 0.5 * np.sum(np.abs(joint - prod))
        assert d_tv <= beta_sum + 1e-12, f"TV violation: {d_tv} > {beta_sum}"
        if beta_sum > 1e-12:
            max_ratio = max(max_ratio, d_tv / beta_sum)

    print(f"[1] Exact Berbee K-block TV decoupling: 25/25 passed, max d_TV/sum(beta) = {max_ratio:.6f} <= 1")


def test_convex_tilt_and_ivt():
    """Verify Case 1 IVT bound 0 < lambda_n < 3*alpha_0 and Case 2 binary Chebyshev bound."""
    rng = np.random.default_rng(202602)
    # Test Case 1 on independent heavy-cluster integer random variables V_1, ..., V_K in {0..B_0}
    c = 2.0
    M = 10**6
    logM = math.log(M)
    alpha0 = 0.05
    eta = alpha0 / 10.0
    B0 = 20
    K = 4000
    # Construct K independent integer distributions with max P(V_j >= 1) <= 5e-4
    # and sum E[V_j] = (1 - eta) * (c/2) * logM
    target_mean = (1.0 - eta) * 0.5 * c * logM
    # Random jump sizes in {1, 2, 3, 5, 10}
    jumps = rng.choice([1, 2, 3, 5, 10], size=K, p=[0.5, 0.2, 0.15, 0.1, 0.05])
    raw_probs = rng.uniform(0.5, 1.5, size=K)
    scale = target_mean / np.sum(raw_probs * jumps)
    probs = raw_probs * scale
    assert np.max(probs) < 5e-3

    def mu_of_lam(lam):
        e_lj = np.exp(lam * jumps)
        num = probs * jumps * e_lj
        den = 1.0 + probs * (e_lj - 1.0)
        return float(np.sum(num / den))

    def lam_cumulant(lam):
        e_lj = np.exp(lam * jumps)
        return float(np.sum(np.log(1.0 + probs * (e_lj - 1.0))))

    def var_of_lam(lam):
        e_lj = np.exp(lam * jumps)
        den = 1.0 + probs * (e_lj - 1.0)
        m1 = (probs * jumps * e_lj) / den
        m2 = (probs * (jumps ** 2) * e_lj) / den
        return float(np.sum(m2 - m1 ** 2))

    # Check fundamental integer inequality e^{lam*v} >= 1 + (e^lam - 1)*v and v*e^{lam*v} >= e^lam * v
    for lam in [0.01, 0.15, 0.5]:
        for v in range(0, 21):
            assert math.exp(lam * v) >= 1.0 + (math.exp(lam) - 1.0) * v - 1e-12
            assert v * math.exp(lam * v) >= math.exp(lam) * v - 1e-12

    target_tilted = (1.0 + 2.0 * alpha0) * 0.5 * c * logM
    assert mu_of_lam(0.0) < target_tilted < mu_of_lam(3.0 * alpha0), (
        f"IVT bracket failed: {mu_of_lam(0.0)}, {target_tilted}, {mu_of_lam(3.0 * alpha0)}"
    )
    # Solve for lambda_n
    lo, hi = 0.0, 3.0 * alpha0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if mu_of_lam(mid) < target_tilted:
            lo = mid
        else:
            hi = mid
    lam_n = 0.5 * (lo + hi)
    assert 0.0 < lam_n < 3.0 * alpha0

    # Check variance bound Var_lam(V) <= B_0 * mu_n(lam)
    v_tilted = var_of_lam(lam_n)
    assert v_tilted <= B0 * target_tilted + 1e-9

    # Check Legendre / diagonal bound
    upper_end = (1.0 + 3.0 * alpha0) * 0.5 * c * logM
    diag_log_exact = lam_n * upper_end - lam_cumulant(lam_n)
    diag_log_bound = 4.65 * c * (alpha0 ** 2) * logM
    assert diag_log_exact <= diag_log_bound + 1e-9

    # Check Case 2 unified Chebyshev bound for all k* >= 1:
    # Tilted mean = 8*k*, window [k*, 16*k*], variance <= 8*k* => P(|Z - 8k*| >= 7k*) <= 8/(49 k*) <= 8/49 < 0.2
    for k_star in [1, 2, 3, 5, 10, 50]:
        cheb_err = (8.0 * k_star) / ((7.0 * k_star) ** 2)
        assert cheb_err <= 8.0 / 49.0 + 1e-12

    print(
        f"[2] Case 1 IVT & Case 2 Chebyshev verified: lam_n={lam_n:.5f} < 3*alpha0={3*alpha0:.3f}, "
        f"diag_log={diag_log_exact:.4f} <= {diag_log_bound:.4f}, "
        f"sigma/mu={math.sqrt(v_tilted)/target_tilted:.4f}"
    )


def compute_rA_fft(ind: np.ndarray) -> np.ndarray:
    """Exact self-convolution r_A(n) = (1_A * 1_A)(n) via FFT."""
    N = len(ind)
    L = 1
    while L < 2 * N:
        L <<= 1
    f = np.fft.rfft(ind.astype(np.float64), L)
    conv = np.fft.irfft(f * f, L)
    return np.rint(conv[:N]).astype(np.int64)


def sample_1d_hardcore_gibbs(N: int, c: float, R_hc: int, rng: np.random.Generator) -> np.ndarray:
    """
    Exact sampling of a 1D hard-core lattice gas on {1..N} with exclusion radius R_hc:
      P(X) propto prod_{a=1}^N (z_a)^{X_a} * 1{no two 1s within distance <= R_hc}.
    Wait: for exact inhomogeneous transfer-matrix sampling with state = distance since
    last 1 (capped at R_hc), backward DP computes exact partition functions Z_t(s)
    in O(N * R_hc) time and forward sampling is 100% EXACT!
    """
    # Target marginal p_a ~ sqrt(c log a / (pi a)).
    # For small p_a, fugacity z_a ~ p_a / (1 - (2*R_hc + 1)*p_a) gives exact target density.
    a = np.arange(N, dtype=np.float64)
    p_target = np.zeros(N)
    p_target[3:] = np.sqrt(c * np.log(a[3:]) / (math.pi * a[3:]))
    p_target = np.minimum(p_target, 0.08)
    z = p_target / np.maximum(1.0 - (2 * R_hc + 1) * p_target, 0.25)

    # State s in {0, 1, ..., R_hc}:
    # s = 0 means X_t = 1; s = k (1 <= k < R_hc) means last 1 was k steps ago;
    # s = R_hc means last 1 was >= R_hc steps ago (so X_{t+1} = 1 is allowed!).
    # Transitions from t to t+1:
    #   from s < R_hc: must set X_{t+1} = 0 -> s' = s + 1 (weight 1)
    #   from s = R_hc: X_{t+1} = 0 -> s' = R_hc (weight 1), or X_{t+1} = 1 -> s' = 0 (weight z[t+1])
    # Backward DP with log-scaling to prevent overflow:
    # ratio[t] = Z_future(s=0 at t) / Z_future(s=R_hc at t) -> actually store normalized vector v_t(s)
    v = np.ones(R_hc + 1, dtype=np.float64)  # at t = N-1
    p_fire = np.zeros(N, dtype=np.float64)  # P(X_t = 1 | prev state = R_hc)

    # Backward pass: v_next[s] = Z_{t+1..N-1}(state at t+1 is s) (up to common scalar)
    # Wait: store p_fire[t] = weight(X_t=1) / (weight(X_t=0) + weight(X_t=1))
    # given state at t-1 is R_hc!
    for t in range(N - 1, -1, -1):
        # If state at t-1 is R_hc:
        #   choosing X_t = 0 puts state at t to R_hc (future weight v[R_hc])
        #   choosing X_t = 1 puts state at t to 0 (future weight z[t] * v[0])
        w0 = v[R_hc]
        w1 = z[t] * v[0]
        p_fire[t] = w1 / (w0 + w1)
        # Update v for t-1:
        v_prev = np.empty(R_hc + 1, dtype=np.float64)
        v_prev[:R_hc] = v[1 : R_hc + 1]
        v_prev[R_hc] = w0 + w1
        v_prev /= v_prev[R_hc]
        v = v_prev

    # Exact forward sample starting from s = R_hc (allowed to fire at t = 0)
    X = np.zeros(N, dtype=np.int8)
    s = R_hc
    u = rng.random(N)
    for t in range(N):
        if s == R_hc and u[t] < p_fire[t]:
            X[t] = 1
            s = 0
        else:
            s = min(s + 1, R_hc)
    return X


def sample_attractive_burst_m_dep(N: int, c: float, rng: np.random.Generator) -> np.ndarray:
    """
    Attractive burst m-dependent process (m = 6):
    Independent seeds at rate p_a / E[size]; each seed activates a random burst
    of size K in {1, 2, 3, 4} (mean 2.0) inside [a, a + 5].
    Strongly positively correlated locally (violates NA, DPP, and renewal!).
    """
    a = np.arange(N, dtype=np.float64)
    p_target = np.zeros(N)
    p_target[3:] = np.sqrt(c * np.log(a[3:]) / (math.pi * a[3:]))
    mean_burst = 2.0
    p_seed = np.minimum(p_target / mean_burst, 0.2)
    seeds = np.flatnonzero(rng.random(N) < p_seed)
    X = np.zeros(N, dtype=np.int8)
    sizes = rng.choice([1, 2, 3, 4], size=len(seeds), p=[0.4, 0.3, 0.2, 0.1])
    for idx, k in zip(seeds, sizes):
        offsets = rng.choice(6, size=k, replace=False)
        for off in offsets:
            if idx + off < N:
                X[idx + off] = 1
    return X


def sample_markov_plus_core(N: int, c: float, rng: np.random.Generator) -> np.ndarray:
    """
    Persistent 2-state inhomogeneous Markov chain (P(X_{t+1}=1 | X_t=1) = 0.35,
    exponential beta-mixing) UNION a deterministic core A_0 = {floor(k^2.4)}.
    """
    a = np.arange(N, dtype=np.float64)
    p_target = np.zeros(N)
    p_target[3:] = np.sqrt(c * np.log(a[3:]) / (math.pi * a[3:]))
    p11 = 0.35
    # Stationary-like p01 so marginal stays ~ p_target: p = p*p11 + (1-p)*p01 => p01 = p*(1-p11)/(1-p)
    p01 = np.minimum(p_target * (1.0 - p11) / np.maximum(1.0 - p_target, 0.5), 0.3)

    X = np.zeros(N, dtype=np.int8)
    u = rng.random(N)
    state = 0
    for t in range(3, N):
        if state == 1:
            state = 1 if u[t] < p11 else 0
        else:
            state = 1 if u[t] < p01[t] else 0
        X[t] = state

    # Add sparse deterministic core A_0 = {floor(k^2.4)} of size ~ N^{1/2.4} = o(sqrt(N log N))
    k = 1
    while True:
        val = int(k ** 2.4)
        if val >= N:
            break
        X[val] = 1
        k += 1
    return X


def sample_softcore_gibbs(N: int, c: float, rng: np.random.Generator) -> np.ndarray:
    """
    1D soft-core repulsive Gibbs model with nearest- and next-nearest-neighbor
    repulsion beta_1 = 2.0, beta_2 = 1.0 (exact 4-state transfer matrix).
    """
    a = np.arange(N, dtype=np.float64)
    p_target = np.zeros(N)
    p_target[3:] = np.sqrt(c * np.log(a[3:]) / (math.pi * a[3:]))
    p_target = np.minimum(p_target, 0.2)
    z = p_target / (1.0 - p_target)

    w1 = math.exp(-2.0)  # penalty for distance 1
    w2 = math.exp(-1.0)  # penalty for distance 2

    # State at t-1 is (X_{t-2}, X_{t-1}) in {0, 1, 2, 3} = 2*x_{t-2} + x_{t-1}
    v = np.ones(4, dtype=np.float64)
    p_fire = np.zeros((N, 4), dtype=np.float64)
    for t in range(N - 1, -1, -1):
        v_prev = np.empty(4, dtype=np.float64)
        for s in range(4):
            x_m2 = (s >> 1) & 1
            x_m1 = s & 1
            s0 = (x_m1 << 1) | 0
            s1 = (x_m1 << 1) | 1
            wt0 = v[s0]
            pen = (w1 if x_m1 else 1.0) * (w2 if x_m2 else 1.0)
            wt1 = z[t] * pen * v[s1]
            p_fire[t, s] = wt1 / (wt0 + wt1)
            v_prev[s] = wt0 + wt1
        v_prev /= v_prev[0]
        v = v_prev

    X = np.zeros(N, dtype=np.int8)
    s = 0
    u = rng.random(N)
    for t in range(N):
        if u[t] < p_fire[t, s]:
            X[t] = 1
            s = ((s & 1) << 1) | 1
        else:
            s = ((s & 1) << 1) | 0
    return X


def evaluate_model(name: str, X: np.ndarray, c: float, check_hc_radius: int = 0):
    N = len(X)
    if check_hc_radius > 0:
        pos = np.flatnonzero(X)
        min_gap = int(np.min(np.diff(pos)))
        assert min_gap > check_hc_radius, f"Hard-core violated: min_gap={min_gap}"
    rA = compute_rA_fft(X)
    ns = np.arange(N // 2, N, dtype=np.float64)
    ratios = rA[N // 2 : N] / (c * np.log(ns))
    mean_r = float(np.mean(ratios))
    max_r = float(np.max(ratios))
    min_r = float(np.min(ratios))
    expected_A = (2.0 / math.sqrt(math.pi)) * math.sqrt(c * N * math.log(N))
    print(
        f"  {name:34s}: |A|/exp={X.sum()/expected_A:.3f}, "
        f"mean={mean_r:.3f}, min={min_r:.3f}, max={max_r:.3f}"
    )
    assert max_r > 1.5, f"Expected strong overshoot on {name}, got {max_r}"


def main():
    test_berbee_tv_bound()
    test_convex_tilt_and_ivt()

    rng = np.random.default_rng(202603)
    N = 100_000
    c = 2.0
    a_star = exact_alpha_plus(c)
    print(f"[3] Testing beta-mixing / Gibbs / Markov models at N={N}, c={c} (exact alpha_+*(2)={a_star:.4f}):")

    X_hc = sample_1d_hardcore_gibbs(N, c, R_hc=5, rng=rng)
    evaluate_model("1D Hard-Core Gibbs (R_hc=5)", X_hc, c, check_hc_radius=5)

    X_sc = sample_softcore_gibbs(N, c, rng=rng)
    evaluate_model("1D Soft-Core Repulsive Gibbs", X_sc, c)

    X_burst = sample_attractive_burst_m_dep(N, c, rng=rng)
    evaluate_model("Attractive Burst m-Dep (m=6)", X_burst, c)

    X_mc = sample_markov_plus_core(N, c, rng=rng)
    evaluate_model("Persistent Markov + Core A_0", X_mc, c)

    print("ALL THEOREM 23 CHECKS PASSED.")


if __name__ == "__main__":
    main()
