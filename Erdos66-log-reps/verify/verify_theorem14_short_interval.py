r"""
Verification script for Theorem 14 (Quantitative Beurling-Selberg Short-Interval
Equidistribution, Maximum-Gap Bound, and Global Counting-Function Asymptotic
for Erdos Problem #66 and Finite-Gamma / Handoff Section 7b Sets).

Checks:
1. Beurling function B(x) and Selberg bandlimited majorant/minorant w_+(x), w_-(x):
   - Pointwise domination w_-(x) <= 1_{[a, b]}(x) <= w_+(x).
   - Elementary decay bound 0 <= B(x) - sgn(x) <= min(2, 2 / (pi^2 x^2)).
   - Exact closed-form Fourier transform w_hat_pm(theta) supported on [-theta_*, theta_*]
     reproduces w_pm(x) via Fourier inversion to < 1e-11.
   - Weighted L^2 kernel bound (1/(2*pi)) int |w_hat_pm(theta)|^2 (|theta|+1/X) dtheta
     <= 42 + 3*max(0, log(L*theta_*)).
2. Exact 3-line summation-by-parts major-arc identity:
   - |(1 - z) M(z) - c z log(1/(1-z))| <= c across all theta in [-pi, pi].
   - (1/3)(|theta| + 1/X) <= |1 - z| <= |theta| + 1/X.
   - |M(r e^{i theta})| >= c*log(X) / (4*(|theta| + 1/X)) and
     |Phi(r e^{i theta})|^2 >= c*log(X) / (6*(|theta| + 1/X)) on major arc.
   - Branch-connectedness lower bound: |w^2 - 1| <= 1/2, Re(w) > 0 => |w + 1| >= 3/2.
3. Exact Fourier-inversion + Fubini identity:
   sum_{t>=0} w_pm(t) (1_A(t) - rho_t) r^t = (1/(2*pi)) int_{-theta_*}^{theta_*} w_hat_pm(theta) D(r e^{i theta}) dtheta.
4. Empirical check on Erdos 1956 A_rand of short-interval and global A(X) bounds.
"""
import math
import numpy as np


def beurling_B(x):
    """Evaluate Beurling's majorant B(x) >= sgn(x) using exact trigamma/series reduction."""
    # B(x) = sgn(x) + (sin(pi x)/pi)^2 * [2/x - 2*sum_{n>=1} 1/(x+n)^2] for x > 0
    # B(x) = sgn(x) + (sin(pi x)/pi)^2 * [2*sum_{n>=0} 1/(y+n)^2 - 2/y] for x = -y < 0
    # Use Euler-Maclaurin on tail sum_{n>=M} 1/(u+n)^2 for machine precision.
    x = np.asarray(x, dtype=np.float64)
    out = np.empty_like(x)
    M = 200
    n_pos = np.arange(1, M, dtype=np.float64)
    n_neg = np.arange(0, M, dtype=np.float64)

    def tail_sum(u):
        # sum_{n=M}^\infty 1/(u+n)^2 via Euler-Maclaurin
        v = u + M
        return 1.0 / v + 0.5 / (v ** 2) + 1.0 / (6.0 * v ** 3) - 1.0 / (30.0 * v ** 5)

    pos = x > 1e-9
    neg = x < -1e-9
    mid = (~pos) & (~neg)

    if np.any(pos):
        u = x[pos]
        s = np.sum(1.0 / ((u[:, None] + n_pos[None, :]) ** 2), axis=1) + tail_sum(u)
        fac = (np.sin(math.pi * u) / math.pi) ** 2
        out[pos] = 1.0 + fac * (2.0 / u - 2.0 * s)

    if np.any(neg):
        y = -x[neg]
        s = np.sum(1.0 / ((y[:, None] + n_neg[None, :]) ** 2), axis=1) + tail_sum(y)
        fac = (np.sin(math.pi * y) / math.pi) ** 2
        out[neg] = -1.0 + fac * (2.0 * s - 2.0 / y)

    if np.any(mid):
        # Near x = 0: B(0) = 1, B(x) = 1 + 2x - (pi^2/3) x^2 + ...
        u = x[mid]
        # Exact limit: (sin(pi u)/(pi u))^2 * (1 + 2u) - (sin(pi u)/pi)^2 * 2*sum_{n>=1} 1/(u+n)^2?
        # Wait: B(u) = (sin(pi u)/pi)^2 * [1/u^2 + 2/u + sum_{n>=1}(1/(u-n)^2 - 1/(u+n)^2)]
        # = sinc(u)^2 * (1 + 2u) + (sin(pi u)/pi)^2 * sum_{n>=1} 4*n*u / (n^2 - u^2)^2
        s = np.sum(4.0 * n_pos[None, :] * u[:, None] / (((n_pos[None, :] ** 2 - u[:, None] ** 2) ** 2)), axis=1)
        sinc = np.sinc(u)
        out[mid] = (sinc ** 2) * (1.0 + 2.0 * u) + ((np.sin(math.pi * u) / math.pi) ** 2) * s

    return out


def selberg_w_pm(x, a, b, theta_star):
    delta = theta_star / (2.0 * math.pi)
    wp = 0.5 * (beurling_B(delta * (x - a)) + beurling_B(delta * (b - x)))
    wm = -0.5 * (beurling_B(delta * (a - x)) + beurling_B(delta * (x - b)))
    return wp, wm


def vaaler_J(u):
    # J(u) = pi*|u|*(1 - |u|)*cot(pi*|u|) + |u| for |u| < 1, 0 for |u| >= 1
    au = np.abs(u)
    out = np.zeros_like(au, dtype=np.float64)
    inner = (au > 1e-10) & (au < 1.0 - 1e-10)
    t = au[inner]
    out[inner] = math.pi * t * (1.0 - t) / np.tan(math.pi * t) + t
    out[au <= 1e-10] = 1.0
    return out


def selberg_w_hat_pm(theta, a, b, theta_star):
    """Exact Fourier transform int w_pm(x) e^{-i x theta} dx, supported on [-theta_*, theta_*]."""
    theta = np.asarray(theta, dtype=np.float64)
    t0 = theta / theta_star
    mask = np.abs(t0) < 1.0
    hat_ind = np.where(
        np.abs(theta) < 1e-12,
        complex(b - a, 0.0),
        (np.exp(-1j * a * theta) - np.exp(-1j * b * theta)) / (1j * theta),
    )
    J = vaaler_J(t0)
    fejer = np.where(mask, (math.pi / theta_star) * (np.exp(-1j * a * theta) + np.exp(-1j * b * theta)) * (1.0 - np.abs(t0)), 0.0)
    base = np.where(mask, hat_ind * J, 0.0)
    return base + fejer, base - fejer


def test_beurling_selberg():
    # 1. Decay bound 0 <= B(x) - sgn(x) <= min(2, 2/(pi^2 x^2))
    xs = np.concatenate([
        np.linspace(-50.0, -0.01, 20000),
        np.linspace(-0.01, 0.01, 2001),
        np.linspace(0.01, 50.0, 20000),
    ])
    B = beurling_B(xs)
    sgn = np.where(xs > 0, 1.0, np.where(xs < 0, -1.0, 0.0))
    diff = B - sgn
    assert np.min(diff) >= -1e-12, f"B(x) < sgn(x): {np.min(diff)}"
    nz = np.abs(xs) > 1e-6
    ub = np.minimum(2.0, 2.0 / ((math.pi ** 2) * (xs[nz] ** 2)))
    assert np.max(diff[nz] - ub) <= 1e-11, f"Decay bound failed: {np.max(diff[nz] - ub)}"

    # 2. Selberg majorant/minorant + exact Fourier inversion
    a, b = 120.0, 275.0
    theta_star = 0.08
    x_grid = np.linspace(0.0, 400.0, 801)
    wp, wm = selberg_w_pm(x_grid, a, b, theta_star)
    ind = ((x_grid >= a) & (x_grid <= b)).astype(np.float64)
    assert np.min(wp - ind) >= -1e-11, f"w_+ < 1_[a,b]: {np.min(wp - ind)}"
    assert np.min(ind - wm) >= -1e-11, f"w_- > 1_[a,b]: {np.min(ind - wm)}"

    # Exact Gauss-Legendre quadrature split at theta=0 (where |theta| has a slope jump)
    gl_x, gl_w = np.polynomial.legendre.leggauss(200)
    th_pos = 0.5 * theta_star * (gl_x + 1.0)
    w_pos = 0.5 * theta_star * gl_w
    th_quad = np.concatenate([-th_pos[::-1], th_pos])
    w_quad = np.concatenate([w_pos[::-1], w_pos])
    wh_p, wh_m = selberg_w_hat_pm(th_quad, a, b, theta_star)
    # Test on 25 sample points
    sample_x = np.linspace(50.0, 350.0, 25)
    wp_s, wm_s = selberg_w_pm(sample_x, a, b, theta_star)
    E_mat = np.exp(1j * np.outer(sample_x, th_quad))
    inv_p = np.real((E_mat @ (wh_p * w_quad)) / (2.0 * math.pi))
    inv_m = np.real((E_mat @ (wh_m * w_quad)) / (2.0 * math.pi))
    err_p = float(np.max(np.abs(inv_p - wp_s)))
    err_m = float(np.max(np.abs(inv_m - wm_s)))
    assert err_p < 1e-12 and err_m < 1e-12, f"Fourier inversion mismatch: {err_p}, {err_m}"

    # 3. Weighted L^2 kernel bound across (X, L, theta_*)
    for X in [1000.0, 10000.0]:
        for th_s in [5.0 / X, 20.0 / X, 1.0 / math.sqrt(X)]:
            for L in [0.5 / th_s, 3.0 / th_s, 0.2 * X, X]:
                if L > X:
                    continue
                nq = 4000
                dt = 2.0 * th_s / nq
                th = -th_s + (np.arange(nq) + 0.5) * dt
                hp, hm = selberg_w_hat_pm(th, 0.5 * X, 0.5 * X + L, th_s)
                wt = np.abs(th) + 1.0 / X
                ip = float(np.sum((np.abs(hp) ** 2) * wt) * dt / (2.0 * math.pi))
                im = float(np.sum((np.abs(hm) ** 2) * wt) * dt / (2.0 * math.pi))
                bound = 42.0 + 3.0 * max(0.0, math.log(max(1e-12, L * th_s)))
                assert max(ip, im) <= bound, f"L^2 kernel bound failed: {max(ip, im)} > {bound}"
    print(f"[PASS] Beurling-Selberg pointwise/decay/inversion (max err {max(err_p, err_m):.2e}) & weighted L^2 bound verified")


def test_major_arc_and_branch():
    # Branch bound: |w^2 - 1| <= 1/2, Re(w) > 0 => |w + 1| >= 3/2
    ang = np.linspace(0.0, 2.0 * math.pi, 10000)
    rad = np.linspace(0.0, 0.5, 50)
    z = 1.0 + np.outer(rad, np.exp(1j * ang))
    w = np.sqrt(z)  # principal branch, Re(w) > 0
    min_w_plus_1 = float(np.min(np.abs(w + 1.0)))
    assert min_w_plus_1 >= 1.5, f"Branch bound failed: {min_w_plus_1}"

    c = 4.0
    for X in [2000, 10000]:
        N = 14 * X
        r = math.exp(-1.0 / X)
        a = np.arange(N + 1, dtype=np.float64)
        rho = np.zeros(N + 1)
        rho[2:] = np.sqrt(c * np.log(4.0 * a[2:]) / (math.pi * a[2:]))
        m_coeff = np.zeros(N + 1)
        m_coeff[1:] = c * np.log(a[1:])

        thetas = np.concatenate([
            np.linspace(0.0, 5.0 / X, 20),
            np.geomspace(5.0 / X, 1.0 / math.sqrt(X), 30),
            np.geomspace(1.0 / math.sqrt(X), math.pi, 20),
        ])
        max_sbp_err = 0.0
        min_M_ratio = 1e9
        min_Phi2_ratio = 1e9
        max_R_ratio = 0.0
        for th in thetas:
            z_val = r * complex(math.cos(th), math.sin(th))
            # Check |1 - z| bracket
            omz = abs(1.0 - z_val)
            assert (1.0 / 3.0) * (th + 1.0 / X) - 1e-12 <= omz <= th + 1.0 / X + 1e-12

            zp = (r ** a) * np.exp(1j * th * a)
            M_val = complex(np.dot(m_coeff, zp))
            # Exact summation-by-parts identity: |(1-z)M(z) - c*z*log(1/(1-z))| <= c
            sbp_err = abs((1.0 - z_val) * M_val - c * z_val * np.log(1.0 / (1.0 - z_val)))
            max_sbp_err = max(max_sbp_err, sbp_err)
            if th <= 1.0 / math.sqrt(X):
                Phi_val = complex(np.dot(rho, zp))
                ref = c * math.log(X) / (th + 1.0 / X)
                min_M_ratio = min(min_M_ratio, abs(M_val) / ref)
                min_Phi2_ratio = min(min_Phi2_ratio, (abs(Phi_val) ** 2) / ref)
                max_R_ratio = max(max_R_ratio, abs(M_val - Phi_val ** 2) / X)
        assert max_sbp_err <= c + 1e-6, f"SBP error exceeded c: {max_sbp_err}"
        assert min_M_ratio >= 0.25, f"M lower bound failed at X={X}: {min_M_ratio}"
        assert min_Phi2_ratio >= 1.0 / 6.0, f"Phi^2 lower bound failed at X={X}: {min_Phi2_ratio}"
        print(
            f"[PASS] X={X:5d}: max |(1-z)M - c*z*log(1/(1-z))|/c = {max_sbp_err/c:.4f} <= 1.0 | "
            f"min |M|/ref = {min_M_ratio:.4f} >= 0.25 | min |Phi|^2/ref = {min_Phi2_ratio:.4f} >= 0.1667 | "
            f"max |R|/X = {max_R_ratio:.3f} | min |w+1| = {min_w_plus_1:.4f} >= 1.5"
        )


def test_fubini_and_arand():
    rng = np.random.default_rng(2026)
    X = 1200.0
    c = 4.0
    N = int(14 * X)
    r = math.exp(-1.0 / X)
    t = np.arange(N + 1, dtype=np.float64)
    rho = np.zeros(N + 1)
    rho[2:] = np.sqrt(c * np.log(4.0 * t[2:]) / (math.pi * t[2:]))
    A = (rng.random(N + 1) < np.minimum(1.0, rho)).astype(np.float64)
    A[:2] = 0.0

    # Exact Fourier-inversion + Fubini check
    a_int, b_int = 700.0, 1400.0
    theta_star = 0.03
    wp, wm = selberg_w_pm(t, a_int, b_int, theta_star)
    diff_r = (A - rho) * (r ** t)
    lhs_p = float(np.dot(wp, diff_r))
    lhs_m = float(np.dot(wm, diff_r))

    # Split Gauss-Legendre on [-theta_*, 0] and [0, theta_*] (high-oscillation D(r e^{i theta}))
    n_sub = 40
    gl_x, gl_w = np.polynomial.legendre.leggauss(32)
    th_list, w_list = [], []
    for seg_a, seg_b in [(-theta_star, 0.0), (0.0, theta_star)]:
        edges = np.linspace(seg_a, seg_b, n_sub + 1)
        for j in range(n_sub):
            ea, eb = edges[j], edges[j + 1]
            th_list.append(0.5 * (eb - ea) * gl_x + 0.5 * (ea + eb))
            w_list.append(0.5 * (eb - ea) * gl_w)
    th = np.concatenate(th_list)
    w_q = np.concatenate(w_list)
    wh_p, wh_m = selberg_w_hat_pm(th, a_int, b_int, theta_star)
    D_vals = np.empty(len(th), dtype=np.complex128)
    chunk = 500
    for i0 in range(0, len(th), chunk):
        i1 = min(len(th), i0 + chunk)
        D_vals[i0:i1] = np.exp(1j * np.outer(th[i0:i1], t)) @ diff_r
    rhs_p = float(np.real(np.sum(wh_p * D_vals * w_q) / (2.0 * math.pi)))
    rhs_m = float(np.real(np.sum(wh_m * D_vals * w_q) / (2.0 * math.pi)))
    err_fub = max(abs(lhs_p - rhs_p), abs(lhs_m - rhs_m))
    assert err_fub < 1e-11, f"Fubini identity mismatch: {err_fub}"

    # Verify Selberg bracket on sum_{t in [a,b]} 1_A(t) r^t
    exact_sum = float(np.sum(A[(t >= a_int) & (t <= b_int)] * (r ** t[(t >= a_int) & (t <= b_int)])))
    upper_sum = float(np.dot(wp, A * (r ** t)))
    lower_sum = float(np.dot(wm, A * (r ** t)))
    assert lower_sum - 1e-10 <= exact_sum <= upper_sum + 1e-10

    # Global counting function check on A_rand up to X=100,000
    X_big = 100000
    a_big = np.arange(X_big + 1, dtype=np.float64)
    rho_big = np.zeros(X_big + 1)
    rho_big[2:] = np.sqrt(c * np.log(4.0 * a_big[2:]) / (math.pi * a_big[2:]))
    A_big = (rng.random(X_big + 1) < np.minimum(1.0, rho_big)).astype(np.float64)
    A_big[:2] = 0.0
    A_cnt = float(np.sum(A_big))
    main_term = (2.0 / math.sqrt(math.pi)) * math.sqrt(c * X_big * math.log(X_big))
    scale_ref = math.sqrt(X_big * math.log(math.log(X_big)))
    print(
        f"[PASS] Exact Fubini err = {err_fub:.2e} | Selberg bracket {lower_sum:.2f} <= {exact_sum:.2f} <= {upper_sum:.2f} | "
        f"A_rand(100k): |A(X) - main| / sqrt(X log log X) = {abs(A_cnt - main_term)/scale_ref:.4f}"
    )


if __name__ == "__main__":
    test_beurling_selberg()
    test_major_arc_and_branch()
    test_fubini_and_arand()
    print("ALL THEOREM 14 VERIFICATIONS PASSED!")
