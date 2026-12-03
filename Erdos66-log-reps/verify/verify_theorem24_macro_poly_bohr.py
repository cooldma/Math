"""
Verification script for Theorem 24 (Macroscopic Antipode-Free Quadratic Bohr
Impossibility on Full Measure & All-Degree Polynomial Equidistribution on Dense G_delta).

Tests:
1. 2-step continued-fraction odd-parity transition lemma on all 6 valid F_2^2
   determinant-1 states of ((p_{k-1}, q_{k-1}), (p_k, q_k)).
2. Exact quadratic antipode identity and literal r_A(q_k) = 0 for macroscopic
   half-circle quadratic Bohr sets A = {a : {gamma a^2} in [0, 0.45]} across
   multiple irrationals gamma at odd convergents q_k.
3. Inhomogeneous antipode identity and literal r_A(n) = 0 for badly approximable
   gamma = (1 + sqrt(5))/2 (golden ratio!) and golden-angle/random alpha at odd n
   satisfying ||gamma*n + alpha - 1/2|| <= eps / (2n).
4. Elementary 3-line complete polynomial exponential sum bound
   |sum_{r mod q} e(f(r)/q)| <= 2 * q^{1 - 2^{-(d-1)}} for primes q > d, d in {2,3,4,5}.
"""

import math
import numpy as np


def frac(x: float) -> float:
    return x - math.floor(x)


def dist_to_int(x: float) -> float:
    f = frac(x)
    return min(f, 1.0 - f)


def test_cf_parity_transition():
    """Check that every det-1 state in F_2^2 reaches (1,1) in <= 1 step with a_{k+1} in {1, 2}."""
    nonzero = [(1, 0), (0, 1), (1, 1)]
    states = []
    for u in nonzero:
        for v in nonzero:
            if (u[0] * v[1] - u[1] * v[0]) % 2 == 1:
                states.append((u, v))
    assert len(states) == 6
    for (p_prev, q_prev), (p_cur, q_cur) in states:
        # Either (p_cur, q_cur) == (1, 1) already, OR one of a_{k+1} in {1, 2} produces (1, 1)!
        if (p_cur, q_cur) == (1, 1):
            found = True
        else:
            found = False
            for a_next in (1, 2):
                p_next = (a_next * p_cur + p_prev) % 2
                q_next = (a_next * q_cur + q_prev) % 2
                if (p_next, q_next) == (1, 1):
                    found = True
                    break
        assert found, f"Failed for state {(p_prev, q_prev)}, {(p_cur, q_cur)}"
    print("[1] CF F_2^2 odd-parity transition: all 6/6 det-1 states reach (1,1) in <= 1 step.")


def cf_convergents(x: float, max_q: int = 50000):
    """Return list of (p_k, q_k, a_{k+1}) convergents of x with q_k <= max_q."""
    a_list = []
    rem = x
    for _ in range(40):
        a = int(math.floor(rem))
        a_list.append(a)
        f = rem - a
        if f < 1e-13:
            break
        rem = 1.0 / f
    convs = []
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    for idx, a in enumerate(a_list):
        p = a * p_m1 + p_m2
        q = a * q_m1 + q_m2
        if q > max_q:
            break
        a_next = a_list[idx + 1] if idx + 1 < len(a_list) else None
        convs.append((p, q, a_next))
        p_m2, p_m1 = p_m1, p
        q_m2, q_m1 = q_m1, q
    return convs


def test_macro_quadratic_antipode():
    """Verify exact identity and literal r_A(q_k) = 0 on macroscopic K = [0, 0.45]."""
    # Choose irrationals with large odd convergents (including pi, e, and synthetic large-a_k)
    rng = np.random.default_rng(2026240)
    gammas = [
        ("pi/2", math.pi / 2.0),
        ("log(2)/2", math.log(2.0) / 2.0),
    ] + [(f"rand_{i}", float(rng.uniform(0.1, 1.0))) for i in range(60)]
    checked = 0
    for name, gamma in gammas:
        convs = cf_convergents(2.0 * gamma, max_q=15000)
        for p, q, a_next in convs:
            if (p % 2 == 1) and (q % 2 == 1) and q >= 5 and a_next is not None and a_next >= 12:
                # Theta_k = q*(2*gamma*q - p), |theta_k| < 1/a_next <= 1/12
                theta_k = q * (2.0 * gamma * q - p)
                assert abs(theta_k) < 1.0 / a_next + 1e-9
                # Verify exact antipode identity for all 0 <= a <= q:
                # ||gamma*a^2 - gamma*(q-a)^2 - 1/2|| <= |theta_k|/2 < 1/(2*a_next) <= 1/24 < 0.05
                a_vals = np.arange(q + 1, dtype=np.int64)
                b_vals = q - a_vals
                diff_mod1 = np.mod(gamma * (a_vals * a_vals - b_vals * b_vals) - 0.5, 1.0)
                dist_half = np.minimum(diff_mod1, 1.0 - diff_mod1)
                max_err = float(np.max(dist_half))
                assert max_err <= 0.5 * abs(theta_k) + 1e-6, f"Identity failed: {max_err}"

                # Macroscopic antipode-free set K = [0, 0.45] (distance from K to K+1/2 is 0.05)
                # Since max_err < 1/24 = 0.0417 < 0.05, r_A(q) MUST be literally 0!
                in_A = np.mod(gamma * (a_vals * a_vals), 1.0) <= 0.45
                rA_q = int(np.sum(in_A & in_A[::-1]))
                assert rA_q == 0, f"Expected r_A({q}) = 0 for {name}, got {rA_q}"
                checked += 1
    assert checked >= 5, f"Expected at least 5 odd large-a_next convergents, got {checked}"
    print(f"[2] Macroscopic quadratic antipode-free K=[0, 0.45]: {checked} odd convergents tested, all r_A(q_k) = 0.")


def test_inhomogeneous_golden_ratio():
    """Verify Theorem 24(2) on badly approximable gamma = (1+sqrt(5))/2 and random alpha."""
    gamma = 0.5 * (1.0 + math.sqrt(5.0))  # golden ratio: ALL partial quotients = 1!
    rng = np.random.default_rng(202624)
    eps = 0.04  # K = [0, 0.45] has margin 0.05 > eps/2 = 0.02
    convs = cf_convergents(2.0 * gamma, max_q=40000)
    # Pick a convergent q_k ~ 20000 and verify U_k(eps) covers disjoint intervals and gives r_A(n) = 0
    hits = 0
    for trial in range(15):
        alpha = float(rng.uniform(0.0, 1.0))
        # Search for an odd n <= 15000 with ||gamma*n + alpha - 1/2|| <= eps / (2*n)
        # Note: since we test 15 random alphas up to N=15000, use finer scan or pick from U_k(eps)
        found_n = None
        for p, q, _ in convs:
            if q < 100 or q > 15000:
                continue
            limit = q // 4
            js = np.arange(limit, dtype=np.int64)
            ns = 2 * js + 1
            errs = np.mod(gamma * ns + alpha - 0.5, 1.0)
            errs = np.minimum(errs, 1.0 - errs)
            ok = np.flatnonzero(errs <= eps / (2.0 * ns))
            if len(ok) > 0:
                found_n = int(ns[ok[0]])
                break
        if found_n is None:
            # Find any odd n <= 20000 with ||gamma*n + alpha - 1/2|| <= 0.04 / n
            ns = np.arange(1, 20001, 2, dtype=np.int64)
            errs = np.mod(gamma * ns + alpha - 0.5, 1.0)
            errs = np.minimum(errs, 1.0 - errs)
            ok = np.flatnonzero(errs <= eps / (2.0 * ns))
            if len(ok) > 0:
                found_n = int(ns[ok[0]])
        if found_n is not None:
            n = found_n
            a_vals = np.arange(n + 1, dtype=np.int64)
            b_vals = n - a_vals
            Pa = gamma * (a_vals * a_vals) + alpha * a_vals
            Pb = gamma * (b_vals * b_vals) + alpha * b_vals
            diff_half = np.mod(Pa - Pb - 0.5, 1.0)
            dist_half = np.minimum(diff_half, 1.0 - diff_half)
            assert float(np.max(dist_half)) <= 0.5 * eps + 1e-8
            in_A = np.mod(Pa, 1.0) <= 0.45
            rA_n = int(np.sum(in_A & in_A[::-1]))
            assert rA_n == 0, f"Expected r_A({n}) = 0 for golden ratio + alpha={alpha:.4f}, got {rA_n}"
            hits += 1

    # Also verify exact pairwise disjointness of U_k(eps) intervals for golden ratio at q_k
    p_test, q_test, _ = [c for c in convs if 1000 <= c[1] <= 5000][0]
    limit = q_test // 4
    js = np.arange(limit, dtype=np.int64)
    xs = np.sort(np.mod(-(2.0 * gamma * js + gamma - 0.5), 1.0))
    gaps = np.diff(xs)
    wrap_gap = 1.0 - xs[-1] + xs[0]
    min_gap = float(min(np.min(gaps), wrap_gap))
    assert min_gap >= 0.75 / q_test - 1e-12, f"Disjointness bound failed: {min_gap} < {0.75/q_test}"
    print(
        f"[3] Inhomogeneous golden-ratio antipode: {hits}/15 random alphas hit r_A(n)=0 below 20000; "
        f"U_k min_gap*q_k = {min_gap * q_test:.4f} >= 0.75"
    )
    assert hits >= 5


def test_complete_poly_sum_bound():
    """Verify elementary 3-line bound |sum_{r mod q} e(f(r)/q)| <= 2 * q^{1 - 2^{-(d-1)}}."""
    rng = np.random.default_rng(202625)
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31]
    max_ratio = 0.0
    total = 0
    for d in [2, 3, 4, 5]:
        exp_bound = 1.0 - (2.0 ** (-(d - 1)))
        for q in primes:
            if q <= d:
                continue
            r = np.arange(q, dtype=np.int64)
            for _ in range(25):
                # Random degree-d polynomial over F_q with nonzero leading coeff
                coeffs = rng.integers(0, q, size=d + 1)
                coeffs[d] = int(rng.integers(1, q))
                val = np.zeros(q, dtype=np.int64)
                for k in range(d, -1, -1):
                    val = (val * r + coeffs[k]) % q
                S = abs(np.sum(np.exp(2j * math.pi * val / q)))
                bound = 2.0 * (q ** exp_bound)
                assert S <= bound + 1e-10, f"Bound failed for d={d}, q={q}: {S} > {bound}"
                max_ratio = max(max_ratio, S / bound)
                total += 1
    print(f"[4] Elementary complete polynomial sum bound: {total}/{total} passed, max |S|/bound = {max_ratio:.5f} <= 1")


def main():
    test_cf_parity_transition()
    test_macro_quadratic_antipode()
    test_inhomogeneous_golden_ratio()
    test_complete_poly_sum_bound()
    print("ALL THEOREM 24 CHECKS PASSED.")


if __name__ == "__main__":
    main()
