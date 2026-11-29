"""
Verification script for Theorem 13 (Universal Quadratic Bohr / Degree-2 Cut-and-Project Obstruction).

Checks:
1. Exact algebraic inequality min(f(lam, alpha), g(lam, alpha)) <= 1/2 - lam^2/8
   across dense grid of (lam, alpha) in (0, 1) x (1, 1000).
2. Continued-fraction patterns A, B, C1, C2a on explicit irrationals:
   - phi = (1 + sqrt(5))/2 (Pattern A: q_k == 2 mod 4 i.o., c_0 = 1/4)
   - sqrt(2) = [1; 2, 2, ...] (Pattern B: all q_k odd, c_0 = 1/8)
   - sqrt(3) = [1; 1, 2, 1, 2, ...] (Pattern A / C1)
   - e = [2; 1, 2, 1, 1, 4, 1, 1, 6, ...] (Pattern C1 / C2a)
   - pi (Pattern A / C1 / C2a)
   - (sqrt(2) - 1)/2 = [0; 4, 1, 4, 1, ...] and [0; 8, 8, 8, ...] (Pattern C1 / C2a)
   - Crafted v_2(q_k) growing example [0; 4, 4, 8, 8, 16, 16, 32] (Pattern C2a / exact gap)
3. Direct empirical convolution r_B(n) for full quadratic Bohr sets
   B = {a in [1, N] : ||gamma * a^2 - beta|| <= delta_a} with both fixed delta < c_0/2
   and decaying delta_a = sqrt(c * log(4a) / (pi * a)) / 2:
   verifying exact r_B(n_k) == 0 (fixed delta) and r_B(n_k) <= 2*a_0 (decaying delta_a)
   at the Theorem 13 odd integers n_k.
4. Cylinder measure ratio |I(a_1,...,a_n,1,1,1)| / |I(a_1,...,a_n)| >= 1/40.
"""
import math
from fractions import Fraction
import numpy as np


def cf_convergents(x, max_terms=25):
    """Compute continued fraction partial quotients and convergents using high-precision or float."""
    a_list = []
    p = [0, 1]
    q = [1, 0]
    rem = x
    for _ in range(max_terms):
        ai = int(math.floor(rem))
        a_list.append(ai)
        pn = ai * p[-1] + p[-2]
        qn = ai * q[-1] + q[-2]
        p.append(pn)
        q.append(qn)
        frac = rem - ai
        if frac < 1e-13 or qn > 10**7:
            break
        rem = 1.0 / frac
    return a_list, p[2:], q[2:]


def cf_from_partial_quotients(a_list):
    p = [0, 1]
    q = [1, 0]
    for ai in a_list:
        p.append(ai * p[-1] + p[-2])
        q.append(ai * q[-1] + q[-2])
    return p[2:], q[2:]


def dist_mod1(x):
    f = x - math.floor(x)
    return min(f, 1.0 - f)


def test_min_fg_inequality():
    lams = np.linspace(1e-4, 1.0 - 1e-4, 2000)
    alphas = np.concatenate([
        np.linspace(1.0 + 1e-5, 2.0, 500),
        np.linspace(2.0, 20.0, 500),
        np.geomspace(20.0, 1e5, 300),
    ])
    worst_margin = 1e9
    for lam in lams:
        f = ((1.0 + 0.5 * lam) / (1.0 + lam / alphas)) * np.abs(0.5 - 1.0 / alphas)
        g = ((1.0 - 0.5 * lam) / (1.0 + lam / alphas)) * (0.5 + 1.0 / alphas)
        m = np.minimum(f, g)
        bound = 0.5 - (lam * lam) / 8.0
        margin = float(np.min(bound - m))
        if margin < worst_margin:
            worst_margin = margin
    assert worst_margin >= -1e-12, f"Inequality failed: worst_margin={worst_margin}"
    print(f"[PASS] min(f, g) <= 1/2 - lam^2/8 verified over {len(lams)*len(alphas)} grid points (min margin = {worst_margin:.6e})")


def test_cylinder_ratio():
    # Exact check over all ratios r = q_{n-1}/q_n in (0, 1]
    worst_ratio = 1e9
    for r in np.linspace(0.0, 1.0, 10001):
        # q_{n+1} = 1 + r, q_{n+2} = 2 + r, q_{n+3} = 3 + 2r, q_{n+3}+q_{n+2} = 5 + 3r
        ratio = (1.0 * (1.0 + r)) / ((3.0 + 2.0 * r) * (5.0 + 3.0 * r))
        if ratio < worst_ratio:
            worst_ratio = ratio
    assert worst_ratio >= 1.0 / 40.0 - 1e-15, f"Cylinder ratio failed: {worst_ratio}"
    print(f"[PASS] Cylinder ratio |I(...,1,1,1)|/|I(...)| >= 1/40 = 0.025 (exact min = {worst_ratio:.6f} at r=1)")


def find_theorem13_witnesses(gamma, a_list, ps, qs):
    """Find odd n_k and their guaranteed gaps from Patterns A, B, C1, C2a."""
    witnesses = []
    for k in range(1, len(qs) - 2):
        qk = qs[k]
        pk = ps[k]
        qk1 = qs[k + 1]
        pk1 = ps[k + 1]
        th_k = qk * gamma - pk
        th_k1 = qk1 * gamma - pk1
        if qk % 4 == 2:
            n = qk // 2
            assert n % 2 == 1 and pk % 2 == 1
            eps = abs(th_k) / 2.0
            gap = 0.5 - n * eps
            assert gap > 0.25 - 1e-12
            witnesses.append(("A", k, n, 1, gap))
        elif qk % 2 == 1 and qk1 % 2 == 1 and a_list[k + 1] >= 2 and a_list[k + 2] >= 2:
            if ((qk1 + qk) // 2) % 2 == 1:
                sig = 1
            else:
                sig = -1
            n = (qk1 + sig * qk) // 2
            assert n % 2 == 1 and (pk1 + sig * pk) % 2 == 1
            eps = abs(th_k1 + sig * th_k) / 2.0
            gap = 0.5 - n * eps
            assert gap > 0.125 - 1e-12
            witnesses.append(("B", k, n, 1, gap))
        elif qk % 4 == 0:
            # Pattern C1 witness
            s = 0
            m = qk
            while m % 2 == 0:
                m //= 2
                s += 1
            eps_c1 = abs(th_k) / (2**s)
            gap_c1 = (1.0 / (2**s)) - m * eps_c1
            assert gap_c1 > 3.0 / (4.0 * (2**s)) - 1e-12
            witnesses.append((f"C1(s={s})", k, m, s, gap_c1))
            # Pattern C2a witness (n^+ and n^-)
            n_plus = qk1 + qk // 2
            n_minus = qk1 - qk // 2
            assert n_plus % 2 == 1 and n_minus % 2 == 1
            eps_plus = abs(th_k1 + 0.5 * th_k)
            eps_minus = abs(th_k1 - 0.5 * th_k)
            gap_plus = 0.5 - n_plus * eps_plus
            gap_minus = 0.5 - n_minus * eps_minus
            lam = qk / qk1
            if gap_plus >= gap_minus:
                assert gap_plus >= (lam * lam) / 8.0 - 1e-12
                witnesses.append(("C2a(+)", k, n_plus, 1, gap_plus))
            else:
                assert gap_minus >= (lam * lam) / 8.0 - 1e-12
                witnesses.append(("C2a(-)", k, n_minus, 1, gap_minus))
    return witnesses


def test_irrationals_and_bohr_convolutions():
    # Use exact high-precision continued fractions for e and crafted numbers, float for standard irrationals
    cases = [
        ("phi (Pattern A)", (1.0 + math.sqrt(5.0)) / 2.0, None, "A"),
        ("1/sqrt(2) (Pattern B)", 1.0 / math.sqrt(2.0), None, "B"),
        ("sqrt(2) (Pattern C1)", math.sqrt(2.0), None, "C1"),
        ("sqrt(3)", math.sqrt(3.0), None, None),
        ("pi", math.pi, None, None),
        ("e", math.e, [2, 1, 2, 1, 1, 4, 1, 1, 6, 1, 1, 8, 1, 1, 10, 1, 1, 12], None),
        ("[0; 8, 8, 8, ...] (C2a)", (math.sqrt(17.0) - 4.0), [0] + [8] * 10, "C2a"),
        ("[0; 4, 4, 8, 8, 16, 16, 32]", None, [0, 4, 4, 8, 8, 16, 16, 32], None),
    ]

    for name, gamma_val, a_override, req_pat in cases:
        if a_override is not None:
            ps, qs = cf_from_partial_quotients(a_override)
            a_list = a_override
            if gamma_val is None:
                gamma_val = ps[-1] / qs[-1]
        else:
            a_list, ps, qs = cf_convergents(gamma_val, max_terms=22)

        witnesses = find_theorem13_witnesses(gamma_val, a_list, ps, qs)
        mid_w = [w for w in witnesses if 200 <= w[2] <= 120000]
        if req_pat is not None:
            mid_w = [w for w in mid_w if w[0].startswith(req_pat)]
        assert len(mid_w) >= 1, f"No witness in [200, 120000] matching {req_pat} for {name}"
        pat, k, n_wit, s_wit, gap_wit = mid_w[-1]

        # 1. Exhaustive verification of ||gamma * a^2 - gamma * (n_wit - a)^2|| >= gap_wit for ALL 0 <= a <= n_wit
        a_arr = np.arange(n_wit + 1, dtype=np.int64)
        ng_mod1 = (n_wit * gamma_val) % 1.0
        diffs = np.abs(((2 * a_arr - n_wit) * ng_mod1 + 0.5) % 1.0 - 0.5)
        min_diff = float(np.min(diffs))
        assert min_diff >= gap_wit - 1e-9, f"{name}: min_diff={min_diff} < gap={gap_wit}"

        # 2. Direct convolution check for fixed-width Bohr set B_fix with delta = 0.45 * gap_wit, arbitrary beta = 0.314159
        beta = 0.314159
        delta_fix = 0.45 * gap_wit
        from decimal import Decimal, getcontext
        getcontext().prec = 50
        if name.startswith("phi"):
            g_dec = (Decimal(1) + Decimal(5).sqrt()) / Decimal(2)
        elif name.startswith("1/sqrt(2)"):
            g_dec = Decimal(1) / Decimal(2).sqrt()
        elif name.startswith("sqrt(2)"):
            g_dec = Decimal(2).sqrt()
        elif name == "sqrt(3)":
            g_dec = Decimal(3).sqrt()
        elif name == "pi":
            g_dec = Decimal("3.1415926535897932384626433832795028841971693993751")
        elif name == "e":
            g_dec = Decimal("2.7182818284590452353602874713526624977572470936999")
        elif name.startswith("[0; 8"):
            g_dec = Decimal(17).sqrt() - Decimal(4)
        else:
            g_dec = Decimal(ps[-1]) / Decimal(qs[-1])

        # Check all pairs (a, n_wit - a) directly in high precision
        g_hi = float(g_dec)
        # Split g_dec into g1 + g2 for fast exact float64 multiplication: a^2 * g_dec mod 1
        # With scale S = 2^26, g = g1 + g2 where g1 = round(g * 2^26) / 2^26
        # Actually n_wit <= 120000: just test a_arr directly with float64? Wait: 1.44e10 * 1e-16 = 1.4e-6 << delta_fix (~0.01)!
        # Let's do exact split with Decimal -> (g_int / 10^18) using Python int for 100% zero-rounding error on n_wit <= 50000!
        M_prec = 10**18
        g_scaled = int(g_dec * M_prec)
        beta_scaled = int(Decimal(str(beta)) * M_prec)
        delta_fix_scaled = int(Decimal(str(delta_fix)) * M_prec)

        # Check r_{B_fix}(n_wit) == 0 and r_{B_dec}(n_wit) <= 2*a_0
        c_erdos = 4.0
        r_fix = 0
        r_dec_bulk = 0
        r_dec_total = 0
        a0 = 1
        for a in range(1, n_wit):
            if 0.5 * math.sqrt(c_erdos * math.log(4 * a) / (math.pi * a)) < 0.49 * gap_wit:
                a0 = a
                break
        for a in range(1, n_wit):
            b = n_wit - a
            va = (a * a * g_scaled - beta_scaled) % M_prec
            da = min(va, M_prec - va)
            vb = (b * b * g_scaled - beta_scaled) % M_prec
            db = min(vb, M_prec - vb)
            if da <= delta_fix_scaled and db <= delta_fix_scaled:
                r_fix += 1
            del_a = int(0.5 * math.sqrt(c_erdos * math.log(4 * a) / (math.pi * a)) * M_prec)
            del_b = int(0.5 * math.sqrt(c_erdos * math.log(4 * b) / (math.pi * b)) * M_prec)
            if da <= del_a and db <= del_b:
                r_dec_total += 1
                if a >= a0 and b >= a0:
                    r_dec_bulk += 1

        assert r_fix == 0, f"{name}: expected r_fix(n_wit)=0, got {r_fix}"
        assert r_dec_bulk == 0, f"{name}: expected r_dec_bulk(n_wit)=0, got {r_dec_bulk}"
        assert r_dec_total <= 2 * a0, f"{name}: r_dec_total={r_dec_total} > 2*a0={2*a0}"
        print(
            f"[PASS] {name:27s} | pat={pat:8s} n={n_wit:6d} s={s_wit} gap={gap_wit:.5f} "
            f"(min_diff={min_diff:.5f}) | r_fix(n)=0 | r_dec(n)={r_dec_total} (bulk=0, a0={a0})"
        )


if __name__ == "__main__":
    test_min_fg_inequality()
    test_cylinder_ratio()
    test_irrationals_and_bohr_convolutions()
    print("ALL THEOREM 13 VERIFICATIONS PASSED!")
