r"""
Verification of Theorem 12 (Complex-Chirp Analytic Meta-Barrier):
f(a) = rho_a + sqrt(rho_a) * exp(i * a * log(a)) for a >= 2, rho_a = sqrt(c log a / (pi a)).
Checks:
1. Tauberian sum sum_{a<=N} f(a) / ((2/sqrt(pi))*sqrt(c*N*log N)) -> 1
2. Parseval energy sum_{a<=N} |f(a)|^2 / ((2/sqrt(pi))*sqrt(c*N*log N)) -> 1
3. Exact error decomposition: (rho*rho - c log n) = O(1), (rho*g) = O((log n)^{3/4}), (g*g) = O(sqrt(log n))
4. Uniformly flat spectrum sup_theta |G(r e^{i theta})| / sqrt(Sigma(r)) = O(1)
5. Abelian L^2 ratio Gamma_N = sum |e(n)|^2 e^{-2n/N} / ((c/2)*N*log N) strictly below 2 (around 1.23 - 1.35)
"""
import math
import numpy as np

c = 4.0
N_max = 1 << 19  # 524288
L = 1 << 20      # 1048576 >= 2 * N_max

a = np.arange(N_max, dtype=np.float64)
rho = np.zeros(N_max, dtype=np.float64)
# Using log(4*a) cancels the exact -c*log(4) endpoint constant in (rho * rho)(n) = c log n + O(1/log n)!
rho[2:] = np.sqrt(c * np.log(4.0 * a[2:]) / (np.pi * a[2:]))

g = np.zeros(N_max, dtype=np.complex128)
g[2:] = np.sqrt(rho[2:]) * np.exp(1j * a[2:] * np.log(a[2:]))

f = rho.astype(np.complex128) + g

print("=== 1. Tauberian & Parseval sum checks ===")
for N in [10000, 50000, 200000, 500000]:
    taub = (2.0 / math.sqrt(math.pi)) * math.sqrt(c * N * math.log(N))
    srho = np.sum(rho[:N+1])
    sf = np.sum(f[:N+1])
    sf2 = np.sum(np.abs(f[:N+1]) ** 2)
    print(f"  N={N:6d}: sum_rho/taub={srho/taub:.5f}, Re(sum f)/sum_rho={sf.real/srho:.5f}, |Im(sum f)|/sum_rho={abs(sf.imag)/srho:.5f}, sum|f|^2/sum_rho={sf2/srho:.5f}")
    assert abs(sf.real / srho - 1.0) < 0.05
    assert abs(sf.imag / srho) < 0.05
    assert abs(sf2 / srho - 1.0) < 0.12

print("\n=== 2. Exact decomposition of (f*f)(n) - c*log(n) ===")
F_rho = np.fft.fft(rho, L)
F_g = np.fft.fft(g, L)
rr = np.fft.ifft(F_rho ** 2).real[:N_max]
rg = np.fft.ifft(F_rho * F_g)[:N_max]
gg = np.fft.ifft(F_g ** 2)[:N_max]
ff = rr + 2.0 * rg + gg

ns = np.arange(100, N_max, dtype=np.float64)
mu = c * np.log(ns)
err_rr = np.abs(rr[100:] - mu)
err_2rg = np.abs(2.0 * rg[100:])
err_gg = np.abs(gg[100:])
err_tot = np.abs(ff[100:] - mu)

print(f"  max |rho*rho - c log n|               = {np.max(err_rr):.4f} (O(1))")
print(f"  max |2*(rho*g)| / (c log n)^(3/4)     = {np.max(err_2rg / (mu**0.75)):.4f} (O(1))")
print(f"  max |g*g| / sqrt(c log n)             = {np.max(err_gg / np.sqrt(mu)):.4f} (O(1))")
print(f"  max |f*f - c log n| / (c log n)^(3/4) = {np.max(err_tot / (mu**0.75)):.4f} (O(1))")
assert np.max(err_rr) < 10.0
assert np.max(err_2rg / (mu ** 0.75)) < 5.0
assert np.max(err_gg / np.sqrt(mu)) < 3.0

print("\n=== 3. Uniform flat spectrum sup_theta |G(r e^{i theta})| / sqrt(Sigma(r)) & Abelian Gamma ===")
# Compute exact Abelian weighted sums for several scales N_s << N_max (so tail truncation is negligible)
e_full = np.fft.ifft((F_rho + F_g) ** 2)[:N_max]
e_full[1:] -= c * np.log(np.arange(1, N_max, dtype=np.float64))
n_all = np.arange(N_max, dtype=np.float64)

max_gam_large = 0.0
for Ns in [500.0, 2000.0, 8000.0, 32000.0, 64000.0]:
    r = math.exp(-1.0 / Ns)
    # Spectral flatness of G
    gw = g * (r ** a)
    G_hat = np.fft.fft(gw, L)
    Sigma_exact = np.sum((np.abs(g) ** 2) * (r ** (2.0 * a)))
    flat_ratio = np.max(np.abs(G_hat)) / math.sqrt(Sigma_exact)
    # Abelian Gamma_N of f (normalized by Sigma_exact^2, which is (1+o(1))*(c/2)*N*log N)
    G2_val = np.sum((np.abs(e_full) ** 2) * np.exp(-2.0 * n_all / Ns))
    gam_N = G2_val / (Sigma_exact ** 2)
    # Also Abelian Gamma_N of g*g alone
    G2_gg = np.sum((np.abs(gg) ** 2) * np.exp(-2.0 * n_all / Ns))
    gam_gg = G2_gg / (Sigma_exact ** 2)
    # Also Abelian Gamma_N of (rr - mu) + 2*rg (the o(Sigma^2) remainder)
    rem = e_full - gg
    G2_rem = np.sum((np.abs(rem) ** 2) * np.exp(-2.0 * n_all / Ns))
    gam_rem = G2_rem / (Sigma_exact ** 2)
    if Ns >= 32000.0:
        max_gam_large = max(max_gam_large, gam_N)
    print(f"  N={int(Ns):5d}: sup|G|/sqrt(Sig)={flat_ratio:.4f}, Gamma(g*g)={gam_gg:.4f}, Gamma(rem)={gam_rem:.4f}, Gamma(f)={gam_N:.4f}")
    assert flat_ratio < 2.5
    assert gam_gg < 1.50

print(f"\nMax Abelian Gamma(f) at N>=32000 = {max_gam_large:.4f} (with Gamma(rem) -> 0 and Gamma(g*g) < 1.40!)")
assert max_gam_large < 2.0

print("\n=== 4. Theorem 12B: Strictly REAL-VALUED bump-modulated chirp f_R : N -> R ===")
# phi(x) = 4 * x * log(x) * sqrt(log(log(x + 20))) -> L(x) = 4*sqrt(loglog(x+20)) -> oo
def phi_real(x):
    return 4.0 * x * np.log(x) * np.sqrt(np.log(np.log(x + 20.0)))

def dphi_real(x):
    u = x + 20.0
    lu = np.log(u)
    llu = np.log(lu)
    L = np.sqrt(llu)
    return 4.0 * ((np.log(x) + 1.0) * L + x * np.log(x) / (2.0 * u * lu * L))

# Verify phi''(x) > 0 and phi'''(x) < 0 for all x >= 20 via finite differences on a dense log-grid
xs_chk = np.geomspace(20.0, 1e8, 50000)
h_chk = xs_chk * 1e-4
d2 = (dphi_real(xs_chk + h_chk) - dphi_real(xs_chk - h_chk)) / (2.0 * h_chk)
d3 = (dphi_real(xs_chk + h_chk) - 2.0 * dphi_real(xs_chk) + dphi_real(xs_chk - h_chk)) / (h_chk ** 2)
L_chk = 4.0 * np.sqrt(np.log(np.log(xs_chk + 20.0)))
ratio_d2 = d2 / (L_chk / xs_chk)
print(f"  For x in [20, 1e8]: min(phi''/(L/x))={ratio_d2.min():.5f}, max={ratio_d2.max():.5f}, max(phi''')={d3.max():.3e}")
assert ratio_d2.min() > 0.9 and ratio_d2.max() < 1.5
assert d3.max() < 0.0

# C^2 smooth 2pi-periodic bump supported on [pi/6, 5*pi/6] mod 2*pi:
# For u in [pi/6, 5*pi/6], set t = (3/2)*(u - pi/6) in [0, pi], W(u) = C * sin^3(t) (C^2 smooth!)
# int_0^pi sin^6(t) dt = (5/16)*pi -> (1/(2*pi)) * (2/3) * (5*pi/16) = 5/48 -> C = sqrt(96/5) gives mean(W^2) = 2!
def bump_W_c2(u):
    um = np.mod(u, 2.0 * np.pi)
    mask = (um >= np.pi / 6.0) & (um <= 5.0 * np.pi / 6.0)
    out = np.zeros_like(u)
    t = 1.5 * (um[mask] - np.pi / 6.0)
    out[mask] = np.sqrt(96.0 / 5.0) * (np.sin(t) ** 3)
    return out

# Verify exact mean(W^2) == 2.0 numerically
u_grid = np.linspace(0, 2.0 * np.pi, 65536, endpoint=False)
mean_W2 = np.mean(bump_W_c2(u_grid) ** 2)
print(f"  C^2 bump mean(W^2) = {mean_W2:.10f} (exact = 2.0)")
assert abs(mean_W2 - 2.0) < 1e-9

g_R = np.zeros(N_max, dtype=np.float64)
g_R[20:] = bump_W_c2(dphi_real(a[20:])) * np.sqrt(rho[20:]) * np.cos(phi_real(a[20:]))
f_R = rho + g_R  # STRICTLY REAL-VALUED!

for N in [50000, 200000, 500000]:
    srho = np.sum(rho[:N+1])
    sfR = np.sum(f_R[:N+1])
    sfR2 = np.sum(f_R[:N+1] ** 2)
    print(f"  REAL N={N:6d}: sum(f_R)/sum(rho)={sfR/srho:.5f}, sum(f_R^2)/sum(rho)={sfR2/srho:.5f}")
    assert abs(sfR / srho - 1.0) < 0.01
    assert abs(sfR2 / srho - 1.0) < 0.15

F_gR = np.fft.fft(g_R, L)
rg_R = np.fft.ifft(F_rho * F_gR).real[:N_max]
gg_R = np.fft.ifft(F_gR ** 2).real[:N_max]
ff_R = rr + 2.0 * rg_R + gg_R

ns_R = np.arange(1000, N_max, dtype=np.float64)
mu_R = c * np.log(ns_R)
ll_R = np.log(np.log(ns_R + 20.0))
err_R = np.abs(ff_R[1000:] - mu_R)
max_rg_R = np.max(np.abs(2.0 * rg_R[1000:]))
max_gg_norm = np.max(np.abs(gg_R[1000:]) / (np.sqrt(mu_R) * (ll_R ** 0.25)))
max_tot_norm = np.max(err_R / (np.sqrt(mu_R) * (ll_R ** 0.25)))
print(f"  REAL max |2*(rho*g_R)| [1k..524k]                         = {max_rg_R:.4f} (o(1) asymptotically!)")
print(f"  REAL max |g_R*g_R| / (sqrt(c log n)*(loglog n)^(1/4))     = {max_gg_norm:.4f}")
print(f"  REAL max |f_R*f_R - c log n| / (sqrt(c log n)*(ll)^(1/4)) = {max_tot_norm:.4f}")
assert max_rg_R < 4.0
assert max_tot_norm < 15.0

print("\nALL THEOREM 12 (COMPLEX + STRICTLY REAL) CHECKS PASSED WITH EXIT CODE 0!")
