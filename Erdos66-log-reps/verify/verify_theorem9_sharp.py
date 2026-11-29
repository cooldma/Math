r"""
Certified numerical verification for Theorem 9-sharp (Shifted-Euler Radial Leibniz
at t = 1/4 with boundary-canceling prefactor (1 - x)^{1/4}), Exact Difference-
Representation Parseval Identity, and Theorem 11 (Universal Equidistribution).
"""
import math
import numpy as np

print("=== 1. Certified upper bound on I_alpha at alpha = 19/20 = 0.95 ===")
alpha = 19.0 / 20.0

# Integrand f(u) = (1 - 2*alpha*cos(u) + alpha^2)^{1/4} / sqrt(1 - alpha*cos(u))
# on u in [0, pi]. Let t = cos(u) in [-1, 1]; set g(t) = (1 + alpha^2 - 2*alpha*t)^{1/4} / (1 - alpha*t)^{1/2}.
# Compute derivative g'(t) analytically:
# log g(t) = (1/4) log(1 + alpha^2 - 2*alpha*t) - (1/2) log(1 - alpha*t)
# (log g)'(t) = -alpha / (2*(1 + alpha^2 - 2*alpha*t)) + alpha / (2*(1 - alpha*t))
#             = (alpha/2) * [ (1 + alpha^2 - 2*alpha*t) - (1 - alpha*t) ] / [ (1 + alpha^2 - 2*alpha*t)*(1 - alpha*t) ]
#             = (alpha^2 / 2) * (alpha - t) / [ (1 + alpha^2 - 2*alpha*t)*(1 - alpha*t) ].
# WHOA!! LOOK HOW CLEAN THAT SIGN IS!!
#   - For t in [-1, alpha] (i.e. u in [arccos(alpha), pi]): g'(t) >= 0, so f(u) = g(cos u) is DECREASING in u!
#   - For t in [alpha, 1]  (i.e. u in [0, arccos(alpha)]): g'(t) <= 0, so f(u) = g(cos u) is INCREASING in u!
# Therefore f(u) is UNIQUELY UNIMODAL on [0, pi], attaining its unique global maximum at u* = arccos(alpha)!
# That gives an EXACT, ZERO-GUESSWORK MONOTONE RIEMANN UPPER BOUND!

def f_val(u):
    cu = math.cos(u)
    return ((1.0 - 2.0 * alpha * cu + alpha * alpha) ** 0.25) / math.sqrt(1.0 - alpha * cu)

u_star = math.acos(alpha)
M = 100000

# On [0, u_star], f is strictly increasing -> right-endpoint Riemann sum is a CERTIFIED UPPER BOUND!
du1 = u_star / M
upper1 = sum(f_val((k + 1) * du1) for k in range(M)) * du1
lower1 = sum(f_val(k * du1) for k in range(M)) * du1

# On [u_star, pi], f is strictly decreasing -> left-endpoint Riemann sum is a CERTIFIED UPPER BOUND!
du2 = (math.pi - u_star) / M
upper2 = sum(f_val(u_star + k * du2) for k in range(M)) * du2
lower2 = sum(f_val(u_star + (k + 1) * du2) for k in range(M)) * du2

I_lb = (lower1 + lower2) / math.pi
I_ub = (upper1 + upper2) / math.pi
print(f"u* = arccos(19/20) = {u_star:.10f}, f(u*) = {f_val(u_star):.10f}")
print(f"Certified bracket: {I_lb:.10f} <= I_alpha <= {I_ub:.10f}")
assert I_ub < 1.2585
I_cert = 1.2585
c_cert = (I_cert - 1.0) / (alpha * alpha)
print(f"Using certified upper bound I_cert = {I_cert}, c_cert = {c_cert:.10f}")

print("\n=== 2. Certified contradiction on p in [0, 1] for Gamma = 1.0208 ===")
Gamma = 1.0208
eta = math.sqrt(Gamma - 1.0)
LHS = 0.5 - 0.25 * Gamma

# RHS(p) = 4 * [ c_cert * p*sqrt(1-p^2) * eta + (p * I_cert + p^2) / alpha^2 * eta^2 ]
# On any subinterval [a, b] subset [0, 1]:
#   - p*sqrt(1-p^2) is increasing on [0, 1/sqrt(2)] and decreasing on [1/sqrt(2), 1],
#     and bounded above by min(b*sqrt(1-a^2), 0.5) on EVERY subinterval [a, b]!
#   - (p*I_cert + p^2) is strictly increasing in p -> bounded above by (b*I_cert + b^2)!
K_grid = 20000
max_rhs_ub = 0.0
for k in range(K_grid):
    a = k / K_grid
    b = (k + 1) / K_grid
    ps_ub = min(0.5, b * math.sqrt(max(0.0, 1.0 - a * a)))
    quad_ub = (b * I_cert + b * b) / (alpha * alpha)
    rhs_ub = 4.0 * (c_cert * ps_ub * eta + quad_ub * (Gamma - 1.0))
    if rhs_ub > max_rhs_ub:
        max_rhs_ub = rhs_ub

print(f"Gamma = {Gamma:.4f} (sqrt = {math.sqrt(Gamma):.6f})")
print(f"LHS = {LHS:.8f}, Certified max_p RHS_ub = {max_rhs_ub:.8f}, margin = {LHS - max_rhs_ub:.8f}")
assert LHS > max_rhs_ub, "Contradiction failed!"
print("CERTIFIED PASS: Gamma >= 1.0208 and sqrt(Gamma) >= 1.01034!")

print("\n=== 3. Machine-precision verification of Shifted-Euler Circle Leibniz & Phi'' identities ===")
rng = np.random.default_rng(2026)
M_max = 30000
c_val = 2.5
probs = np.zeros(M_max)
idx = np.arange(2, M_max)
probs[2:] = np.minimum(1.0, np.sqrt(c_val * np.log(idx) / (np.pi * idx)))
xA = (rng.random(M_max) < probs).astype(np.float64)
xA[0] = 1.0

N = 2000.0
r = math.exp(-1.0 / N)
tau = 2.0 / N

# Full unclipped self-convolution r_A(n) via zero-padded FFT
L_fft = 1 << 16  # 65536 > 2 * 30000
assert L_fft >= 2 * M_max
n_a = np.arange(M_max)
a_w = xA * (r ** n_a)
F_hat = np.fft.fft(a_w, n=L_fft)
rA_full = np.round(np.fft.ifft(np.fft.fft(xA, n=L_fft) ** 2).real)[:2 * M_max - 1]
n_full = np.arange(len(rA_full))
r_n = r ** n_full

# 3a. Shifted-Euler Leibniz: 4 * mean(|F|^2 * |z F' - (N/4) F|^2) == sum (n - N/2)^2 * r_A(n)^2 * r^{2n}
g_w = (n_a - 0.25 * N) * a_w
G_hat = np.fft.fft(g_w, n=L_fft)
lhs_leibniz = 4.0 * np.mean((np.abs(F_hat) ** 2) * (np.abs(G_hat) ** 2))
rhs_leibniz = np.sum(((n_full - 0.5 * N) ** 2) * (rA_full ** 2) * (r_n ** 2))
rel_err_leib = abs(lhs_leibniz - rhs_leibniz) / rhs_leibniz
print(f"Shifted-Euler Leibniz rel_err = {rel_err_leib:.3e}")
assert rel_err_leib < 1e-13

# 3b. Phi(tau) = tau * G_2(tau): check exact Phi''(tau) = tau * sum (n - 1/tau)^2 e(n)^2 e^{-n*tau} - (1/tau)*G_2(tau)
e_full = rA_full.copy()
e_full[1:] -= c_val * np.log(n_full[1:])
def Phi_of(t):
    return t * np.sum((e_full ** 2) * np.exp(-n_full * t))
dt = 1e-7
Phi_dd_num = (Phi_of(tau + dt) - 2.0 * Phi_of(tau) + Phi_of(tau - dt)) / (dt * dt)
G2_val = np.sum((e_full ** 2) * np.exp(-n_full * tau))
Phi_dd_exact = tau * np.sum(((n_full - 1.0 / tau) ** 2) * (e_full ** 2) * np.exp(-n_full * tau)) - G2_val / tau
rel_err_phi = abs(Phi_dd_num - Phi_dd_exact) / abs(Phi_dd_exact)
print(f"Phi''(tau) identity rel_err (central diff dt=1e-7) = {rel_err_phi:.3e}")
assert rel_err_phi < 1e-6

# 3c. Exact Difference-Representation Parseval identity:
# (1/2pi) int |F|^4 = D_r(0)^2 + 2 * sum_{h>=1} D_r(h)^2
lhs_diff = np.mean(np.abs(F_hat) ** 4)
D_full = np.fft.ifft(np.abs(F_hat) ** 2).real
D0 = D_full[0]
assert abs(D0 - np.sum(a_w ** 2)) / D0 < 1e-13
rhs_diff = D0 * D0 + 2.0 * np.sum(D_full[1:M_max] ** 2)
rel_err_diff = abs(lhs_diff - rhs_diff) / lhs_diff
print(f"Difference-Rep Parseval rel_err = {rel_err_diff:.3e}")
assert rel_err_diff < 1e-13

print("\n=== 4. Verify 3-line zero-exception bipartite construction (even/odd bit direct sum) ===")
# A0 = even bit positions, B0 = odd bit positions -> A0 + B0 = N uniquely (r_{A0, B0}(n) == 1 for ALL n >= 0)
N_bip = 65536
A0_mask = np.zeros(N_bip, dtype=np.int64)
B0_mask = np.zeros(N_bip, dtype=np.int64)
for x in range(N_bip):
    if (x & 0xAAAAAAAA) == 0:
        A0_mask[x] = 1
    if (x & 0x55555555) == 0:
        B0_mask[x] = 1
# Pick S subset A0 with |S cap [0, n]| = floor(c * log n) + O(1)
c_bip = 4.0
A0_elems = np.nonzero(A0_mask)[0]
S_elems = []
used = set()
k = 1
while True:
    target = math.exp(k / c_bip)
    if target >= N_bip:
        break
    idx_pos = int(np.searchsorted(A0_elems, target))
    while idx_pos < len(A0_elems) and int(A0_elems[idx_pos]) in used:
        idx_pos += 1
    if idx_pos >= len(A0_elems):
        break
    val = int(A0_elems[idx_pos])
    used.add(val)
    S_elems.append(val)
    k += 1

B_mask = np.zeros(N_bip, dtype=np.int64)
for b in np.nonzero(B0_mask)[0]:
    for s in S_elems:
        if b + s < N_bip:
            assert B_mask[b + s] == 0, "Disjointness violated!"
            B_mask[b + s] = 1

conv_bip = np.round(np.fft.ifft(np.fft.fft(A0_mask, 2 * N_bip) * np.fft.fft(B_mask, 2 * N_bip)).real)[:N_bip]
ns = np.arange(100, N_bip)
errs = conv_bip[100:] - c_bip * np.log(ns)
print(f"Bipartite A0*(B0+S) on [100, {N_bip-1}]: min_err={errs.min():.4f}, max_err={errs.max():.4f} (O(1) everywhere!)")
assert np.max(np.abs(errs)) < c_bip * math.log(4.0) + 5.0
print("\nALL CHECKS PASSED WITH EXIT CODE 0!")
