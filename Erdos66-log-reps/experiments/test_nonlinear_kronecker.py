"""
Test brand-new single-set mechanism:
  A = { a in [1, N] : || a * beta - gamma * a^theta || <= 0.5 * delta(a) }
where delta(a) = sqrt(c * log(a) / (pi * a)).
Compare against Erdős 1956 independent random set of the EXACT same delta(a)!
Also test:
  (i)  pure nonlinear phase (beta = 0): || gamma * a^theta || <= 0.5 * delta(a)
  (ii) linear + nonlinear phase: || a * beta - gamma * a^theta || <= 0.5 * delta(a)
  (iii) cubic-field A union B with nonlinear phase perturbations!
"""

import math
import numpy as np


def eval_set(name: str, inA: np.ndarray, mu_exact: np.ndarray, N: int):
    nfft = 1
    while nfft < 2 * N + 2:
        nfft <<= 1
    FA = np.fft.rfft(inA, nfft)
    rA = np.rint(np.fft.irfft(FA * FA, nfft)).astype(np.int64)[: N + 1]
    print(f"\n=== {name} (|A|={int(inA.sum())}) ===")
    for lo, hi in [(10000, 20000), (50000, 100000), (100000, 200000), (200000, N)]:
        err = rA[lo : hi + 1] - mu_exact[lo : hi + 1]
        mu = mu_exact[lo : hi + 1]
        print(
            f"  [{lo:6d}, {hi:6d}]: mu~{np.mean(mu):5.2f} | "
            f"min(r)={int(np.min(rA[lo:hi+1])):3d}, max(r)={int(np.max(rA[lo:hi+1])):3d} | "
            f"min(e)={np.min(err):+6.2f}, max(e)={np.max(err):+6.2f}, "
            f"max|e|/mu={np.max(np.abs(err)/mu):.4f}, RMS(e)/sqrt(mu)={np.sqrt(np.mean(err**2/mu)):.3f}"
        )


def run_tests(N: int = 300000, c: float = 4.0):
    a = np.arange(1, N + 1, dtype=np.float64)
    delta = np.minimum(1.0, np.sqrt(c * np.log(np.maximum(a, 2.0)) / (math.pi * a)))
    delta[0] = 0.0

    nfft = 1
    while nfft < 2 * N + 2:
        nfft <<= 1
    FD = np.fft.rfft(delta, nfft)
    mu_exact = np.fft.irfft(FD * FD, nfft)[: N + 1]

    # Control: Erdős 1956 independent random set
    rng = np.random.default_rng(12345)
    randA = (rng.random(N) < delta).astype(np.float64)
    eval_set("CONTROL: Erdos 1956 Independent Random", randA, mu_exact, N)

    alpha = 2.0 * math.cos(2.0 * math.pi / 7.0)
    beta = alpha * alpha
    gamma = math.sqrt(2.0)

    # Test various exponents theta with and without linear beta*a
    for theta in [0.5, 2.0 / 3.0, 0.75, 1.5]:
        phase = (a * beta - gamma * (a ** theta)) % 1.0
        dist = np.minimum(phase, 1.0 - phase)
        inA = (dist <= 0.5 * delta).astype(np.float64)
        eval_set(f"beta*a - sqrt(2)*a^{theta:.3f}", inA, mu_exact, N)

    # Pure nonlinear without linear term (beta = 0), theta = 2/3, 3/2
    for theta in [2.0 / 3.0, 1.5]:
        phase = (gamma * (a ** theta)) % 1.0
        dist = np.minimum(phase, 1.0 - phase)
        inA = (dist <= 0.5 * delta).astype(np.float64)
        eval_set(f"PURE sqrt(2)*a^{theta:.3f}", inA, mu_exact, N)

    # Test A union B where A uses beta*a - eps*a^(2/3), B uses alpha*a - eps*a^(2/3)
    # Wait: with half density each so total density = delta(a)
    for theta in [0.6, 0.75]:
        pA = (a * beta - 0.37 * (a ** theta)) % 1.0
        dA = np.minimum(pA, 1.0 - pA)
        pB = (a * alpha - 0.71 * (a ** theta)) % 1.0
        dB = np.minimum(pB, 1.0 - pB)
        inAB = ((dA <= 0.25 * delta) | (dB <= 0.25 * delta)).astype(np.float64)
        eval_set(f"UNION A(beta,a^{theta}) U B(alpha,a^{theta})", inAB, mu_exact, N)


if __name__ == "__main__":
    run_tests()
