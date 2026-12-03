# Erdős Problem #66 — Structural Theorems, Sharp Boundaries, and Obstructions

**Problem** (Erdős, \$500 open prize problem; [`erdosproblems.com/66`](https://www.erdosproblems.com/66)). Determine whether there exists a subset $`A \subseteq \mathbb{N}`$ such that

```math
\lim_{n \to \infty} \frac{(1_A * 1_A)(n)}{\log n} = c
```

exists for some real constant $`c \neq 0`$, where $`r_A(n) = (1_A * 1_A)(n) = |\{(a, b) \in A \times A : a + b = n\}|`$.

**Status:** Full Erdős Problem #66 over $`\mathbb{N}`$ (and the intermediate $`\sqrt{\log n}`$-window problem $`|r_A(n) - c \log n| \le K \sqrt{c \log n}`$ over $`\mathbb{N}`$ and prime $`\mathbb{Z}/P\mathbb{Z}`$) remains **open**. This directory presents **34 rigorously proved, line-by-line audited theorems** (plus Corollary 11A, Lemmas 1.1, 6.1, 20.1, 20.2, 21.1, 23.1, 24.1, and 3 structural obstruction propositions) with **25 independent computational verification scripts**, establishing:
- affirmative resolutions in all finite settings ($`\mathbb{F}_q^2`$ down to the exact optimal Parseval floor $`(3 + o(1))\sqrt{c \log N}`$, all finite cyclic groups $`\mathbb{Z}/N\mathbb{Z}`$ including all primes $`P`$, almost-power-width integer intervals $`[X \exp(-\frac{\log X}{\omega(X)}), X]`$, global sharp upper bound $`\limsup r_A/\log = c`$, global sharp lower bound $`\liminf r_S/\log = c`$ with quantitative full natural density $`1`$, exact zero-exception bipartite $`1_A * 1_B`$, and strictly real-valued analytic chirps reaching the exact $`O(\sqrt{c \log n})`$ floor everywhere in $`\mathbb{N}`$);
- unconditional analytic, probabilistic, Diophantine, and structural obstructions on every hypothetical solution $`A \subseteq \mathbb{N}`$ (improving the Erdős–Sárközy / Horváth constant $`1`$ to $`\Gamma \ge 1.0450 > 1`$ via the shifted-Euler operator $`G_{1/4}`$ and closed-form Cayley–Szegő outer factor, quantitative Beurling–Selberg short-interval / max-gap / counting-function / Weyl-sum / AP / Dirichlet-character / Bohr-discrepancy bounds, sharp nonnegative dip phase diagrams, full-measure polynomial/quadratic Bohr obstructions, and impossibilities for arbitrary block-stratified/hypergeometric sets, all Hermitian Determinantal Point Processes, overlapping perturbed lattices, renewal processes, and all $`\beta`$-mixing / $`\phi`$-mixing / Markov / 1D Gibbs / hard-core / $`m`$-dependent random sets);
- the **Four-Filter Vise**, proving precisely why 14 standard disproof toolkits fail and what exact combination of properties ($`1_A \in \{0, 1\}`$ plus $`\mathbb{N}`$ causality/multi-scale geometry) any genuine disproof must fuse.

Full proofs are in [`results.md`](results.md), and the chronological research log, dead ends, and diagnostic experiments are in [`notes.md`](notes.md).

## Summary of Proved Theorems

### Affirmative Resolutions & Boundary Constructions (Filters 2–4)

| Theorem | Domain / Setting | Result | Verification |
| :--- | :--- | :--- | :--- |
| **Theorem 1** | All $`\mathbb{F}_q^2`$ ($`q`$ odd prime power) | $`\max_g \lvert r_A(g) - c\log N \rvert \le (3+o(1))c^{3/4}(\log N)^{3/4}`$ | [`verify/verify_theorem1_full.py`](verify/verify_theorem1_full.py) |
| **Theorem 1-sharp** | $`\mathbb{F}_{q_0^r}^2`$ ($`r \ge 2`$, Paley subfield shifts) | $`(1-o(1))\sqrt{c\log N} \le \max_g \lvert r_A(g) - c\log N \rvert \le (3+o(1))\sqrt{c\log N}`$ ($`\Gamma \to 1`$) | [`verify/verify_paley_sharp.py`](verify/verify_paley_sharp.py) |
| **Theorem 1-prime-sharp** | All prime $`\mathbb{F}_p^2`$ (no subfield; Repeated-Paley + Lemma 1.1) | $`\max_g \lvert r_A(g) - c\log N \rvert = O(c^{2/3}(\log N)^{2/3})`$ via self-contained discrete $`L^4`$ cotangent MZ proof | [`verify/verify_theorem1_2b_sharp.py`](verify/verify_theorem1_2b_sharp.py) |
| **Theorem 2A** | All $`\mathbb{Z}/N\mathbb{Z}`$ (incl. all primes $`P`$) | $`\max_n \lvert r_A(n) - c\log N \rvert = O((\log N)^{5/6})`$ ($`O((\log N)^{4/5})`$ for $`N = L p^2`$) | [`verify/verify_cyclic_l2p2.py`](verify/verify_cyclic_l2p2.py), [`verify/verify_all_cyclic_and_2c.py`](verify/verify_all_cyclic_and_2c.py) |
| **Theorem 2A-sharp** | All $`\mathbb{Z}/N\mathbb{Z}`$ (5-digit linear curvature, no origin patch) | $`\max_n \lvert r_A(n) - c\log N \rvert = O((\log N)^{3/4}(\log\log N)^{1/4})`$ | [`verify/verify_linear_curvature.py`](verify/verify_linear_curvature.py) |
| **Theorem 2B-sharp** | Cyclic $`\mathbb{Z}/(L_1 L_3 p^2)\mathbb{Z}`$ (4-digit top-parabola, no origin patch) | $`\max_n \lvert r_A(n) - M \rvert = O(M^{2/3}(\log M)^{1/3})`$ with exact main term $`L_1 L_3`$ | [`verify/verify_theorem1_2b_sharp.py`](verify/verify_theorem1_2b_sharp.py) |
| **Theorems 2 & 2C** | Integer intervals $`[X\exp(-\frac{\log X}{\omega(X)}), X] \subset \mathbb{N}`$ | Pure self-convolution $`\lvert r_A(n) - c\log n \rvert = O(\omega(X)^{-1/5}(\log\omega(X))^{1/5}\log n)`$ for every $`\omega(X) \to \infty`$ | [`verify/verify_all_cyclic_and_2c.py`](verify/verify_all_cyclic_and_2c.py) |
| **Theorem 2D** | All of $`\mathbb{N}`$ (global sharp upper bound) | $`\limsup_{n\to\infty} r_A(n)/\log n = c`$ everywhere + $`\overline{d}(S) = 1`$ convergence | — |
| **Theorem 6 & Cor 6A** | All of $`\mathbb{N}`$ (2D badly approximable Kronecker + CRT) | Full natural density $`d(E) = 1`$ self-convolution convergence; bipartite $`1_A * 1_B \sim c\log n`$ | [`verify/verify_theorem6_density1.py`](verify/verify_theorem6_density1.py) |
| **Theorem 6-sharp** | All of $`\mathbb{N}`$ (1-line prime-free Kronecker $`S_1 \cup S_2`$) | **Global sharp lower bound** $`r_S(n) \ge c\log n - O((\log n)^{2/3}(\log\log n)^2)`$ everywhere + **super-polynomial-in-$`\log N`$ density-$`1`$ convergence** ($`O(N\exp(-c_2\frac{\sqrt{\log N}}{\log\log N})) \ll_A N(\log N)^{-A}`$ at $`\frac{\log n}{\log\log n}`$; $`O(N\exp(-c_2(\log N)^{1/3}))`$ at $`(\log n)^{5/6}`$) via rectangular-box Lemma 6.1 + global bipartite $`(1_{S_1}*1_{S_2})(n) \ll (\log n)^{3/2}`$ + zero-exception ultra-short tail $`\le 2`$ + power-saving self-strip localization | [`verify/verify_theorem6_sharp.py`](verify/verify_theorem6_sharp.py), [`verify/verify_lemma6_1_sharp.py`](verify/verify_lemma6_1_sharp.py) |
| **Theorems 12, 12B, 12C** | Analytic chirps on $`\mathbb{N}`$ ($`\sum f \sim \sum \lvert f \rvert^2 \sim \sum \rho`$) | Complex ($`O((\log n)^{3/4})`$, $`\Gamma \approx 1.51`$), smooth real ($`O(\sqrt{\log n}(\log\log n)^{1/4})`$), and **bump-free strictly real dyadic chirp reaching exact $`O(\sqrt{c\log n})`$ everywhere** (Thm 12C) | [`verify/verify_theorem12_chirp.py`](verify/verify_theorem12_chirp.py), [`verify/verify_theorem12c_sharp_real.py`](verify/verify_theorem12c_sharp_real.py) |

### Unconditional Obstructions & Structural Necessities in $`\mathbb{N}`$

| Theorem | Mechanism | Main Result | Verification |
| :--- | :--- | :--- | :--- |
| **Theorem 3** | Multi-scale Fejér window Parseval | Windowed RMS $`\ge (1-o(1))\sqrt{(c\log N)/H}`$ for $`1 \le H = o(\sqrt{N}/(\log N)^{3/2})`$ | — |
| **Theorem 4 & Theorem 8** | Private-variable decoupling + $`\chi^2`$-KL tilt | No $`O(N^{1/2-\eta})`$ patch of Erdős 1956 $`A_0`$, and no deterministic-core + independent-random-layer hybrid solves #66 a.s. | — |
| **Theorem 5 (Props 5A–5C)** | Additive cross-term & digit structure | Cross-term inevitability, no infinite mixed-radix product sets, no $`qA \subseteq A`$ ($`q \ge 2`$) | — |
| **Theorem 7** | High-moment Fourier dichotomy | Non-pairing $`2m`$-tuple cancellation required at $`m = \lceil 48 c\varepsilon_N^2 \log N \rceil`$ (constant $`m = \lceil 48 K^2 \rceil`$ under $`\lvert e(n) \rvert \le K\sqrt{c\log n}`$) | — |
| **Theorem 9 (sharpened)** | Shifted-Euler $`G_{1/4}`$ + closed-form Cayley–Szegő ($`t = 4/5`$) + mean-subtraction | Unconditional $`\Gamma \ge 1.0450 > 1`$ and $`\limsup \lvert e(n) \rvert/\sqrt{c\log n} \ge \sqrt{1.0450} > 1.02225 > 1`$ (pure integer proof $`430{,}000 < 430{,}592`$, zero integrals; more than doubling excess over Erdős–Sárközy 1985 / Horváth 2002), plus exact Wick-threshold negative covariance for all $`\Gamma < 2`$ | [`verify/verify_theorem9.py`](verify/verify_theorem9.py), [`verify/verify_theorem9_sharp.py`](verify/verify_theorem9_sharp.py) |
| **Theorems 10, 11 & Cor 11A** | Monothetic group Haar & difference-rep Parseval | Rules out all degree-$`1`$ Bohr / compact-abelian cut-and-project sets even under $`r_A(n) = O(\log n)`$; proves universal Fourier decay, Haar equidistribution, and full natural density $`1`$ of $`A - A`$ ($`O(N/\log N)`$ missing differences under $`\Gamma < \infty`$) | [`verify/verify_theorem9_sharp.py`](verify/verify_theorem9_sharp.py) |
| **Theorems 13 & 17** | Continued-fraction $`3`$-step parity steering + exact $`\mathbb{T}^2`$ pairwise independence | Rules out all single-window quadratic Bohr sets $`A \subseteq \{a : \lVert \gamma a^2 - \beta \rVert \le \delta_a\}`$ outside a Lebesgue-null set $`\mathcal{E}_{\mathrm{dyad}}`$, all finite unions & compact targets on full-measure $`\mathcal{G}_{\mathrm{quad}}`$, all **general inhomogeneous quadratics** $`\gamma a^2 + \alpha a`$ on full $`2\mathrm{D}`$ measure $`\mathcal{G}_{\mathrm{quad}}^{(2)}`$, and **all degrees $`d \ge 3`$ (even and odd)** on dense $`G_\delta`$ | [`verify/verify_theorem13_quadratic_bohr.py`](verify/verify_theorem13_quadratic_bohr.py), [`verify/verify_theorem17_union_bohr.py`](verify/verify_theorem17_union_bohr.py) |
| **Theorems 14 & 15** | Nonnegativity + Beurling–Selberg bandlimited kernels + Hölder $`(4/3, 4)`$ | Sharp short-interval equidistribution, zero-$`\log\log`$ max-gap bound $`\ll (\sqrt{\Gamma}+1) X / \sqrt{c\log X}`$, global count $`\lvert A(X) - \frac{2}{\sqrt{\pi}}\sqrt{c X\log X} \rvert \ll (\sqrt{\Gamma}+1)\sqrt{X\log\log X}`$, uniform Weyl-sum saving $`(\log X)^{1/4}`$, growing-modulus AP equidistribution up to $`q = o((\log X)^{1/3})`$, and Bohr discrepancy $`(\log X)^{-1/4}\log\log X`$ | [`verify/verify_theorem14_short_interval.py`](verify/verify_theorem14_short_interval.py), [`verify/verify_theorem15_16.py`](verify/verify_theorem15_16.py) |
| **Theorem 16** | Nonnegativity Parseval / AM–GM + Sidon continuum | Sharp exponent jump $`1/2 \to 2/3`$ for $`f \ge \rho`$ ($`(4c^2)^{1/3}(\log n)^{2/3}`$ in $`\mathbb{N}`$, $`(3-o(1))c^{2/3}(\log N)^{2/3}`$ in $`\mathbb{Z}/N\mathbb{Z}`$), below-$`\rho`$ deficit laws, and **complete exact nonnegative dip phase diagram** in $`\mathbb{Z}/N\mathbb{Z}`$: $`\Theta(\alpha^{-2})`$ for $`f \ge (1-\alpha)\rho`$, reaching $`(8+o(1))\sqrt{c\log P}`$ in every prime $`\mathbb{Z}/P\mathbb{Z}`$ and exact $`(1+o(1))\sqrt{c\log N}`$ ($`\Gamma \to 1`$) on Bose–Chowla/Singer moduli | [`verify/verify_theorem15_16.py`](verify/verify_theorem15_16.py), [`verify/verify_theorem16_phase_diagram.py`](verify/verify_theorem16_phase_diagram.py) |
| **Theorem 18** | Exact Poisson Lagrange optimizer + binary $`\ell^1`$ telescoping + Popoviciu / Thm 9 | Sharp lag-$`d`$ autocorrelation bound $`\lvert C_e(d) \rvert/(\Gamma\Sigma^2) \le \sqrt{1 - \Gamma^{-2}}`$, finite-difference uncertainty $`J_d \ge 2(\Gamma - \sqrt{\Gamma^2 - 1}) \ge \Gamma^{-1}`$ (forcing $`\limsup \lvert r_A(n) - r_A(n - d) \rvert = +\infty`$ for every $`d \ge 1`$ under full #66), binary run-length ceiling $`\Gamma \ge \frac{2}{3}\lfloor \delta_d^{-1} \rfloor`$, and drift-invariant global spread $`\ge 2\sqrt{1.0450} > 2.04450 > 2`$ | [`verify/verify_theorem18_uncertainty.py`](verify/verify_theorem18_uncertainty.py) |
| **Theorem 19** | Upper-tail Negative Association + Rolle/Leibniz real-rootedness + Esscher tilt | Rules out **all** block-stratified and block-hypergeometric random sets with unbounded dependence range up to dyadic blocks $`[2^j, 2^{j+1})`$ (incl. $`1`$-per-block sets with $`O(1)`$ counting error and dyadic-block uniform subsets): $`\limsup r_A(n)/\log n \ge c(1 + \min(\frac{\delta^2}{20e}, \frac{\delta}{20\sqrt{ce^3}})) > c`$ a.s. | [`verify/verify_theorem19_stratified.py`](verify/verify_theorem19_stratified.py) |
| **Theorem 20** | Frobenius determinant bound + exact path transfer matrix + tilted Paley–Zygmund | Rules out **all** Hermitian Determinantal Point Processes ($`0 \preceq K \preceq I`$) with infinite-range repulsion (incl. hyperuniform warped sine-kernel & projection DPPs) under $`\sum_{a \le N} p_a^2 = o(\sqrt{N/\log N})`$: $`\mathbb{P}(\lim r_A/\log = c) = 0`$, and exact Erdős–Rényi overshoot $`\limsup r_A(n)/\log n \ge \alpha_+^*(c)\cdot c > c`$ a.s. | [`verify/verify_theorem20_dpp.py`](verify/verify_theorem20_dpp.py) |
| **Theorem 21** | NA of overlapping set indicators + even/odd renewal-bridge conditioning + Esscher tilt | Rules out **both** arbitrary overlapping perturbed deterministic sequences $`\{x_k + \xi_k\}`$ (even with massive multi-cell overlap and zero separation on $`X`$) and **renewal processes** $`a_k = \sum_{j=1}^k G_j`$ with infinite-range global dependence (down to minimal $`1`$-bit gaps $`G_j \in \{g_j, g_j + 1\}`$): $`\mathbb{P}(\lim r_A/\log = c) = 0`$ | [`verify/verify_theorem21_perturbed_renewal.py`](verify/verify_theorem21_perturbed_renewal.py) |
| **Theorem 22** | Integrated Beurling–Selberg $`\widetilde{W}_\pm`$ + disjoint-arc Hölder $`(4/3, 4)`$ + Gauss sums | Cube-power upgrade to **unweighted $`L^2`$ AP equidistribution** up to $`q = o(\log X)`$ ($`o(\eta(X)^{-2})`$ generally), universal residue-class coverage $`\lvert A_X \bmod q \rvert \gg \min(q, \frac{\sqrt{q}}{\eta(X)}, \sqrt{X})`$ for all $`2 \le q \le X`$, and growing-modulus primitive Dirichlet character decay + $`L^2`$ character large sieve | [`verify/verify_theorem22_modular_l2.py`](verify/verify_theorem22_modular_l2.py) |
| **Theorem 23** | $`K`$-block Berbee TV decoupling + tail $`0\text{--}1`$ law + two-regime Esscher IVT / dyadic-bucket tilt | Rules out **all** polynomially/exponentially $`\beta`$-mixing, $`\phi`$-mixing, $`m`$-dependent, finite-order Markov, and 1D finite-range Gibbs / Ising / hard-core random sets (with arbitrary local clustering/repulsion and arbitrary sparse deterministic core of size $`o(\sqrt{M\log M})`$), plus explicit a.s. overshoot $`\limsup r_A/\log \ge \alpha_{\mathrm{mix}}(c,\gamma)\cdot c > c`$ | [`verify/verify_theorem23_mixing_gibbs.py`](verify/verify_theorem23_mixing_gibbs.py) |
| **Theorem 24** | Quadratic antipode identity + CF parity cylinders + Lemma 24.1 + Thm 22 | **Full-measure** macroscopic antipode-free quadratic impossibility ($`K \cap (K+\frac{1}{2}) = \emptyset`$, measure up to $`\frac{1}{2}`$, forcing $`r_A(q_k)=0`$ i.o.; and for **every** irrational $`\gamma`$ + a.e. $`\alpha`$ on $`\gamma a^2 + \alpha a`$), plus **dense-$`G_\delta`$** all-degree ($`d \ge 2`$) polynomial Weyl-sum decay & macroscopic equidistribution (cannot avoid any open arc) | [`verify/verify_theorem24_macro_poly_bohr.py`](verify/verify_theorem24_macro_poly_bohr.py) |

## Running Verifications

All verification scripts require only Python 3 and `numpy`:

```bash
python verify/verify_theorem1_full.py
python verify/verify_paley_sharp.py
python verify/verify_theorem1_2b_sharp.py
python verify/verify_cyclic_l2p2.py
python verify/verify_all_cyclic_and_2c.py
python verify/verify_linear_curvature.py
python verify/verify_theorem6_density1.py
python verify/verify_theorem6_sharp.py
python verify/verify_lemma6_1_sharp.py
python verify/verify_theorem9_sharp.py
python verify/verify_theorem12_chirp.py
python verify/verify_theorem12c_sharp_real.py
python verify/verify_theorem13_quadratic_bohr.py
python verify/verify_theorem14_short_interval.py
python verify/verify_theorem15_16.py
python verify/verify_theorem16_phase_diagram.py
python verify/verify_theorem17_union_bohr.py
python verify/verify_theorem18_uncertainty.py
python verify/verify_theorem19_stratified.py
python verify/verify_theorem20_dpp.py
python verify/verify_theorem21_perturbed_renewal.py
python verify/verify_theorem22_modular_l2.py
python verify/verify_theorem23_mixing_gibbs.py
python verify/verify_theorem24_macro_poly_bohr.py
```

## Directory Layout

- [`results.md`](results.md): Complete line-by-line audited proofs of all 34 theorems, Corollary 11A, Lemmas 1.1/6.1/20.1/20.2/21.1/23.1/24.1, and Propositions 5A–5C.
- [`notes.md`](notes.md): Chronological research log, Four-Filter Vise, dead ends, and diagnostic measurements.
- [`verify/`](verify/): 25 standalone Python verification scripts certifying identities, bounds, and explicit constructions.
- [`experiments/`](experiments/): C++ simulated-annealing / multiscale diagnostics (`diag_zn.cpp`, `opt_zp_prefix.cpp`, `exp_multiscale_diag.cpp`) and exploratory Python scripts (`test_*.py`).
- [`references/`](references/): Parallel-run handoff documents (`HANDOFF_from_parallel_run.md`, `SIR_analysis.md`) referenced and audited in `notes.md` and `results.md`.
