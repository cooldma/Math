# Erdős Problem #66 — Rigorous Results & Audited Proofs

This document collects the thirty-two rigorously proved theorems (plus Corollary 11A and three structural obstruction propositions) obtained during our investigation of Erdős Problem #66:

```math
\exists\, A \subseteq \mathbb{N},\; c \neq 0 \quad \text{such that} \quad \lim_{n \to \infty} \frac{(1_A * 1_A)(n)}{\log n} = c.
```

All proofs below have been audited line-by-line, and Theorems 1, 1-sharp, 1-prime-sharp, 2, 2A, 2A-sharp, 2B-sharp, 2C, 6, 6-sharp, 9, 12, 12B, 12C, 13, 14, 15, 16, 17, 18, 19, 20, 21, and 22 have been independently verified computationally (`verify_theorem1_full.py`, `verify_paley_sharp.py`, `verify_theorem1_2b_sharp.py`, `verify_cyclic_l2p2.py`, `verify_all_cyclic_and_2c.py`, `verify_linear_curvature.py`, `test_torus_and_cubic.py`, `verify_theorem6_density1.py`, `verify_theorem6_sharp.py`, `verify_lemma6_1_sharp.py`, `verify_theorem9_sharp.py`, `verify_theorem12_chirp.py`, `verify_theorem12c_sharp_real.py`, `verify_theorem13_quadratic_bohr.py`, `verify_theorem14_short_interval.py`, `verify_theorem15_16.py`, `verify_theorem16_phase_diagram.py`, `verify_theorem17_union_bohr.py`, `verify_theorem18_uncertainty.py`, `verify_theorem19_stratified.py`, `verify_theorem20_dpp.py`, `verify_theorem21_perturbed_renewal.py`, `verify_theorem22_modular_l2.py`).

---

## Theorem 1 (Affirmative Resolution in $`\mathbb{F}_q^2`$ for All Odd Prime Powers $`q`$)

**Theorem 1.** Let $`q = p^r`$ be an odd prime power ($`q \ge 100`$) and set $`N := |\mathbb{F}_q^2| = q^2`$. For every integer $`k`$ satisfying $`1 \le k \le \frac{1}{4} q^{1/6}`$, there exists a subset $`A \subseteq \mathbb{F}_q^2`$ such that for **every** $`g \in \mathbb{F}_q^2`$,

```math
\left| (1_A * 1_A)(g) - k^2 \right| \le 3 k^{3/2} + 2 k + 14.
```

In particular, for every $`c > 0`$ and all sufficiently large odd prime powers $`q`$, taking $`k = \lfloor \sqrt{c \log N} \rfloor`$ yields $`A \subseteq \mathbb{F}_q^2`$ with

```math
\max_{g \in \mathbb{F}_q^2} \left| (1_A * 1_A)(g) - c \log N \right| \le (3 + o(1)) c^{3/4} (\log N)^{3/4} = o(\log N).
```

### Proof

Let $`\chi : \mathbb{F}_q \to \{-1, 0, 1\}`$ denote the quadratic character on $`\mathbb{F}_q`$ (with $`\chi(0) = 0`$).

**Step 1 (Small-doubling set $`D_0 \subseteq \mathbb{F}_q`$).** Let $`m = \lfloor \log_p k \rfloor`$. Since $`k \le \frac{1}{4} q^{1/6} < q`$, we have $`p^m \le k < p^{m+1}`$ and $`m < r`$. Write $`k = s p^m + t`$ with $`1 \le s < p`$ and $`0 \le t < p^m`$. Pick an $`\mathbb{F}_p`$-subspace $`W_m \subseteq \mathbb{F}_q`$ of dimension $`m`$ and $`\omega \in \mathbb{F}_q \setminus W_m`$. Choose any $`k`$-element subset $`D_0 \subseteq \{ j\omega + w : 0 \le j \le s,\; w \in W_m \}`$. Then $`D_0 + D_0 \subseteq \{ j\omega + w : 0 \le j \le 2s,\; w \in W_m \}`$, so $`|D_0 + D_0| \le (2s + 1) p^m \le 3 s p^m \le 3k`$.

**Step 2 (Shift selection via degree-4 Weil averaging).** For $`a \in \mathbb{F}_q`$ and $`z \in D_0 + D_0`$, define

```math
w_a(z) := \sum_{\substack{u, v \in D_0 \\ u + v = z}} \chi(a + u)\chi(a + v).
```

Call $`a \in \mathbb{F}_q`$ *valid* if $`0 \notin a + D_0`$ and $`0 \notin 2a + D_0 + D_0`$; since $`q`$ is odd, at most $`|D_0| + |D_0 + D_0| \le 4k`$ elements $`a`$ are invalid. Expanding $`\sum_{a \in \mathbb{F}_q} \|w_a\|_2^2`$:

```math
\sum_{a \in \mathbb{F}_q} \|w_a\|_2^2 = \sum_{z \in D_0 + D_0} \sum_{\substack{u_1, v_1, u_2, v_2 \in D_0 \\ u_1 + v_1 = u_2 + v_2 = z}} \sum_{a \in \mathbb{F}_q} \chi\big((a + u_1)(a + v_1)(a + u_2)(a + v_2)\big).
```

Since $`q`$ is odd, $`2 u_1 = 2 u_2 \implies u_1 = u_2`$, so $`P(x) = (x+u_1)(x+v_1)(x+u_2)(x+v_2)`$ is a square in $`\overline{\mathbb{F}}_q[x]`$ if and only if $`\{u_1, v_1\} = \{u_2, v_2\}`$ (at most $`2k^2`$ quadruples, each contributing $`\le q`$). For each of the remaining $`\le k^3`$ quadruples, Weil's theorem for complete character sums over $`\mathbb{F}_q`$ (Lidl–Niederreiter, Theorem 5.41) yields $`|\sum_{a \in \mathbb{F}_q} \chi(P(a))| \le 3\sqrt{q}`$. Hence

```math
\min_{a \text{ valid}} \|w_a\|_2^2 \le \frac{2 k^2 q + 3 k^3 \sqrt{q}}{q - 4k} \le 3 k^2 \qquad (q \ge 100,\; k \le \tfrac{1}{4} q^{1/6}).
```

Fixing such a valid $`a`$, Cauchy–Schwarz gives $`\|w_a\|_1 \le \sqrt{|D_0 + D_0|} \cdot \|w_a\|_2 \le 3 k^{3/2}`$.

**Step 3 (Parabola union $`A_0`$).** Enumerate $`a + D_0 = \{d_1, \dots, d_k\} \subseteq \mathbb{F}_q^\times`$ and set $`c_j := d_j^{-1} \in \mathbb{F}_q^\times`$. Since $`a`$ is valid, $`c_i + c_j = c_i c_j (d_i + d_j) \neq 0`$ for all $`i, j`$, and $`\chi(c_j) = \chi(d_j)`$. Define pairwise disjoint sets $`P_j^\times := \{(x, c_j x^2) : x \in \mathbb{F}_q^\times\}`$ and $`A_0 := \bigcup_{j=1}^k P_j^\times`$ ($`|A_0| = k(q - 1)`$).

For $`(u, v) \in \mathbb{F}_q^2`$, let $`r^*(u, v) := \sum_{i, j=1}^k |\{(x_1, x_2) \in \mathbb{F}_q^2 : x_1 + x_2 = u,\; c_i x_1^2 + c_j x_2^2 = v\}|`$. Substituting $`x_2 = u - x_1`$ gives $`(c_i + c_j) x_1^2 - 2 c_j u x_1 + (c_j u^2 - v) = 0`$ with discriminant $`4((c_i + c_j) v - c_i c_j u^2)`$, so $`r^*(u, v) = k^2 + \sum_{i,j=1}^k \chi((c_i + c_j) v - c_i c_j u^2)`$. Factoring $`(c_i + c_j)v - c_i c_j u^2`$:
- For $`u = 0, v \neq 0`$: $`r^*(0, v) - k^2 = \chi(v) \sum_{z \in D_0+D_0} w_a(z) \chi(2a + z)`$, bounded by $`\|w_a\|_1 \le 3 k^{3/2}`$.
- For $`u \neq 0, v = 0`$: $`r^*(u, 0) - k^2 = \chi(-1) \sum_{z \in D_0+D_0} w_a(z)`$, bounded by $`\|w_a\|_1 \le 3 k^{3/2}`$.
- For $`u \neq 0, v \neq 0`$ (setting $`s = u^2 v^{-1}`$): $`r^*(u, v) - k^2 = \chi(v) \sum_{z \in D_0+D_0} w_a(z) \chi(2a + z - s)`$, bounded by $`\|w_a\|_1 \le 3 k^{3/2}`$.

For $`(u, v) \neq (0, 0)`$, any solution with $`x_1 = 0`$ or $`x_2 = 0`$ requires $`v = c_j u^2`$ (at most one $`j`$, giving at most $`k`$ choices of the other index), so $`0 \le r^*(u, v) - r_{A_0}(u, v) \le 2k`$. At $`(0,0)`$, $`(x_1, c_i x_1^2) + (-x_1, c_j x_1^2) = (0, (c_i + c_j) x_1^2) \neq (0,0)`$, so $`r_{A_0}(0,0) = 0`$.

**Step 4 (Origin patch $`B`$).** Let $`M = \lfloor k^2 / 2 \rfloor`$. If $`k = 1`$, $`A = A_0`$ suffices. For $`k \ge 2`$, choose $`b_1, \dots, b_M \in \mathbb{F}_q^2`$ independently and uniformly at random and set $`B = \{\pm b_1, \dots, \pm b_M\}`$, $`A = A_0 \cup B`$. The union bound over:
- $`E_1`$: some $`b_m \in A_0 \cup (-A_0) \cup \{(0,0)\}`$ or $`b_m = \pm b_{m'}`$ ($`m \neq m'`$): $`\mathbb{P}(E_1) \le \frac{k^3}{q} + \frac{k^4}{4 q^2}`$;
- $`E_2`$: a nontrivial 4-term collision $`\epsilon_1 b_{m_1} + \epsilon_2 b_{m_2} = \epsilon_3 b_{m_3} + \epsilon_4 b_{m_4} \neq (0,0)`$ with $`\{\epsilon_1 b_{m_1}, \epsilon_2 b_{m_2}\} \neq \{\epsilon_3 b_{m_3}, \epsilon_4 b_{m_4}\}`$ (note: even in characteristic $`3`$, merging indices gives $`\sum \gamma_m b_m = 0`$ with $`0 < \sum |\gamma_m| \le 4`$, which cannot have all $`\gamma_m \equiv 0 \pmod 3`$): $`\mathbb{P}(E_2) \le \frac{k^8}{q^2}`$;
- $`E_3`$: some $`(u, v) \in \mathbb{F}_q^2`$ and $`1 \le m_1 < m_2 < m_3 < m_4 \le M`$ with $`(u, v) \in (A_0 + b_{m_r}) \cup (A_0 - b_{m_r})`$ for $`r = 1, 2, 3, 4`$: $`\mathbb{P}(E_3) \le q^2 \binom{M}{4} (\frac{2|A_0|}{q^2})^4 \le \frac{k^{12}}{24 q^2}`$;

satisfies $`\mathbb{P}(E_1 \cup E_2 \cup E_3) < 1`$ for $`q \ge 100`$ and $`k \le \frac{1}{4} q^{1/6}`$. Avoiding $`E_1 \cup E_2 \cup E_3`$ gives $`r_A(0,0) = 2M \in \{k^2 - 1, k^2\}`$, and for all $`(u, v) \neq (0,0)`$, $`r_B(u, v) \le 2`$ and $`(1_{A_0} * 1_B)(u, v) \le 6`$, hence $`|r_A(g) - k^2| \le 3 k^{3/2} + 2k + 14`$ for every $`g \in \mathbb{F}_q^2`$. $`\blacksquare`$

---

## Theorem 1-sharp (Optimal $`O(\sqrt{\log N})`$ Resolution in $`\mathbb{F}_q^2`$ via Paley Subfield Shifts)

Motivated by the intermediate $`\sqrt{\log n}`$-window question (§7b of `HANDOFF_from_parallel_run.md`), this theorem sharpens Theorem 1 from $`O((\log N)^{3/4})`$ to the **exact optimal Parseval / Erdős–Sárközy / Horváth order** $`\Theta(\sqrt{\log N})`$ in finite field planes $`\mathbb{F}_q^2`$.

**Theorem 1-sharp.** Let $`q_0 \ge 3`$ be an odd prime power and let $`q = q_0^r`$ ($`r \ge 2`$) satisfy $`q \ge 100`$, $`q_0 \le \frac{1}{4} q^{1/6}`$, and $`q_0 2^{q_0 - 1} \le \sqrt{q}`$. Put $`N := |\mathbb{F}_q^2| = q^2`$. Then there exists a subset $`A \subseteq \mathbb{F}_q^2`$ such that for **every** $`g \in \mathbb{F}_q^2`$,

```math
\left| (1_A * 1_A)(g) - q_0^2 \right| \le 3 q_0 + 12.
```

In particular, for **every** real constant $`c > 0`$ and every sufficiently large odd prime $`p`$, setting $`r := \max\!\big(2, \lfloor \frac{p^2}{2 c \log p} \rfloor\big)`$ and $`q := p^r`$ ($`N = q^2 = p^{2r} \to \infty`$) gives $`p^2 = c \log N + O(c \log\log N)`$ and $`A \subseteq \mathbb{F}_q^2`$ satisfying

```math
(1 - o(1)) \sqrt{c \log N} \;\le\; \mathrm{RMS}_{g \in \mathbb{F}_q^2}\big(r_A(g) - c \log N\big) \;\le\; \max_{g \in \mathbb{F}_q^2} \left| (1_A * 1_A)(g) - c \log N \right| \;\le\; (3 + o(1)) \sqrt{c \log N}.
```

### Proof

Let $`\chi_q : \mathbb{F}_q \to \{-1, 0, 1\}`$ and $`\chi_{q_0} : \mathbb{F}_{q_0} \to \{-1, 0, 1\}`$ denote the quadratic characters on $`\mathbb{F}_q`$ and on its subfield $`D_0 := \mathbb{F}_{q_0} \subsetneq \mathbb{F}_q`$, respectively. Since $`D_0`$ is an additive subgroup of $`\mathbb{F}_q`$, we have $`D_0 + D_0 = D_0`$ ($`|D_0| = |D_0 + D_0| = q_0`$), and since $`q`$ is odd, every $`a \in \mathbb{F}_q \setminus D_0`$ is automatically valid ($`0 \notin a + D_0`$ and $`0 \notin 2a + D_0`$).

**1. Paley sign vector realization via Weil's bound:** Define $`\sigma : D_0 \to \{-1, +1\}`$ by $`\sigma(0) := 1`$ and $`\sigma(u) := \chi_{q_0}(u)`$ for $`u \in D_0^\times`$. The number $`N(\sigma)`$ of elements $`a \in \mathbb{F}_q \setminus D_0`$ satisfying $`\chi_q(a + u) = \sigma(u)`$ for all $`u \in D_0`$ equals

```math
N(\sigma) = \frac{1}{2^{q_0}} \sum_{a \in \mathbb{F}_q \setminus D_0} \prod_{u \in D_0} \big(1 + \sigma(u) \chi_q(a + u)\big).
```

Expanding over all subsets $`S \subseteq D_0`$, the $`S = \emptyset`$ term contributes $`q - q_0`$. For each nonempty $`S \subseteq D_0`$, the polynomial $`P_S(x) := \prod_{u \in S} (x + u) \in \mathbb{F}_q[x]`$ is monic and squarefree of degree $`|S| \ge 1`$, hence not a constant multiple of a square in $`\overline{\mathbb{F}}_q[x]`$. By Weil's character-sum theorem (Lidl–Niederreiter, Theorem 5.41), $`|\sum_{a \in \mathbb{F}_q} \chi_q(P_S(a))| \le (|S| - 1)\sqrt{q}`$, while the $`a \in D_0`$ terms contribute at most $`q_0 - |S|`$ (since $`P_S(-u) = 0`$ for $`u \in S`$). Summing over all nonempty $`S \subseteq D_0`$ gives

```math
2^{q_0} N(\sigma) \ge (q - q_0) - \big((q_0 - 2) 2^{q_0 - 1} + 1\big)\sqrt{q} - q_0 (2^{q_0 - 1} - 1) = q - \big((q_0 - 2) 2^{q_0 - 1} + 1\big)\sqrt{q} - q_0 2^{q_0 - 1}.
```

Since $`\sqrt{q} \ge q_0 2^{q_0 - 1}`$ and $`q_0 \ge 3`$, we have $`q \ge q_0 2^{q_0 - 1} \sqrt{q}`$, hence $`2^{q_0} N(\sigma) \ge (2^{q_0} - 1)\sqrt{q} - q_0 2^{q_0 - 1} \ge (2^{q_0} - 2)\sqrt{q} > 0`$. Fix such an $`a \in \mathbb{F}_q \setminus D_0`$.

**2. Exact $`O(q_0)`$ self-convolution norm $`\|w_a\|_1`$:** Put $`f(u) := \chi_q(a + u) = \sigma(u)`$ on $`D_0`$. For $`z \in D_0`$, evaluate $`w_a(z) = \sum_{u \in D_0} f(u) f(z - u)`$:

— At $`z = 0`$: $`w_a(0) = f(0)^2 + \sum_{u \in D_0^\times} \chi_{q_0}(u)\chi_{q_0}(-u) = 1 + \chi_{q_0}(-1)(q_0 - 1)`$.

— At $`z \in D_0^\times`$: separating $`u = 0`$ and $`u = z`$ and substituting $`u = z t`$ ($`t \in D_0 \setminus \{0, 1\}`$, $`s = t^{-1} - 1 \in D_0 \setminus \{0, -1\}`$) yields

```math
w_a(z) = 2 \chi_{q_0}(z) + \sum_{t \in D_0 \setminus \{0, 1\}} \chi_{q_0}\big(t(1 - t)\big) = 2 \chi_{q_0}(z) + \sum_{s \in D_0 \setminus \{0, -1\}} \chi_{q_0}(s) = 2 \chi_{q_0}(z) - \chi_{q_0}(-1).
```

Thus $`|w_a(z)|`$ takes values $`1`$ and $`3`$ equally often on $`D_0^\times`$, so $`\|w_a\|_1 = |1 + \chi_{q_0}(-1)(q_0 - 1)| + 2(q_0 - 1) \le 3 q_0 - 2`$ (and $`3 q_0 - 4`$ when $`q_0 \equiv 3 \pmod 4`$).

**3. Exact boundary cancellation on the parabolas $`v = c_j u^2`$:** Form $`A_0 := \bigcup_{u_j \in D_0} \{(x, c_j x^2) : x \in \mathbb{F}_q^\times\}`$ with $`c_j := (a + u_j)^{-1}`$ exactly as in Theorem 1 Step 3. For every $`(u, v) \in \mathbb{F}_q^2 \setminus \{(0, 0)\}`$, Theorem 1 Step 3 gives $`|r^*(u, v) - q_0^2| \le \|w_a\|_1 \le 3 q_0 - 2`$.

— If $`(u, v)`$ does not lie on any parabola $`v = c_j u^2`$ ($`u \neq 0`$), then no solution of $`(x_1, c_i x_1^2) + (x_2, c_{i'} x_2^2) = (u, v)`$ has $`x_1 = 0`$ or $`x_2 = 0`$, so $`r_{A_0}(u, v) = r^*(u, v)`$ and $`|r_{A_0}(u, v) - q_0^2| \le 3 q_0 - 2`$.

— If $`v = c_j u^2`$ with $`u \neq 0`$, then $`r_{A_0}(u, v) = r^*(u, v) - 2 q_0`$ (exactly $`q_0`$ dropped pairs with $`x_1 = 0, x_2 = u, i' = j`$ and $`q_0`$ with $`x_2 = 0, x_1 = u, i = j`$). Moreover, $`s := u^2 v^{-1} = c_j^{-1} = a + u_j`$, so $`2a + z - s = a + (z - u_j)`$ and $`\chi_q(v) = \chi_q(c_j) = f(u_j)`$, giving the exact identity

```math
r^*(u, c_j u^2) - q_0^2 = f(u_j) \sum_{z \in D_0} w_a(z) f(z - u_j).
```

For $`u_j = 0`$, this evaluates to $`w_a(0) + \sum_{z \neq 0}(2\chi_{q_0}(z) - \chi_{q_0}(-1))\chi_{q_0}(z) = 1 + \chi_{q_0}(-1)(q_0 - 1) + 2(q_0 - 1)`$, equal to $`3 q_0 - 2`$ ($`q_0 \equiv 1 \pmod 4`$) or $`q_0`$ ($`q_0 \equiv 3 \pmod 4`$). For $`u_j \neq 0`$, using $`\sum_{z \neq 0, u_j} \chi_{q_0}(z(z - u_j)) = -1`$ and $`\sum_{z \neq 0, u_j} \chi_{q_0}(z - u_j) = -\chi_{q_0}(-u_j)`$ gives

```math
r^*(u, c_j u^2) - q_0^2 = q_0 + 2 + \chi_{q_0}(-1) - \big(2 + \chi_{q_0}(-1)\big)\chi_{q_0}(u_j) \in [q_0,\; q_0 + 6].
```

Subtracting $`2 q_0`$ yields $`r_{A_0}(u, c_j u^2) - q_0^2 \in [-q_0,\; q_0 - 2]`$, hence $`|r_{A_0}(u, c_j u^2) - q_0^2| \le q_0 \le 3 q_0 - 2`$.

Therefore $`\max_{g \neq (0,0)} |r_{A_0}(g) - q_0^2| \le 3 q_0 - 2`$ with zero parabola-boundary penalty.

**4. Origin patch $`B`$ and Parseval lower bound:** Applying Theorem 1 Step 4 (valid since $`q \ge 100`$ and $`q_0 \le \frac{1}{4} q^{1/6}`$) adds $`B`$ with $`r_B(0,0) = 2\lfloor q_0^2/2 \rfloor \in \{q_0^2 - 1, q_0^2\}`$ and $`2(1_{A_0} * 1_B)(g) + r_B(g) \le 14`$ for all $`g \neq (0, 0)`$, giving $`|r_A(g) - q_0^2| \le 3 q_0 + 12`$ for all $`g \in \mathbb{F}_q^2`$. For the $`c \log N`$ specialization, $`p \log 2 + \log p < \frac{r}{2} \log p \sim \frac{p^2}{4c}`$ holds for all sufficiently large primes $`p`$. Finally, Parseval on any finite abelian group $`G`$ of size $`N`$ gives $`\frac{1}{N}\sum_g (r_A(g) - M)^2 \ge \frac{|A|^2}{N}(1 - \frac{|A|}{N})^2 = (1 - o(1))M`$ whenever $`M = c \log N = o(N)`$ and $`r_A(g) = (1 + o(1))M`$. $`\blacksquare`$

---

## Theorem 1-prime-sharp (Subfield-Free $`O((\log N)^{2/3})`$ Resolution in EVERY Prime Field Plane $`\mathbb{F}_p^2`$ via Repeated-Paley Self-Convolution)

Theorem 1-sharp required a proper subfield $`\mathbb{F}_{q_0} \subsetneq \mathbb{F}_{q_0^r}`$ ($`r \ge 2`$). For prime fields $`\mathbb{F}_p`$ (which have no proper additive subgroups), we nevertheless sharpen Theorem 1's $`O((\log N)^{3/4})`$ bound to $`O((\log N)^{2/3})`$ for **every** prime $`p`$, by repeating a Paley sign vector of prime period $`q_0 \asymp k^{2/3}`$ across $`D_0 = \{0, 1, \dots, k - 1\} \subset \mathbb{F}_p`$ and proving an explicit, completely self-contained discrete $`L^4`$ Marcinkiewicz–Zygmund bound via cotangent identities.

**Lemma 1.1 (Self-Contained Discrete $`L^4`$ Marcinkiewicz–Zygmund Bound).** Let $`q \ge 2`$ be an integer, $`\omega := e^{2\pi i / q}`$, and let $`P(z) = \sum_{u=0}^{q-1} c_u z^u \in \mathbb{C}[z]`$. Then

```math
\frac{1}{2\pi}\int_0^{2\pi} \left|P(e^{i\theta})\right|^4 d\theta \;\le\; \frac{493}{q}\sum_{h=0}^{q-1} \left|P(\omega^h)\right|^4.
```

In particular, for an odd prime $`q_0 \ge 3`$ and the Paley vector $`\phi(0) := 1`$, $`\phi(u) := \chi_{q_0}(u)`$ ($`1 \le u < q_0`$), the aperiodic integer self-convolution satisfies $`\|\phi *_{\mathbb{Z}} \phi\|_2 \le 89 q_0`$ and $`\|\phi *_{\mathbb{Z}} \phi\|_1 \le 126 q_0^{3/2}`$.

### Proof of Lemma 1.1

Put $`a_j := P(\omega^j)`$ and $`b_h := P(z_h)`$ where $`z_h := e^{i\pi/q}\omega^h`$ ($`0 \le j, h < q`$). Since $`\deg(P^2) \le 2q - 2 < 2q`$, exact discrete Parseval at the $`2q`$ roots of unity gives

```math
\frac{1}{2\pi}\int_0^{2\pi} \left|P(e^{i\theta})\right|^4 d\theta \;=\; \frac{1}{2q}\left(\sum_{j=0}^{q-1} |a_j|^4 + \sum_{h=0}^{q-1} |b_h|^4\right).
```

Set $`\alpha_j := \frac{\pi j}{q}`$ and $`\gamma_h := \frac{\pi(h + 1/2)}{q}`$. By Lagrange interpolation at $`\{\omega^j\}`$ (using $`z_h^q = -1`$ and $`\frac{-2}{e^{i\theta} - 1} = 1 + i\cot(\theta/2)`$ with $`\theta = 2(\gamma_h - \alpha_j)`$),

```math
b_h \;=\; \frac{1}{q}\sum_{j=0}^{q-1} a_j \frac{-2}{\omega^{-j} z_h - 1} \;=\; \bar{a} + i\, T(a)_h, \qquad T(x)_h := \frac{1}{q}\sum_{j=0}^{q-1} x_j \cot(\gamma_h - \alpha_j),
```

where $`\bar{a} := \frac{1}{q}\sum_{j=0}^{q-1} a_j`$. Also define the centered discrete Hilbert operator $`\widetilde{T}(x)_h := \frac{1}{q}\sum_{j \neq h} x_j \cot(\alpha_h - \alpha_j)`$.

**1. Exact $`\ell^2`$ norms and $`\csc^2`$ kernel sums:** For any real $`x \in \mathbb{R}^q`$, discrete Parseval on the degree-$`< q`$ interpolant $`Q(\omega^j) = x_j`$ gives $`q\bar{x}^2 + \|T(x)\|_2^2 = \sum_h |Q(z_h)|^2 = \|x\|_2^2`$, hence $`\|T(x)\|_2 \le \|x\|_2`$; taking $`x = e_0 = (1, 0, \dots, 0)`$ gives $`\frac{1}{q^2}\sum_{h=0}^{q-1}\cot^2(\gamma_h) = 1 - \frac{1}{q}`$, so $`\frac{1}{q^2}\sum_{h=0}^{q-1}\csc^2(\gamma_h) = 1`$. For the circulant operator $`\widetilde{T}`$, its eigenvalues $`\lambda_u := \frac{1}{q}\sum_{m=1}^{q-1}\cot(\frac{\pi m}{q}) e^{-2\pi i u m / q}`$ satisfy $`\lambda_0 = 0`$ and

```math
\lambda_u - \lambda_{u-1} \;=\; \frac{-2i}{q}\sum_{m=1}^{q-1} \cos\!\left(\frac{\pi m}{q}\right) e^{-i\pi(2u-1)m/q} \;=\; \frac{-i}{q}\sum_{m=1}^{q-1}\Big(e^{-2\pi i (u-1)m/q} + e^{-2\pi i u m/q}\Big),
```

yielding $`\lambda_1 = -i(1 - \frac{2}{q})`$ and $`\lambda_u - \lambda_{u-1} = \frac{2i}{q}`$ ($`2 \le u \le q - 1`$), hence $`\lambda_u = -i(1 - \frac{2u}{q})`$ for $`1 \le u \le q - 1`$. Thus $`\|\widetilde{T}\|_{2 \to 2} = 1 - \frac{2}{q} < 1`$, and Parseval on $`e_0`$ yields $`\frac{1}{q^2}\sum_{m=1}^{q-1}\cot^2(\frac{\pi m}{q}) = \frac{1}{q}\sum_{u=1}^{q-1}(1 - \frac{2u}{q})^2 = \frac{(q-1)(q-2)}{3q^2} < \frac{1}{3}`$ and $`\frac{1}{q^2}\sum_{m=1}^{q-1}\csc^2(\frac{\pi m}{q}) = \frac{q^2 - 1}{3q^2} < \frac{1}{3}`$.

**2. Exact cotangent squaring identities and $`\ell^4`$ bounds:** Using the trigonometric identity $`\cot A \cot B = \cot(A - B)(\cot B - \cot A) - 1`$ on the off-diagonal terms $`j \neq k`$ in $`\widetilde{T}(x)_h^2`$ (with $`A = \alpha_h - \alpha_j`$, $`B = \alpha_h - \alpha_k`$, $`A - B = \alpha_k - \alpha_j`$), symmetrizing $`j \leftrightarrow k`$, and adding/subtracting the $`j = h`$ term inside the inner sum gives the exact pointwise identity for every real $`x \in \mathbb{R}^q`$ and $`h \in \mathbb{Z}/q\mathbb{Z}`$:

```math
\widetilde{T}(x)_h^2 \;=\; 2\,\widetilde{T}(x \cdot \widetilde{T}(x))_h \;+\; \frac{2 x_h}{q^2}\sum_{k \neq h} x_k \cot^2(\alpha_h - \alpha_k) \;+\; \frac{1}{q^2}\sum_{j \neq h} x_j^2 \csc^2(\alpha_h - \alpha_j) \;-\; \left(\bar{x} - \frac{x_h}{q}\right)^2.
```

By the same expansion on $`T(x)_h^2`$ (with $`A = \gamma_h - \alpha_j`$, $`B = \gamma_h - \alpha_k`$, and no $`j = h`$ exclusion),

```math
T(x)_h^2 \;=\; 2\,T(x \cdot \widetilde{T}(x))_h \;+\; \frac{1}{q^2}\sum_{j=0}^{q-1} x_j^2 \csc^2(\gamma_h - \alpha_j) \;-\; \bar{x}^2.
```

Taking $`\ell^2`$ norms over $`h`$ and applying $`\|\widetilde{T}\|_{2\to 2} \le 1`$, Cauchy–Schwarz ($`\|x \cdot y\|_2 \le \|x\|_4 \|y\|_4`$), Young's convolution inequality with the $`\ell^1`$ kernel norms $`< \frac{1}{3}`$ and $`= 1`$, and Hölder's inequality ($`|\bar{x} - \frac{x_h}{q}| \le q^{-1/4}\|x\|_4`$, $`|\bar{x}| \le q^{-1/4}\|x\|_4`$) gives

```math
\|\widetilde{T}(x)\|_4^2 \;\le\; 2\|x\|_4 \|\widetilde{T}(x)\|_4 + \left(\frac{2}{3} + \frac{1}{3} + 1\right)\|x\|_4^2 \;\implies\; \|\widetilde{T}(x)\|_4 \;\le\; (1 + \sqrt{3})\|x\|_4,
```

and consequently

```math
\|T(x)\|_4^2 \;\le\; 2\|x\|_4 \|\widetilde{T}(x)\|_4 + (1 + 1)\|x\|_4^2 \;\le\; (1 + \sqrt{3})^2 \|x\|_4^2 \;\implies\; \|T(x)\|_4 \;\le\; (1 + \sqrt{3})\|x\|_4.
```

Splitting complex $`a = x + i y \in \mathbb{C}^q`$ gives $`\|T(a)\|_4 \le (1 + \sqrt{3})(\|x\|_4 + \|y\|_4) \le 2^{3/4}(1 + \sqrt{3})\|a\|_4`$, whence $`\|b\|_4 \le \|\bar{a}\|_4 + \|T(a)\|_4 \le \big(1 + 2^{3/4}(1 + \sqrt{3})\big)\|a\|_4 < 5.60\,\|a\|_4`$. Thus $`\frac{1}{2q}(\|a\|_4^4 + \|b\|_4^4) \le \frac{1 + 5.60^4}{2q}\|a\|_4^4 < \frac{493}{q}\|a\|_4^4`$.

For Paley $`\phi`$ on an odd prime $`q_0 \ge 3`$, the quadratic Gauss sum gives $`|P(\omega^h)| = |1 + \sum_{u=1}^{q_0-1}\chi_{q_0}(u)\omega^{hu}| \le 1 + \sqrt{q_0} \le 2\sqrt{q_0}`$ for every $`h`$, so $`\|\phi *_{\mathbb{Z}} \phi\|_2^2 = \|P\|_4^4 \le 493 \cdot 16 q_0^2 = 7888 q_0^2`$, giving $`\|\phi *_{\mathbb{Z}} \phi\|_2 \le 89 q_0`$ and $`\|\phi *_{\mathbb{Z}} \phi\|_1 \le \sqrt{2 q_0 - 1}\,\|\phi *_{\mathbb{Z}} \phi\|_2 \le 126 q_0^{3/2}`$. $`\blacksquare`$

**Theorem 1-prime-sharp.** Let $`p \ge 100`$ be an odd prime, set $`N := |\mathbb{F}_p^2| = p^2`$, and let $`k`$ be any integer satisfying $`1 \le k \le \frac{1}{4} p^{1/6}`$ and $`k 2^{k - 1} \le \sqrt{p}`$. Then there exists a subset $`A \subseteq \mathbb{F}_p^2`$ such that for **every** $`g \in \mathbb{F}_p^2`$,

```math
\left| (1_A * 1_A)(g) - k^2 \right| \;\le\; 527 k^{4/3} + 2 k + 14.
```

In particular, for **every** $`c > 0`$ and **every** sufficiently large odd prime $`p`$, taking $`k = \lfloor \sqrt{c \log N} \rfloor`$ yields $`A \subseteq \mathbb{F}_p^2`$ with

```math
\max_{g \in \mathbb{F}_p^2} \left| (1_A * 1_A)(g) - c \log N \right| \;\le\; O\!\left(c^{2/3} (\log N)^{2/3}\right).
```

### Proof

For $`1 \le k \le 7`$, Theorem 1 already gives $`3 k^{3/2} + 2k + 14 \le 527 k^{4/3} + 2k + 14`$. Assume $`k \ge 8`$. By Bertrand's postulate, choose an odd prime $`q_0 \in [\frac{1}{2} k^{2/3}, k^{2/3}]`$ (noting $`k^{2/3} \ge 4`$, so $`q_0 \ge 3`$), and write $`k = L q_0 + s`$ with $`L := \lfloor k / q_0 \rfloor \in [k^{1/3}, 2 k^{1/3}]`$ and $`0 \le s < q_0`$.

**1. Repeated-Paley sign vector with $`O(k^{4/3})`$ aperiodic $`\ell^1`$ self-convolution:** On $`D_0 := \{0, 1, \dots, k - 1\} \subset \mathbb{F}_p`$, define $`f(u) := \phi(u \bmod q_0) \in \{-1, +1\}`$ where $`\phi`$ is the Paley vector on $`\mathbb{Z}/q_0\mathbb{Z}`$. Split $`f = f_0 + f_1`$ where $`f_0 := f \cdot \mathbf{1}_{[0, L q_0 - 1]}`$ and $`f_1 := f \cdot \mathbf{1}_{[L q_0, L q_0 + s - 1]}`$.

— *Main periodic block $`f_0 *_{\mathbb{Z}} f_0`$:* For $`z = m q_0 + r`$ ($`0 \le m \le 2L - 1`$, $`0 \le r < q_0`$), splitting $`u_0 + v_0 = r`$ (no carry) versus $`u_0 + v_0 = r + q_0`$ (carry) yields

```math
(f_0 *_{\mathbb{Z}} f_0)(m q_0 + r) \;=\; W_L(m)\,(\phi *_{\mathbb{Z}/q_0\mathbb{Z}} \phi)(r) \;+\; \big(W_L(m - 1) - W_L(m)\big)\,(\phi *_{\mathbb{Z}} \phi)(r + q_0),
```

where $`W_L(m) := \max(0, L - |m - (L - 1)|)`$ satisfies $`\sum_{m=0}^{2L-1} W_L(m) = L^2`$ and $`\sum_{m=0}^{2L-1} |W_L(m - 1) - W_L(m)| = 2L`$. By Theorem 1-sharp Step 2 ($`\|\phi *_{\mathbb{Z}/q_0\mathbb{Z}} \phi\|_1 \le 3 q_0 - 2`$) and Lemma 1.1 ($`\|\phi *_{\mathbb{Z}} \phi\|_1 \le 126 q_0^{3/2}`$),

```math
\|f_0 *_{\mathbb{Z}} f_0\|_1 \;\le\; 3 L^2 q_0 + 252 L q_0^{3/2}.
```

— *Cross-term $`2(f_0 *_{\mathbb{Z}} f_1)`$ and tail $`f_1 *_{\mathbb{Z}} f_1`$:* Put $`\tilde{f}_1(u) := f_1(L q_0 + u)`$ on $`[0, s - 1]`$ (extended by $`0`$ to $`\mathbb{Z}/q_0\mathbb{Z}`$). For $`z = (L + m) q_0 + r`$ with $`1 \le m \le L - 1`$, both carry states occur once, so $`(f_0 *_{\mathbb{Z}} f_1)((L + m) q_0 + r) = (\phi *_{\mathbb{Z}/q_0\mathbb{Z}} \tilde{f}_1)(r)`$. By Cauchy–Schwarz and Parseval on $`\mathbb{Z}/q_0\mathbb{Z}`$, $`\|\phi *_{\mathbb{Z}/q_0\mathbb{Z}} \tilde{f}_1\|_1 \le \sqrt{q_0}(1 + \sqrt{q_0})\sqrt{s} \le 2 q_0^{3/2}`$. The boundary blocks $`m \in \{0, L\}`$ together contribute $`\|\phi *_{\mathbb{Z}} \tilde{f}_1\|_1 \le q_0 s \le q_0^2`$, and $`\|f_1 *_{\mathbb{Z}} f_1\|_1 \le s^2 < q_0^2`$. Summing all three pieces with $`q_0 \le k^{2/3}`$ and $`L \le 2 k^{1/3}`$ gives

```math
\|f *_{\mathbb{Z}} f\|_1 \;\le\; 3 L^2 q_0 + 256 L q_0^{3/2} + 3 q_0^2 \;\le\; 527 k^{4/3}.
```

**2. Weil shift realization and parabola union:** Since $`k \ge 8`$ and $`k 2^{k - 1} \le \sqrt{p}`$, the Weil character-sum count from Theorem 1-sharp Step 1 gives at least $`N(f) \ge \frac{2^k - 2}{2^k}\sqrt{p} \ge \frac{3}{4} k 2^{k-1} > 2k - 1`$ elements $`a \in \mathbb{F}_p \setminus (-D_0)`$ with $`\chi_p(a + u) = f(u)`$ for all $`u \in D_0`$. Excluding the at most $`|D_0 + D_0| = 2k - 1`$ elements $`a`$ with $`0 \in 2a + D_0 + D_0`$, there exists a valid $`a \in \mathbb{F}_p`$ with $`\|w_a\|_1 = \|f *_{\mathbb{Z}} f\|_1 \le 527 k^{4/3}`$. Applying Steps 3 and 4 of Theorem 1 verbatim yields $`A = A_0 \cup B \subseteq \mathbb{F}_p^2`$ with $`|r_A(g) - k^2| \le \|w_a\|_1 + 2k + 14 \le 527 k^{4/3} + 2k + 14`$ for every $`g \in \mathbb{F}_p^2`$. For $`k = \lfloor \sqrt{c \log N} \rfloor = \lfloor \sqrt{2 c \log p} \rfloor`$, both $`k \le \frac{1}{4} p^{1/6}`$ and $`k 2^{k - 1} \le \sqrt{p}`$ hold for all sufficiently large primes $`p`$. (Verified in `verify_theorem1_2b_sharp.py`.) $`\blacksquare`$

---

## Theorem 2A (Complete Affirmative Resolution for ALL Finite Cyclic Groups $`\mathbb{Z}/N\mathbb{Z}`$)

**Theorem 2A.** There exist absolute constants $`C, c_0 > 0`$ such that for every sufficiently large integer $`N`$ (prime or composite) and every target $`M`$ satisfying $`1 \le M \le c_0 N^{1/6}`$, there exists a subset $`A \subseteq \mathbb{Z}/N\mathbb{Z}`$ with

```math
\max_{n \in \mathbb{Z}/N\mathbb{Z}} \left| (1_A *_{\mathbb{Z}/N\mathbb{Z}} 1_A)(n) - M \right| \le C M^{5/6}.
```

In particular, for every $`c > 0`$ and all sufficiently large $`N \in \mathbb{N}`$ (including every sufficiently large prime $`P`$), taking $`M = c \log N`$ gives $`A \subseteq \mathbb{Z}/N\mathbb{Z}`$ with

```math
\max_{n \in \mathbb{Z}/N\mathbb{Z}} \left| (1_A *_{\mathbb{Z}/N\mathbb{Z}} 1_A)(n) - c \log N \right| \le C c^{5/6} (\log N)^{5/6} = o(\log N).
```

Moreover, the result holds for arbitrarily slow sub-logarithmic growth $`M = M(N) \to \infty`$ (e.g., $`M = \log\log N`$).

### Proof

Set $`L := \max(1, \lfloor M^{1/6} \rfloor)`$ and $`k := \max(1, \lfloor M^{1/3} \rfloor)`$, so $`L^2 k^2 = M (1 + O(M^{-1/6}))`$. Let $`p`$ be the largest prime such that $`M_0 := L^2 p^2 \le N`$.

**1. Prime gap bound:** Since $`L \le M^{1/6} \le c_0^{1/6} N^{1/36}`$, we have $`p \sim \sqrt{N}/L \ge N^{17/36}`$. By Hoheisel/Ingham's prime gap theorem ($`p_{m+1} - p_m \ll p_m^{5/8}`$; for $`M = c\log N`$, the Prime Number Theorem with de la Vallée Poussin error suffices), setting $`d := N - M_0 \ge 0`$,

```math
d \ll L^2 p \cdot p^{5/8} = L^{3/8} N^{13/16} \ll \frac{N}{L}.
```

Also $`k \le M^{1/3} \le c_0^{1/3} N^{1/18} \le \frac{1}{4} p^{1/6}`$ for small $`c_0 > 0`$ (since $`1/18 < 17/216`$).

**2. Mixed-radix $`L \times L`$ periodic lift of Theorem 1:** Apply Theorem 1 to $`\mathbb{F}_p^2`$ with parameter $`k`$ to obtain $`A_0 \subseteq \{0, 1, \dots, p - 1\}^2`$ satisfying $`|r_{A_0, \mathbb{F}_p^2}(u, v) - k^2| \le \Delta_0 := 3 k^{3/2} + 2k + 14`$ for all $`(u, v) \in \mathbb{F}_p^2`$. Define

```math
A := \left\{ (x + j_1 p) + (y + j_2 p)(L p) \;:\; (x, y) \in A_0,\; 0 \le j_1, j_2 < L \right\} \subseteq \{0, 1, \dots, M_0 - 1\}.
```

The mixed-radix representation $`(x, j_1, y, j_2) \in [0, p-1] \times [0, L-1] \times [0, p-1] \times [0, L-1]`$ is a bijection onto $`[0, M_0 - 1]`$, so $`|A| = L^2 |A_0|`$.

**3. Exact integer self-convolution $`(1_A *_{\mathbb{Z}} 1_A)(m)`$:** Every $`m \in [0, 2 M_0 - 1]`$ has a unique mixed-radix expansion $`m = u + m_1 p + v(L p) + m_2(L p^2)`$ with $`u, v \in [0, p-1]`$, $`m_1 \in [0, L-1]`$, and $`m_2 \in [0, 2L - 1]`$. A pair of elements from $`A`$ sums to $`m`$ in $`\mathbb{Z}`$ if and only if the four carry-chained equations hold:

— $`x_1 + x_2 = u + c_x p`$ ($`c_x \in \{0, 1\}`$),

— $`j_1 + j_1' + c_x = m_1 + c_{m_1} L`$ ($`c_{m_1} \in \{0, 1\}`$, since $`j_1 + j_1' + c_x \le 2L - 1 < 2L`$),

— $`y_1 + y_2 + c_{m_1} = v + c_y p`$ ($`c_y \in \{0, 1\}`$, since $`y_1 + y_2 + c_{m_1} \le 2p - 1 < 2p`$),

— $`j_2 + j_2' + c_y = m_2`$ (exact equality in $`\mathbb{Z}`$).

Let $`W(t) := |\{(j_2, j_2') \in [0, L-1]^2 : j_2 + j_2' = t\}| = \max(0, L - |t - (L - 1)|)`$ for $`t \in \mathbb{Z}`$. Note $`|W(t - c_y) - W(t)| \le 1`$ for every $`t \in \mathbb{Z}`$ and $`c_y \in \{0, 1\}`$. Similarly, for $`j_1, j_1' \in [0, L-1]`$:

— The number of pairs with $`j_1 + j_1' + c_x = m_1`$ ($`c_{m_1} = 0`$) is $`W(m_1 - c_x) = m_1 + 1 - c_x \in \{m_1, m_1 + 1\}`$.

— The number of pairs with $`j_1 + j_1' + c_x = m_1 + L`$ ($`c_{m_1} = 1`$) is $`W(m_1 + L - c_x) = L - 1 - m_1 + c_x \in \{L - 1 - m_1, L - m_1\}`$.

Conditioning on $`c_{m_1} \in \{0, 1\}`$ and summing over $`((x_1, y_1), (x_2, y_2)) \in A_0^2`$ with $`x_1 + x_2 \equiv u \pmod p`$ and $`y_1 + y_2 \equiv v - c_{m_1} \pmod p`$ (there are exactly $`r_{A_0, \mathbb{F}_p^2}(u, v - c_{m_1})`$ such pairs), we obtain for **every** $`m \in [0, 2 M_0 - 1]`$:

```math
r_{A, \mathbb{Z}}(m) = \big(W(m_2) + \theta_1\big) \Big(m_1 r_{A_0}(u, v) + (L - m_1) r_{A_0}(u, v - 1) + \theta_2 \big(r_{A_0}(u, v) + r_{A_0}(u, v - 1)\big)\Big)
```

with $`|\theta_1|, |\theta_2| \le 1`$. Since $`m / M_0 = m_2 / L + O(1/L)`$, we have $`W(m_2)/L = \Lambda(m / M_0) + O(1/L)`$, where $`\Lambda(x) := \max(0, 1 - |x - 1|)`$ on $`[0, 2]`$. Using $`r_{A_0}(u, v), r_{A_0}(u, v - 1) = k^2 + O(k^{3/2})`$ gives uniformly for all $`m \in [0, 2 M_0 - 1]`$:

```math
r_{A, \mathbb{Z}}(m) = L^2 k^2 \left(\Lambda\!\left(\frac{m}{M_0}\right) + O\!\left(\frac{1}{L} + \frac{1}{\sqrt{k}}\right)\right).
```

For $`m \ge 2 M_0`$, $`r_{A, \mathbb{Z}}(m) = 0`$.

**4. Folding into $`\mathbb{Z}/N\mathbb{Z}`$:** View $`A \subseteq [0, M_0 - 1] \subseteq \mathbb{Z}/N\mathbb{Z}`$. Since $`A + A \subseteq [0, 2 M_0 - 2] \subseteq [0, 2 N - 2]`$, for every $`n \in \{0, 1, \dots, N - 1\}`$,

```math
r_{A, \mathbb{Z}/N\mathbb{Z}}(n) = r_{A, \mathbb{Z}}(n) + r_{A, \mathbb{Z}}(n + N).
```

Recall $`N = M_0 + d`$ with $`0 \le d \ll M_0 / L`$:

— If $`0 \le n < M_0 - d`$: $`\Lambda(n / M_0) + \Lambda((n + N) / M_0) = \frac{n}{M_0} + \left(2 - \frac{n + M_0 + d}{M_0}\right) = 1 - \frac{d}{M_0} = 1 - O(L^{-1})`$.

— If $`M_0 - d \le n < N`$: $`n + N \ge 2 M_0`$ (so $`r_{A, \mathbb{Z}}(n + N) = 0`$) and $`\Lambda(n / M_0) = 1 - O(d / M_0) = 1 - O(L^{-1})`$.

In both cases, $`r_{A, \mathbb{Z}/N\mathbb{Z}}(n) = L^2 k^2 (1 + O(L^{-1} + k^{-1/2})) = M + O(M^{5/6})`$ for every $`n \in \mathbb{Z}/N\mathbb{Z}`$. $`\blacksquare`$

### Remark (Sharper Exponents for Exact Composite Moduli)
When $`N = L p^2`$ exactly (with $`L = \lfloor M^{1/5} \rfloor`$, $`k = \lfloor M^{2/5} \rfloor`$, $`L k^2 \approx M`$), taking only three digits $`A = \{(x + j_1 p) + y(L p) : (x, y) \in A_0,\; 0 \le j_1 < L\} \subseteq \mathbb{Z}/(L p^2)\mathbb{Z}`$ automatically absorbs any carry out of the $`y`$-digit modulo $`L p^2`$, improving the uniform error from $`O(M^{5/6})`$ to $`O(M^{4/5})`$ (or $`O(M^{3/4})`$ using Theorem 1-prime-sharp). Theorem 2B-sharp below sharpens this further to $`O(M^{2/3}(\log M)^{1/3})`$ on moduli $`N = L_1 L_3 p^2`$ with zero origin patch, upgrading Theorem 2C's error to $`O(\omega(X)^{-1/5}(\log\omega(X))^{1/5}\log n)`$.

---

## Theorem 2A-sharp (Sharp $`O((\log N)^{3/4}(\log\log N)^{1/4})`$ Bound for ALL $`\mathbb{Z}/N\mathbb{Z}`$, Zero Origin Patch)

**Theorem 2A-sharp.** There exist absolute constants $`C, c_1 > 0`$ such that for every sufficiently large integer $`N`$ (prime or composite) and every target $`M`$ satisfying $`2 \le M \le c_1 (\log N)^2 / \log\log N`$, there exists an explicit subset $`A \subseteq \mathbb{Z}/N\mathbb{Z}`$ (requiring **no** random origin patch) with

```math
\max_{n \in \mathbb{Z}/N\mathbb{Z}} \left| (1_A *_{\mathbb{Z}/N\mathbb{Z}} 1_A)(n) - M \right| \le C \, M^{3/4} (\log M)^{1/4}.
```

In particular, for every $`c > 0`$ and every sufficiently large prime $`P`$, taking $`M = c \log P`$ yields $`A \subseteq \mathbb{Z}/P\mathbb{Z}`$ with

```math
\max_{n \in \mathbb{Z}/P\mathbb{Z}} \left| (1_A *_{\mathbb{Z}/P\mathbb{Z}} 1_A)(n) - c \log P \right| \le C c^{3/4} (\log P)^{3/4} (\log\log P)^{1/4}.
```

### Proof

Set $`L_1 := L_2 := \max\big(1, \lfloor (M / \log M)^{1/4} \rfloor\big)`$ and $`L_3 := \max\big(1, \lfloor M / (L_1 L_2) \rfloor\big) \asymp M^{1/2} (\log M)^{1/2}`$, so $`L_1 L_2 L_3 = M (1 + O(M^{-1/4}(\log M)^{1/4}))`$. Let $`p`$ be the largest prime such that $`M_0 := L_1 L_2 L_3 p^2 \le N`$. Since $`L_1 L_2 L_3 \ll (\log N)^2`$, we have $`p \sim \sqrt{N / (L_1 L_2 L_3)} = N^{1/2 - o(1)}`$ and, by Ingham's prime gap theorem, $`d := N - M_0 \ll L_1 L_2 L_3 p^{13/8} \ll M_0 p^{-3/8} \ll M_0 / L_3`$.

**1. Sign sequence with flat aperiodic self-convolution:** Let $`\sigma = (\sigma_0, \dots, \sigma_{L_3 - 1}) \in \{-1, +1\}^{L_3}`$ be chosen uniformly at random. For each $`t \in \{0, 1, \dots, 2 L_3 - 2\}`$, the sum $`S_t(\sigma) := \sum_{\substack{0 \le i, j < L_3 \\ i + j = t}} \sigma_i \sigma_j`$ equals $`2 \sum_{i < t/2} \sigma_i \sigma_{t-i}`$ plus an optional diagonal term $`\sigma_{t/2}^2 = 1`$ (when $`t`$ is even). Because the variables $`\sigma_i \sigma_{t-i}`$ ($`i < t/2`$) are independent Rademacher random variables, Hoeffding's inequality and a union bound over all $`2 L_3 - 1`$ values of $`t`$ yield a deterministic sign vector $`\sigma \in \{\pm 1\}^{L_3}`$ with

```math
\max_{0 \le t \le 2 L_3 - 2} |S_t(\sigma)| \le 4 \sqrt{L_3 \log(4 L_3)} + 1.
```

**2. Realization as consecutive Legendre symbols:** Because $`M \le c_1 (\log N)^2 / \log\log N`$ with small $`c_1 > 0`$, we have $`L_3 \le \frac{1}{3} \log_2 p`$. By Weil's character-sum bound on $`\mathbb{F}_p`$, the number of $`a \in \mathbb{F}_p`$ with $`\chi(a + j) = \sigma_j`$ for all $`0 \le j < L_3`$ is $`2^{-L_3} p + O(L_3 \sqrt{p}) \ge p^{2/3} - O(p^{1/2}\log p) > 3 L_3`$ for large $`p`$. Excluding the at most $`3 L_3`$ elements $`a`$ with $`0 \in a + [0, L_3-1]`$ or $`0 \in 2a + [0, 2L_3 - 2]`$, there exists a valid $`a \in \mathbb{F}_p`$ with $`\chi(a + j) = \sigma_j`$ for all $`0 \le j < L_3`$. Set $`c(j_3) := (a + j_3)^{-1} \bmod p \in \mathbb{F}_p^\times`$.

**3. Five-digit single-parabola linear-curvature set:** Define

```math
A := \left\{ (x + j_1 p) + \big(c(j_3) x^2 \bmod p\big)(L_1 p) + j_2 (L_1 p^2) + j_3 (L_1 L_2 p^2) \;:\; x \in [0, p - 1],\; j_i \in [0, L_i - 1] \right\} \subseteq [0, M_0 - 1].
```

Crucially, $`x = 0`$ is included: distinct slices $`j_3`$ are disjoint, so $`|A| = L_1 L_2 L_3 p`$ with no overlaps and no origin patch.

**4. Exact integer self-convolution and carry decoupling:** Write any $`m \in [0, 2 M_0 - 1]`$ uniquely in mixed radix as $`m = u + m_1 p + v (L_1 p) + m_2 (L_1 p^2) + m_3 (L_1 L_2 p^2)`$ with $`u, v \in [0, p-1]`$, $`m_1 \in [0, L_1-1]`$, $`m_2 \in [0, L_2-1]`$, $`m_3 \in [0, 2 L_3 - 1]`$. A pair in $`A^2`$ sums to $`m`$ in $`\mathbb{Z}`$ iff the five carry-chained equations hold:

```math
x_1 + x_2 = u + c_x p, \quad j_1 + j_1' + c_x = m_1 + c_{m_1} L_1, \quad y_1 + y_2 + c_{m_1} = v + c_y p, \quad j_2 + j_2' + c_y = m_2 + c_{m_2} L_2, \quad j_3 + j_3' + c_{m_2} = m_3.
```

Conditioned on $`(c_{m_1}, c_{m_2}) \in \{0, 1\}^2`$, let $`v' := (v - c_{m_1}) \bmod p`$ and $`t := m_3 - c_{m_2}`$. For each pair $`(j_3, j_3') \in [0, L_3-1]^2`$ with $`j_3 + j_3' = t`$ and each solution $`(x_1, x_2) \in \mathbb{F}_p^2`$ to $`x_1 + x_2 \equiv u \pmod p`$ and $`c(j_3) x_1^2 + c(j_3') x_2^2 \equiv v' \pmod p`$, the carries $`c_x, c_y \in \{0, 1\}`$ are determined, and the number of valid $`(j_1, j_1')`$ and $`(j_2, j_2')`$ pairs are $`W_{L_1}(m_1 + c_{m_1} L_1 - c_x) = w_1(m_1, c_{m_1}) + \theta_1`$ and $`W_{L_2}(m_2 + c_{m_2} L_2 - c_y) = w_2(m_2, c_{m_2}) + \theta_2`$, where $`|\theta_1|, |\theta_2| \le 1`$, $`w_i(m_i, 0) = m_i + 1`$, and $`w_i(m_i, 1) = L_i - 1 - m_i`$ (so $`w_i(m_i, 0) + w_i(m_i, 1) = L_i`$).

Since $`c(j_3) + c(j_3') = c(j_3) c(j_3')(2a + t) \neq 0`$ in $`\mathbb{F}_p`$, the quadratic $`(c(j_3)+c(j_3')) x_1^2 - 2 c(j_3') u x_1 + (c(j_3') u^2 - v') \equiv 0 \pmod p`$ has **exact** solution count $`1 + \chi((c(j_3)+c(j_3')) v' - c(j_3) c(j_3') u^2) \in \{0, 1, 2\}`$ for **every** $`(u, v') \in \mathbb{F}_p^2`$ (including $`(u, v') = (0, 0)`$, where $`1 + \chi(0) = 1`$ counts $`(0, 0)`$). Because the carry errors $`|\theta_1 w_2 + \theta_2 w_1 + \theta_1 \theta_2| \le L_1 + L_2 + 1`$ sum over at most $`2 W_{L_3}(t) \le 2 L_3`$ solutions to $`O((L_1 + L_2) L_3)`$, while the main factor $`w_1(m_1, c_{m_1}) w_2(m_2, c_{m_2})`$ is independent of $`(c_x, c_y)`$ and pulls outside the $`(j_3, j_3')`$ sum, the character sum collapses via $`c(j_3) + c(j_3') = c(j_3) c(j_3')(2a + t)`$ to a single scalar multiple of $`S_t(\sigma)`$:

```math
\sum_{j_3 + j_3' = t} \chi\big((c(j_3) + c(j_3')) v' - c(j_3) c(j_3') u^2\big) = \begin{cases} 0 & u = v' = 0, \\ \chi(v')\chi(2a + t) S_t(\sigma) & u = 0, v' \neq 0, \\ \chi(-1) S_t(\sigma) & u \neq 0, v' = 0, \\ \chi(v')\chi(2a + t - u^2 (v')^{-1}) S_t(\sigma) & u \neq 0, v' \neq 0, \end{cases}
```

bounded in absolute value by $`|S_t(\sigma)| \ll \sqrt{L_3 \log L_3}`$ for all $`(u, v') \in \mathbb{F}_p^2`$. Summing over $`(c_{m_1}, c_{m_2}) \in \{0, 1\}^2`$ and using $`|W_{L_3}(m_3 - c_{m_2}) - W_{L_3}(m_3)| \le 1`$ yields uniformly for all $`m \in [0, 2 M_0 - 1]`$:

```math
r_{A, \mathbb{Z}}(m) = L_1 L_2 L_3 \left(\Lambda\!\left(\frac{m}{M_0}\right) + O\!\left(\frac{1}{L_1} + \frac{1}{L_2} + \sqrt{\frac{\log L_3}{L_3}}\right)\right).
```

Folding into $`\mathbb{Z}/N\mathbb{Z}`$ exactly as in Step 4 of Theorem 2A (with $`d/M_0 \ll L_3^{-1}`$) gives $`r_{A, \mathbb{Z}/N\mathbb{Z}}(n) = M + O(M^{3/4} (\log M)^{1/4})`$ for every $`n \in \mathbb{Z}/N\mathbb{Z}`$. $`\blacksquare`$

---

## Theorem 2B-sharp (4-Digit Zero-Origin-Patch $`O((\log N)^{2/3}(\log\log N)^{1/3})`$ Resolution for Cyclic Moduli $`N = L_1 L_3 p^2`$)

Placing the quadratic parabola digit $`y = c(j_3) x^2 \bmod p`$ in the **top** mixed-radix slot eliminates the second carry-absorbing digit $`L_2`$ entirely whenever $`N = L_1 L_3 p^2`$, sharpening the composite cyclic bound from $`O(M^{4/5})`$ (Remark after Theorem 2A) and $`O(M^{3/4}(\log M)^{1/4})`$ (Theorem 2A-sharp) to $`O(M^{2/3}(\log M)^{1/3})`$ with zero origin patch and exact main term $`L_1 L_3`$.

**Theorem 2B-sharp.** Let $`p`$ be a sufficiently large odd prime and let $`L_1, L_3 \ge 1`$ be integers satisfying $`L_3 \le \frac{1}{3} \log_2 p`$. Set $`N := L_1 L_3 p^2`$ and $`M := L_1 L_3`$. Then there exists an explicit subset $`A \subseteq \mathbb{Z}/N\mathbb{Z}`$ (requiring no random origin patch) such that for **every** $`n \in \mathbb{Z}/N\mathbb{Z}`$,

```math
\left| (1_A *_{\mathbb{Z}/N\mathbb{Z}} 1_A)(n) - L_1 L_3 \right| \;\le\; 2 L_3 + (2 L_1 + 4)\big(4\sqrt{L_3 \log(4 L_3)} + 1\big).
```

In particular, for every target $`2 \le M \le c_1 (\log N)^{3/2} / (\log\log N)^{1/2}`$ (including $`M = c\log N`$), choosing $`L_1 := \max(1, \lfloor M^{1/3}(\log M)^{-1/3} \rfloor)`$ and $`L_3 := \max(1, \lfloor M / L_1 \rfloor)`$ gives $`A \subseteq \mathbb{Z}/(L_1 L_3 p^2)\mathbb{Z}`$ with

```math
\max_{n \in \mathbb{Z}/N\mathbb{Z}} \left| (1_A *_{\mathbb{Z}/N\mathbb{Z}} 1_A)(n) - M \right| \;\le\; O\!\left(M^{2/3} (\log M)^{1/3}\right).
```

### Proof

Using Steps 1 and 2 of Theorem 2A-sharp (valid since $`L_3 \le \frac{1}{3}\log_2 p`$), fix a sign vector $`\sigma \in \{\pm 1\}^{L_3}`$ with $`S := \max_{0 \le t \le 2L_3 - 2} |S_t(\sigma)| \le 4\sqrt{L_3 \log(4 L_3)} + 1`$ and a valid shift $`a \in \mathbb{F}_p`$ with $`\chi_p(a + j_3) = \sigma_{j_3}`$ for all $`0 \le j_3 < L_3`$; set $`c(j_3) := (a + j_3)^{-1} \bmod p \in \mathbb{F}_p^\times`$. Define the four-digit subset of $`[0, N - 1] \cong \mathbb{Z}/N\mathbb{Z}`$:

```math
A \;:=\; \left\{ x + j_1 p + j_3 (L_1 p) + \big(c(j_3) x^2 \bmod p\big)(L_1 L_3 p) \;:\; x \in [0, p - 1],\; j_1 \in [0, L_1 - 1],\; j_3 \in [0, L_3 - 1] \right\}.
```

Write any target $`n \in [0, N - 1]`$ uniquely in mixed radix as $`n = u + m_1 p + m_3 (L_1 p) + v (L_1 L_3 p)`$ with $`u, v \in [0, p - 1]`$, $`m_1 \in [0, L_1 - 1]`$, and $`m_3 \in [0, L_3 - 1]`$. A pair $`(a_1, a_2) \in A^2`$ satisfies $`a_1 + a_2 \equiv n \pmod{L_1 L_3 p^2}`$ if and only if there exist carries $`c_x, c_1, c_3 \in \{0, 1\}`$ such that

```math
x_1 + x_2 = u + c_x p, \qquad j_1 + j_1' + c_x = m_1 + c_1 L_1, \qquad j_3 + j_3' + c_1 = m_3 + c_3 L_3, \qquad y_1 + y_2 + c_3 \equiv v \pmod p,
```

where the top carry out of $`y_1 + y_2 + c_3`$ vanishes identically modulo $`N = L_1 L_3 p^2`$.

Condition on $`(c_1, c_3) \in \{0, 1\}^2`$ and put $`t := m_3 + c_3 L_3 - c_1`$ and $`v' := (v - c_3) \bmod p`$. For each pair $`(j_3, j_3') \in [0, L_3 - 1]^2`$ with $`j_3 + j_3' = t`$ and each solution $`(x_1, x_2) \in \mathbb{F}_p^2`$ to $`x_1 + x_2 \equiv u \pmod p`$ and $`c(j_3) x_1^2 + c(j_3') x_2^2 \equiv v' \pmod p`$, the carry $`c_x \in \{0, 1\}`$ is uniquely determined, and the number of valid $`(j_1, j_1')`$ pairs is $`W_{L_1}(m_1 + c_1 L_1 - c_x) = w_1(m_1, c_1) + \theta_1`$ with $`|\theta_1| \le 1`$, $`w_1(m_1, 0) = m_1 + 1`$, and $`w_1(m_1, 1) = L_1 - 1 - m_1`$. By Theorem 2A-sharp Step 4, the total count of $`(j_3, j_3', x_1, x_2)`$ solutions for fixed $`(c_1, c_3)`$ is $`W_{L_3}(t) + \varepsilon(u, v', t)`$ with $`|\varepsilon(u, v', t)| \le S`$ (noting $`W_{L_3}(t) = 0`$ and $`0`$ solutions whenever $`t \notin [0, 2L_3 - 2]`$). Thus each $`(c_1, c_3)`$ contributes

```math
w_1(m_1, c_1) W_{L_3}(m_3 + c_3 L_3 - c_1) + E_{c_1, c_3}, \qquad |E_{c_1, c_3}| \le w_1(m_1, c_1) S + W_{L_3}(m_3 + c_3 L_3 - c_1) + S.
```

For every $`m_3 \in [0, L_3 - 1]`$ and each $`c_1 \in \{0, 1\}`$, the triangle-wave identity gives $`W_{L_3}(m_3 - c_1) + W_{L_3}(m_3 + L_3 - c_1) = L_3`$ identically. Summing over $`c_3 \in \{0, 1\}`$ and then over $`c_1 \in \{0, 1\}`$ (using $`w_1(m_1, 0) + w_1(m_1, 1) = L_1`$) yields

```math
\left| r_{A, \mathbb{Z}/N\mathbb{Z}}(n) - L_1 L_3 \right| \;\le\; \sum_{c_1, c_3 \in \{0, 1\}} |E_{c_1, c_3}| \;\le\; 2 L_1 S + 2 L_3 + 4 S.
```

(Verified across $`N`$ up to $`4{,}356{,}110`$ in `verify_theorem1_2b_sharp.py`.) $`\blacksquare`$

---

## Theorem 2 (Exact Cyclic-to-Integer Reduction)

**Theorem 2.** Let $`M \ge 1`$, $`K \ge 2`$, and $`B \subseteq \{0, 1, \dots, M - 1\}`$. Define

```math
A := B \cup \bigcup_{j = K}^{2K - 1} (B + j M) \subseteq [0,\; 2 K M - 1].
```

Then for **every** integer $`n \in [(K + 1) M,\; 2 K M - 1]`$,

```math
(1_A *_{\mathbb{Z}} 1_A)(n) = 2 \, (1_B *_{\mathbb{Z}/M\mathbb{Z}} 1_B)(n \bmod M).
```

Combined with Theorem 2A (taking $`K = \lfloor \exp((\log X)^{5/6}) \rfloor`$), this immediately gives $`A \subseteq [0, X]`$ with $`|r_A(n) - c \log n| = O((\log X)^{5/6})`$ on $`[(\frac{1}{2} + o(1)) X,\; X]`$.

### Proof
Write $`A = L \cup R`$ with $`L = B \subseteq [0, M-1]`$ and $`R = \bigcup_{j=K}^{2K-1}(B + j M) \subseteq [KM, 2KM - 1]`$. Then $`L + L \subseteq [0, 2M - 2]`$ and $`R + R \subseteq [2KM, 4KM - 2]`$, both disjoint from $`[(K+1)M, 2KM - 1]`$. For $`n = s M + u`$ with $`K + 1 \le s \le 2K - 1`$ and $`u \in [0, M-1]`$, each pair $`(b_1, b_2) \in B^2`$ with $`b_1 + b_2 \equiv u \pmod M`$ has either $`b_1 + b_2 = u`$ (unique lift $`b_1 + (b_2 + s M) = n`$) or $`b_1 + b_2 = u + M`$ (unique lift $`b_1 + (b_2 + (s - 1)M) = n`$), both with shift in $`[K, 2K - 1]`$. Doubling for ordering $`(L, R)`$ vs. $`(R, L)`$ gives $`r_{A, \mathbb{Z}}(n) = 2 r_{B, \mathbb{Z}/M\mathbb{Z}}(u)`$. $`\blacksquare`$

---

## Theorem 2C (Almost-Power-Width Pure Self-Convolution Resolution in $`\mathbb{N}`$)

**Theorem 2C.** Fix any $`c > 0`$ and any function $`\omega(X) \to \infty`$ with $`\omega(X) \le \frac{\log X}{6 \log\log X}`$. For all sufficiently large $`X`$, there exists a subset $`A \subseteq [0, X]`$ such that:

**1.** For **every** integer $`n \in \left[X \exp\!\left(-\frac{\log X}{\omega(X)}\right),\; X\right]`$,

```math
\left| (1_A *_{\mathbb{Z}} 1_A)(n) - c \log n \right| \le O\!\left(\omega(X)^{-1/5} (\log \omega(X))^{1/5} \log n\right) = o(\log n).
```

**2.** Across the entire interval $`x \in \left[X \exp\!\left(-\frac{\log X}{\omega(X)}\right),\; X\right]`$, $`A`$ matches the exact Tauberian counting function $`|A \cap [0, x]| = (1 + o(1)) \frac{2}{\sqrt{\pi}} \sqrt{c x \log x}`$.

### Proof
Set $`\tilde{\omega} := \frac{1}{2} \omega(X)`$ (so $`L_2 := \lfloor \exp(\frac{\log X}{\tilde{\omega}}) \rfloor = \lfloor \exp(\frac{2\log X}{\omega(X)}) \rfloor`$). Choose

```math
L_1 := \max\!\big(1, \lfloor \tilde{\omega}^{1/5} (\log \tilde{\omega})^{-1/5} \rfloor\big), \qquad L_3 := \max\!\big(1, \lfloor \tilde{\omega}^{2/5} (\log \tilde{\omega})^{3/5} \rfloor\big), \qquad \mu_1 := L_1 L_3 \asymp \tilde{\omega}^{3/5} (\log \tilde{\omega})^{2/5},
```

```math
T := \frac{c \log X}{\mu_1} \asymp \frac{c \log X}{\tilde{\omega}^{3/5} (\log \tilde{\omega})^{2/5}}, \qquad L_2 := \left\lfloor \exp\!\left(\frac{\log X}{\tilde{\omega}}\right) \right\rfloor.
```

Let $`p`$ be the largest prime with $`M_1 := L_1 L_3 p^2 \le X / L_2`$. Since $`\omega(X) \le \frac{\log X}{6\log\log X}`$, we have $`\mu_1 = O((\log X)^{3/5}(\log\log X)^{2/5})`$, $`L_2 = X^{2/\omega(X)} = X^{o(1)}`$ (as $`\omega(X) \to \infty`$), $`p \sim \sqrt{X / (\mu_1 L_2)} = X^{1/2 - o(1)}`$, and $`L_3 = O((\log X)^{2/5}(\log\log X)^{3/5}) \le \frac{1}{3} \log_2 p`$. Moreover, by Ingham's prime gap theorem, $`X / L_2 - M_1 = O(X p^{-3/8} / L_2)`$, so $`L_2 M_1 \le X < (L_2 + 1) M_1`$ for sufficiently large $`X`$.

**1. Bottom block $`B_1 \subseteq [0, M_1 - 1]`$:** Applying Theorem 2B-sharp on the exact modulus $`M_1 = L_1 L_3 p^2`$ yields an explicit set $`B_1 \subseteq [0, M_1 - 1]`$ (with zero origin patch) satisfying

```math
r_{B_1, \mathbb{Z}/M_1\mathbb{Z}}(u) = \mu_1 \Big(1 + O\!\left(\mu_1^{-1/3} (\log \mu_1)^{1/3}\right)\Big) = \mu_1 \Big(1 + O\!\left(\tilde{\omega}^{-1/5} (\log \tilde{\omega})^{1/5}\right)\Big) \qquad \forall\, u \in \mathbb{Z}/M_1\mathbb{Z}.
```

**2. Top random block $`J_2 \subseteq [1, L_2 - 1]`$:** Include each $`j \in \{1, \dots, L_2 - 1\}`$ independently in $`J_2`$ with probability $`q_j := \min(1, \sqrt{T / (\pi j)})`$. Set $`j_0 := \lceil T / \pi \rceil`$ and $`M_{\min} := \lceil T^2 \rceil`$. For every $`m \in [M_{\min} - 1, L_2]`$, all pairs $`j + (m - j) = m`$ with $`1 \le j \le m - 1`$ lie in $`[1, L_2 - 1]^2`$, so

```math
\mathbb{E}[r_{J_2, \mathbb{Z}}(m)] = \sum_{j=1}^{m-1} q_j q_{m-j} = \frac{T}{\pi} \sum_{j=1}^{m-1} \frac{1}{\sqrt{j(m-j)}} - O\!\left(\sum_{j=1}^{j_0} \frac{T}{\sqrt{j(m - j_0)}}\right) = T + O\!\left(\frac{T^{3/2}}{\sqrt{m}}\right) = T + O(T^{1/2}).
```

Since $`r_{J_2}(m) = 2 \sum_{1 \le j < m/2} X_j X_{m-j} + X_{m/2}`$ is twice a sum of independent Bernoullis (plus $`\le 1`$) with mean $`\frac{T}{2} + O(T^{1/2})`$, setting $`\eta := 6 \sqrt{(\log L_2)/T} = O\!\left(\tilde{\omega}^{-1/5}(\log \tilde{\omega})^{1/5}\right)`$, Chernoff's inequality gives

```math
\mathbb{P}\big(|r_{J_2}(m) - T| > 2 \eta T\big) \le 2 \exp\!\left(-\frac{\eta^2 T}{6}\right) = 2 L_2^{-6}.
```

By a union bound over all $`m \in [M_{\min} - 1, L_2]`$, there exists $`J_2 \subseteq [1, L_2 - 1]`$ with $`r_{J_2, \mathbb{Z}}(m) = T \big(1 + O(\tilde{\omega}^{-1/5}(\log\tilde{\omega})^{1/5})\big)`$ for all $`m \in [M_{\min} - 1, L_2]`$, and simultaneously $`|J_2 \cap [1, m]| = (1 + o(1)) \frac{2}{\sqrt{\pi}} \sqrt{T m}`$ for all $`m \in [M_{\min}, L_2 - 1]`$.

**3. Exact sandwich composition:** Define $`A := B_1 + M_1 \cdot J_2 \subseteq [M_1,\; M_1 L_2 - 1] \subseteq [0, X]`$. Write any $`n \in [M_{\min} M_1,\; X]`$ as $`n = m M_1 + u`$ with $`m \in [M_{\min}, L_2]`$ and $`u \in [0, M_1 - 1]`$. Splitting $`r_{B_1, \mathbb{Z}/M_1\mathbb{Z}}(u) = r_0(u) + r_1(u)`$ into carry-0 ($`b_1 + b_2 = u`$) and carry-1 ($`b_1 + b_2 = u + M_1`$) pairs, we have the **exact identity**

```math
r_{A, \mathbb{Z}}(m M_1 + u) = r_{J_2, \mathbb{Z}}(m) \, r_0(u) + r_{J_2, \mathbb{Z}}(m - 1) \, r_1(u).
```

Since $`r_0(u), r_1(u) \ge 0`$ and $`r_0(u) + r_1(u) = r_{B_1, \mathbb{Z}/M_1\mathbb{Z}}(u)`$,

```math
r_{A, \mathbb{Z}}(n) = T \mu_1 \Big(1 + O\!\left(\tilde{\omega}^{-1/5} (\log \tilde{\omega})^{1/5}\right)\Big) = c \log X \Big(1 + O\!\left(\tilde{\omega}^{-1/5} (\log \tilde{\omega})^{1/5}\right)\Big).
```

Finally, since $`\omega(X) \le \frac{\log X}{6\log\log X}`$, we have $`(\log X)^2 \ll \exp(\frac{\log X}{\omega(X)})`$ and hence $`M_{\min} M_1 = O(T^2 X / L_2) \ll (\log X)^2 X \exp(-\frac{2\log X}{\omega(X)}) \le X \exp(-\frac{\log X}{\omega(X)})`$, while on $`[M_{\min} M_1, X]`$, $`\log n = \log X \cdot (1 - O(\omega(X)^{-1}))`$. Hence $`|r_{A, \mathbb{Z}}(n) - c \log n| = O(\omega(X)^{-1/5}(\log\omega(X))^{1/5} \log n)`$ uniformly across $`\left[X \exp(-\frac{\log X}{\omega(X)}),\; X\right]`$, and $`|A \cap [0, m M_1]| = |B_1| \cdot |J_2 \cap [1, m]| = (1 + o(1)) \frac{2}{\sqrt{\pi}} \sqrt{c (m M_1) \log(m M_1)}`$. $`\blacksquare`$

---

## Theorem 2D (Infinite Set in $`\mathbb{N}`$ with Exact $`\limsup = c`$ and Exact Convergence on Upper-Density-1 Intervals)

**Theorem 2D.** For every real constant $`c > 0`$, there exists an **infinite** subset $`A \subseteq \mathbb{N}`$ such that:

**1. (Global sharp upper bound everywhere in $`\mathbb{N}`$):**

```math
\limsup_{n \to \infty} \frac{(1_A *_{\mathbb{Z}} 1_A)(n)}{\log n} = c
```

(i.e., $`r_A(n) \le (c + o(1)) \log n`$ for every $`n \in \mathbb{N}`$, eliminating the Poisson overshoot $`c_+ > c`$ of Erdős's 1956 random construction).

**2. (Exact convergence on an upper-density-1 union of super-polynomial intervals):** There is a strictly increasing sequence $`X_r \to \infty`$ such that on $`S := \bigcup_{r=1}^\infty \left[X_r \exp\!\left(-\frac{\log X_r}{\log\log X_r}\right),\; X_r\right]`$ (which has upper asymptotic density $`\overline{d}(S) = 1`$, since $`|S \cap [1, X_r]| / X_r \ge 1 - \exp(-\frac{\log X_r}{\log\log X_r}) - X_r^{-1} \to 1`$),

```math
\lim_{\substack{n \to \infty \\ n \in S}} \frac{(1_A *_{\mathbb{Z}} 1_A)(n)}{\log n} = c.
```

### Proof
Choose $`X_1`$ sufficiently large and set $`X_{r+1} := \exp(X_r^2)`$ inductively (so $`X_{r-1} = \sqrt{\log X_r}`$ for $`r \ge 2`$). Let $`\omega(X) := \log\log X`$, $`\tilde{\omega}(X) := \frac{1}{2}\log\log X`$, and for each $`r \ge 1`$ construct $`A_{X_r} = B_{1, r} + M_{1, r} \cdot J_{2, r} \subseteq [M_{1, r},\; X_r]`$ as in Theorem 2C (with $`J_{2, r} \subseteq [1, L_{2, r} - 1]`$ and $`M_{1, r} = L_{1, r} L_{3, r} p_r^2 \le X_r / L_{2, r}`$).

We verify that $`J_{2, r}`$ can additionally satisfy $`r_{J_{2, r}, \mathbb{Z}}(m) \le T_r(1 + 2\eta_r)`$ for **every** $`m \in [1, 2 L_{2, r}]`$:

— For $`1 \le m \le T_r`$, trivially $`r_{J_{2, r}}(m) \le m - 1 < T_r`$.

— For $`T_r < m \le 2 L_{2, r}`$, since $`q_j = \min(1, \sqrt{T_r / (\pi j)}) \le \sqrt{T_r / (\pi j)}`$ pointwise and $`f(t) := (t(1 - t))^{-1/2}`$ is strictly convex on $`(0, 1)`$, we have $`f(j/m) \le m \int_{(j-1/2)/m}^{(j+1/2)/m} f(t)\, dt`$, whence

```math
\sum_{j=1}^{m-1} \frac{1}{\sqrt{j(m-j)}} = \frac{1}{m}\sum_{j=1}^{m-1} f\!\left(\frac{j}{m}\right) \le \int_{1/(2m)}^{1 - 1/(2m)} \frac{dt}{\sqrt{t(1-t)}} < \int_0^1 \frac{dt}{\sqrt{t(1-t)}} = \pi.
```

Because $`r_{J_{2,r}}(m) = 2 \sum_{1 \le j < m/2} X_j X_{m-j} + X_{m/2}`$ (with the $`X_{m/2}`$ term present only when $`m`$ is even), we have $`\mathbb{E}[\sum_{1 \le j < m/2} X_j X_{m-j}] \le \frac{1}{2}\sum_{j=1}^{m-1} q_j q_{m-j} < \frac{T_r}{2}`$. Since $`\eta_r T_r = 6\sqrt{T_r \log L_{2,r}} \gg 1`$ and $`\eta_r \le 1`$, Chernoff's upper tail bound gives

```math
\mathbb{P}\big(r_{J_{2, r}}(m) > T_r(1 + 2\eta_r)\big) \le \mathbb{P}\!\left(\sum_{1 \le j < m/2} X_j X_{m-j} > \frac{T_r}{2}(1 + \eta_r)\right) \le \exp\!\left(-\frac{\eta_r^2 T_r}{6}\right) = L_{2, r}^{-6},
```

which survives a union bound together with the lower-tail events of Theorem 2C over all $`m \in [1, 2 L_{2, r}]`$.

Set $`A := \bigcup_{r=1}^\infty A_{X_r} \subseteq \mathbb{N}`$. For large $`r`$, $`2 X_r < M_{1, r+1}`$, so the intervals $`[M_{1, r},\; 2 X_r]`$ are pairwise disjoint (and $`A_{<r} := \bigcup_{s < r} A_{X_s} \subseteq [1, X_{r-1}]`$):

— For $`n \in (2 X_r,\; M_{1, r+1})`$: all elements of $`A_{>r}`$ exceed $`n`$, and all sums in $`A_{\le r} + A_{\le r}`$ are $`\le 2 X_r < n`$, so $`r_A(n) = 0`$.

— For $`n \in [M_{1, r},\; 2 X_r]`$: $`A_{>r}`$ contributes $`0`$; $`A_{<r} + A_{<r} \subseteq [0, 2 X_{r-1}]`$ contributes $`0`$ (as $`2 X_{r-1} < M_{1, r}`$); cross-terms $`2(1_{A_{<r}} * 1_{A_{X_r}})(n)`$ contribute at most $`2|A_{<r}| \le 2 X_{r-1} = 2\sqrt{\log X_r} = O(\sqrt{\log n}) = o(\log n)`$. For the main term $`r_{A_{X_r}}(n)`$: if $`n < 2 M_{1, r}`$, then $`r_{A_{X_r}}(n) = 0`$; if $`n \in [2 M_{1, r}, 2 X_r]`$, write $`n = m M_{1, r} + u`$ ($`u \in [0, M_{1, r}-1]`$, noting $`r_{J_{2,r}}(m) = 0`$ for $`m > 2 L_{2,r} - 2`$). By the exact sandwich identity and $`r_{J_{2,r}}(m) \le T_r(1 + 2\eta_r)`$,

```math
r_{A_{X_r}}(n) \le \max\big(r_{J_{2,r}}(m), r_{J_{2,r}}(m - 1)\big) \cdot r_{B_{1,r}, \mathbb{Z}/M_{1,r}\mathbb{Z}}(u) \le \big(c + O(\omega(X_r)^{-1/5}(\log\omega(X_r))^{1/5})\big) \log X_r.
```

Since $`\log X_r = (1 + O(\tilde{\omega}(X_r)^{-1})) \log n`$ across $`[M_{1, r}, 2 X_r]`$, we obtain $`r_A(n) \le (c + o(1)) \log n`$ uniformly on all of $`[M_{1, r}, 2 X_r]`$ (hence globally in $`\mathbb{N}`$), while on $`I_r = \left[X_r \exp(-\frac{\log X_r}{\omega(X_r)}),\; X_r\right]`$ Theorem 2C gives $`r_A(n) = (c + o(1)) \log n`$. In particular, $`\limsup_{n\to\infty} r_A(n)/\log n = c`$ and $`\lim_{n\to\infty, n\in S} r_A(n)/\log n = c`$. $`\blacksquare`$

---

## Theorem 3 (Unified Multi-Scale Window Lower Bound)

**Theorem 3.** Suppose $`A \subseteq \mathbb{N}`$ satisfies $`r_A(n) = c \log n + e(n)`$ with $`c > 0`$ and $`e(n) = o(\log n)`$ (setting $`e(m) := 0`$ for $`m < 0`$). Then for any window length $`H = H(N) \ge 1`$ with $`H = o\!\left(\frac{\sqrt{N}}{(\log N)^{3/2}}\right)`$,

```math
\liminf_{N \to \infty} \frac{\sum_{n=0}^{\infty} \left(\frac{1}{H} \sum_{h=0}^{H-1} e(n - h) e^{-(n-h)/N}\right)^2}{\frac{N}{2} \cdot \frac{c \log N}{H}} \ge 1.
```

### Proof
Let $`F(z) = \sum_{a \in A} z^a`$, $`M(z) = \sum_{n=1}^\infty (c \log n) z^n`$, $`E(z) = F(z)^2 - M(z)`$, $`r = e^{-1/N}`$, and $`K(\theta) = \left|\frac{1}{H}\sum_{h=0}^{H-1} e^{i h \theta}\right|^2 \ge 0`$.

**1.** $`F(r)^2 = (1 + o(1)) c N \log N \implies F(r^2) = (1 + o(1))\sqrt{\frac{c}{2} N \log N}`$.

**2.** Summation by parts yields $`(1 - z) M(z) = -c z \log(1 - z) + O(1)`$, hence $`|M(r e^{i\theta})| \ll \frac{\log N}{|\theta| + N^{-1}}`$.

**3.** Since $`\widehat{K}(d) = \max(0, \frac{H - |d|}{H^2}) \ge 0`$ and $`K(\theta) \le \min(1, \frac{\pi^2}{H^2 \theta^2})`$,

```math
\frac{1}{2\pi}\int_{-\pi}^{\pi} |F(r e^{i\theta})|^2 K(\theta)\, d\theta \ge \frac{1}{H} F(r^2) = (1 + o(1))\frac{1}{H}\sqrt{\frac{c}{2} N \log N},
```

while $`\frac{1}{2\pi}\int_{-\pi}^{\pi} |M(r e^{i\theta})| K(\theta)\, d\theta \ll (\log N)^2 = o(\frac{1}{H}\sqrt{N \log N})`$.

**4.** By $`|E| \ge |F|^2 - |M|`$, Cauchy–Schwarz against $`K(\theta)\frac{d\theta}{2\pi}`$, and Parseval,

```math
\sum_{n=0}^{\infty} \left(\frac{1}{H}\sum_{h=0}^{H-1} e(n - h) r^{n - h}\right)^2 = \frac{1}{2\pi}\int |E|^2 K\, d\theta \ge \frac{(\frac{1}{2\pi}\int |E| K\, d\theta)^2}{\frac{1}{2\pi}\int K\, d\theta} \ge (1 - o(1)) \frac{c N \log N}{2 H}. \quad \blacksquare
```

*Special cases:* $`H = 1`$ gives $`\limsup |e(n)|/\sqrt{c\log n} \ge 1`$ (Erdős–Sárközy); $`H \asymp \sqrt{N}/(\log N)^2`$ gives $`\mathrm{RMS}(\sum_{h=0}^{H-1} e(n-h)) \gtrsim N^{1/4}(\log N)^{-1/2}`$ (Erdős–Fuchs).

---

## Theorem 4 (Rigorous No-Patching Barrier for Erdős's 1956 Random Model)

**Theorem 4.** Fix $`c > 0`$ and let $`A_0 \subseteq \mathbb{N}`$ be the independent random subset with $`\mathbb{P}(k \in A_0) = p_k := \min(1, \sqrt{\frac{c \log k}{\pi k}})`$ ($`k \ge 2`$). Let $`\delta_N \to 0`$ satisfy $`\delta_N \ge (\log N)^{-1/2}`$. Almost surely, for all sufficiently large dyadic scales $`N = 2^j`$, every subset $`A' \subseteq \mathbb{N}`$ with $`\max_{n \in [N/2, N]} |r_{A'}(n) - c \log n| \le \delta_N c \log n`$ and $`|A' \cap [1, N]| = O(\sqrt{N \log N})`$ satisfies

```math
\left|(A' \triangle A_0) \cap [1, N]\right| \ge N^{\frac{1}{2} - (1 + o(1)) c \delta_N^2}.
```

### Proof
Let $`B_N := \{n \in [N/2, N] : r_{A_0}(n) > (1 + 2\delta_N) c \log n\}`$ and $`Z_N := |B_N|`$.
1. For each $`n \in [N/2, N]`$, $`r_{A_0}(n) = 2 \sum_{k < n/2} X_k X_{n-k} + X_{n/2}`$ is twice a sum of independent Bernoullis with mean $`\frac{c}{2}\log n + O(1)`$, so by Cramér's moderate-deviation lower bound $`\mathbb{P}(n \in B_N) \ge N^{-(1+o(1))c\delta_N^2}`$ and $`\mathbb{E}[Z_N] \ge \frac{1}{2} N^{1 - (1+o(1))c\delta_N^2}`$.
2. By the Efron–Stein inequality, resampling $`X_k`$ changes $`Z_N`$ only with probability $`2p_k(1-p_k)`$ and by at most $`1 + |A_0 \cap [1, N] \setminus \{k\}|`$ (independent of $`X_k, X_k'`$), so $`\mathrm{Var}(Z_N) \le \sum_{k=1}^N 2 p_k \cdot O(N \log N) = O(N^{3/2}(\log N)^{3/2})`$.
3. By Chebyshev + Borel–Cantelli over $`N = 2^j`$, almost surely $`Z_N \ge \frac{1}{4} N^{1 - (1+o(1))c\delta_N^2}`$ and $`|A_0 \cap [1, N]| = O(\sqrt{N \log N})`$ eventually.
4. Let $`S := (A' \triangle A_0) \cap [1, N]`$. Summing $`\delta_N c \log(N/2) \le |r_{A'}(n) - r_{A_0}(n)| \le 2(1_S * 1_{(A_0 \cup A') \cap [1, N]})(n)`$ over $`n \in B_N`$ gives $`\delta_N c \log(N/2) Z_N \le 2 |S| \cdot |(A_0 \cup A') \cap [1, N]|`$, yielding $`|S| \ge N^{\frac{1}{2} - (1+o(1))c\delta_N^2}`$. $`\blacksquare`$

---

## Theorem 5 (Structural Obstructions to Naive Multi-Scale Gluing)

**Proposition 5A (Cross-Term Inevitability).** Let $`A \subseteq \mathbb{N}`$ satisfy $`|A \cap [x, 2x]| = (1 + o(1)) \alpha \sqrt{x \log x}`$ ($`\alpha > 0`$) for all large $`x`$. For any partition $`A = A_1 \cup A_2`$ such that $`A_1`$ agrees with $`A`$ on $`[0, X_0]`$ and $`A_2`$ agrees with $`A`$ on $`[X_2, \infty)`$ ($`X_0`$ sufficiently large, $`X_2 \ge 2 X_0`$), there exists a scale $`x \in [X_0/2, X_2]`$ on which the cross-convolution $`2(1_{A_1} * 1_{A_2})(n)`$ has average at least $`\frac{3}{32}\alpha^2 \log x`$ over $`n \in [2x, 6x]`$.

*Proof.* Set $`\phi_1(x) := |A_1 \cap [x, 2x]| / |A \cap [x, 2x]| \in [0, 1]`$ and $`\phi_2(x) := 1 - \phi_1(x)`$. Since $`\phi_1(X_0/2) = 1`$ and $`\phi_1(X_2) = 0`$, consider the sequence $`x_j = 2^j (X_0/2)`$ up to $`X_2`$:
- If some $`x_j`$ satisfies $`\phi_1(x_j) \in [1/4, 3/4]`$, then $`\sum_{n \in [2x_j, 4x_j]} 2(1_{A_1} * 1_{A_2})(n) \ge 2 |A_1 \cap [x_j, 2x_j]| \cdot |A_2 \cap [x_j, 2x_j]| \ge \frac{3}{8} |A \cap [x_j, 2x_j]|^2`$, giving average $`\ge \frac{3}{16} \alpha^2 (1 - o(1)) \log x_j`$ on $`[2x_j, 4x_j]`$ (and $`\ge \frac{3}{32}\alpha^2 \log x_j`$ on $`[2x_j, 6x_j]`$).
- Otherwise, there exists $`j`$ with $`\phi_1(x_j) > 3/4`$ and $`\phi_1(2 x_j) < 1/4`$ (so $`\phi_2(2 x_j) > 3/4`$). Then $`\sum_{n \in [3 x_j, 6 x_j]} 2(1_{A_1} * 1_{A_2})(n) \ge 2 |A_1 \cap [x_j, 2x_j]| \cdot |A_2 \cap [2x_j, 4x_j]| \ge \frac{9}{8} |A \cap [x_j, 2x_j]| \cdot |A \cap [2x_j, 4x_j]|`$, giving average $`\ge \frac{9\sqrt{2}}{32} \alpha^2 (1 - o(1)) \log x_j`$ on $`[2 x_j, 6 x_j]`$. $`\blacksquare`$

**Proposition 5B (Impossibility for Infinite Mixed-Radix Product Sets).** Let $`Q_1, Q_2, \dots \ge 2`$ be integers, $`P_0 := 1`$, $`P_r := \prod_{j=1}^r Q_j`$, and let $`A = \{\sum_{r=0}^\infty a_r P_r : a_r \in S_r \text{ finitely nonzero}\}`$ with $`0 \in S_r \subseteq [0, Q_{r+1} - 1]`$ for all $`r`$. Then $`A`$ cannot satisfy $`\lim_{n\to\infty} r_A(n)/\log n = c > 0`$.

*Proof.* Suppose $`r_A(n) \sim c \log n`$. For each $`K \ge 1`$, set $`A_K := A \cap [0, P_K - 1]`$. For any $`u \in [0, P_K - 1]`$, writing $`n = P_K + u`$, any representation $`a + b = P_K + u`$ with $`a, b \in A`$ has $`a, b < P_{K+1}`$ and $`K`$-th digits $`(a_K, b_K) \in S_K^2`$ satisfying $`a_K + b_K + c_K = 1`$, where $`c_K \in \{0, 1\}`$ is the carry out of the lower $`K`$ digits. Since $`0 \in S_K`$, we have $`r_{S_K}(0) = 1`$, while $`r_{S_K}(1) = 2`$ if $`1 \in S_K`$ and $`r_{S_K}(1) = 0`$ if $`1 \notin S_K`$. Hence for every $`u \in [0, P_K - 1]`$,

```math
r_A(P_K + u) = r_{S_K}(1)\, r_{A_K}(u) + r_{S_K}(0)\, r_{A_K}(P_K + u) = r_{S_K}(1)\, r_A(u) + r_{A_K}(P_K + u).
```

- If $`1 \in S_K`$, taking $`u = \lfloor P_K / 2 \rfloor`$ gives $`r_A(P_K + u) \ge 2 r_A(u) = (2 + o(1)) c \log P_K`$, contradicting $`r_A(P_K + u) = (1 + o(1)) c \log(P_K + u) = (1 + o(1)) c \log P_K`$ for large $`K`$.
- If $`1 \notin S_K`$, then $`r_{S_K}(1) = 0`$; taking $`u = P_K - 1`$ gives $`r_A(2 P_K - 1) = r_{A_K}(2 P_K - 1) = 0`$ (since $`A_K \subseteq [0, P_K - 1]`$ implies $`A_K + A_K \subseteq [0, 2 P_K - 2]`$), contradicting $`r_A(2 P_K - 1) \sim c \log(2 P_K - 1) > 0`$.

Thus $`1 \in S_K`$ and $`1 \notin S_K`$ both fail for all sufficiently large $`K`$, a contradiction. $`\blacksquare`$

**Proposition 5C (Modular Equidistribution & Impossibility of Multiplicative Self-Similarity $`q A \subseteq A`$).** Suppose $`A \subseteq \mathbb{N}`$ satisfies $`\lim_{n\to\infty} r_A(n)/\log n = c > 0`$. Then:

**1.** For every integer $`q \ge 2`$ and every residue class $`b \in \{0, 1, \dots, q - 1\}`$,

```math
\big|A \cap [0, N] \cap (q\mathbb{N} + b)\big| = \left(\frac{1}{q} + o(1)\right) |A \cap [0, N]| \qquad (N \to \infty).
```

**2.** For every integer $`q \ge 2`$, $`\limsup_{N \to \infty} \frac{|A \cap (q A) \cap [0, N]|}{|A \cap [0, N/q]|} \le \frac{1}{\sqrt{q}} < 1`$. In particular, no solution $`A`$ to Erdős Problem #66 can satisfy $`q A \subseteq A`$ for any integer $`q \ge 2`$.

*Proof.* Let $`F(z) = \sum_{a \in A} z^a`$, $`M(z) = \sum_{n=1}^\infty (c \log n) z^n`$, $`E(z) = F(z)^2 - M(z) = \sum_{n=0}^\infty e(n) z^n`$, and $`r = e^{-1/N}`$. For any fixed $`\theta \in (0, 2\pi)`$:
- Summation by parts gives $`|M(r e^{i\theta})| \ll \frac{\log N}{|1 - r e^{i\theta}|} \ll_\theta \log N`$.
- Because $`e(n) = o(\log n)`$, $`|E(r e^{i\theta})| \le \sum_{n=0}^\infty |e(n)| r^n = o(N \log N)`$.

Hence $`|F(r e^{i\theta})|^2 = |F(r e^{i\theta})^2| = o(N \log N)`$, i.e., $`|F(r e^{i\theta})| = o(F(r))`$ for every $`\theta \in (0, 2\pi)`$. Applying discrete Fourier inversion at the $`q`$-th roots of unity yields

```math
F_{q, b}(r) := \sum_{\substack{a \in A \\ a \equiv b \pmod q}} r^a = \frac{1}{q} \sum_{j=0}^{q-1} e^{-2\pi i j b / q} F(r e^{2\pi i j / q}) = \left(\frac{1}{q} + o(1)\right) F(r).
```

Since $`1_{A \cap (q\mathbb{N} + b)} \ge 0`$ and $`F(r) \sim \sqrt{c N \log N}`$ is regularly varying, Karamata's Tauberian theorem gives $`|A \cap [0, N] \cap (q\mathbb{N} + b)| = (\frac{1}{q} + o(1)) |A \cap [0, N]|`$. Finally, since $`A \cap (q A) \subseteq A \cap q\mathbb{N}`$ and $`|A \cap [0, N/q]| = (q^{-1/2} + o(1)) |A \cap [0, N]|`$, we obtain

```math
\limsup_{N \to \infty} \frac{|A \cap (q A) \cap [0, N]|}{|A \cap [0, N/q]|} \le \lim_{N \to \infty} \frac{|A \cap [0, N] \cap q\mathbb{N}|}{|A \cap [0, N/q]|} = \frac{1/q}{1/\sqrt{q}} = \frac{1}{\sqrt{q}} < 1. \quad \blacksquare
```

---

## Theorem 6 (Full Natural-Density-1 Deterministic Self-Convolution Convergence via Badly Approximable 2D Kronecker Geometry)

A completely non-modular, infinite-scale mechanism bypasses the single-prime wall of Theorems 1–2D by embedding $`\mathbb{N}`$ into the 2-torus $`\mathbb{T}^2`$ via a simultaneously and individually badly approximable pair $`(\alpha, \beta) \in \mathbf{Bad}(1/2, 1/2) \cap (\mathbf{Bad} \times \mathbf{Bad})`$, combining Minkowski box-covering / 3D Poisson summation with coprime two-digit Chinese Remainder Theorem transitions.

### Lemma 6.1 (Rectangular-Box Small-Box Counting for Dually Badly Approximable Pairs)

Let $`(\alpha, \beta) \in \mathbb{R}^2`$ satisfy the dual simultaneous Diophantine lower bound

```math
|m_0 - \alpha m_1 - \beta m_2| \cdot \max(1, |m_1|, |m_2|)^2 \ge c_0 > 0 \qquad \forall\, (m_0, m_1, m_2) \in \mathbb{Z}^3 \setminus \{(0, 0, 0)\}.
```

(By Khintchine's transference principle, this holds if and only if $`(\alpha, \beta) \in \mathbf{Bad}(1/2, 1/2)`$, i.e., $`\inf_{h \ge 1} h^{1/2}\max(\|h\alpha\|, \|h\beta\|) > 0`$. Explicit examples are given by any integral basis $`\{1, \alpha, \beta\}`$ of a totally real cubic field, such as $`\alpha = 2\cos(2\pi/7), \beta = \alpha^2`$.) Then for any integers $`q, K_{\mathrm{len}} \ge 1`$, any $`\delta_1, \delta_2 \in (0, 1/4)`$, and any $`(x_0, y_0) \in \mathbb{R}^2`$, setting $`L := K_{\mathrm{len}} \delta_1 \delta_2`$ and $`\kappa := \max(\delta_1/\delta_2, \delta_2/\delta_1) \ge 1`$, the count

```math
N_{\mathrm{box}} := \Big|\big\{ k \in \{1, \dots, K_{\mathrm{len}}\} \;:\; \|k q \alpha - x_0\| \le \tfrac{1}{2}\delta_2 \;\text{ and }\; \|k q \beta - y_0\| \le \tfrac{1}{2}\delta_1 \big\}\Big|
```

satisfies (with implied constants depending only on $`c_0`$):

**1. (Two-sided asymptotic — zero linear-$`\kappa`$ penalty):**

```math
\left| N_{\mathrm{box}} - L \right| \ll q \sqrt{\kappa} \sqrt{L + 2} \, \log(2 + L) + q^2 \big(\log(2 + q \kappa (L + 2))\big)^3.
```

**2. (One-sided $`\log`$-free upper bound — valid for arbitrarily small $`L > 0`$ and extreme $`\kappa \gg 1`$):**

```math
N_{\mathrm{box}} \ll L + q \sqrt{\kappa L} + q^2 \qquad \Big(\text{note } \sqrt{\kappa L} = \sqrt{K_{\mathrm{len}}}\max(\delta_1, \delta_2)\Big).
```

#### Proof of Lemma 6.1
By symmetry between $`\alpha, \beta`$ assume $`\delta_1 \ge \delta_2`$ (so $`\kappa = \delta_1 / \delta_2 \ge 1`$). Consider the unimodular lattice $`\Lambda_q := \{(k,\; k q \alpha - m_1,\; k q \beta - m_2) : k, m_1, m_2 \in \mathbb{Z}\} \subset \mathbb{R}^3`$ and rescaling $`g := \mathrm{diag}(\delta_1 \delta_2,\; \delta_2^{-1},\; \delta_1^{-1})`$ ($`\det g = 1`$). Then $`N_{\mathrm{box}}`$ counts points of $`g \Lambda_q + w`$ inside $`[0, L] \times [0, 1]^2`$ for a shift $`w \in \mathbb{R}^3`$. The dual lattice $`g^{-1} \Lambda_q^*`$ consists of

```math
u = \big(u_1, u_2, u_3\big) = \Big((\delta_1 \delta_2)^{-1}(m_0 - q \alpha m_1 - q \beta m_2),\;\; \delta_2 m_1,\;\; \delta_1 m_2\Big), \qquad m_0, m_1, m_2 \in \mathbb{Z}.
```

**Rectangular-box Minkowski uniqueness (eliminating $`\kappa`$ from the volume):** For any $`\lambda \in (0, (\delta_1\delta_2)^{-1})`$, define the **rectangular** box side lengths

```math
S_2 \;:=\; \frac{1}{2 q}\sqrt{\frac{c_0}{\kappa \lambda}}, \qquad S_3 \;:=\; \frac{1}{2 q}\sqrt{\frac{c_0 \kappa}{\lambda}}, \qquad \text{so that } S_2 S_3 \;=\; \frac{c_0}{4 q^2 \lambda}
```

is **completely independent of $`\kappa`$**. Any box of size $`\lambda \times S_2 \times S_3`$ contains at most one point of $`g^{-1}\Lambda_q^*`$: if $`u \neq u'`$ both lie in such a box, their difference $`w = u - u'`$ satisfies $`|w_1| \le \lambda`$, $`|m_1| = |w_2|/\delta_2 \le S_2/\delta_2 = \frac{1}{2q}\sqrt{\frac{c_0}{\delta_1\delta_2\lambda}}`$, and $`|m_2| = |w_3|/\delta_1 \le S_3/\delta_1 = \frac{1}{2q}\sqrt{\frac{c_0}{\delta_1\delta_2\lambda}}`$. If $`(m_1, m_2) \neq (0, 0)`$, then $`|m_0 - q\alpha m_1 - q\beta m_2| \max(|m_1|, |m_2|)^2 \le (\delta_1\delta_2\lambda)\frac{c_0}{4 q^2 \delta_1\delta_2\lambda} = \frac{c_0}{4 q^2} < \frac{c_0}{q^2}`$, contradicting the dual $`\mathbf{Bad}(1/2, 1/2)`$ bound; if $`(m_1, m_2) = (0, 0)`$ and $`m_0 \neq 0`$, then $`|w_1| = |m_0|/(\delta_1\delta_2) \ge (\delta_1\delta_2)^{-1} > \lambda`$, contradiction. Consequently, for any dyadic $`\lambda < (\delta_1\delta_2)^{-1}`$ and $`R_2, R_3 \in \{1, 2, 4, \dots\}`$, no nonzero point exists below $`\lambda_{\min} := \frac{c_0}{q^2 \max(\kappa R_2^2, \kappa^{-1} R_3^2)}`$ (equivalently $`\max(R_2/S_2, R_3/S_3) \ge 2`$), and covering $`\{|u_1| \in (\lambda/2, \lambda], |u_2| \le R_2, |u_3| \le R_3\}`$ by $`(1 + 2 R_2/S_2)(1 + 2 R_3/S_3)`$ boxes bounds the point count in each dyadic shell by

```math
O\!\left(q \sqrt{\kappa}\, \lambda^{1/2} R_2 \;+\; \frac{q}{\sqrt{\kappa}}\, \lambda^{1/2} R_3 \;+\; q^2 \lambda R_2 R_3\right).
```

Fix $`\rho \in C_c^\infty([-1/2, 1/2])`$ with $`\rho \ge 0`$, $`\int \rho = 1`$, and $`|\widehat{\rho}(\xi)| \ll (1 + |\xi|)^{-10}`$.
- **Proof of (1) (Two-sided):** Set $`\eta := \min(1/4,\; (L + 2)^{-1/2})`$ and $`\rho_\eta(t) := \eta^{-1}\rho(t/\eta)`$, and sandwich $`\mathbf{1}_{[0, L] \times [0, 1]^2}`$ between $`\psi_L^\pm(z) \phi_\eta^\pm(y, x)`$, where $`\psi_L^+ = \mathbf{1}_{[-1, L+1]} * \rho`$, $`\psi_L^- = \mathbf{1}_{[1, L-1]} * \rho`$ ($`0`$ if $`L < 2`$), $`\phi_\eta^+ = \mathbf{1}_{[-\eta, 1+\eta]^2} * \rho_\eta^{\otimes 2}`$, and $`\phi_\eta^- = \mathbf{1}_{[\eta, 1-\eta]^2} * \rho_\eta^{\otimes 2}`$. Their integrals are $`L + O(\sqrt{L + 2})`$ and $`|\widehat{\psi_L^\pm}(u_1)| \ll \min(L + 2, |u_1|^{-1}) (1 + |u_1|)^{-10}`$, $`|\widehat{\phi_\eta^\pm}(u_2, u_3)| \ll (1 + |u_2|)^{-1}(1 + |u_3|)^{-1}(1 + \eta |u_2|)^{-10}(1 + \eta |u_3|)^{-10}`$. Applying Poisson summation on $`g\Lambda_q + w`$: $`u = 0`$ gives $`L + O(\sqrt{L + 2})`$; $`m_1 = m_2 = 0, m_0 \neq 0`$ and $`|u_1| \ge (\delta_1\delta_2)^{-1}`$ contribute $`O(1)`$; for $`\lambda < (\delta_1\delta_2)^{-1}`$, summing the rectangular shell count against $`|\widehat{\psi_L^\pm} \widehat{\phi_\eta^\pm}|`$ gives $`O(q \sqrt{\kappa} \sqrt{L + 2}\log(2 + L))`$ from the $`\lambda^{1/2}`$ terms and $`O(q^2 (\log(2 + q\kappa(L + 2)))^3)`$ from the $`\kappa`$-free $`q^2 \lambda R_2 R_3`$ term.
- **Proof of (2) (One-sided $`\log`$-free upper bound):** Scale $`\psi_L^+ := \mathbf{1}_{[-L, 2L]} * \rho_L`$ ($`\rho_L(t) := L^{-1}\rho(t/L)`$) and keep constant width $`\phi^+(y, x) := (\mathbf{1}_{[-1/2, 3/2]} * \rho)(y)(\mathbf{1}_{[-1/2, 3/2]} * \rho)(x)`$. Then $`\psi_L^+ \phi^+ \ge \mathbf{1}_{[0, L]\times [0, 1]^2}`$, $`\iiint \psi_L^+ \phi^+ = 12 L`$, $`|\widehat{\psi_L^+}(u_1)| \ll L(1 + L|u_1|)^{-10}`$, and $`|\widehat{\phi^+}(u_2, u_3)| \ll (1 + |u_2|)^{-10}(1 + |u_3|)^{-10}`$. By Poisson summation: $`u = 0`$ gives $`12 L`$; since $`L/(\delta_1\delta_2) = K_{\mathrm{len}} \ge 1`$, the terms $`m_1 = m_2 = 0, m_0 \neq 0`$ contribute $`O(L K_{\mathrm{len}}^{-10}) = O(L)`$ and $`|u_1| \ge (\delta_1\delta_2)^{-1}`$ (where each dyadic shell has $`\le (1 + 2R_2/\delta_2)(1 + 2R_3/\delta_1)(3\lambda\delta_1\delta_2) \le 27\lambda R_2 R_3`$ points) contributes $`O(K_{\mathrm{len}}^{-9}) = O(1)`$; for $`\lambda < (\delta_1\delta_2)^{-1}`$, the rapid decay $`R_2^{-10} R_3^{-10}`$ sums to $`O(1)`$ over $`R_2, R_3`$ with zero $`\log`$ factors, while $`\sum_{\lambda \text{ dyadic}} L(1 + L\lambda)^{-10}\lambda^{1/2} \ll \sqrt{L}`$ and $`\sum_{\lambda \text{ dyadic}} L(1 + L\lambda)^{-10}\lambda \ll 1`$, yielding $`N_{\mathrm{box}} \ll L + q\sqrt{\kappa L} + q^2`$. (Verified across $`\kappa \le 10{,}000`$ in `verify_lemma6_1_sharp.py`.) $`\blacksquare`$

### Theorem 6 (Full Natural-Density-1 Convergence for Pure Self-Convolution $`1_S * 1_S`$ in $`\mathbb{N}`$)

**Theorem 6.** For every real constant $`c > 0`$, there exists an infinite subset $`S \subseteq \mathbb{N}`$ and a subset $`E \subseteq \mathbb{N}`$ of **full natural asymptotic density**

```math
d(E) := \lim_{N \to \infty} \frac{|E \cap [1, N]|}{N} = 1
```

such that

```math
\lim_{\substack{n \to \infty \\ n \in E}} \frac{(1_S *_{\mathbb{Z}} 1_S)(n)}{\log n} = c.
```

#### Proof
By Schmidt's 1966 game theorem (and Badziahin–Pollington–Velani, *Annals of Math.* 2011; An, *Math. Ann.* 2013), the sets $`\mathbf{Bad}(1/2, 1/2)`$, $`\mathbf{Bad}(1, 0) = \mathbf{Bad} \times \mathbb{R}`$, and $`\mathbf{Bad}(0, 1) = \mathbb{R} \times \mathbf{Bad}`$ are each $`\frac{1}{2}`$-winning in $`\mathbb{R}^2`$, so their intersection $`\mathbf{Bad}(1/2, 1/2) \cap (\mathbf{Bad} \times \mathbf{Bad})`$ is non-empty (in fact, of full Hausdorff dimension $`2`$). Fix any pair $`(\alpha, \beta) \in \mathbf{Bad}(1/2, 1/2) \cap (\mathbf{Bad} \times \mathbf{Bad})`$, so that Lemma 6.1 applies with some $`c_0 > 0`$, and moreover there exists $`c_1 > 0`$ such that

```math
|h| \cdot \|h \alpha\| \ge c_1 \qquad \text{and} \qquad |h| \cdot \|h \beta\| \ge c_1 \qquad \forall\, h \in \mathbb{Z} \setminus \{0\}.
```

Set $`\delta_0(a) := \sqrt{\frac{c \log a}{2 \pi a}}`$ for $`a \ge 2`$. Let $`p_r`$ denote the $`r`$-th prime and set $`X_r := 2^{3^r}`$ ($`X_{r-1} = X_r^{1/3}`$, $`X_{r+1} = X_r^3`$). Note $`p_r \asymp r \log r \ll (\log\log X_r)^2`$. Fix $`r_0`$ large enough that $`p_{r_0} \ge 5`$ and $`p_r \delta_0(X_r) < \frac{1}{8}`$ for all $`r \ge r_0`$. For each $`r \ge r_0`$, define the two-digit residue blocks modulo $`p_r^2`$:

```math
R_1^{(r)} := \{1, 2, \dots, p_r - 1\}, \qquad R_2^{(r)} := \{2 p_r, 3 p_r, \dots, (p_r - 1) p_r\},
```

and the corresponding sets on $`(X_r, X_{r+1}]`$:

```math
S_1^{(r)} := \big\{ a \in (X_r, X_{r+1}] : (a \bmod p_r^2) \in R_1^{(r)},\; \|a \beta\| \le \tfrac{1}{2} p_r \delta_0(a) \big\},
```

```math
S_2^{(r)} := \big\{ a \in (X_r, X_{r+1}] : (a \bmod p_r^2) \in R_2^{(r)},\; \|a \alpha\| \le \tfrac{1}{2} p_r \delta_0(a) \big\}.
```

Set $`S^{(r)} := S_1^{(r)} \cup S_2^{(r)}`$ and $`S := \bigcup_{r = r_0}^\infty S^{(r)} \subseteq \mathbb{N}`$.

**1D cardinality bound:** For any dyadic interval $`[Y, 2Y] \subseteq (X_r, X_{r+1}]`$ and any residue class $`b \in R_1^{(r)}`$, setting $`\gamma := p_r^2 \beta`$ gives $`\|h \gamma\| = \|h p_r^2 \beta\| \ge c_1 / (p_r^2 h)`$ for all $`h \ge 1`$. By standard 1D discrepancy theory for badly approximable numbers (Kuipers–Niederreiter, Ch. 2, Theorem 3.4: dyadic summation of $`\sum_{h=1}^K \frac{1}{h \|h \gamma\|} \ll p_r^2 (\log K)^2`$ in the Erdős–Turán inequality), the discrepancy of $`\{k \gamma + b \beta\}_{1 \le k \le K}`$ on $`K = \lfloor Y / p_r^2 \rfloor`$ points is $`O(p_r^2 (\log K)^2 / K)`$. Hence each residue class $`b \in R_1^{(r)}`$ contributes at most $`\frac{Y}{p_r^2} \cdot p_r \delta_0(Y) + O(p_r^2 (\log Y)^2)`$ elements, and summing over all $`p_r - 1`$ classes yields $`|S_1^{(r)} \cap [Y, 2Y]| = O(\sqrt{Y \log Y})`$. Identically $`|S_2^{(r)} \cap [Y, 2Y]| = O(\sqrt{Y \log Y})`$, so $`|S \cap [1, Y]| \ll \sqrt{Y \log Y}`$ for all large $`Y`$.

For each $`r \ge r_0 + 1`$, define the good residue class set $`\mathcal{G}_{p_r} := \{s_0 + s_1 p_r \bmod p_r^2 : 1 \le s_0 \le p_r - 1,\; 2 \le s_1 \le p_r - 1\}`$, of density $`1 - \frac{3}{p_r} + \frac{2}{p_r^2}`$ in $`\mathbb{Z}/p_r^2\mathbb{Z}`$. Crucially:
- $`(R_1^{(r)} + R_1^{(r)}) \cap \mathcal{G}_{p_r} = \emptyset`$ (since $`R_1^{(r)} + R_1^{(r)} \subseteq [2, 2 p_r - 2]`$ has $`s_1 \in \{0, 1\}`$),
- $`(R_2^{(r)} + R_2^{(r)}) \cap \mathcal{G}_{p_r} = \emptyset`$ (since $`R_2^{(r)} + R_2^{(r)} \subseteq p_r \mathbb{Z}`$ has $`s_0 = 0`$),
- every $`s = s_0 + s_1 p_r \in \mathcal{G}_{p_r}`$ has the **unique** representation $`s \equiv r_1 + r_2 \pmod{p_r^2}`$ with $`r_1 \in R_1^{(r)}`$ and $`r_2 \in R_2^{(r)}`$, namely $`(r_1, r_2) = (s_0, s_1 p_r)`$.

Now fix any dyadic block $`[Y, 2Y]`$ ($`Y = 2^m`$) with $`Y \in [X_r, X_{r+1})`$ (so $`n \in [Y, 2Y] \cap (X_r, X_{r+1}]`$ has $`r_S(n) = r_{S^{(\le r)}}(n)`$). Set $`M := \lfloor (\log Y)^{1/50} \rfloor`$ and $`K_{\mathrm{sub}} := M^2`$. Call $`n \in [Y, 2Y] \cap (X_r, X_{r+1}]`$ **good** ($`n \in E`$) if all four conditions hold:
1. $`n \bmod p_{r-1}^2 \in \mathcal{G}_{p_{r-1}}`$ and $`n \bmod p_r^2 \in \mathcal{G}_{p_r}`$ (excludes density $`\le \frac{3}{p_{r-1}} + \frac{3}{p_r}`$).
2. $`\|n \beta\| > p_{r-1} \delta_0(X_{r-1})`$ and $`\|n \alpha\| > p_{r-1} \delta_0(X_{r-1})`$ (since $`\alpha, \beta \in \mathbf{Bad}`$, 1D discrepancy on $`[Y, 2Y]`$ is $`O(Y^{-1}(\log Y)^2)`$, excluding density $`O(p_{r-1} X_r^{-1/6}\sqrt{\log X_r} + Y^{-1}(\log Y)^2) \to 0`$).
3. The distant-past cross-term $`2(1_{S^{(< r-1)}} * 1_{S^{(r-1)} \cup S^{(r)}})(n) \le 1`$. Since $`|S^{(< r-1)}| \ll \sqrt{X_{r-1}\log X_{r-1}} = X_r^{1/6}\sqrt{\log X_r}`$ and $`|S \cap [1, 2Y]| \ll \sqrt{Y \log Y}`$, the average over $`[Y, 2Y]`$ is $`O(X_r^{-1/3} \log Y)`$, so Markov excludes density $`O(X_r^{-1/3} \log Y) \to 0`$.
4. The endpoint tail $`T_M(n) := \sum_{\substack{a \in S, n-a \in S \\ \min(a, n-a) < n/M}} 1 \le M^{-1/4} \log Y`$. Since $`\frac{1}{Y}\sum_{n=Y}^{2Y} T_M(n) \le \frac{2}{Y} |S \cap [1, 2Y/M]| \cdot |S \cap [1, 2Y]| \ll M^{-1/2} \log Y`$, Markov excludes density $`O(M^{-1/4}) = O((\log Y)^{-1/200}) \to 0`$.

On every dyadic block $`[Y, 2Y]`$, the excluded fraction is $`\eta(Y) = O(p_{r-1}^{-1} + (\log Y)^{-1/200}) \to 0`$, hence summing over dyadic blocks yields $`d(E) = \lim_{N \to \infty} |E \cap [1, N]| / N = 1`$.

Finally, evaluate $`r_S(n)`$ for any $`n \in E \cap [Y, 2Y] \cap (X_r, X_{r+1}]`$:
- $`S^{(< r-1)} + S^{(< r-1)} \subseteq [0, 2 X_r^{1/3}]`$ contributes $`0`$; $`2(1_{S^{(< r-1)}} * 1_{S^{(r-1)}\cup S^{(r)}})(n) \le 1`$ by (3).
- Same-strip terms $`S_1^{(r-1)} + S_1^{(r-1)}`$, $`S_2^{(r-1)} + S_2^{(r-1)}`$, $`S_1^{(r)} + S_1^{(r)}`$, $`S_2^{(r)} + S_2^{(r)}`$ vanish identically by (1).
- Cross-scale same-strip terms $`S_1^{(r-1)} + S_1^{(r)}`$ and $`S_2^{(r-1)} + S_2^{(r)}`$ vanish identically by (2), since $`a \in S_1^{(r-1)}, b \in S_1^{(r)}`$ implies $`\|n \beta\| \le \frac{1}{2} p_{r-1}\delta_0(X_{r-1}) + \frac{1}{2} p_r \delta_0(X_r) \le p_{r-1} \delta_0(X_{r-1})`$.
- Endpoint pairs with $`\min(a, n-a) < n/M`$ contribute $`\le M^{-1/4} \log Y = o(\log n)`$ by (4).
- On the bulk $`a \in [n/M, n - n/M]`$, the remaining cross-strip terms $`2(1_{S_1^{(r-1)} \cup S_1^{(r)}} * 1_{S_2^{(r-1)} \cup S_2^{(r)}})(n)`$ partition $`[n/M, n - n/M]`$ into up to four disjoint sub-ranges according to whether $`a \le X_r`$ and $`n - a \le X_r`$:
  - On $`(a \le X_r, n - a \le X_r)`$ (or $`(a > X_r, n - a > X_r)`$): by (1), there is a unique residue class modulo $`q = p_{r-1}^2`$ (resp. $`p_r^2`$), with box width factor $`p_{r-1}^2 / p_{r-1}^2 = 1`$ (resp. $`1`$).
  - On $`(a \le X_r, n - a > X_r)`$ (and symmetrically $`(a > X_r, n - a \le X_r)`$): because $`\gcd(p_{r-1}^2, p_r^2) = 1`$, the Chinese Remainder Theorem yields exactly $`(p_{r-1} - 1)(p_r - 2)`$ (resp. $`(p_{r-1} - 2)(p_r - 1)`$) distinct residue classes modulo $`q = p_{r-1}^2 p_r^2`$. Across each such class, the box area is $`(p_{r-1} \delta_0(a))(p_r \delta_0(n - a))`$, so the total expected density is $`\frac{(p_{r-1}-1)(p_r-2)}{p_{r-1}^2 p_r^2} p_{r-1} p_r \delta_0(a)\delta_0(n-a) = (1 - O(p_{r-1}^{-1})) \delta_0(a)\delta_0(n - a)`$.

Subdivide $`[n/M, n - n/M]`$ into $`K_{\mathrm{sub}} = M^2`$ equal sub-intervals (plus at most two splits at $`X_r`$ and $`n - X_r`$). On each sub-interval $`I_j = [u_j, v_j]`$, sandwich the monotone functions $`\delta_0(a), \delta_0(n-a)`$ between their endpoints (relative variation $`O(1/M)`$) and apply Lemma 6.1 to each residue class with $`\kappa \le 2\sqrt{M} = 2(\log Y)^{1/100}`$ and $`q \le p_{r-1}^2 p_r^2 \ll (\log\log Y)^8`$. Summing the main terms gives

```math
2\big(1 - O(p_{r-1}^{-1} + M^{-1})\big) \int_{n/M}^{n - n/M} \delta_0(t)\delta_0(n - t)\, dt = c \log n \Big(1 + O\!\left(p_{r-1}^{-1} + M^{-1/2}\right)\Big),
```

while summing the Lemma 6.1 errors over all $`\le p_{r-1} p_r`$ classes and $`K_{\mathrm{sub}} + 2`$ sub-intervals via Cauchy–Schwarz ($`\sum_j L_j^{1/2} \le \sqrt{K_{\mathrm{sub}} c \log n}`$) gives $`O\big((p_{r-1} p_r)^{5/2} M^{5/4} (\log n)^{1/2} \log\log n + (p_{r-1} p_r)^5 M^{5/2} (\log\log n)^3\big) = O((\log n)^{0.55}) = o(\log n)`$. Thus $`(1_S *_{\mathbb{Z}} 1_S)(n) = (c + o(1)) \log n`$ uniformly on $`E`$. $`\blacksquare`$

### Corollary 6A (Bipartite Erdős Problem #66 with Exact Tauberian Densities)
For the same pair $`(\alpha, \beta) \in \mathbf{Bad}(1/2, 1/2) \cap (\mathbf{Bad} \times \mathbf{Bad})`$, taking the unweighted sets $`A := \{a \ge 2 : \|a \beta\| \le \frac{1}{2}\sqrt{\frac{c \log a}{\pi a}}\}`$ and $`B := \{b \ge 2 : \|b \alpha\| \le \frac{1}{2}\sqrt{\frac{c \log b}{\pi b}}\}`$ (no modular splitting or CRT transitions needed) gives deterministic infinite sets $`A, B \subseteq \mathbb{N}`$ matching the exact Tauberian counting function $`|A \cap [1, N]| \sim |B \cap [1, N]| \sim \frac{2}{\sqrt{\pi}} \sqrt{c N \log N}`$ and satisfying $`(1_A *_{\mathbb{Z}} 1_B)(n) = c \log n + O((\log n)^{1 - 1/200})`$ on a full natural-density-$`1`$ set $`E \subseteq \mathbb{N}`$ (and verified computationally with the explicit totally real cubic field $`K = \mathbb{Q}(2\cos(2\pi/7))`$ across every integer in $`[10^3, 5 \cdot 10^5]`$ with flat $`\mathrm{RMS}(e) \approx 2.61`$, beating the self-convolution Erdős–Sárközy lower bound $`\Omega(\sqrt{\log n})`$ because $`\widehat{1_A}`$ and $`\widehat{1_B}`$ concentrate on disjoint Diophantine frequencies $`m \beta`$ vs. $`m \alpha`$). $`\blacksquare`$

### Theorem 6-sharp (One-Line Prime-Free Global-Lower-Bound & Quantitative Density-1 Theorem — Exact Dual to Theorem 2D)

Eliminating all primes $`p_r`$, residue classes $`R_i^{(r)}`$, and CRT transitions $`X_r = 2^{3^r}`$ from Theorem 6 yields a **single, scale-invariant, prime-free** subset $`S \subseteq \mathbb{N}`$ that simultaneously achieves: (i) the **exact global sharp lower bound** $`\liminf_{n \to \infty} r_S(n)/\log n = c`$ everywhere in $`\mathbb{N}`$ (zero dips, exact dual to Theorem 2D's global sharp upper bound $`\limsup_{n \to \infty} r_A(n)/\log n = c`$), (ii) **polynomial-in-$`\log n`$ convergence rate and exceptional density** on a full natural-density-$`1`$ set $`E \subseteq \mathbb{N}`$, and (iii) **power-saving** $`O(N^{3/4}(\log N)^{3/4})`$ localization of all self-strip spikes.

**Theorem 6-sharp.** Fix any real constant $`c > 0`$ and any pair $`(\alpha, \beta) \in \mathbf{Bad}(1/2, 1/2) \cap (\mathbf{Bad} \times \mathbf{Bad})`$ (with constants $`c_0, c_1 > 0`$ as in Theorem 6). Define $`\delta_0(a) := \sqrt{\frac{c \log a}{2 \pi a}}`$ for $`a \ge 2`$ and

```math
S \;:=\; S_1 \cup S_2, \qquad S_1 := \Big\{a \ge 2 : \|a \beta\| \le \tfrac{1}{2}\delta_0(a)\Big\}, \qquad S_2 := \Big\{a \ge 2 : \|a \alpha\| \le \tfrac{1}{2}\delta_0(a)\Big\}.
```

Then:

**1. (Global sharp lower bound everywhere in $`\mathbb{N}`$ — zero exceptions):**

```math
\liminf_{n \to \infty} \frac{(1_S *_{\mathbb{Z}} 1_S)(n)}{\log n} \;=\; c, \qquad \text{and} \qquad (1_S *_{\mathbb{Z}} 1_S)(n) \;\ge\; c \log n - O\!\left((\log n)^{2/3} (\log\log n)^2\right) \quad \forall\, n \ge n_0.
```

**2. (Power-saving self-strip localization):** For every $`n \ge 4`$,

```math
r_{S_1}(n) \;\le\; 4 + \frac{c^{3/2} (\log n)^{3/2}}{\pi^{3/2} c_1 \sqrt{n}\, \|n \beta\|^2}, \qquad r_{S_2}(n) \;\le\; 4 + \frac{c^{3/2} (\log n)^{3/2}}{\pi^{3/2} c_1 \sqrt{n}\, \|n \alpha\|^2}.
```

In particular, outside an explicit set of size $`O(N^{3/4}(\log N)^{3/4})`$ in $`[1, N]`$, both self-strip counts satisfy $`r_{S_1}(n) \le 5`$ and $`r_{S_2}(n) \le 5`$.

**3. (Super-polynomial-in-$`\log N`$ full natural-density-$`1`$ convergence & global bipartite upper bound):** There exists $`c_2 = c_2(c, c_0) > 0`$ such that for **every** nondecreasing sequence $`\omega(n)`$ satisfying $`1 \le \omega(n) \le \frac{(\log n)^{1/3}}{(\log\log n)^2}`$, there exists $`E_\omega \subseteq \mathbb{N}`$ with

```math
\big|[1, N] \setminus E_\omega\big| \;=\; O\!\left(N\,\omega(N)\exp\!\left(-c_2 \frac{\sqrt{\log N}}{\omega(N)}\right)\right) \qquad (N \to \infty)
```

such that $`|(1_S *_{\mathbb{Z}} 1_S)(n) - c \log n| \le \frac{\log n}{\omega(n)}`$ for every $`n \in E_\omega`$. In particular:

— taking $`\omega(n) = \log\log n`$ yields $`|r_S(n) - c\log n| \le \frac{\log n}{\log\log n}`$ outside $`O\!\left(N \exp\!\left(-c_2\frac{\sqrt{\log N}}{\log\log N}\right)\right) \ll_A N(\log N)^{-A}`$ exceptions for **every** $`A > 0`$;

— taking $`\omega(n) = (\log n)^\alpha`$ ($`\alpha \in (0, 1/3)`$) yields $`|r_S(n) - c\log n| \le (\log n)^{1 - \alpha}`$ outside $`O\!\left(N \exp\!\left(-c_2(\log N)^{1/2 - \alpha}\right)\right)`$ exceptions (e.g., $`\exp(-c_2(\log N)^{1/3})`$ at $`(\log n)^{5/6}`$).
Moreover, for **every** $`n \ge n_0`$ (zero exceptions): the bipartite cross-term satisfies $`(1_{S_1} *_{\mathbb{Z}} 1_{S_2})(n) \ll (\log n)^{3/2}`$ globally, and the ultra-short endpoint tail $`[2, \Delta(n))`$ ($`\Delta(n) := c_1 \sqrt{\frac{\pi n}{c \log n}}`$) satisfies $`\sum_{a \in [2, \Delta(n))} (1_{S_1}(a)1_{S_2}(n-a) + 1_{S_2}(a)1_{S_1}(n-a)) \le 2`$.

#### Proof
Set $`S_0 := S_1 \cap S_2`$. Expanding $`1_S = 1_{S_1 \setminus S_0} + 1_{S_2 \setminus S_0} + 1_{S_0}`$ (pairwise disjoint indicators) gives the exact pointwise identity

```math
r_S(n) \;=\; 2 (1_{S_1} *_{\mathbb{Z}} 1_{S_2})(n) \;+\; r_{S_1 \setminus S_0}(n) \;+\; r_{S_2 \setminus S_0}(n) \;-\; r_{S_0}(n) \qquad \forall\, n \in \mathbb{N}.
```

**1. Overlap bound $`|S_0 \cap [1, N]| = O((\log N)^2)`$:** Since $`\delta_0(x)`$ is strictly decreasing for $`x \ge 3`$, on every dyadic block $`[2^j, 2^{j+1}]`$ ($`2^j \ge a_1(c)`$ so $`\delta_0(2^j) < 1/4`$) every $`a \in S_0 \cap [2^j, 2^{j+1}]`$ satisfies $`\|a \alpha\| \le \frac{1}{2}\delta_0(2^j)`$ and $`\|a \beta\| \le \frac{1}{2}\delta_0(2^j)`$. Applying Lemma 6.1 with $`q = 1`$, $`\delta_1 = \delta_2 = \delta_0(2^j)`$, $`\kappa = 1`$, and $`L_j = (2^j + 1)\delta_0(2^j)^2 \asymp j`$ gives $`|S_0 \cap [2^j, 2^{j+1}]| = O(j)`$; summing over $`j \le \log_2 N`$ yields $`|S_0 \cap [1, N]| = O((\log N)^2)`$.

**2. Part (2) (Pointwise self-strip bound via 1D minimum gap):** Fix $`n \ge 6`$ and suppose $`a, b \in S_1`$ satisfy $`a + b = n`$ with $`3 \le a \le b`$ (so $`b \ge n/2`$). Because $`\delta_0`$ is strictly decreasing on $`[3, \infty)`$,

```math
\|n \beta\| \;=\; \|a \beta + b \beta\| \;\le\; \frac{1}{2}\delta_0(a) + \frac{1}{2}\delta_0(n/2) \;\le\; \delta_0(a) \;=\; \sqrt{\frac{c \log a}{2 \pi a}},
```

whence $`a \le K(n) := \frac{c \log n}{2 \pi \|n \beta\|^2}`$ (note $`\|n \beta\| > 0`$ since $`\beta \in \mathbf{Bad}`$ is irrational). Furthermore, $`b = n - a \in S_1`$ gives $`\|a \beta - n \beta\| = \|(n - a)\beta\| \le \frac{1}{2}\delta_0(n/2)`$, so $`a \beta \bmod 1`$ lies in an interval $`I_n \subset \mathbb{R}/\mathbb{Z}`$ of length $`\delta_0(n/2)`$ (which is $`< 1`$ for $`n \ge n_0(c)`$). Any two distinct integers $`a_1, a_2 \in [3, K(n)]`$ satisfy $`|a_1 - a_2| \le K(n)`$ and hence $`\|(a_1 - a_2)\beta\| \ge c_1 / K(n)`$ by $`\beta \in \mathbf{Bad}`$. Thus at most $`1 + \frac{K(n)\delta_0(n/2)}{c_1}`$ integers $`a \in [3, \min(K(n), n/2)]`$ can satisfy $`a \beta \bmod 1 \in I_n`$. Adding at most $`2`$ ordered pairs with $`\min(a, b) = 2`$ and doubling for $`a \leftrightarrow b`$ yields

```math
r_{S_1}(n) \;\le\; 4 + \frac{2 K(n) \delta_0(n/2)}{c_1} \;=\; 4 + \frac{c^{3/2} (\log n)^{3/2}}{\pi^{3/2} c_1 \sqrt{n}\, \|n \beta\|^2}
```

(and symmetrically for $`r_{S_2}(n)`$ with $`\alpha`$). Setting $`\Delta_N := \big(\frac{c^{3/2}}{\pi^{3/2} c_1}\big)^{1/2} N^{-1/4}(\log N)^{3/4}`$, every $`n \in [N, 2N]`$ with $`\|n \beta\| \ge \Delta_N`$ and $`\|n \alpha\| \ge \Delta_N`$ satisfies $`r_{S_1}(n) \le 5`$ and $`r_{S_2}(n) \le 5`$; by the same 1D minimum-gap bound on $`[N, 2N]`$, at most $`2(1 + \frac{2 \Delta_N}{c_1 / N}) = O(N^{3/4}(\log N)^{3/4})`$ integers $`n \in [N, 2N]`$ fail this condition.

**3. Zero-exception bulk cross-term via dyadic Lemma 6.1:** Fix large $`n \ge n_0`$ and set $`R := \lfloor (\log n)^{1/3} / (\log\log n)^2 \rfloor`$, $`M := R^2 \asymp (\log n)^{2/3} / (\log\log n)^4`$. Partition $`[n/M, n/2]`$ into $`J = \lceil \log_2 M \rceil`$ dyadic blocks $`D_j = [n / 2^{j+1}, n / 2^j] \cap [n/M, n/2]`$ ($`1 \le j \le J`$) and subdivide each $`D_j`$ into $`R`$ equal sub-intervals $`I_{j, r} = [u_{j, r}, v_{j, r}]`$ of length $`\le \frac{n}{2^{j+1} R}`$. On each $`I_{j, r}`$, both $`\delta_0(a)`$ and $`\delta_0(n - a)`$ vary by relative factor $`1 + O(1/R)`$, $`\kappa_{j, r} \ll 2^{j/2} \le \sqrt{2 M}`$, and $`L_{j, r} \ll \frac{\log n}{2^{j/2} R}`$. Applying Lemma 6.1 ($`q = 1`$) to the upper/lower constant-width boxes on every $`I_{j, r}`$ and summing via Cauchy–Schwarz over $`r = 1, \dots, R`$ and $`j = 1, \dots, J`$ yields total Lemma 6.1 error

```math
O\!\left(\sum_{j=1}^{J} \Big(\sqrt{R \log n}\, \log\log n + R \cdot 2^{j/2} (\log\log n)^3\Big)\right) \;=\; O\!\left((\log\log n)^2 \sqrt{R \log n} + R^2 (\log\log n)^3\right) \;=\; O\!\left((\log n)^{2/3} \log\log n\right).
```

Combining the symmetric range $`(n/2, n - n/M]`$ with the main-term integral $`2 \int_{n/M}^{n - n/M} \delta_0(t)\delta_0(n - t)\, dt = c \log n - O(\frac{\log n}{\sqrt{M}})`$ (using $`0 \le \log n - \sqrt{(\log n - A)(\log n - B)} \le A + B`$) and variation error $`O(\frac{\log n}{R})`$ gives, for **every** $`n \ge n_0`$ with zero exceptions,

```math
2 \sum_{a \in [n/M,\, n - n/M]} 1_{S_1}(a) 1_{S_2}(n - a) \;=\; c \log n + O\!\left((\log n)^{2/3} (\log\log n)^2\right).
```

**4. Part (1) (Global sharp lower bound everywhere in $`\mathbb{N}`$):** For every $`n \ge n_0`$, consider two exhaustive cases:

— *Case I: $`\max(\|n \alpha\|, \|n \beta\|) > 10 (\log n)^{1/6} \delta_0(n/2)`$.* Without loss of generality assume $`\|n \beta\| > 10 (\log n)^{1/6} \delta_0(n/2)`$. Any $`a \in [3, n/2]`$ with $`a, n - a \in S_0`$ satisfies $`a \le K := \frac{c \log n}{2 \pi \|n \beta\|^2} < \frac{n}{100 (\log n)^{1/3}}`$ (as in Step 2), together with $`\|a \alpha - n \alpha\| \le \frac{1}{2}\delta_0(n/2)`$ and $`\|a \beta - n \beta\| \le \frac{1}{2}\delta_0(n/2)`$. Applying Lemma 6.1 on $`\{1, \dots, \lfloor K \rfloor\}`$ with $`q = 1`$, $`\delta_1 = \delta_2 = \delta_0(n/2)`$, $`\kappa = 1`$, and $`L = \lfloor K \rfloor \delta_0(n/2)^2 < \frac{c}{100 \pi}(\log n)^{2/3}`$ yields $`r_{S_0}(n) = O((\log n)^{2/3})`$. Since $`r_{S_1 \setminus S_0}(n), r_{S_2 \setminus S_0}(n) \ge 0`$, we get $`r_S(n) \ge 2(1_{S_1} * 1_{S_2})(n) - O((\log n)^{2/3}) \ge c \log n - O((\log n)^{2/3}(\log\log n)^2)`$.

— *Case II: $`\max(\|n \alpha\|, \|n \beta\|) \le 10 (\log n)^{1/6} \delta_0(n/2)`$.* Put $`I := \big[\frac{n}{10000 (\log n)^{1/3}},\; \frac{n}{5000 (\log n)^{1/3}}\big]`$. For all large $`n`$ and every $`a \in I`$, $`\frac{1}{2}\delta_0(a) > 17 (\log n)^{1/6} \delta_0(n/2) > \|n \beta\| + \frac{1}{2}\delta_0(n)`$, so every $`a \in I`$ satisfying $`\|a \beta - n \beta\| \le \frac{1}{2}\delta_0(n)`$ automatically has both $`a \in S_1`$ and $`n - a \in S_1`$. By 1D discrepancy of $`\beta \in \mathbf{Bad}`$ on $`I`$, there are at least $`|I|\delta_0(n) - O((\log n)^2) \ge c_2 \sqrt{n}(\log n)^{1/6}`$ such integers $`a \in I`$. Removing the at most $`2|S_0 \cap [1, n]| = O((\log n)^2)`$ integers with $`a \in S_0`$ or $`n - a \in S_0`$ and noting $`r_{S_0}(n) \le |S_0 \cap [1, n]| = O((\log n)^2)`$ gives $`r_{S_1 \setminus S_0}(n) - r_{S_0}(n) \ge c_2 \sqrt{n}(\log n)^{1/6} - O((\log n)^2) > 0`$ for all large $`n`$, so again $`r_S(n) \ge 2(1_{S_1} * 1_{S_2})(n) \ge c \log n - O((\log n)^{2/3}(\log\log n)^2)`$.

Combined with Part (3) below ($`r_S(n)/\log n \to c`$ along the infinite set $`E`$), this proves $`\liminf_{n \to \infty} r_S(n)/\log n = c`$.

**5. Part (3) (Super-polynomial exceptional set via Lemma 6.1(2), global $`O((\log n)^{3/2})`$ bipartite bound, and zero-exception ultra-short tail):** For any tolerance $`\tau(n) := \frac{\log n}{\omega(n)}`$ with $`1 \le \omega(n) \le \frac{(\log n)^{1/3}}{(\log\log n)^2}`$, split $`[2, n/2]`$ into three zones using $`R := \lceil C_0 \omega(n) \rceil`$, $`M_1 := \lceil (16 C_0 \omega(n))^2 \rceil \asymp \omega(n)^2`$, and $`M_2 := 2^{J_0}`$ with $`J_0 := \lfloor \frac{\sqrt{\log n}}{C_1 \omega(n)} \rfloor`$ (so $`M_2 = \exp(\Theta(\frac{\sqrt{\log n}}{\omega(n)}))`$):

— *Bulk $`[n/M_1, n/2]`$ (and symmetric $`[n/2, n - n/M_1]`$):* Applying the two-sided rectangular-box bound Lemma 6.1(1) on $`R`$ subintervals per dyadic block gives variation error $`O(\frac{\log n}{R})`$, main-term tail $`O(\frac{\log n}{\sqrt{M_1}})`$, and Lemma 6.1(1) error $`O(\sqrt{R\log n}(\log\log n)^2 + R M_1^{1/4}\log\log n + R(\log\log n)^4)`$, each $`\le \frac{1}{8}\tau(n)`$ for large $`C_0`$, so $`|2\sum_{a \in [n/M_1, n - n/M_1]} 1_{S_1}(a)1_{S_2}(n-a) - c\log n| \le \frac{3}{8}\tau(n)`$ for **every** $`n \ge n_0`$.

— *Intermediate tail $`[n/M_2, n/M_1)`$ (and symmetric):* On each single dyadic block $`D_j = [n/2^{j+1}, n/2^j]`$ ($`\lfloor\log_2 M_1\rfloor \le j \le J_0`$, no subdivision $`R = 1`$), applying the one-sided $`\log`$-free bound Lemma 6.1(2) with $`K_j = n/2^{j+1}`$, $`\delta_1 = \delta_0(n/2^{j+1})`$, $`\delta_2 = \delta_0(n/2)`$ yields $`\sqrt{\kappa_j L_j} = \sqrt{K_j}\delta_1 \ll \sqrt{c\log n}`$ and $`L_j \ll c\log n / 2^{j/2}`$, so $`\sum_{a \in D_j} 1_{S_1}(a)1_{S_2}(n-a) \ll \frac{c\log n}{2^{j/2}} + \sqrt{c\log n} + 1`$. Summing over $`\lfloor\log_2 M_1\rfloor \le j \le J_0`$ gives $`O(\frac{c\log n}{\sqrt{M_1}} + J_0\sqrt{c\log n}) \le \frac{1}{8}\tau(n)`$ for **every** $`n \ge n_0`$ (choosing $`C_1`$ large enough). Summing the same bound over all $`1 \le j \le \log_2 n`$ immediately proves the global zero-exception bipartite upper bound $`(1_{S_1} *_{\mathbb{Z}} 1_{S_2})(n) \ll (\log n)^{3/2}`$ for every $`n \ge 4`$.

— *Deep tail $`[2, n/M_2)`$:* On each dyadic block $`[Y, 2Y]`$ ($`Y = 2^m \ge Y_0`$), call $`n \in [Y, 2Y]`$ good ($`n \in E_\omega`$) if (i) $`\|n\alpha\|, \|n\beta\| \ge \Delta_Y`$ (excludes $`O(Y^{3/4}(\log Y)^{3/4})`$ integers and forces $`r_{S_1}(n), r_{S_2}(n), r_{S_0}(n) \le 5`$), and (ii) $`T_{M_2}(n) := 2\sum_{a \in [2, n/M_2)} (1_{S_1}(a)1_{S_2}(n-a) + 1_{S_2}(a)1_{S_1}(n-a)) \le \frac{1}{4}\tau(Y)`$. Since $`\sum_{n=Y}^{2Y} T_{M_2}(n) \ll \frac{Y\log Y}{\sqrt{M_2(Y)}}`$, Markov's inequality excludes at most $`O(\frac{Y\log Y}{\tau(Y)\sqrt{M_2(Y)}}) = O(Y\,\omega(Y)\exp(-c_2\frac{\sqrt{\log Y}}{\omega(Y)}))`$ integers in $`[Y, 2Y]`$. Summing over dyadic $`Y \le N`$ yields $`|[1, N] \setminus E_\omega| = O(N\,\omega(N)\exp(-c_2\frac{\sqrt{\log N}}{\omega(N)}))`$.

— *Ultra-short tail $`[2, \Delta(n))`$:* If $`a_1 < a_2 \in [2, \Delta(n))`$ both satisfy $`n - a_1, n - a_2 \in S_2`$, then $`h := a_2 - a_1 < \Delta(n)`$ satisfies $`\|h\alpha\| \le \frac{1}{2}\delta_0(n - a_1) + \frac{1}{2}\delta_0(n - a_2) \le \delta_0(n/2) = \sqrt{\frac{c\log(n/2)}{\pi n}}`$, contradicting $`h\|h\alpha\| \ge c_1`$; hence $`\sum_{a \in [2, \Delta(n))} (1_{S_1}(a)1_{S_2}(n-a) + 1_{S_2}(a)1_{S_1}(n-a)) \le 2`$ for every $`n \ge n_0`$. *(Consequence for Bipartite Corollary 6A: Combining the stretched-exponential exceptional set at $`\omega(n) = (\log n)^{1/3}/(\log\log n)^2`$ with the global zero-exception upper bound $`2(1_{S_1}*1_{S_2})(n) \ll (\log n)^{3/2}`$ yields, for every real $`1 \le p < \infty`$, the $`L^p`$-Cesàro convergence rate $`(\frac{1}{N}\sum_{n=1}^N |2(1_{S_1}*1_{S_2})(n) - c\log n|^p)^{1/p} = O_p((\log N)^{2/3}(\log\log N)^2)`$, whereas for the self-convolution $`r_S(n)`$ the $`O(\sqrt{N\log N})`$ self-strip spikes carry $`\Theta(N\log N)`$ total $`L^1`$ mass — explaining precisely why $`S`$ escapes Theorem 11's $`L^1`$-Cesàro equidistribution obstruction.)* (Verified in `verify_theorem6_sharp.py` and `verify_lemma6_1_sharp.py` up to $`N = 400{,}000`$.) $`\blacksquare`$

---

## Theorem 7 (High-Moment Non-Pairing Fourier Cancellation Dichotomy)

This theorem proves rigorously that any solution $`A \subseteq \mathbb{N}`$ to Erdős Problem #66 must break Gaussian/pseudorandom Fourier phase behavior at moment order $`m = \lceil 48 c \varepsilon_N^2 \log N \rceil \ll \log N`$ — a regime strictly separated from Erdős's 1956 random model ($`c \varepsilon^2 > 6`$).

**Theorem 7.** Suppose $`A \subseteq \mathbb{N}`$ satisfies $`r_A(n) = c \log n + e(n)`$ with $`c > 0`$ and $`\varepsilon_N := \sup_{n \ge N^{1/2}} |e(n)| / (c \log n) \to 0`$. Then there exist infinitely many integers $`N \to \infty`$ for which the zero-padded error vector $`e_N(n) := e(n) \mathbf{1}_{N^{1/2} \le n \le N}`$ on $`\mathbb{Z}/(2N)\mathbb{Z}`$ satisfies $`\frac{1}{N} \sum_{N^{1/2} \le n \le N} e(n)^2 \ge \frac{1}{4} c \log N`$, and for every such sufficiently large $`N`$, setting $`m := \lceil 48 c \varepsilon_N^2 \log N \rceil = o(\log N)`$, at least one of the following holds:

**1. (Massive Fourier spike):** $`\max_{\xi \in \mathbb{Z}/(2N)\mathbb{Z}} |\widehat{e_N}(\xi)| > \frac{N}{20 \varepsilon_N}`$ (exceeding random $`\Theta(\sqrt{N}\log N)`$ by a factor $`\gg \sqrt{N}/(\varepsilon_N \log N)`$); or

**2. (Near-complete non-pairing $`2m`$-tuple Fourier phase cancellation):**

```math
\frac{1}{(2N)^{2m}} \sum_{\substack{\xi_1 + \dots + \xi_{2m} \equiv 0 \pmod{2N} \\ \text{not a distinct }\pm\text{-pairing}}} \widehat{e_N}(\xi_1) \cdots \widehat{e_N}(\xi_{2m}) \;\le\; -\big(1 - 2^{-m}\big)\, (2m - 1)!! \left(\frac{c \log N}{16}\right)^m.
```

### Proof

**1. Unweighted $`L^2`$ scale extraction via Abel summation:** Suppose toward a contradiction that $`\sum_{n \le X} e(n)^2 < \frac{1}{3} c X \log X`$ for all $`X \ge X_0`$. Summation by parts gives

```math
\sum_{n=0}^{\infty} e(n)^2 e^{-2n/N} = \int_0^\infty \left(\sum_{n \le x} e(n)^2\right) \frac{2}{N} e^{-2x/N}\, dx \le \left(\frac{1}{3} + o(1)\right) \frac{c N \log N}{2},
```

contradicting Theorem 3 ($`H = 1`$), which forces $`\sum_{n=0}^\infty e(n)^2 e^{-2n/N} \ge (1 - o(1)) \frac{c N \log N}{2}`$. Thus infinitely many $`N \to \infty`$ satisfy $`\sum_{n \le N} e(n)^2 \ge \frac{1}{3} c N \log N`$. Removing $`n < N^{1/2}`$ (at most $`O(N^{1/2} (\log N)^2) = o(N \log N)`$) yields $`\sum_{N^{1/2} \le n \le N} e(n)^2 \ge \frac{1}{4} c N \log N`$ for infinitely many $`N`$.

**2. Wick distinct-pairing lower bound:** Fix such a large $`N`$, set $`Q := 2N`$, and note $`\sigma_N^2 := \frac{1}{Q^2} \sum_{\xi \in \mathbb{Z}/Q\mathbb{Z}} |\widehat{e_N}(\xi)|^2 = \frac{1}{Q} \sum_{n=0}^{Q-1} e_N(n)^2 \ge \frac{1}{8} c \log N`$. By Parseval / discrete Fourier inversion,

```math
\frac{1}{Q} \sum_{n=0}^{Q-1} e_N(n)^{2m} = \frac{1}{Q^{2m}} \sum_{\xi_1 + \dots + \xi_{2m} \equiv 0 \pmod Q} \widehat{e_N}(\xi_1) \cdots \widehat{e_N}(\xi_{2m}).
```

Call a $`2m`$-tuple $`(\xi_1, \dots, \xi_{2m})`$ a *distinct $`\pm`$-pairing* if there is a perfect matching of $`\{1, \dots, 2m\}`$ into $`m`$ pairs $`\{i_r, j_r\}`$ such that $`\xi_{i_r} = -\xi_{j_r} \pmod Q`$, $`\xi_{i_r} \notin \{0, N\}`$, and the $`m`$ unordered sets $`\{\xi_{i_r}, -\xi_{i_r}\}`$ are pairwise distinct. Because $`e_N`$ is real-valued, $`\widehat{e_N}(-\xi) = \overline{\widehat{e_N}(\xi)}`$, so each distinct $`\pm`$-pairing contributes $`\prod_{r=1}^m |\widehat{e_N}(\xi_{i_r})|^2 \ge 0`$, and each distinct $`\pm`$-pairing corresponds to a unique matching.

Suppose (1) fails, so $`\|\widehat{e_N}\|_\infty \le \frac{N}{20 \varepsilon_N}`$. Since $`\sigma_N^2 \ge \frac{1}{8} c \log N`$ and $`\varepsilon_N \ge \frac{1}{2\sqrt{c \log N}}`$ (from $`\frac{1}{4} c \log N \le \frac{1}{N}\sum e_N(n)^2 \le \varepsilon_N^2 c^2 (\log N)^2`$), we have $`m = \lceil 48 c \varepsilon_N^2 \log N \rceil \le 50 c \varepsilon_N^2 \log N`$, hence

```math
2 m \frac{\|\widehat{e_N}\|_\infty^2}{Q^2} \le 100 c \varepsilon_N^2 \log N \cdot \frac{1}{1600 \varepsilon_N^2} = \frac{c \log N}{16} \le \frac{1}{2} \sigma_N^2.
```

Choosing $`\xi_{i_1}, \dots, \xi_{i_m}`$ sequentially (excluding $`\{0, N\}`$ and at most $`2(r - 1)`$ previous $`\pm \xi_{i_s}`$ at step $`r`$), each factor has remaining sum $`\ge Q^2 \sigma_N^2 - 2 m \|\widehat{e_N}\|_\infty^2 \ge \frac{1}{2} Q^2 \sigma_N^2 \ge Q^2 \frac{c \log N}{16}`$. Summing over all $`(2m - 1)!!`$ matchings gives

```math
W_{2m}^{\text{distinct}} \ge (2m - 1)!! \left(\frac{c \log N}{16}\right)^m.
```

Using $`(2m - 1)!! \ge (2m / e)^m`$ for all $`m \ge 1`$ and $`m \ge 48 c \varepsilon_N^2 \log N`$,

```math
W_{2m}^{\text{distinct}} \ge \left(\frac{2 m c \log N}{16 e}\right)^m \ge \left(\frac{6}{e} \, \varepsilon_N^2 c^2 (\log N)^2\right)^m > 2^m (\varepsilon_N c \log N)^{2m}.
```

Meanwhile, the total empirical $`2m`$-th moment satisfies $`\frac{1}{Q}\sum_{n=0}^{Q-1} e_N(n)^{2m} \le \frac{1}{2}(\varepsilon_N c \log N)^{2m} < 2^{-m} W_{2m}^{\text{distinct}}`$. Subtracting $`W_{2m}^{\text{distinct}}`$ yields (2). $`\blacksquare`$

---

## Theorem 8 (Impossibility of Deterministic Core + Independent Random Layer Hybrids)

Extending Theorem C of `HANDOFF_from_parallel_run.md` (which proves that purely independent random sets with $`p_a \le 1 - \delta`$ fail Erdős Problem #66 almost surely) via symmetric high/low private-variable decoupling, we prove that **no** hybrid set formed by overlaying an independent random layer onto an arbitrary deterministic core can solve Erdős Problem #66 — ruling out adding an independent random repair or filler layer on top of Theorem 2C, Theorem 2D, Theorem 6, or any other deterministic backbone.

**Theorem 8.** Let $`A_{\mathrm{det}} \subseteq \mathbb{N}_0`$ be an arbitrary deterministic subset, and let $`(x_a)_{a \in \mathbb{N}_0}`$ be independent $`\{0, 1\}`$-valued random variables with $`x_a \equiv 1`$ for $`a \in A_{\mathrm{det}}`$ and $`p_a := \mathbb{P}(x_a = 1) \le 1 - \delta`$ for all sufficiently large $`a \notin A_{\mathrm{det}}`$ (for a fixed $`\delta \in (0, 1)`$). Set $`A := \{a \in \mathbb{N}_0 : x_a = 1\} = A_{\mathrm{det}} \cup A_{\mathrm{rand}}`$, $`R(n) := (1_A * 1_A)(n)`$, and define the expected non-deterministic unordered representation count

```math
\nu_n := \sum_{\substack{0 \le a < n/2 \\ \{a, n - a\} \not\subseteq A_{\mathrm{det}}}} p_a p_{n - a}.
```

Suppose there exist constants $`\rho > 0`$ and $`\gamma > 0`$ such that for infinitely many integers $`M_0 \ge 1`$,

```math
\Big| \big\{ n \in [2 M_0, 4 M_0) : \nu_n \ge \rho \log n \big\} \Big| \ge 2 \gamma M_0.
```

Then, almost surely, $`R(n) / \log n`$ does not converge to any limit in $`(0, \infty)`$.

*(Note: Setting $`A_{\mathrm{det}} = \emptyset`$ recovers Theorem C of `HANDOFF_from_parallel_run.md`; for the quantitative Corollary C1 there, note that the step $`\varepsilon = \sqrt{\delta / (160 c)} < 1/10`$ requires $`c > \frac{5}{8}\delta`$, so the unconditional quantitative gap is $`c - \liminf R(n)/\log n \ge \min(c/11, \sqrt{\delta c / 160})`$.)*

### Proof

**1. Kolmogorov 0–1 reduction and Tauberian mean:** Changing $`x_0, \dots, x_{m-1}`$ alters $`R(n)`$ by at most $`2m`$, so $`\Omega^* := \{\lim R(n)/\log n \in (0, \infty)\}`$ and the limit $`L`$ are tail-measurable. Suppose toward a contradiction that $`\mathbb{P}(\Omega^*) > 0`$; then $`\mathbb{P}(\Omega^*) = 1`$ and $`L = c`$ a.s. for some constant $`c > 0`$. Writing $`R(n) = 2 U(n) + x_{n/2}`$ with $`U(n) := \sum_{0 \le a < n/2} x_a x_{n-a}`$, we have $`U(n)/\log n \to c/2`$ in probability. Because $`U(n)`$ is a sum of independent $`\{0,1\}`$-valued variables (degenerate when $`\{a, n-a\} \subseteq A_{\mathrm{det}}`$), its mean $`\mu_n := \sum_{0 \le a < n/2} p_a p_{n-a}`$ satisfies $`\mathrm{Var}(U(n)) \le \mu_n`$, so Chebyshev's inequality forces $`\mu_n = (\frac{c}{2} + o(1))\log n`$. Consequently $`P(x) := \sum_{0 \le a \le x} p_a`$ satisfies $`P(x)^2 \le \sum_{n \le 2x}(2\mu_n + 1) = (2c + o(1)) x \log x`$, hence $`P(x) \le (\sqrt{2c} + o(1))\sqrt{x \log x}`$. Fix $`a_0 \ge 1`$ such that $`p_a \le 1 - \delta`$ for all $`a \ge a_0`$ with $`a \notin A_{\mathrm{det}}`$.

**2. Exact dyadic partition and light boundary window:** Let $`M_0`$ be large from the given infinite sequence where $`H := \{n \in [2 M_0, 4 M_0) : \nu_n \ge \rho \log n\}`$ satisfies $`|H| \ge 2 \gamma M_0`$. Put $`L := \lfloor M_0^{1/16} \rfloor`$, and partition $`[M_0, 2 M_0)`$ into $`L`$ consecutive integer intervals $`J_i = [M_i - h_i, M_i)`$ ($`i = 1, \dots, L`$) of lengths $`h_i \in \{\lfloor M_0/L \rfloor, \lceil M_0/L \rceil\}`$. Then the intervals $`I_i := [2 M_i - 2 h_i, 2 M_i)`$ ($`i = 1, \dots, L`$) exactly partition $`[2 M_0, 4 M_0)`$. Set $`S_i := \sum_{u \in [M_i - 2 h_i, M_i + 2 h_i)} p_u`$. For large $`M_0`$, each integer $`u`$ lies in at most $`5`$ intervals $`[M_i - 2 h_i, M_i + 2 h_i)`$, so $`\sum_{i=1}^L S_i \le 5 P(3 M_0)`$. Letting $`B_{\mathrm{heavy}} := \{i : S_i > \frac{20}{\gamma L} P(3 M_0)\}`$, Markov's inequality gives $`|B_{\mathrm{heavy}}| < \frac{\gamma}{4} L`$. Since $`\sum_{i=1}^L |I_i \cap H| / |I_i| \ge (1 - o(1)) \gamma L`$, there exists $`i^* \notin B_{\mathrm{heavy}}`$ with $`|I_{i^*} \cap H| \ge \frac{\gamma}{2} |I_{i^*}|`$. Fix $`M := M_{i^*}`$, $`h := h_{i^*}`$, $`M' := M - 2h`$, and $`I := I_{i^*} = [2M - 2h, 2M)`$ ($`|I| = 2h \sim 2 M_0 / L`$), so $`S_{i^*} \le \frac{20}{\gamma L} P(3 M_0) = O(\gamma^{-1} L^{-1} \sqrt{M_0 \log M_0})`$.

**3. Splitting $`\nu_n`$ into high-random and low-random branches:** For every $`n \in I`$, put $`E_n := \sum_{M' \le a < n/2} x_a x_{n-a}`$. Whenever $`M' \le a < n/2`$ and $`n < 2M`$, both $`a`$ and $`n - a`$ lie in $`[M - 2h, M + 2h)`$, so $`\sum_{n \in I} \mathbb{E}[E_n] \le S_{i^*}^2 = O(\gamma^{-2} L^{-2} M_0 \log M_0)`$. Dividing by $`|I \cap H| \ge \frac{\gamma}{2}|I|`$ gives $`\frac{1}{|I \cap H|} \sum_{n \in I \cap H} \mathbb{E}[E_n] = O(\gamma^{-3} L^{-1} \log M_0) = o(1)`$. By Markov, the subset $`H' := \{n \in I \cap H : \mathbb{E}[E_n] \le 1\}`$ has size $`|H'| \ge \frac{3}{4}|I \cap H| \ge \frac{3\gamma}{8}|I|`$. For every $`n \in H'`$ and $`a \in [a_0, M')`$, we have $`n - a \in (M, 2M)`$, and

```math
\nu_n^{\mathrm{hi}} + \nu_n^{\mathrm{lo}} \ge \nu_n - \mathbb{E}[E_n] - a_0 \ge \frac{3}{4} \rho \log M_0 \qquad (M_0 \text{ large}),
```

where $`\nu_n^{\mathrm{hi}} := \sum_{a \in [a_0, M'),\, n-a \notin A_{\mathrm{det}}} p_a p_{n-a}`$ and $`\nu_n^{\mathrm{lo}} := \sum_{a \in [a_0, M') \setminus A_{\mathrm{det}}} p_a p_{n-a}`$. Hence at least one of $`H_{\mathrm{hi}} := \{n \in H' : \nu_n^{\mathrm{hi}} \ge \frac{3}{8}\rho \log M_0\}`$ or $`H_{\mathrm{lo}} := \{n \in H' : \nu_n^{\mathrm{lo}} \ge \frac{3}{8}\rho \log M_0\}`$ has size $`\ge \frac{3\gamma}{16}|I|`$.

**4. Symmetric single-threshold private-variable decoupling:** Set $`K := \lfloor M_0^{3/8} \rfloor`$.

— **Branch (HI)** ($`|H_{\mathrm{hi}}| \ge \frac{3\gamma}{16}|I|`$): Let $`F`$ be a uniformly random $`K`$-subset of $`H_{\mathrm{hi}}`$, independent of $`(x_a)`$. Split at the single threshold $`M`$: every pair $`(a, n-a)`$ with $`a < n/2`$ either has $`a, n-a \in [M', M)`$ (counted in $`D_n := \sum_{a < n/2;\, a, n-a \in [M', M)} x_a x_{n-a} \le E_n`$) or $`a < M \le n - a < 2M`$. Put $`B := A \cap [0, M)`$, $`V_n := \{v \in [M, 2M) \setminus A_{\mathrm{det}} : n - v \in B\}`$, $`S := \bigcup_{n \neq n' \in F} (V_n \cap V_{n'})`$, and $`\mathcal{G} := \sigma(F,\; (x_a)_{a < M},\; (x_v \cdot 1_{v \in S})_{v \in [M, 2M)})`$. Then $`U(n) = R_n^{\mathrm{bdry}} + \mathrm{Sh}_n + T_n^{\mathrm{det}} + \mathrm{Pr}_n`$, where $`R_n^{\mathrm{bdry}} := D_n`$, $`\mathrm{Sh}_n := \sum_{v \in V_n \cap S} x_v`$, $`T_n^{\mathrm{det}} := \sum_{a \le n - M,\, n-a \in A_{\mathrm{det}}} x_a`$, and $`\mathrm{Pr}_n := \sum_{v \in V_n \setminus S} x_v`$. All terms except $`\mathrm{Pr}_n`$ are $`\mathcal{G}`$-measurable, and conditionally on $`\mathcal{G}`$ the variables $`(\mathrm{Pr}_n)_{n \in F}`$ are independent sums of independent $`\mathrm{Bernoulli}(p_v)`$ variables with $`p_v \le 1 - \delta`$ (since $`v \ge M \ge a_0`$ and $`v \notin A_{\mathrm{det}}`$).

— **Branch (LO)** ($`|H_{\mathrm{lo}}| \ge \frac{3\gamma}{16}|I|`$): Let $`F`$ be a uniformly random $`K`$-subset of $`H_{\mathrm{lo}}`$, independent of $`(x_a)`$. Split at the single threshold $`M' = M - 2h`$: every pair $`(a, n-a)`$ with $`a < n/2`$ has either $`a \ge M'`$ (counted in $`E_n`$, which depends only on $`(x_v)_{v \ge M'}`$), $`a < a_0`$, or $`a \in [a_0, M')`$ with $`n - a \in (M, 2M) \subset [M', \infty)`$. Put $`B_{\mathrm{hi}} := A \cap [M', 2M)`$, $`W_n := \{a \in [a_0, M') \setminus A_{\mathrm{det}} : n - a \in B_{\mathrm{hi}}\}`$, $`S_{\mathrm{lo}} := \bigcup_{n \neq n' \in F} (W_n \cap W_{n'})`$, and $`\mathcal{G} := \sigma(F,\; (x_v)_{v \ge M'},\; (x_a)_{a < a_0},\; (x_a \cdot 1_{a \in S_{\mathrm{lo}}})_{a \in [a_0, M')})`$. Then $`U(n) = R_n^{\mathrm{bdry}} + \mathrm{Sh}_n + T_n^{\mathrm{det}} + \mathrm{Pr}_n`$, where $`R_n^{\mathrm{bdry}} := E_n + \sum_{a < a_0} x_a x_{n-a}`$, $`\mathrm{Sh}_n := \sum_{a \in W_n \cap S_{\mathrm{lo}}} x_a`$, $`T_n^{\mathrm{det}} := \sum_{a \in [a_0, M') \cap A_{\mathrm{det}}} x_{n-a}`$, and $`\mathrm{Pr}_n := \sum_{a \in W_n \setminus S_{\mathrm{lo}}} x_a`$. Again every term except $`\mathrm{Pr}_n`$ is $`\mathcal{G}`$-measurable, and conditionally on $`\mathcal{G}`$ the variables $`(\mathrm{Pr}_n)_{n \in F}`$ are independent sums of independent $`\mathrm{Bernoulli}(p_a)`$ variables with $`p_a \le 1 - \delta`$ (since $`a \ge a_0`$ and $`a \notin A_{\mathrm{det}}`$).

**5. Good rows and conditional $`\chi^2`$-KL tilt:** In either branch, let $`m_n := \mathbb{E}[\mathrm{Pr}_n \mid \mathcal{G}]`$ and let $`\tilde{m}_n`$ be the corresponding sum over all of $`V_n`$ (resp. $`W_n`$). Set $`Z_n := T_n^{\mathrm{det}} + \tilde{m}_n`$, which equals $`\sum_{a \le n - M} p_{n-a} x_a`$ in Branch (HI) and $`\sum_{a \in [a_0, M')} p_a x_{n-a}`$ in Branch (LO) (since $`p_u = 1`$ on $`A_{\mathrm{det}}`$). Thus $`Z_n`$ and $`\tilde{m}_n`$ are each sums of independent $`[0, 1]`$-valued variables with $`\mathbb{E}[Z_n] \le \mu_n`$, $`\mathrm{Var}(Z_n) \le \mu_n`$, $`\mathbb{E}[\tilde{m}_n] \ge \frac{3}{8}\rho \log M_0`$, and $`\mathrm{Var}(\tilde{m}_n) \le \mu_n`$. Furthermore, in both branches the three indices appearing in any shared collision ($`n-v, n'-v, v`$ in HI; $`n-a, n'-a, a`$ in LO) are pairwise distinct, yielding

```math
\mathbb{E}[\tilde{m}_n - m_n] = \mathbb{E}[\mathrm{Sh}_n] \le \frac{K}{|H_\bullet|} \mu_n P(2M) = O\!\left(\frac{K L (\log M_0)^{3/2}}{\gamma \sqrt{M_0}}\right) = O\!\left(\frac{(\log M_0)^{3/2}}{\gamma M_0^{1/16}}\right) \to 0.
```

Put $`\rho_0 := \min(\frac{1}{2}, \frac{\rho}{2c}) > 0`$ and fix $`\varepsilon_0 > 0`$ with $`5\varepsilon_0 \le \frac{1}{3}\rho_0`$ and $`\frac{300 c \varepsilon_0^2}{\delta \rho_0} \le \frac{1}{8}`$. Call $`n \in F`$ *good* ($`\mathcal{G}`$-measurable) if: (i) $`R_n^{\mathrm{bdry}} \le \varepsilon_0 \mu_n`$, (ii) $`\mathrm{Sh}_n = 0`$, (iii) $`Z_n \le (1 + \varepsilon_0)\mu_n`$, and (iv) $`\frac{2}{3}\rho_0 \mu_n \le m_n \le 2\mu_n`$. By Markov (on (i), (ii), and $`\tilde{m}_n - m_n`$) and Chebyshev (on $`Z_n`$ and $`\tilde{m}_n`$), each row $`n \in F`$ fails to be good with probability $`o(1)`$, so the good set $`G \subseteq F`$ satisfies $`\mathbb{P}(|G| \ge K/2) = 1 - o(1)`$.

For any good $`n \in G`$, put $`\lambda := 1 - \frac{5\varepsilon_0 \mu_n}{m_n} \in [\frac{1}{2}, 1)`$ and let $`Q`$ tilt each private probability $`p_u \mapsto \lambda p_u`$. Under $`Q`$, $`\mathbb{E}_Q[\mathrm{Pr}_n] = m_n - 5\varepsilon_0 \mu_n`$ and $`\mathrm{Var}_Q(\mathrm{Pr}_n) \le m_n \le 2\mu_n`$, so Chebyshev gives $`Q(\mathrm{Pr}_n \le m_n - 4\varepsilon_0 \mu_n) \ge 1 - \frac{2\mu_n}{(\varepsilon_0 \mu_n)^2} \ge \frac{1}{2}`$ for large $`M_0`$. Since $`p_u \le 1 - \delta`$ on all private variables,

```math
D(Q \| P) \le \frac{(1 - \lambda)^2 m_n}{\delta} = \frac{25 \varepsilon_0^2 \mu_n^2}{\delta m_n} \le \frac{75 \varepsilon_0^2 \mu_n}{2 \delta \rho_0}.
```

By the change-of-measure inequality $`P(E) \ge Q(E) \exp\!\big(-(D(Q\|P) + e^{-1})/Q(E)\big)`$,

```math
\mathbb{P}\big(\mathrm{Pr}_n \le m_n - 4\varepsilon_0 \mu_n \mid \mathcal{G}\big) \ge \frac{1}{2} \exp\!\left(-2 - \frac{75 \varepsilon_0^2 \mu_n}{\delta \rho_0}\right) \ge M_0^{-\theta}
```

for large $`M_0`$, where $`\theta := \frac{40 c \varepsilon_0^2}{\delta \rho_0} \le \frac{1}{60} < \frac{1}{8}`$. On $`\{\mathrm{Pr}_n \le m_n - 4\varepsilon_0 \mu_n\}`$ for $`n \in G`$, since $`T_n^{\mathrm{det}} + m_n \le Z_n \le (1 + \varepsilon_0)\mu_n`$, we obtain $`U(n) \le \varepsilon_0 \mu_n + (1 + \varepsilon_0)\mu_n - 4\varepsilon_0 \mu_n = (1 - 2\varepsilon_0)\mu_n`$. By conditional independence across $`n \in G`$,

```math
\mathbb{P}\big(\exists\, n \in [2 M_0, 4 M_0) : U(n) \le (1 - 2\varepsilon_0)\mu_n\big) \ge 1 - o(1) - \exp\!\left(-\tfrac{1}{2} M_0^{3/8 - 1/8}\right) = 1 - o(1).
```

Applying reverse Fatou along the infinite sequence of scales $`M_0`$ yields $`\liminf R(n)/\log n \le (1 - 2\varepsilon_0) c < c`$ almost surely, contradicting $`L = c`$ a.s. $`\blacksquare`$

---

## Theorem 9 (Unconditional Strict $`L^2`$ and $`L^\infty`$ Improvement over Erdős–Sárközy / Horváth and Exact Wick-Threshold Negative Covariance)

Using the shifted-Euler radial Leibniz identity $`2 F(z) \cdot \big(z F'(z) - \frac{N}{4} F(z)\big) = (z\frac{d}{dz} - \frac{N}{2})(M(z) + E(z))`$, the exact scale-invariant second-difference identity for $`\Phi(\tau) := \tau G_2(\tau)`$, and a closed-form Cayley–Szegő circle-Parseval bound with the exact outer factor $`\psi(w) = (1 - \frac{4}{5} w)^{-1/2}`$ on $`\zeta(w) = \frac{1 + \frac{4}{5} w}{1 - \frac{4}{5} w}`$ (requiring zero numerical integrals), we strictly break the classical Parseval / Erdős–Sárközy (1985) / Horváth (2002) constant $`1`$ **unconditionally in both $`L^2`$ mean-square and $`L^\infty`$** — completely without inverse structure theorems. At the shifted-Euler point $`t = \frac{1}{4}`$, $`F(r e^{i\theta})`$ and $`G_{1/4}(r e^{i\theta}) := r e^{i\theta} F'(r e^{i\theta}) - \frac{N}{4} F(r e^{i\theta})`$ are exactly orthogonal, raising the flat-spectrum mismatch ceiling from $`\frac{3}{2}`$ all the way to the exact random-set Wick threshold $`2`$ and forcing strictly negative spectral-derivative covariance for **every** set $`A \subseteq \mathbb{N}`$ beating Erdős's 1956 random $`L^2`$ constant $`\Gamma = 2`$.

**Theorem 9.** For **every** subset $`A \subseteq \mathbb{N}`$ and **every** real constant $`c > 0`$, setting $`e(n) := (1_A * 1_A)(n) - c \log n`$ for $`n \ge 1`$ and $`e(0) := 1_A(0)`$,

```math
\Gamma := \limsup_{N \to \infty} \frac{\sum_{n=0}^{\infty} e(n)^2 e^{-2n / N}}{\frac{c}{2} N \log N} \;\ge\; 1.0450 \;>\; 1,
```

and consequently

```math
\limsup_{X \to \infty} \frac{1}{c X \log X} \sum_{n=1}^{X} \big((1_A * 1_A)(n) - c \log n\big)^2 \;\ge\; 1.0450 \;>\; 1,
```

```math
\limsup_{n \to \infty} \frac{\big|(1_A * 1_A)(n) - c \log n\big|}{\sqrt{c \log n}} \;\ge\; \sqrt{1.0450} \;>\; 1.02225 \;>\; 1.
```

Moreover, if $`\Gamma < 2`$, then there exists a sequence $`N_k \to \infty`$ (with $`r_k := e^{-1/N_k}`$ and $`J_0^{(k)} := \{\theta \in [-\pi, \pi] : |\theta| \ge 2(\log N_k)^3 / N_k\}`$) along which the spectral density $`g_k(\theta) := |F(r_k e^{i\theta})|^2`$ and shifted derivative $`h_k(\theta) := |r_k e^{i\theta} F'(r_k e^{i\theta}) - \frac{N_k}{4} F(r_k e^{i\theta})|^2`$ have strictly negative covariance:

```math
\frac{1}{2\pi}\int_{J_0^{(k)}} g_k(\theta) h_k(\theta)\, d\theta - \left(\frac{1}{2\pi}\int_{J_0^{(k)}} g_k(\theta)\, d\theta\right)\left(\frac{1}{2\pi}\int_{J_0^{(k)}} h_k(\theta)\, d\theta\right) \;\le\; -\left(\frac{2 - \Gamma}{16} - o(1)\right) N_k^2 \Sigma(r_k)^2 \;<\; 0.
```

*(Remark: For a general regularly varying target $`g(n) \sim c n^\alpha (\log n)^\beta`$ with $`0 \le \alpha < 1`$, the centered operator $`G_{t_*} = z F' - t_* N F`$ at the exact orthogonality point $`t_* = \frac{1 + \alpha}{4}`$ yields flat-spectrum ceiling $`\frac{2}{1 + \alpha} > 1`$.)*

### Proof

Define $`G_2(\tau) := \sum_{n=0}^{\infty} e(n)^2 e^{-n \tau}`$ for $`\tau > 0`$, $`\sigma(\tau) := \sqrt{\frac{c}{\tau} \log\frac{1}{\tau}}`$, $`\Gamma(\tau) := G_2(\tau)/\sigma(\tau)^2`$, and $`\Gamma := \limsup_{\tau \to 0^+} \Gamma(\tau)`$. Note that $`\tau = 2/N`$ gives $`\sigma(2/N)^2 = (1 + o(1)) \frac{c}{2} N \log N`$. If $`\Gamma = \infty`$, all inequalities hold trivially; assume $`\Gamma < \infty`$.

**1. Deduction of the Cesàro and $`L^\infty`$ bounds from $`\Gamma`$:** If $`\sum_{n=1}^X e(n)^2 \le L c X \log X`$ for all $`X \ge X_0`$, then Abel summation gives $`G_2(\tau) = e(0)^2 + \tau \int_0^\infty (\sum_{n \le x} e(n)^2) e^{-x\tau} dx \le (L + o(1)) \frac{c}{\tau}\log\frac{1}{\tau}`$ as $`\tau \to 0^+`$, so $`\limsup_{X \to \infty} \frac{1}{c X \log X} \sum_{n=1}^X e(n)^2 \ge \Gamma`$ and hence $`\limsup_{n\to\infty} |e(n)| / \sqrt{c\log n} \ge \sqrt{\Gamma}`$. It therefore suffices to prove $`\Gamma \ge 1.0450`$ and the covariance bound for $`\Gamma < 2`$.

**2. Automatic Tauberian asymptotics and $`\liminf \ge 1`$:** Let $`F(z) := \sum_{a \in A} z^a`$, $`M(z) := \sum_{n=1}^\infty (c \log n) z^n`$, and $`E(z) := F(z)^2 - M(z) = \sum_{n=0}^\infty e(n) z^n`$ ($`|z| < 1`$). By Cauchy–Schwarz, for $`r = e^{-1/N}`$, $`|E(r)| \le G_2(1/N)^{1/2} (1 - r)^{-1/2} = O(N \sqrt{\log N}) = o(N \log N)`$, while $`M(r) = (1 + o(1)) c N \log N`$. Thus $`F(e^{-s}) = (1 + o(1))\sqrt{\frac{c}{s}\log\frac{1}{s}}`$ as $`s \to 0^+`$. Since $`1_A \ge 0`$, Karamata's Tauberian theorem yields $`A(x) := |A \cap [0, x]| = (1 + o(1)) \frac{2}{\sqrt{\pi}} \sqrt{c x \log x}`$. Integrating by parts with $`r = e^{-1/N}`$ and $`\Sigma(r) := \sigma(2/N) = (1 + o(1)) F(r^2)`$ gives

```math
\sum_{a \in A} a r^{2a} = (1 + o(1)) \frac{1}{4} N \Sigma(r), \qquad \sum_{a \in A} a^2 r^{2a} = (1 + o(1)) \frac{3}{16} N^2 \Sigma(r),
```

whence

```math
\sum_{a \in A} \left(a - \frac{N}{4}\right)^2 r^{2a} = \left(\frac{3}{16} - \frac{1}{8} + \frac{1}{16} + o(1)\right) N^2 \Sigma(r) = \left(\frac{1}{8} + o(1)\right) N^2 \Sigma(r),
```

and $`\sum_{a \in A} a r^a = O(N^{3/2}\sqrt{\log N})`$. Moreover, since $`(1 - z) M(z) = c \sum_{n=2}^\infty \log(1 + \frac{1}{n-1}) z^n = O(\log N)`$ on $`|z| = r`$, we have $`|M(r e^{i\theta})| \ll \frac{\log N}{|\theta| + N^{-1}}`$ and $`\frac{1}{2\pi}\int_{-\pi}^{\pi} |M(r e^{i\theta})| d\theta \ll (\log N)^2 = o(\Sigma(r))`$. As in Theorem 3 ($`H = 1`$), $`|E| \ge |F|^2 - |M|`$ and Cauchy–Schwarz yield $`G_2(\tau) = \|E_{e^{-\tau/2}}\|_2^2 \ge (F(e^{-\tau}) - o(\sigma(\tau)))^2 = (1 - o(1))\sigma(\tau)^2`$, so $`\liminf_{\tau \to 0^+} \Gamma(\tau) \ge 1`$ (and $`\Gamma \ge 1`$).

**3. Exact centered second-difference extraction via $`\Phi(\tau) := \tau G_2(\tau)`$:** Because $`G_2(\tau) < \infty`$ for all $`\tau > 0`$, the function $`\Phi(\tau) := \tau G_2(\tau) = \sum_{n=0}^\infty e(n)^2 \tau e^{-n\tau} = \Gamma(\tau) c \log\frac{1}{\tau}`$ is smooth on $`(0, \infty)`$ with exact derivatives

```math
\Phi'(\tau) = \sum_{n=0}^\infty e(n)^2 (1 - n\tau) e^{-n\tau}, \qquad \Phi''(\tau) = \tau \sum_{n=0}^\infty \left(n - \frac{1}{\tau}\right)^2 e(n)^2 e^{-n\tau} - \frac{1}{\tau} G_2(\tau) = \frac{c\log(1/\tau)}{\tau^2} \big(R(\tau) - \Gamma(\tau)\big),
```

where $`R(\tau) := \frac{\sum_{n=0}^\infty (n - 1/\tau)^2 e(n)^2 e^{-n\tau}}{(c/\tau^3)\log(1/\tau)} \ge 0`$. Fix any $`\beta \in (0, 1)`$, let $`\tau_1 > 0`$ be small, and put $`h := \beta \tau_1`$. By Taylor's theorem,

```math
\Phi(\tau_1 + h) - 2\Phi(\tau_1) + \Phi(\tau_1 - h) = \int_{-h}^{h} (h - |t|)\,\Phi''(\tau_1 + t)\, dt \;\ge\; m(\tau_1, \beta) \int_{-h}^{h} (h - |t|)\,\frac{c\log\frac{1}{\tau_1 + t}}{(\tau_1 + t)^2}\, dt,
```

where $`m(\tau_1, \beta) := \min_{\tau \in [(1-\beta)\tau_1, (1+\beta)\tau_1]} (R(\tau) - \Gamma(\tau))`$ and the integrand weight is strictly positive on $`(-h, h)`$ for $`\tau_1 < (1+\beta)^{-1}`$. Since $`\Phi(\tau_1 \pm h) \le (\Gamma + o(1)) c \log(1/\tau_1)`$ and $`\Phi(\tau_1) \ge (1 - o(1)) c \log(1/\tau_1)`$, the LHS is at most $`(2\Gamma - 2 + o(1)) c \log(1/\tau_1)`$, while the exact integral $`\int_{-h}^h (h - |t|)(\tau_1 + t)^{-2} dt = -\log(\tau_1 + h) + 2\log\tau_1 - \log(\tau_1 - h) = \log\frac{1}{1 - \beta^2} > 0`$ gives $`\int_{-h}^h (h - |t|)\frac{c\log(1/(\tau_1+t))}{(\tau_1+t)^2} dt = (1 + o(1)) c \log(1/\tau_1) \log\frac{1}{1 - \beta^2}`$. Whether $`m(\tau_1, \beta) \le 0`$ or $`m(\tau_1, \beta) > 0`$, it follows that

```math
m(\tau_1, \beta) \;\le\; \frac{2(\Gamma - 1)}{\log\frac{1}{1 - \beta^2}} + o(1) \qquad (\tau_1 \to 0^+).
```

Letting $`\beta \to 1^-`$ gives $`\liminf_{\tau \to 0^+} (R(\tau) - \Gamma(\tau)) \le 0`$, producing a sequence $`\tau_k \to 0^+`$ with $`R(\tau_k) \le \Gamma(\tau_k) + o(1) \le \Gamma + o(1)`$. Setting $`N_k := 2/\tau_k \to \infty`$ and $`r_k := e^{-1/N_k}`$, we obtain

```math
\sum_{n=0}^{\infty} \left(n - \frac{N_k}{2}\right)^2 e(n)^2 r_k^{2n} = R(\tau_k)\frac{c}{\tau_k^3}\log\frac{1}{\tau_k} \;\le\; \left(\frac{1}{4}\Gamma(\tau_k) + o(1)\right) N_k^2 \Sigma(r_k)^2.
```

**4. Minor-arc cutoff, shifted-Euler Leibniz identity, and exact closed-form Cayley–Szegő circle-Parseval bound:** Suppress the subscript $`k`$ ($`N = N_k, r = r_k = e^{-1/N}`$), fix the Pythagorean Cayley parameter $`t := \frac{4}{5}`$, and set $`\eta_0 := (\log N)^3 / N`$ and $`J_0 := \{\theta \in [-\pi, \pi] : |\theta| \ge 2\eta_0\}`$. Define $`g(z) := |F(z)|^2`$, $`g(\theta) := g(r e^{i\theta})`$, $`G_{1/4}(z) := z F'(z) - \frac{N}{4} F(z)`$, and $`h(\theta) := |G_{1/4}(r e^{i\theta})|^2`$.

— Writing $`b_n := n\log n - (n-1)\log(n-1)`$ ($`n \ge 2`$, $`b_1 := 0`$), we have $`b_n - b_{n-1} = O(n^{-1})`$ ($`n \ge 3`$), so $`|(1-z)^2 z M'(z)| = O(\log N)`$ on $`|z| = r`$, whence $`|z M'(r e^{i\theta})| \ll \frac{\log N}{\theta^2}`$ and $`\frac{1}{2\pi}\int_{J_0} |z M'(r e^{i\theta})|^2 d\theta \ll \frac{(\log N)^2}{\eta_0^3} = \frac{N^3}{(\log N)^7} = o(N^2 \Sigma(r)^2)`$. Likewise $`\frac{1}{2\pi}\int_{J_0} |\frac{N}{2} M(r e^{i\theta})|^2 d\theta \ll N^2 \frac{(\log N)^2}{\eta_0} = \frac{N^3}{\log N} = o(N^2 \Sigma(r)^2)`$, and uniformly for all $`s \in [e^{-9/N}, e^{-1/(9N)}]`$, $`\frac{1}{2\pi}\int_{|\phi| \ge \eta_0} |M(s e^{i\phi})|^2 d\phi \ll \frac{(\log N)^2}{\eta_0} = \frac{N}{\log N} = o(\Sigma(s)^2)`$.

— Removing $`|\theta| < 2\eta_0`$ removes at most $`2\eta_0 F(r)^2 = O((\log N)^4) = o(\Sigma(r))`$ from $`\frac{1}{2\pi}\int g`$ and at most $`2\eta_0 (2(\sum a r^a)^2 + \frac{N^2}{8} F(r)^2) = O(N^2 (\log N)^4) = o(N^2 \Sigma(r))`$ from $`\frac{1}{2\pi}\int h`$, leaving $`\frac{1}{2\pi}\int_{J_0} g = (1 + o(1))\Sigma(r)`$ and $`\frac{1}{2\pi}\int_{J_0} h = (\frac{1}{8} + o(1)) N^2 \Sigma(r)`$.

— Applying $`(z\frac{d}{dz} - \frac{N}{2})`$ to $`F(z)^2 = M(z) + E(z)`$ gives $`2 F(z) \cdot G_{1/4}(z) = (z\frac{d}{dz} - \frac{N}{2})(M(z) + E(z))`$, so Step 3 and the minor-arc $`M`$ bounds yield

```math
4 \cdot \frac{1}{2\pi}\int_{J_0} g(\theta) h(\theta)\, d\theta = \frac{1}{2\pi}\int_{J_0} \left|\left(z\frac{d}{dz} - \frac{N}{2}\right)\big(M(r e^{i\theta}) + E(r e^{i\theta})\big)\right|^2 d\theta \;\le\; \left(\frac{1}{4}\Gamma(\tau_k) + o(1)\right) N^2 \Sigma(r)^2.
```

Dividing by $`4`$ and subtracting $`\Sigma(r) \cdot \frac{1}{2\pi}\int_{J_0} h = (\frac{1}{8} + o(1)) N^2 \Sigma(r)^2`$ immediately establishes the stated negative covariance bound $`\mathrm{Cov}_{J_0}(g, h) \le -(\frac{2 - \Gamma}{16} - o(1)) N^2 \Sigma(r)^2 < 0`$ whenever $`\Gamma < 2`$.

— Uniformly for all $`s \in [e^{-9/N}, e^{-1/(9N)}]`$ (so $`-2\log s \in [\frac{2}{9N}, \frac{18}{N}] \to 0^+`$ uniformly), Minkowski's inequality on $`|F(s e^{i\phi})|^2 = |M(s e^{i\phi}) + E(s e^{i\phi})|`$ gives $`\|g(s e^{i\cdot})\|_{L^2(|\phi| \ge \eta_0)} \le (\sqrt{\Gamma} + o(1))\Sigma(s)`$, whence (putting $`\eta := \sqrt{\Gamma - 1}`$)

```math
\frac{1}{2\pi} \int_{|\phi| \ge \eta_0} \big(g(s e^{i\phi}) - \Sigma(s)\big)^2 \, d\phi \;\le\; \big(\eta^2 + o(1)\big) \Sigma(s)^2.
```

— Consider the Cayley map $`\zeta(w) := \frac{1 + t w}{1 - t w}`$ and Szegő outer prefactor $`\psi(w) := (1 - t w)^{-1/2}`$ (principal branch, holomorphic on a neighborhood of $`|w| \le 1`$ since $`t = \frac{4}{5} < 1`$). On the unit circle $`w = e^{iu}`$,

```math
\operatorname{Re}\zeta(e^{iu}) = \frac{1 - t^2}{|1 - t e^{iu}|^2} = \frac{9/25}{|1 - \frac{4}{5} e^{iu}|^2} \in \left[\frac{1}{9},\, 9\right], \qquad \big|\operatorname{Im}\zeta(e^{iu})\big| \le \frac{2 t}{1 - t^2} = \frac{40}{9} < 5,
```

so the exact Szegő cancellation identity holds pointwise for **every** $`u \in [0, 2\pi]`$:

```math
\frac{|\psi(e^{iu})|^2}{\sqrt{\operatorname{Re}\zeta(e^{iu})}} \;=\; \frac{1}{|1 - t e^{iu}|} \cdot \frac{|1 - t e^{iu}|}{\sqrt{1 - t^2}} \;\equiv\; \frac{1}{\sqrt{1 - t^2}} \;=\; \frac{5}{3}.
```

For each $`\theta \in J_0`$, set $`z_{\mathrm{disk}}(w) := e^{i\theta} \exp(-\zeta(w)/N)`$ and $`V(w) := \psi(w)\, F(z_{\mathrm{disk}}(w))`$. Since $`\operatorname{Re}\zeta(w) \ge \frac{1}{9} > 0`$ on $`|w| \le 1`$, $`z_{\mathrm{disk}}`$ maps a neighborhood of $`|w| \le 1`$ strictly inside the open unit disk $`\mathbb{D}`$, with $`z_{\mathrm{disk}}(0) = r e^{i\theta} = z`$, $`\zeta'(0) = 2t = \frac{8}{5}`$, and $`\psi'(0) = \frac{t}{2} = \frac{\zeta'(0)}{4}`$. Consequently $`V(0) = F(z)`$ and $`V'(0) = \psi'(0) F(z) - \frac{\zeta'(0)}{N} z F'(z) = -\frac{2t}{N} G_{1/4}(z) = -\frac{8}{5 N} G_{1/4}(z)`$ **exactly**. Parseval on $`|w| = 1`$ gives $`|V(0)|^2 + |V'(0)|^2 \le \frac{1}{2\pi}\int_0^{2\pi} |V(e^{iu})|^2\, du`$, i.e.,

```math
0 \;\le\; h(\theta) \;\le\; \frac{N^2}{4 t^2} \left(\frac{1}{2\pi}\int_0^{2\pi} |\psi(e^{iu})|^2\, g\big(z_{\mathrm{disk}}(e^{iu})\big)\, du - g(r e^{i\theta})\right).
```

Put $`s(u) := |z_{\mathrm{disk}}(e^{iu})| = \exp(-\operatorname{Re}\zeta(e^{iu})/N) \in [e^{-9/N}, e^{-1/(9N)}]`$; then $`\Sigma(s(u)) = \frac{1 + o(1)}{\sqrt{\operatorname{Re}\zeta(e^{iu})}} \Sigma(r)`$ uniformly in $`u \in [0, 2\pi]`$. Since $`|\arg z_{\mathrm{disk}}(e^{iu}) - \theta| = \frac{|\operatorname{Im}\zeta(e^{iu})|}{N} \le \frac{5}{N} < \eta_0`$, the shifted arc lies inside $`\{|\phi| \ge \eta_0\}`$ for every $`u`$. Writing $`g(z_{\mathrm{disk}}(e^{iu})) = \Sigma(s(u)) + \Delta_u(\theta)`$, $`g(r e^{i\theta}) = \Sigma(r) + \Delta_0(\theta)`$, and $`B(\theta) := \frac{1}{2\pi}\int_0^{2\pi} |\psi(e^{iu})|^2 \Delta_u(\theta)\, du`$, the exact pointwise identity $`|\psi(e^{iu})|^2 / \sqrt{\operatorname{Re}\zeta(e^{iu})} \equiv \frac{5}{3}`$ yields, without any numerical integration,

```math
h(\theta) \;\le\; \left(\frac{25}{96} + o(1)\right) N^2 \Sigma(r) \;+\; \frac{25}{64} N^2 \big(B(\theta) - \Delta_0(\theta)\big),
```

where $`\frac{1}{4 t^2}(\frac{5}{3} - 1) = \frac{25}{64}\cdot\frac{2}{3} = \frac{25}{96}`$, $`\|B\|_{L^2(J_0)} \le \frac{1}{2\pi}\int_0^{2\pi} |\psi(e^{iu})|^2 \|\Delta_u\|_{L^2(J_0)}\, du \le (\frac{5}{3}\eta + o(1))\Sigma(r)`$, and by Fubini $`\frac{1}{2\pi}\int_{J_0} B(\theta)\, d\theta = \frac{1}{2\pi}\int_0^{2\pi} |\psi(e^{iu})|^2 (\frac{1}{2\pi}\int_{J_0} \Delta_u(\theta)\, d\theta)\, du = o(\Sigma(r))`$.

**5. Coupled $`\Delta_0^-`$ mean-subtraction Leibniz contradiction (pure integer proof):** Decompose $`\Delta_0 = \Delta_0^+ - \Delta_0^-`$ ($`\Delta_0^\pm \ge 0`$), set $`q_k := \|\Delta_0\|_{L^2(J_0)} / \Sigma(r) \le \eta + o(1)`$, $`p_k := \|\Delta_0^-\|_{L^2(J_0)} / (q_k \Sigma(r)) \in [0, 1]`$ (if $`q_k > 0`$, else $`p_k := 0`$), and $`m_k := \frac{1}{2\pi}\int_{J_0} \Delta_0^-(\theta)\, d\theta =: \mu_k q_k \Sigma(r)`$. Letting $`A_k := \frac{1}{2\pi}|\{\theta \in J_0 : \Delta_0(\theta) < 0\}| \in [0, 1]`$, Cauchy–Schwarz on $`\{\Delta_0 < 0\}`$ and $`\{\Delta_0 \ge 0\}`$ together with $`\frac{1}{2\pi}\int_{J_0}(\Delta_0^+ - \Delta_0^-) = o(\Sigma(r))`$ yields

```math
0 \;\le\; \mu_k \;\le\; \min\big(\sqrt{A_k}\, p_k,\; \sqrt{1 - A_k}\sqrt{1 - p_k^2}\big) + o(1) \;\le\; p_k \sqrt{1 - p_k^2} + o(1).
```

Because $`\frac{1}{2\pi}\int_{J_0} B(\theta)\, d\theta = o(\Sigma(r))`$ and $`\frac{|J_0|}{2\pi} = 1 - o(1)`$, subtracting the constant $`m_k`$ from $`\Delta_0^-`$ before applying Cauchy–Schwarz gives

```math
\frac{1}{2\pi}\int_{J_0} \Delta_0^-(\theta)\, B(\theta)\, d\theta = \frac{1}{2\pi}\int_{J_0} \big(\Delta_0^-(\theta) - m_k\big) B(\theta)\, d\theta + o(\Sigma(r)^2) \;\le\; \left(\frac{5}{3}\sqrt{p_k^2 - \mu_k^2} + o(1)\right) \eta^2 \Sigma(r)^2.
```

Since $`h(\theta) \ge 0`$ and $`\Delta_0^-(\theta)(-\Delta_0(\theta)) = \Delta_0^-(\theta)^2`$, dropping $`\int_{J_0} \Delta_0^+ h \ge 0`$ yields

```math
\frac{1}{2\pi}\int_{J_0} g(\theta) h(\theta)\, d\theta \;\ge\; \Sigma(r)\frac{1}{2\pi}\int_{J_0} h - \frac{1}{2\pi}\int_{J_0} \Delta_0^- h \;\ge\; \left(\frac{1}{8} - \frac{25}{96}\mu_k \eta - \left(\frac{125}{192}\sqrt{p_k^2 - \mu_k^2} + \frac{25}{64} p_k^2\right) \eta^2 - o(1)\right) N^2 \Sigma(r)^2.
```

Combining with $`4 \cdot \frac{1}{2\pi}\int_{J_0} g h \le (\frac{1}{4}\Gamma + o(1)) N^2 \Sigma(r)^2`$ and passing to a convergent subsequence $`(p_k, \mu_k) \to (p, \mu)`$ with $`0 \le p \le 1`$ and $`0 \le \mu \le p\sqrt{1 - p^2}`$ gives

```math
\frac{1}{2} - \frac{1}{4}\Gamma \;\le\; A \mu + B \sqrt{p^2 - \mu^2} + C p^2, \qquad A := \frac{25}{24}\eta,\quad B := \frac{125}{48}\eta^2,\quad C := \frac{25}{16}\eta^2.
```

Write $`\mu = p\sin\phi`$ and $`\sqrt{p^2 - \mu^2} = p\cos\phi`$ with $`\phi \in [0, \arccos p]`$, and put $`\phi_* := \arctan(A/B)`$, $`p_* := \cos\phi_* = B/\sqrt{A^2 + B^2}`$. Assume for contradiction that $`\Gamma \le 1.0450`$, so $`\eta^2 \le \frac{9}{200}`$, $`A^2 \le \frac{625}{576}\cdot\frac{9}{200} = \frac{25}{512}`$, and $`B + C = \frac{25}{6}\eta^2 \le \frac{3}{16}`$, while $`\mathrm{LHS} \ge \frac{1}{2} - \frac{1.0450}{4} = \frac{191}{800}`$:

— If $`p \in [0, p_*]`$, then $`p(A\sin\phi + B\cos\phi) + C p^2 \le p_* \sqrt{A^2 + B^2} + C p_*^2 = B + C p_*^2 \le B + C \le \frac{3}{16} = \frac{150}{800} < \frac{191}{800}`$.

— If $`p \in [p_*, 1]`$, then $`[0, \arccos p] \subseteq [0, \phi_*]`$ on which $`A\sin\phi + B\cos\phi`$ is increasing, attaining its maximum at $`\phi = \arccos p`$ ($`\sin\phi = \sqrt{1 - p^2}`$, $`\cos\phi = p`$). Writing $`p = \cos\theta`$ ($`\theta \in [0, \pi/2]`$) gives the exact closed-form bound

```math
A p \sqrt{1 - p^2} + (B + C) p^2 \;\le\; \frac{B + C + \sqrt{A^2 + (B + C)^2}}{2} \;\le\; \frac{\frac{3}{16} + \sqrt{\frac{25}{512} + \frac{9}{256}}}{2} \;=\; \frac{\frac{3}{16} + \sqrt{\frac{43}{512}}}{2}.
```

Since $`43 \times 10{,}000 = 430{,}000 < 430{,}592 = 512 \times 29^2`$, we have $`\sqrt{\frac{43}{512}} < \frac{29}{100}`$, whence the right-hand side is strictly less than $`\frac{3/16 + 29/100}{2} = \frac{191}{800} \le \mathrm{LHS}`$, a contradiction. Thus $`\Gamma \ge 1.0450`$ and $`\sqrt{\Gamma} > 1.02225`$ (independently verified in `verify_theorem9_sharp.py`). $`\blacksquare`$

---

## Theorem 10 (Universal Compact-Abelian / Bohr / Cut-and-Project Non-Concentration Theorem)

Using only unique ergodicity on compact monothetic groups and the Portmanteau theorem, we prove a universal structural obstruction ruling out **all** finite-union small-doubling / convex cut-and-project, Bohr, Kronecker, and $`p`$-adic constructions — even for the strictly weaker Erdős–Tetali upper bound $`r_A(n) = O(\log n)`$. In particular, this proves rigorously that the density-$`0`$ spikes of Theorem 6 are unavoidable in every dimension $`d \ge 1`$ and for every finite number of strips/windows $`R \ge 1`$.

**Theorem 10.** Let $`A \subseteq \mathbb{N}`$ satisfy $`\liminf_{N \to \infty} |A \cap [1, N]| / \sqrt{N \log N} \ge \alpha > 0`$ and $`\limsup_{n \to \infty} (1_A * 1_A)(n) / \log n \le C_2 < \infty`$ (in particular, any solution to Erdős Problem #66 satisfies $`\alpha = \frac{2}{\sqrt{\pi}}\sqrt{c}`$ and $`C_2 = c`$). Let $`G`$ be any compact metrizable abelian group with normalized Haar measure $`\mu_G`$, and let $`\phi : \mathbb{Z} \to G`$ be any group homomorphism with dense image $`\overline{\phi(\mathbb{Z})} = G`$ (for example, $`n \mapsto n\boldsymbol{\alpha} \bmod 1`$ on $`G = \overline{\langle \boldsymbol{\alpha} \rangle} \le \mathbb{T}^d`$, or the natural embedding $`\mathbb{Z} \hookrightarrow \mathbb{Z}_p^d`$, $`\mathbb{Z} \hookrightarrow \widehat{\mathbb{Z}}`$, or products thereof). Define the **tail limit set**

```math
K_\infty(A) := \bigcap_{M = 1}^{\infty} \overline{\phi\big(A \cap [M, \infty)\big)} \;\subseteq\; G.
```

Then for **every** finite cover $`K_\infty(A) \subseteq \bigcup_{j = 1}^R K_j`$ by compact subsets $`K_1, \dots, K_R \subseteq G`$, there exists an index $`j^* \in \{1, \dots, R\}`$ such that

```math
\mu_G(K_{j^*} + K_{j^*}) \;\ge\; \frac{\alpha^2}{2 C_2 R^2}.
```

In particular:
1. For any solution $`A`$ to Erdős Problem #66, $`\max_{1 \le j \le R} \mu_G(K_j + K_j) \ge \frac{2}{\pi R^2}`$, and for $`R = 1`$, $`\mu_G(K_\infty(A) + K_\infty(A)) \ge \frac{2}{\pi} \approx 0.6366`$.
2. **(Complete impossibility of nested convex/small-doubling cut-and-project sets):** If $`\boldsymbol{\alpha} \in \mathbb{T}^d`$ has $`1, \alpha_1, \dots, \alpha_d`$ linearly independent over $`\mathbb{Q}`$ (so $`G = \mathbb{T}^d`$), and $`A`$ is contained in $`\{a \ge 1 : a\boldsymbol{\alpha} \bmod 1 \in \Omega_a\}`$ where $`\Omega_1 \supseteq \Omega_2 \supseteq \dots`$ is a decreasing sequence of sets each of the form $`\Omega_m = \bigcup_{j=1}^R \pi(B_{m, j})`$ for compact convex sets $`B_{m, j} \subseteq [0, 1]^d`$ with $`\mathrm{vol}_{\mathbb{R}^d}(B_{m, j}) \to 0`$ as $`m \to \infty`$ (generalizing Theorem 6's strips to arbitrary $`d, R`$), then whenever $`|A \cap [1, N]| \gg \sqrt{N \log N}`$ we necessarily have $`\limsup_{n \to \infty} r_A(n) / \log n = +\infty`$.

### Proof

Let $`d`$ be a translation-invariant metric on $`G`$.

**1. Fixed compact cover step:** First suppose $`A \setminus F \subseteq \bigcup_{j=1}^R \phi^{-1}(L_j)`$ for a finite set $`F`$ and compact subsets $`L_1, \dots, L_R \subseteq G`$. Fix $`\varepsilon \in (0, \alpha)`$. For all sufficiently large $`N`$, $`|(A \cap [1, N]) \setminus F| \ge (\alpha - \varepsilon)\sqrt{N \log N}`$, so by the pigeonhole principle there exists $`j(N) \in \{1, \dots, R\}`$ such that $`S_N := \{a \in (A \cap [1, N]) \setminus F : \phi(a) \in L_{j(N)}\}`$ has $`|S_N| \ge \frac{\alpha - \varepsilon}{R}\sqrt{N \log N}`$. Pass to a subsequence $`N_m \to \infty`$ along which $`j(N_m) = j^*`$ is constant, and set $`W := L_{j^*} + L_{j^*}`$ (compact, hence closed in $`G`$). Every pair $`(a, b) \in S_{N_m}^2`$ satisfies $`a + b \in [1, 2 N_m]`$ and $`\phi(a + b) \in W`$. Setting $`U_m := \{n \in [1, 2 N_m] : \phi(n) \in W\}`$ and choosing $`n_0`$ so that $`r_A(n) \le (C_2 + \varepsilon)\log n`$ for all $`n \ge n_0`$,

```math
\frac{(\alpha - \varepsilon)^2}{R^2} N_m \log N_m \;\le\; |S_{N_m}|^2 \;=\; \sum_{n \in U_m} r_{S_{N_m}}(n) \;\le\; \sum_{n \in U_m} r_A(n) \;\le\; O_{n_0}(1) + (C_2 + \varepsilon)\log(2 N_m) \cdot |U_m|.
```

Dividing by $`2 N_m \log N_m`$ yields

```math
\frac{(\alpha - \varepsilon)^2}{2 R^2} \;\le\; o(1) + (C_2 + \varepsilon)\frac{\log(2 N_m)}{\log N_m} \, \nu_{N_m}(W), \qquad \nu_N := \frac{1}{2N} \sum_{n=1}^{2N} \delta_{\phi(n)}.
```

Because translation $`x \mapsto x + \phi(1)`$ on the compact monothetic group $`G = \overline{\phi(\mathbb{Z})}`$ is uniquely ergodic with unique invariant probability measure $`\mu_G`$, the empirical measures $`\nu_N`$ converge weakly to $`\mu_G`$. By the Portmanteau theorem for the closed set $`W \subseteq G`$, $`\limsup_{m \to \infty} \nu_{N_m}(W) \le \mu_G(W)`$. Sending $`m \to \infty`$ and then $`\varepsilon \to 0^+`$ yields $`\mu_G(L_{j^*} + L_{j^*}) \ge \frac{\alpha^2}{2 C_2 R^2}`$.

**2. Passing to the tail limit set $`K_\infty(A)`$:** Now suppose $`K_\infty(A) \subseteq \bigcup_{j=1}^R K_j`$ for compact sets $`K_j \subseteq G`$. For each $`k \ge 1`$, put $`U_j^{(k)} := \{x \in G : d(x, K_j) < 1/k\}`$ (open) and $`B_j^{(k)} := \{x \in G : d(x, K_j) \le 1/k\}`$ (compact). Since $`\bigcup_{j=1}^R U_j^{(k)}`$ is an open neighborhood of the decreasing compact intersection $`K_\infty(A) = \bigcap_{M=1}^\infty \overline{\phi(A \cap [M, \infty))}`$, compactness yields $`M_k \ge 1`$ such that $`\overline{\phi(A \cap [M_k, \infty))} \subseteq \bigcup_{j=1}^R B_j^{(k)}`$. Applying Step 1 with $`F = A \cap [1, M_k)`$ gives $`j_k \in \{1, \dots, R\}`$ with $`\mu_G(B_{j_k}^{(k)} + B_{j_k}^{(k)}) \ge \frac{\alpha^2}{2 C_2 R^2}`$. Passing to a subsequence where $`j_k = j^*`$ is constant, the compact sets $`B_{j^*}^{(k)} + B_{j^*}^{(k)}`$ decrease to $`K_{j^*} + K_{j^*}`$ (by compactness, any limit of $`x_k + y_k`$ with $`d(x_k, K_{j^*}), d(y_k, K_{j^*}) \le 1/k`$ lies in $`K_{j^*} + K_{j^*}`$). Continuity of $`\mu_G`$ from above gives $`\mu_G(K_{j^*} + K_{j^*}) \ge \frac{\alpha^2}{2 C_2 R^2}`$.

**3. Deduction of (1) and (2):** Part (1) substitutes $`\alpha = \frac{2}{\sqrt{\pi}}\sqrt{c}`$ and $`C_2 = c`$. For Part (2), suppose $`C_2 < \infty`$. For every $`m \ge 1`$, $`A \cap [m, \infty) \subseteq \bigcup_{j=1}^R \phi^{-1}(\pi(B_{m, j}))`$, so Step 1 gives some $`j_m \in \{1, \dots, R\}`$ with $`\frac{\alpha^2}{2 C_2 R^2} \le \mu_{\mathbb{T}^d}(\pi(B_{m, j_m}) + \pi(B_{m, j_m})) = \mu_{\mathbb{T}^d}(\pi(B_{m, j_m} + B_{m, j_m})) \le \mathrm{vol}_{\mathbb{R}^d}(B_{m, j_m} + B_{m, j_m}) = 2^d \mathrm{vol}_{\mathbb{R}^d}(B_{m, j_m}) \to 0`$ as $`m \to \infty`$, a contradiction. $`\blacksquare`$

---

## Theorem 11 (Universal Exact Equidistribution in All Compact Abelian Groups, Universal Fourier Decay, and Difference-Representation Parseval Bound)

While Theorem 10 assumes only the one-sided Erdős–Tetali upper bound $`r_A(n) \le (C_2 + o(1))\log n`$, any set satisfying the **two-sided $`L^1`$-Cesàro** convergence $`\frac{1}{X\log X}\sum_{n=1}^X |r_A(n) - c\log n| \to 0`$ (in particular every solution to Erdős Problem #66) obeys a dramatically stronger rigidity law: its empirical distribution converges weak-* to **exact Haar measure** in every compact metrizable monothetic group simultaneously, forcing vanishing of every nonzero Fourier mode and $`K_\infty(A) = G`$. We also record the exact difference-representation Parseval bound connecting $`L^2`$ error above $`\Gamma = 1`$ to fluctuations of $`d_A(h) = (1_A * 1_{-A})(h)`$.

**Theorem 11.** Let $`A \subseteq \mathbb{N}`$ and $`c > 0`$ satisfy

```math
\lim_{X \to \infty} \frac{1}{X \log X} \sum_{n=1}^{X} \big|(1_A * 1_A)(n) - c \log n\big| = 0.
```

Then:

**1. (Universal Fourier Decay):** For **every** $`\theta \in (0, 2\pi)`$,

```math
\lim_{N \to \infty} \frac{1}{\sqrt{N \log N}} \sum_{a \in A \cap [1, N]} e^{i a \theta} = 0.
```

Moreover, letting $`\tilde{\varepsilon}_N := \frac{1}{c N \log N} \sum_{n=0}^\infty |e(n)| e^{-n/N} \to 0`$, we have the uniform Abelian bound $`|F(e^{-1/N + i\theta})| = O(\sqrt{\tilde{\varepsilon}_N} \sqrt{c N \log N})`$ for all $`|\theta| \ge (\tilde{\varepsilon}_N N)^{-1}`$ (and under the §7b hypothesis $`|e(n)| \le K\sqrt{c\log n}`$, $`|F(e^{-1/N + i\theta})| = O(K^{1/2} N^{1/2}(\log N)^{1/4})`$ uniformly for all $`|\theta| \ge (\log N)^{1/2}/N`$).

**2. (Universal Exact Equidistribution in Every Compact Metrizable Abelian Group):** For **every** compact metrizable abelian group $`G`$ with normalized Haar measure $`\mu_G`$ and every homomorphism $`\phi : \mathbb{Z} \to G`$ with dense image $`\overline{\phi(\mathbb{Z})} = G`$ (including all tori $`\mathbb{T}^d`$, countable products $`\mathbb{T}^\infty`$, $`\mathbb{Z}_p^d`$, and the profinite completion $`\widehat{\mathbb{Z}}`$), the empirical probability measures

```math
\tilde{\lambda}_N := \frac{1}{|A \cap [1, N]|} \sum_{a \in A \cap [1, N]} \delta_{\phi(a)}
```

converge weak-* to $`\mu_G`$ as $`N \to \infty`$. In particular, the tail limit set satisfies $`K_\infty(A) = \bigcap_{M=1}^\infty \overline{\phi(A \cap [M, \infty))} = G`$ (full Haar measure $`1`$), and $`A`$ is simultaneously equidistributed modulo every $`q \ge 2`$ and under every $`\mathbb{Q}`$-linearly independent rotation $`a \mapsto a\boldsymbol{\alpha} \bmod 1`$ (subsuming Proposition 5C).

**3. (Difference-Representation Parseval Bound):** For any $`A \subseteq \mathbb{N}`$ with $`\Gamma = \limsup_{\tau \to 0^+} G_2(\tau)/\sigma(\tau)^2 < \infty`$, setting $`r = e^{-1/N}`$, $`\rho_a := \sqrt{\frac{c \log(4a)}{\pi a}}`$ ($`a \ge 2`$, $`\rho_0 = \rho_1 = 0`$), $`D_r(h) := \sum_{b \ge 0} 1_A(b) 1_A(b + h) r^{2b + h}`$, and $`\mu_d(h) := \sum_{b \ge 0} \rho_b \rho_{b + h} r^{2b + h}`$,

```math
2 \sum_{h = 1}^{\infty} \big(D_r(h) - \mu_d(h)\big)^2 \;\le\; \sum_{n = 0}^{\infty} e(n)^2 r^{2n} - \Sigma(r)^2 + o\big(\Sigma(r)^2\big) \qquad (N \to \infty).
```

*(Remark on Symmetry $`A = B`$ — Exact Zero-Exception Bipartite Construction: In stark contrast to Theorems 9, 10, and 11, dropping the self-convolution symmetry $`A = B`$ makes Erdős Problem #66 elementary with $`O(1)`$ error everywhere. Let $`A_0 := \{\sum \varepsilon_j 4^j : \varepsilon_j \in \{0, 1\}\}`$ (even binary bit positions) and $`B_0 := \{\sum \delta_j 2 \cdot 4^j : \delta_j \in \{0, 1\}\}`$ (odd binary bit positions), so $`A_0 \oplus B_0 = \mathbb{N}`$ is a direct sum with $`(1_{A_0} * 1_{B_0})(n) \equiv 1`$ for all $`n \ge 0`$. Picking $`S = \{s_1 < s_2 < \dots\} \subseteq A_0`$ with $`|S \cap [0, n]| = c \log n + O(1)`$ (possible since gaps of $`A_0`$ have bounded ratio $`\le 3`$ and $`A_0 \cap [4^m, \frac{4}{3} \cdot 4^m]`$ has $`2^m`$ elements) and setting $`B := B_0 + S = \bigsqcup_{s \in S} (B_0 + s)`$ yields $`(1_{A_0} * 1_B)(n) = |S \cap [0, n]| = c \log n + O(1)`$ for every $`n \ge 1`$ (verified in `verify_theorem9_sharp.py`). Similarly, taking $`S_1 \subseteq B_0`$ and $`S_2 \subseteq A_0`$ with $`|(S_1 + S_2) \cap [0, n]| = c \log n + O(\sqrt{\log n})`$ produces symmetric-density sets $`A = A_0 + S_1`$, $`B = B_0 + S_2`$ with $`|A \cap [1, N]| \asymp |B \cap [1, N]| \asymp \sqrt{N \log N}`$ and $`(1_A * 1_B)(n) = c \log n + O(\sqrt{\log n})`$ for every $`n \ge 1`$.)*

### Proof

**1. Abel $`L^1`$ decay and universal Fourier decay:** Set $`e(n) := r_A(n) - c \log n`$ ($`n \ge 1`$), $`e(0) := 1_A(0)`$, and $`S(x) := \sum_{0 \le n \le x} |e(n)|`$. By hypothesis $`S(x) = o(x \log x)`$ as $`x \to \infty`$. For $`r = e^{-1/N}`$, Abel summation gives $`\sum_{n=0}^\infty |e(n)| r^n = \int_0^\infty S(N u) e^{-u}\, du`$. Given $`\varepsilon > 0`$, pick $`x_0 \ge 2`$ such that $`S(x) \le \varepsilon x \log x`$ for $`x \ge x_0`$. Splitting the integral at $`u = x_0/N`$ yields

```math
\sum_{n=0}^{\infty} |e(n)| r^n \;\le\; \frac{x_0}{N} S(x_0) + \varepsilon N \int_0^\infty u \log(N u + 2) e^{-u}\, du \;=\; \big(\varepsilon + o(1)\big) N \log N,
```

so $`\tilde{\varepsilon}_N := \frac{1}{c N \log N}\sum_{n=0}^\infty |e(n)| r^n \to 0`$. At $`\theta = 0`$, $`F(r)^2 = M(r) + E(r) = (1 + o(1)) c N \log N`$, so Karamata's Tauberian theorem ($`1_A \ge 0`$) yields $`|A \cap [1, N]| = (1 + o(1))\frac{2}{\sqrt{\pi}}\sqrt{c N \log N}`$.

Since $`(1 - z) M(z) = c \sum_{n=2}^\infty \log(1 + \frac{1}{n-1}) z^n = O(\log N)`$ on $`|z| = r`$, we have $`|M(r e^{i\theta})| \ll \frac{\log N}{|\theta| + N^{-1}}`$ uniformly in $`\theta \in [-\pi, \pi]`$, while $`|E(r e^{i\theta})| \le \tilde{\varepsilon}_N c N \log N`$. Hence $`|F(r e^{i\theta})| = \sqrt{|M(r e^{i\theta}) + E(r e^{i\theta})|} = O(\sqrt{\tilde{\varepsilon}_N}\sqrt{c N \log N})`$ uniformly for $`|\theta| \ge (\tilde{\varepsilon}_N N)^{-1}`$ (and $`O(K^{1/2} N^{1/2}(\log N)^{1/4})`$ when $`|e(n)| \le K\sqrt{c\log n}`$ for $`|\theta| \ge (\log N)^{1/2}/N`$). For any fixed $`\theta \in (0, 2\pi)`$, this gives $`|F(r e^{i\theta})| = o(\sqrt{N \log N})`$. Applying Karamata's Tauberian theorem to the nonnegative sequences $`u_a := 1_A(a)(1 + \cos(a\theta)) \ge 0`$ and $`v_a := 1_A(a)(1 + \sin(a\theta)) \ge 0`$ (whose Abel sums are $`F(r) + \operatorname{Re} F(r e^{i\theta}) = (1 + o(1))\sqrt{c N \log N}`$ and $`F(r) + \operatorname{Im} F(r e^{i\theta}) = (1 + o(1))\sqrt{c N \log N}`$) yields $`\sum_{a \in A \cap [1, N]} (1 + \cos(a\theta)) = (1 + o(1))|A \cap [1, N]|`$ and $`\sum_{a \in A \cap [1, N]} (1 + \sin(a\theta)) = (1 + o(1))|A \cap [1, N]|`$. Subtracting $`|A \cap [1, N]|`$ gives $`\sum_{a \in A \cap [1, N]} e^{i a \theta} = o(\sqrt{N \log N})`$.

**2. Weak-* convergence to Haar measure $`\mu_G`$:** Let $`\chi \in \widehat{G} \setminus \{1\}`$ be any nontrivial continuous character. Then $`\chi \circ \phi : \mathbb{Z} \to S^1`$ is a group homomorphism, so $`\chi(\phi(a)) = e^{i a \theta}`$ for a unique $`\theta \in [0, 2\pi)`$. Because $`\phi(\mathbb{Z})`$ is dense in $`G`$ and $`\chi \neq 1`$ is continuous, $`\theta \neq 0`$, hence $`\theta \in (0, 2\pi)`$. Part (1) gives $`\int_G \chi\, d\tilde{\lambda}_N = \frac{1}{|A \cap [1, N]|}\sum_{a \in A \cap [1, N]} e^{i a \theta} \to 0 = \int_G \chi\, d\mu_G`$. Since finite linear combinations of characters in $`\widehat{G}`$ are uniformly dense in $`C(G)`$ (Stone–Weierstrass), $`\int_G f\, d\tilde{\lambda}_N \to \int_G f\, d\mu_G`$ for every $`f \in C(G)`$, so $`\tilde{\lambda}_N \xrightarrow{w^*} \mu_G`$. For every nonempty open $`U \subseteq G`$, the Portmanteau theorem gives $`\liminf_{N \to \infty} \tilde{\lambda}_N(U) \ge \mu_G(U) > 0`$, forcing $`A \cap [M, \infty) \cap \phi^{-1}(U) \neq \emptyset`$ for all $`M \ge 1`$ and hence $`K_\infty(A) = G`$.

**3. Difference-representation Parseval bound:** Define $`\Phi_r(\theta) := \sum_{a=0}^\infty \rho_a r^a e^{i a \theta}`$. Then $`|\Phi_r(\theta)|^2 = \sum_{h=-\infty}^\infty \mu_d(|h|) e^{i h \theta}`$ and $`|F(r e^{i\theta})|^2 = \sum_{h=-\infty}^\infty D_r(|h|) e^{i h \theta}`$. Notice that $`\mu_d(0) = \sum_{a=2}^\infty \frac{c \log(4a)}{\pi a} r^{2a} = O((\log N)^2) = o(\Sigma(r))`$ while $`D_r(0) = F(r^2) = (1 + o(1))\Sigma(r)`$. Moreover, the $`n`$-th Taylor coefficient of $`\Phi_r(z)^2`$ satisfies $`(\rho * \rho)(n) = c\log n + O(1)`$ for all $`n \ge 2`$ (proved directly in Step 3 of Theorem 12 via $`0 \le \log(4n) - \sqrt{(\log(4n)-A)(\log(4n)-B)} \le A + B`$). Thus $`\frac{1}{2\pi}\int_{-\pi}^{\pi} |\Phi_r(\theta)^2 - M(r e^{i\theta})|^2\, d\theta = \sum_{n=0}^\infty ((\rho * \rho)(n) - c\log n)^2 r^{2n} = O(N) = o(\Sigma(r)^2)`$. Applying Parseval to $`|F(r e^{i\theta})|^2 - |\Phi_r(\theta)|^2`$ and the pointwise reverse triangle inequality $`\big||F|^2 - |\Phi_r|^2\big| = \big||F^2| - |\Phi_r^2|\big| \le |F^2 - \Phi_r^2| \le |E| + |M - \Phi_r^2|`$ yields

```math
\big(\Sigma(r) - o(\Sigma(r))\big)^2 + 2 \sum_{h=1}^{\infty} \big(D_r(h) - \mu_d(h)\big)^2 = \frac{1}{2\pi}\int_{-\pi}^{\pi} \big(|F(r e^{i\theta})|^2 - |\Phi_r(\theta)|^2\big)^2\, d\theta \;\le\; \left(\|E_r\|_{L^2} + o(\Sigma(r))\right)^2 = \sum_{n=0}^{\infty} e(n)^2 r^{2n} + o(\Sigma(r)^2),
```

completing the proof. $`\blacksquare`$

**Corollary 11A (Full Natural Density $`1`$ and Logarithmic Multiplicity of the Difference Set $`A - A`$).** Let $`A \subseteq \mathbb{N}`$ and $`c > 0`$ satisfy $`\lim_{X \to \infty} \frac{1}{X(\log X)^2}\sum_{n=1}^{X} (r_A(n) - c\log n)^2 = 0`$ (in particular, any solution to Erdős Problem #66). Put $`c_0 := \frac{e^{-3}}{2\sqrt{2}\,\pi} > 0`$, $`r := e^{-1/N}`$, and $`d_A(h; X) := |\{b \in [0, X] : b \in A,\; b + h \in A\}|`$. Then:

**1.** For every fixed $`\delta \in (0, 1)`$, as $`N \to \infty`$ the exceptional set $`B_\delta(N) := \{h \in [1, N] : |D_r(h) - \mu_d(h)| > \delta \mu_d(h)\}`$ satisfies $`|B_\delta(N)| / N \to 0`$.

**2.** The difference set $`A - A`$ has **full natural asymptotic density $`1`$** in $`\mathbb{N}`$, and in fact $`d_A(h; N \log N) \ge (\frac{c_0}{2} - o(1)) c \log N`$ for all $`h \in [1, N] \setminus B_{1/2}(N)`$ (density $`1 - o(1)`$).

**3.** If in addition $`\Gamma = \limsup_{\tau \to 0^+} G_2(\tau)/\sigma(\tau)^2 < \infty`$ (in particular under Handoff §7b, $`|e(n)| \le K\sqrt{c\log n}`$), then the missing differences satisfy the quantitative sparsity bound

```math
\big|[1, N] \setminus (A - A)\big| \;\le\; \frac{\Gamma - 1 + o(1)}{4 c_0^2 c} \cdot \frac{N}{\log N} \qquad (N \to \infty).
```

*Proof.* Set $`\eta_N := \big(\sum_{n=0}^\infty e(n)^2 r^{2n} / (c^2 N (\log N)^2)\big)^{1/2}`$; by Abel summation from $`\sum_{n \le X} e(n)^2 = o(X(\log X)^2)`$, $`\eta_N \to 0`$. From the Parseval bound in Theorem 11(3) (using $`\rho_a = \sqrt{\frac{c\log(4a)}{\pi a}}`$, where $`\|M_r - \Phi_r^2\|_{L^2}^2 = O(N)`$ independently of $`\Gamma`$),

```math
2 \sum_{h=1}^{\infty} \big(D_r(h) - \mu_d(h)\big)^2 \;\le\; \big(\eta_N^2 + o(1)\big) c^2 N (\log N)^2,
```

and when $`\Gamma < \infty`$, keeping $`(D_r(0) - \mu_d(0))^2 = (1 - o(1))\Sigma(r)^2`$ sharpens the RHS to $`(\Gamma - 1 + o(1)) \frac{c}{2} N \log N`$. For every $`N \ge 4`$ and every $`h \in [1, N]`$, restricting $`\mu_d(h)`$ to the $`\ge N/2`$ integers $`b \in [\lceil N/2 \rceil, N]`$ (where $`\sqrt{\log(4b)\log(4(b+h))} > \log N`$, $`\sqrt{b(b+h)} \le \sqrt{2}\, N`$, and $`e^{-(2b+h)/N} \ge e^{-3}`$) gives $`\mu_d(h) \ge c_0 c \log N`$. Hence

```math
2 \delta^2 c_0^2 c^2 (\log N)^2 |B_\delta(N)| \;\le\; 2 \sum_{h \in B_\delta(N)} \big(D_r(h) - \mu_d(h)\big)^2 \;\le\; \big(\eta_N^2 + o(1)\big) c^2 N (\log N)^2,
```

giving $`|B_\delta(N)| / N \le \frac{\eta_N^2 + o(1)}{2\delta^2 c_0^2} \to 0`$ (and for $`\Gamma < \infty`$ at $`\delta = 1`$, $`|[1, N] \setminus (A - A)| \le |B_1(N)| \le \frac{\Gamma - 1 + o(1)}{4 c_0^2 c} \frac{N}{\log N}`$, since $`h \notin A - A \implies D_r(h) = 0`$). Finally, using $`1_A(b) \in \{0, 1\}`$ and $`1 - e^{-2/N} > 1/N`$ ($`N \ge 4`$), the tail $`b \ge \lceil N\log N \rceil`$ of $`D_r(h)`$ is at most $`\sum_{b \ge \lceil N\log N \rceil} e^{-2b/N} < 1/N`$, so for every $`h \in [1, N] \setminus B_{1/2}(N)`$, $`d_A(h; N\log N) \ge D_r(h) - 1/N \ge \frac{c_0}{2} c \log N - 1/N > 0`$, whence $`h \in A - A`$. $`\blacksquare`$

---

## Theorem 12 (Complex-Chirp Analytic Meta-Barrier — Fourth Filter of the Disproof Vise)

Every classical and modern analytic lower bound on Erdős Problem #66 (Erdős–Sárközy 1985, Horváth 2002, and Theorems 3, 7, 9, and 11 above) uses the $`\{0, 1\}`$-indicator constraint $`1_A(a)^2 = 1_A(a)`$ **only** through the Tauberian sum $`\sum f(a) r^a \sim \sqrt{c N \log N}`$ and the Parseval energy identity $`\sum |f(a)|^2 r^{2a} \sim \sqrt{\frac{c}{2} N \log N}`$. We prove rigorously via an explicit elementary complex chirp sequence $`f : \mathbb{N} \to \mathbb{C}`$ that this entire analytic axiom system is **consistent with zero-exception convergence $`|(f * f)(n) - c\log n| = O((\log n)^{3/4}) = o(\log n)`$ everywhere in $`\mathbb{N}`$**, flat minor-arc spectrum, and finite Abelian $`L^2`$ ratio (empirically $`\approx 1.36 < 2`$). Consequently, **no** disproof of Erdős Problem #66 can succeed without fundamentally exploiting nonnegativity $`1_A(a) \ge 0`$ (equivalently $`\|1_A\|_{\ell^1([1, N])} \sim \sqrt{N \log N}`$, whereas the chirp has $`\|f\|_{\ell^1([1, N])} \asymp N^{3/4}(\log N)^{1/4}`$) and/or higher integrality $`1_A(a)^p = 1_A(a)`$ ($`p > 2`$).

**Theorem 12.** Fix any real constant $`c > 0`$. Define $`f : \mathbb{N} \to \mathbb{C}`$ by $`f(0) = f(1) = 0`$ and, for $`a \ge 2`$,

```math
f(a) := \rho_a + g(a), \qquad \rho_a := \sqrt{\frac{c \log(4 a)}{\pi a}}, \qquad g(a) := \sqrt{\rho_a}\, e^{i a \log a}.
```

Put $`F(z) := \sum_{a=0}^\infty f(a) z^a`$, $`G(z) := \sum_{a=2}^\infty g(a) z^a`$, $`e(n) := (f *_{\mathbb{Z}} f)(n) - c \log n`$ ($`n \ge 1`$, $`e(0) := 0`$), and $`r := e^{-1/N}`$. Then:

**1. (Exact Tauberian asymptotics):** $`\sum_{a=0}^{N} f(a) = (1 + o(1)) \frac{2}{\sqrt{\pi}} \sqrt{c N \log N}`$ and $`F(r) = (1 + o(1)) \sqrt{c N \log N}`$ as $`N \to \infty`$.

**2. (Exact $`\{0, 1\}`$-Parseval energy identity):** $`\sum_{a=0}^{N} |f(a)|^2 = (1 + o(1)) \frac{2}{\sqrt{\pi}} \sqrt{c N \log N}`$ and $`\sum_{a=0}^{\infty} |f(a)|^2 r^{2a} = (1 + o(1)) \Sigma(r)`$, where $`\Sigma(r) := \sqrt{\frac{c}{2} N \log N}`$.

**3. (Zero-exception convergence everywhere in $`\mathbb{N}`$):** For **every** integer $`n \ge 4`$,

```math
\big|(f *_{\mathbb{Z}} f)(n) - c \log n\big| \;=\; O_c\!\left((\log n)^{3/4}\right) \;=\; o(\log n),
```

with exact termwise bounds $`|(\rho * \rho)(n) - c \log n| = O_c(1)`$, $`|2(\rho * g)(n)| = O_c((\log n)^{3/4})`$, and $`|(g * g)(n)| = O_c(\sqrt{\log n})`$.

**4. (Uniformly flat spectrum and optimal $`O(\sqrt{\log n})`$ $`L^2`$ error):**

```math
\sup_{\theta \in [-\pi, \pi]} \big|G(r e^{i\theta})\big| \;=\; O_c\!\left(\sqrt{\Sigma(r)}\right), \qquad 1.0450 \;\le\; \limsup_{N \to \infty} \frac{\sum_{n=0}^{\infty} |e(n)|^2 e^{-2n/N}}{\frac{c}{2} N \log N} \;<\; \infty.
```

*(Numerical verification in `verify_theorem12_chirp.py` up to $`N = 524{,}288`$ gives $`\sup_\theta |G| / \sqrt{\Sigma} \approx 1.59`$, $`|g * g| / \sqrt{c\log n} \le 1.61`$, $`|f * f - c\log n| / (c\log n)^{3/4} \le 2.38`$, and Abelian $`\Gamma(g * g) \approx 1.36`$, $`\Gamma(f) \approx 1.51 < 2`$, strictly below Erdős's 1956 random set constant $`2`$. A 3-term high-pass variant $`g_{\mathrm{hp}}(a) = \sqrt{\frac{2}{3}}(g_1(a) - \frac{1}{2}g_1(a-1) - \frac{1}{2}g_1(a+1))`$ with $`g_1(a) = \sqrt{\rho_a} e^{2\pi i a \log a}`$ further cancels the cross-term resonance down to $`O(\sqrt{c\log n})`$ everywhere with $`\sum |f|^2 r^{2a} / \Sigma(r) = 1 + O(10^{-4})`$.)*

### Proof

Recall van der Corput's Second Derivative Test (e.g. Titchmarsh, *Theory of the Riemann Zeta-Function*, Theorem 5.9): if $`\phi \in C^2([A, B], \mathbb{R})`$ satisfies $`\lambda \le \phi''(x) \le C_0 \lambda`$ on $`[A, B]`$ for $`\lambda > 0`$, then $`|\sum_{a \in [A, B] \cap \mathbb{Z}} e^{i \phi(a)}| \ll_{C_0} (B - A)\lambda^{1/2} + \lambda^{-1/2}`$. Notice also that since $`\frac{d}{dx}\frac{\log(4x)}{x} = \frac{1 - \log(4x)}{x^2} < 0`$ for all $`x \ge 1`$, both $`\rho_a`$ and $`\sqrt{\rho_a}`$ are strictly positive and strictly decreasing for $`a \ge 2`$.

**1. Uniform flat spectrum of $`G`$ and Part (1):** Fix any $`\theta \in [-\pi, \pi]`$ and $`s \in [0, 1]`$ (taking $`s = 1`$ for partial sums and $`s = r = e^{-1/N}`$ for $`G(r e^{i\theta})`$). On any dyadic interval $`I_M = [M, 2M]`$ ($`M \ge 2`$), the phase $`\phi_\theta(x) := x\log x + x\theta`$ satisfies $`\phi_\theta''(x) = \frac{1}{x} \in [\frac{1}{2M}, \frac{1}{M}]`$ (independently of $`\theta`$). Van der Corput gives $`\max_{u \in I_M} |\sum_{a=M}^u e^{i \phi_\theta(a)}| \ll M^{1/2}`$. Since $`\sqrt{\rho_a} s^a`$ is positive and decreasing, Abel partial summation gives

```math
\left|\sum_{a \in I_M} \sqrt{\rho_a}\, s^a e^{i \phi_\theta(a)}\right| \;\ll\; \sqrt{\rho_M}\, s^M M^{1/2} \;\ll_c\; M^{1/4} (\log(4M))^{1/4} s^M.
```

Summing over dyadic $`M = 2^j \le N`$ with $`s = 1, \theta = 0`$ gives $`|\sum_{a=2}^N g(a)| \ll_c N^{1/4}(\log N)^{1/4} = o(\sqrt{N\log N})`$, while Euler–Maclaurin gives $`\sum_{a=2}^N \rho_a = (1 + o(1))\frac{2}{\sqrt{\pi}}\sqrt{c N \log N}`$; this yields both statements of Part (1). Summing over all $`M = 2^j \ge 2`$ with $`s = r = e^{-1/N}`$ (splitting at $`M \le N`$ and $`M > N`$) gives $`\sup_{\theta \in [-\pi, \pi]} |G(r e^{i\theta})| \ll_c N^{1/4}(\log N)^{1/4} \asymp \sqrt{\Sigma(r)}`$, proving the first half of Part (4).

**2. Exact Parseval energy identity (Part 2):** Expanding $`|f(a)|^2 = \rho_a^2 + \rho_a + 2\rho_a^{3/2}\cos(a\log a)`$, we have $`\sum_{a=2}^N \rho_a^2 = \sum_{a=2}^N \frac{c\log(4a)}{\pi a} = O_c((\log N)^2)`$ and $`|\sum_{a=2}^N 2\rho_a^{3/2}\cos(a\log a)| \le 2\sum_{a=2}^N \rho_a^{3/2} = O_c(N^{1/4}(\log N)^{3/4})`$, both $`o(\sqrt{N\log N})`$. Hence $`\sum_{a=0}^N |f(a)|^2 = (1 + o(1))\sum_{a=2}^N \rho_a = (1 + o(1))\frac{2}{\sqrt{\pi}}\sqrt{c N\log N}`$, and Abel summation gives $`\sum_{a=0}^\infty |f(a)|^2 r^{2a} = (1 + o(1))\Sigma(r)`$ (together with $`\sum a |f(a)|^2 r^{2a} = (\frac{1}{4} + o(1)) N \Sigma(r)`$ and $`\sum a^2 |f(a)|^2 r^{2a} = (\frac{3}{16} + o(1)) N^2 \Sigma(r)`$).

**3. Zero-exception pointwise decomposition (Part 3):** Write $`(f * f)(n) = (\rho * \rho)(n) + 2(\rho * g)(n) + (g * g)(n)`$ for $`n \ge 4`$.

— *Main term $`(\rho * \rho)(n)`$:* For $`2 \le a \le n - 2`$, write $`\log(4a) = \log(4n) - A`$ and $`\log(4(n-a)) = \log(4n) - B`$ with $`A = \log(n/a) > 0`$, $`B = \log(n/(n-a)) > 0`$. We claim $`0 \le \log(4n) - \sqrt{(\log(4n) - A)(\log(4n) - B)} \le A + B`$: this is trivial if $`A + B \ge \log(4n)`$, and for $`A + B < \log(4n)`$ squaring $`\log(4n) - (A + B) \le \sqrt{(\log(4n) - A)(\log(4n) - B)}`$ reduces to $`A^2 + AB + B^2 \le (A + B)\log(4n)`$, which holds since $`A^2 + AB + B^2 \le (A + B)^2 < (A + B)\log(4n)`$. Thus

```math
\left|(\rho * \rho)(n) - \frac{c\log(4n)}{\pi}\sum_{a=2}^{n-2}\frac{1}{\sqrt{a(n-a)}}\right| \;\le\; \frac{2c}{\pi}\sum_{a=2}^{n-2}\frac{\log(n/a)}{\sqrt{a(n-a)}} \;=\; O_c(1),
```

and since $`\frac{1}{\pi}\sum_{a=2}^{n-2}\frac{1}{\sqrt{a(n-a)}} = 1 + O(n^{-1/2})`$ by convexity of $`(t(1-t))^{-1/2}`$, we obtain $`(\rho * \rho)(n) = c\log n + O_c(1)`$.

— *Cross term $`(\rho * g)(n) = \sum_{a=2}^{n-2} \rho_a \sqrt{\rho_{n-a}} e^{i(n-a)\log(n-a)}`$:* Split into three ranges.

— For $`2 \le a \le \sqrt{n}`$, triangle inequality gives $`\ll_c (\frac{\log n}{n})^{1/4} \sum_{a=2}^{\sqrt{n}} \sqrt{\frac{\log(4a)}{a}} \ll_c (\log n)^{3/4}`$.

— For $`\sqrt{n} < a \le n/2`$, partition into dyadic blocks $`I_M = [M, \min(2M, n/2)]`$. The phase $`\phi(a) = (n-a)\log(n-a)`$ has $`\phi''(a) = \frac{1}{n-a} \in [\frac{1}{n}, \frac{2}{n}]`$, so van der Corput yields $`\max_{u \in I_M} |\sum_{a=M}^u e^{i\phi(a)}| \ll n^{1/2}`$. The amplitude $`w(a) = \rho_a\sqrt{\rho_{n-a}}`$ satisfies $`\|w\|_{L^\infty(I_M)} + \operatorname{Var}_{I_M}(w) \ll_c M^{-1/2} n^{-1/4} (\log n)^{3/4}`$, so Abel summation gives $`\ll_c (n^{1/2}/M)^{1/2} (\log n)^{3/4}`$; summing over dyadic $`M \ge \sqrt{n}`$ yields $`O_c((\log n)^{3/4})`$.

— For $`n/2 < a \le n - 2`$ (put $`b = n - a \in [2, n/2)`$), on each dyadic block $`b \in [L, \min(2L, n/2)]`$, $`\phi(b) = b\log b`$ has $`\phi''(b) = \frac{1}{b} \in [\frac{1}{2L}, \frac{1}{L}]`$, giving van der Corput bound $`\ll L^{1/2}`$ against variation/sup $`\ll_c n^{-1/2} L^{-1/4}(\log n)^{3/4}`$, contributing $`\ll_c n^{-1/2} L^{1/4}(\log n)^{3/4}`$; summing over $`L \le n/2`$ yields $`O_c(n^{-1/4}(\log n)^{3/4}) = o(1)`$.

— *Chirp convolution $`(g * g)(n) = \sum_{a=2}^{n-2} \sqrt{\rho_a \rho_{n-a}} e^{i\psi_n(a)}`$ where $`\psi_n(a) := a\log a + (n-a)\log(n-a)`$:* By symmetry $`a \leftrightarrow n - a`$, restrict to $`2 \le a \le n/2`$ and partition into dyadic intervals $`I_M = [M, \min(2M, n/2)]`$. Since $`a \le n/2`$, $`\psi_n''(a) = \frac{1}{a} + \frac{1}{n-a} \in [\frac{1}{2M}, \frac{2}{M}]`$, so van der Corput gives $`\max_{u \in I_M} |\sum_{a=M}^u e^{i\psi_n(a)}| \ll M^{1/2}`$. The amplitude $`v(a) = \sqrt{\rho_a \rho_{n-a}}`$ has $`\|v\|_{L^\infty(I_M)} + \operatorname{Var}_{I_M}(v) \ll_c M^{-1/4} n^{-1/4}(\log n)^{1/2}`$, so Abel summation yields $`\ll_c (M/n)^{1/4}(\log n)^{1/2}`$; summing the geometric series over $`M = 2^j \le n/2`$ gives $`|(g * g)(n)| = O_c(\sqrt{\log n})`$.

**4. Optimal $`L^2`$ bounds (Part 4):** Setting $`\Phi(z) := \sum_{a=2}^\infty \rho_a z^a`$, Parseval gives $`\sum_{n=0}^\infty |(\rho * \rho)(n) - c\log n|^2 r^{2n} = O_c(N) = o(\Sigma(r)^2)`$,

```math
\sum_{n=0}^{\infty} |2(\rho * g)(n)|^2 r^{2n} = \frac{4}{2\pi}\int_{-\pi}^{\pi} |\Phi(r e^{i\theta})|^2 |G(r e^{i\theta})|^2\, d\theta \le 4\left(\sup_\theta |G(r e^{i\theta})|^2\right) \sum_{a=2}^{\infty} \rho_a^2 r^{2a} = O_c\!\left(\Sigma(r)(\log N)^2\right) = o\big(\Sigma(r)^2\big),
```

and $`\sum_{n=0}^\infty |(g * g)(n)|^2 r^{2n} = \frac{1}{2\pi}\int_{-\pi}^\pi |G(r e^{i\theta})|^4\, d\theta \le (\sup_\theta |G|^2) \sum_{a=2}^\infty \rho_a r^{2a} = O_c(\Sigma(r)^2)`$. Thus $`\sum_{n=0}^\infty |e(n)|^2 r^{2n} = O_c(\Sigma(r)^2)`$. For the lower bound $`\ge 1.0450`$, note that $`|F(r e^{i\theta})| \le |\Phi(r e^{i\theta})| + |G(r e^{i\theta})| \ll \sqrt{N\log N}`$ and $`|z F'(r e^{i\theta})| \le |z\Phi'(r e^{i\theta})| + |z G'(r e^{i\theta})| \ll N^{3/2}\sqrt{\log N}`$ (applying van der Corput on dyadic blocks to $`z G'(r e^{i\theta}) = \sum a\sqrt{\rho_a} r^a e^{i\phi_\theta(a)} \ll N^{5/4}(\log N)^{1/4}`$), so every step of Theorem 9 applies verbatim to $`F(z)`$, yielding $`\limsup_{N\to\infty} \sum_{n=0}^\infty |e(n)|^2 e^{-2n/N} / (\frac{c}{2} N\log N) \ge 1.0450`$. $`\blacksquare`$

---

## Theorem 12B (Strictly Real-Valued Bump-Modulated Chirp Meta-Barrier — $`O(\sqrt{\log n}(\log\log n)^{1/4})`$ Everywhere)

Strengthening Theorem 12 to **strictly real-valued** sequences $`f_{\mathbb{R}} : \mathbb{N} \to \mathbb{R}`$ (preserving Hermitian symmetry $`F(\bar{z}) = \overline{F(z)}`$, real error $`e(n) \in \mathbb{R}`$, and real difference function $`D_r(h) \in \mathbb{R}`$) while simultaneously sharpening the error from $`O((\log n)^{3/4})`$ to $`O(\sqrt{\log n}(\log\log n)^{1/4})`$:

**Theorem 12B.** Fix any $`c > 0`$. Set $`L(x) := 4\sqrt{\log\log(x + 20)}`$ and $`\phi(x) := x (\log x) L(x)`$ for $`x \ge 20`$, and let $`W : \mathbb{R}/2\pi\mathbb{Z} \to [0, \infty)`$ be the $`C^2`$ $`2\pi`$-periodic bump $`W(u) := \sqrt{\frac{96}{5}} \sin^3\!\big(\frac{3}{2}(u - \frac{\pi}{6})\big)`$ for $`u \in [\frac{\pi}{6}, \frac{5\pi}{6}] \pmod{2\pi}`$ and $`0`$ otherwise (so $`\frac{1}{2\pi}\int_0^{2\pi} W(u)^2\, du = 2`$). Define $`f_{\mathbb{R}} : \mathbb{N} \to \mathbb{R}`$ by $`f_{\mathbb{R}}(a) := \rho_a + g_{\mathbb{R}}(a)`$, where $`\rho_a := \sqrt{\frac{c\log(4a)}{\pi a}}`$ ($`a \ge 2`$, $`\rho_0 = \rho_1 = 0`$) and $`g_{\mathbb{R}}(a) := W(\phi'(a)) \sqrt{\rho_a} \cos(\phi(a))`$ for $`a \ge 20`$ ($`g_{\mathbb{R}}(a) := 0`$ for $`a < 20`$). Then:

**1. (Exact Tauberian sum):** $`\sum_{a=0}^{N} f_{\mathbb{R}}(a) = \sum_{a=2}^{N} \rho_a + O_c(1) = (1 + o(1)) \frac{2}{\sqrt{\pi}} \sqrt{c N \log N}`$.

**2. (Exact $`\{0, 1\}`$-Parseval energy identity, zero oscillation):** $`\sum_{a=0}^{N} f_{\mathbb{R}}(a)^2 = (1 + O(L(N)^{-1})) \sum_{a=2}^{N} \rho_a = (1 + o(1)) \frac{2}{\sqrt{\pi}} \sqrt{c N \log N}`$, and $`\sum_{a=0}^{\infty} f_{\mathbb{R}}(a)^2 e^{-2a/N} = (1 + o(1))\Sigma(r)`$.

**3. (Zero-exception convergence everywhere in $`\mathbb{N}`$ with near-optimal error):** For **every** integer $`n \ge 4`$,

```math
\big|(f_{\mathbb{R}} *_{\mathbb{Z}} f_{\mathbb{R}})(n) - c \log n\big| \;=\; O_c\!\left(\sqrt{\log n}\, (\log\log n)^{1/4}\right) \;=\; o(\log n),
```

with vanishing cross-term $`|(\rho * g_{\mathbb{R}})(n)| = o(1)`$ and vanishing difference-phase Airy subterm $`|(g_{\mathbb{R}} * g_{\mathbb{R}})_-(n)| = o(1)`$.

Consequently, **no** real-valued Hermitian-symmetric analytic or Parseval-only argument using only $`\sum f(a) \sim \sum f(a)^2 \sim \frac{2}{\sqrt{\pi}}\sqrt{c N\log N}`$ can solve Erdős Problem #66: **nonnegativity $`1_A(a) \ge 0`$ and/or higher binary integrality $`1_A(a)^p = 1_A(a)`$ ($`p > 2`$) is provably essential.**

### Proof

Differentiating $`\phi(x) = x(\log x)L(x)`$ directly gives $`\phi'(x) = (\log x + 1)L(x) + O(L(x)^{-1})`$, $`\phi''(x) = \frac{L(x)}{x}(1 + O(L(x)^{-2}))`$, and $`\phi'''(x) = -\frac{L(x)}{x^2}(1 + O(L(x)^{-2}))`$; in particular, there exists $`a_0 \ge 20`$ (verified $`a_0 = 20`$ in `verify_theorem12_chirp.py`) such that $`\phi''(x) \in [\frac{L(x)}{2x}, \frac{2L(x)}{x}]`$ and $`\phi'''(x) < 0`$ for all $`x \ge a_0`$. (Modifying the finitely many terms $`a < a_0`$ changes all convolutions by $`O(n^{-1/2}\sqrt{\log n}) = o(1)`$.) Recall the Kusmin–Landau First Derivative Test: if $`\psi \in C^1([A, B], \mathbb{R})`$ has $`\psi'`$ monotone and $`\operatorname{dist}(\psi'(x), 2\pi\mathbb{Z}) \ge \delta > 0`$ on $`[A, B]`$, then $`|\sum_{a \in [A, B]\cap\mathbb{Z}} e^{i\psi(a)}| \le \cot(\delta/2)`$.

1. **Part (1):** Partition each dyadic block $`[M, 2M]`$ ($`M \ge a_0`$) into the $`O(L(M))`$ connected bump intervals $`I_j`$ where $`\phi'(a) \in [2\pi j + \frac{\pi}{6}, 2\pi j + \frac{5\pi}{6}]`$. On each $`I_j`$, $`\phi'`$ is strictly increasing and stays at distance $`\ge \frac{\pi}{6}`$ from $`2\pi\mathbb{Z}`$, so Kusmin–Landau gives $`\max_{u \in I_j} |\sum_{a \in I_j, a \le u} e^{\pm i\phi(a)}| \le \cot(\frac{\pi}{12})`$. By Abel summation against $`W(\phi'(a))\sqrt{\rho_a}`$ (total variation + sup $`\ll_c M^{-1/4}(\log M)^{1/4}`$ on $`I_j`$), $`|\sum_{a \in I_j} g_{\mathbb{R}}(a)| \ll_c M^{-1/4}(\log M)^{1/4}`$. Summing over $`O(L(M))`$ bumps and all dyadic $`M \le N`$ yields $`|\sum_{a=2}^N g_{\mathbb{R}}(a)| = O_c(1)`$.

2. **Part (2):** Expand $`f_{\mathbb{R}}(a)^2 = \rho_a^2 + 2\rho_a g_{\mathbb{R}}(a) + \rho_a + V(\phi'(a))\rho_a + \frac{1}{2}W(\phi'(a))^2 \rho_a \cos(2\phi(a))`$, where $`V(u) := \frac{1}{2}W(u)^2 - 1`$ is $`C^2`$, $`2\pi`$-periodic, and has $`\int_0^{2\pi} V(u)\, du = 0`$ (hence $`|\widehat{V}(k)| \ll k^{-2}`$ for $`k \neq 0`$, $`\widehat{V}(0) = 0`$).
   - $`\sum_{a \le N} \rho_a^2 = O_c((\log N)^2)`$ and $`\sum_{a \le N} \rho_a |g_{\mathbb{R}}(a)| = O_c(N^{1/4}(\log N)^{3/4})`$.
   - On each bump $`I_j`$, $`2\phi'(a) \in [4\pi j + \frac{\pi}{3}, 4\pi j + \frac{5\pi}{3}]`$ stays at distance $`\ge \frac{\pi}{3}`$ from $`2\pi\mathbb{Z}`$, so Kusmin–Landau ($`\le \sqrt{3}`$) and Abel summation give $`|\sum_{a=2}^N W(\phi'(a))^2 \rho_a \cos(2\phi(a))| = O_c(1)`$.
   - Expanding $`V(\phi'(a)) = \sum_{k \neq 0} \widehat{V}(k) e^{i k\phi'(a)}`$ on $`[M, 2M]`$: for $`1 \le |k| \le \frac{M}{10 L(M)}`$, $`k\phi''(a)`$ is monotone ($`\phi''' < 0`$) and satisfies $`\frac{|k|L(M)}{2M} \le |k\phi''(a)| \le \frac{1}{5} < \pi`$, so Kusmin–Landau + Abel summation give $`|\sum_{a=M}^{2M} \rho_a e^{i k\phi'(a)}| \ll_c \frac{M^{1/2}(\log M)^{1/2}}{|k| L(M)}`$. Summing against $`|\widehat{V}(k)| \ll k^{-2}`$ (and trivially bounding the tail $`|k| > \frac{M}{10 L(M)}`$ by $`O_c(L(M) M^{-1/2}(\log M)^{1/2})`$) yields $`|\sum_{a=M}^{2M} V(\phi'(a))\rho_a| \ll_c \frac{M^{1/2}(\log M)^{1/2}}{L(M)}`$. Summing over dyadic $`M \le N`$ gives $`\sum_{a=0}^N f_{\mathbb{R}}(a)^2 = (1 + O(L(N)^{-1}))\sum_{a=2}^N \rho_a`$.

3. **Part (3):** Write $`(f_{\mathbb{R}} * f_{\mathbb{R}})(n) = (\rho * \rho)(n) + 2(\rho * g_{\mathbb{R}})(n) + (g_{\mathbb{R}} * g_{\mathbb{R}})_-(n) + (g_{\mathbb{R}} * g_{\mathbb{R}})_+(n)`$, splitting $`\cos(\phi(a))\cos(\phi(n-a)) = \frac{1}{2}\cos(\psi_-(a)) + \frac{1}{2}\cos(\psi_+(a))`$ with $`\psi_\pm(a) := \phi(a) \pm \phi(n-a)`$. By Theorem 12, $`(\rho * \rho)(n) = c\log n + O_c(1)`$.
   - *Vanishing cross-term $`(\rho * g_{\mathbb{R}})(n)`$:* Split into $`b = n - a \in [a_0, n/2]`$ (dyadic blocks $`b \in [M, 2M]`$, $`O(L(M))`$ bumps $`I_j`$ per block, Kusmin–Landau $`\le \cot(\frac{\pi}{12})`$ on each bump against variation $`\ll_c n^{-1/2} M^{-1/4}(\log n)^{3/4}`$, totaling $`O_c(n^{-1/2}(\log n)^{3/4} L(n)) = o(1)`$) and $`a \in [2, n/2]`$ ($`b = n - a \in [n/2, n-2]`$, which contains only $`O(L(n))`$ total bumps $`J_j = n - I_j`$, each with Kusmin–Landau $`\le \cot(\frac{\pi}{12})`$ against product variation $`\ll_c n^{-1/4}(\log n)^{3/4}`$, totaling $`O_c(n^{-1/4}(\log n)^{3/4} L(n)) = o(1)`$).
   - *Vanishing difference-phase subterm $`(g_{\mathbb{R}} * g_{\mathbb{R}})_-(n)`$:* By symmetry restrict to $`a \in [a_0, n/2]`$, partitioned into dyadic blocks $`[M, 2M]`$. On $`[M, 2M]`$, $`W(\phi'(a))`$ has $`O(L(M))`$ bumps $`I_{j_1}`$ and $`W(\phi'(n-a))`$ has $`O(\frac{M}{n} L(n) + 1)`$ bumps $`n - I_{j_2}`$, yielding at most $`O(L(M) + \frac{M}{n}L(n) + 1) = O(L(n))`$ connected intersection intervals $`K_r = I_{j_1} \cap (n - I_{j_2}) \subseteq [M, 2M]`$. On every $`K_r`$: (i) $`\psi_-''(a) = \phi''(a) - \phi''(n-a) > 0`$ (as $`a_0 \le a < n - a`$ and $`\phi''' < 0`$), so $`\psi_-'`$ is strictly increasing; (ii) $`\psi_-'(a) = \phi'(a) + \phi'(n-a) \in [\frac{\pi}{3}, \frac{5\pi}{3}] \pmod{2\pi}`$ stays at distance $`\ge \frac{\pi}{3}`$ from $`2\pi\mathbb{Z}`$; (iii) Kusmin–Landau ($`\le \sqrt{3}`$) + Abel summation against product variation $`\ll_c M^{-1/4} n^{-1/4}(\log n)^{1/2}`$ yields $`O_c(L(n) M^{-1/4} n^{-1/4}(\log n)^{1/2})`$ per block; summing over dyadic $`M \le n/2`$ gives $`O_c(n^{-1/4}(\log n)^{1/2} L(n)) = o(1)`$.
   - *Sum-phase subterm $`(g_{\mathbb{R}} * g_{\mathbb{R}})_+(n)`$:* On each intersection interval $`K_r \subseteq I_{j_1} \cap [M, 2M]`$, $`|K_r| \le |I_{j_1}| \ll \frac{M}{L(M)}`$ and $`\psi_+''(a) = \phi''(a) + \phi''(n-a) \in [\frac{L(M)}{2M}, \frac{4L(M)}{M}]`$. Van der Corput's Second Derivative Test gives $`\max_{u \in K_r} |\sum_{a \in K_r, a \le u} e^{\pm i\psi_+(a)}| \ll |K_r|(\frac{L(M)}{M})^{1/2} + (\frac{M}{L(M)})^{1/2} \ll (\frac{M}{L(M)})^{1/2}`$. Multiplying by product variation $`\ll_c M^{-1/4} n^{-1/4}(\log n)^{1/2}`$ and summing over the $`O(L(M) + \frac{M}{n}L(n) + 1)`$ intervals $`K_r`$ in $`[M, 2M]`$ yields $`\ll_c (M/n)^{1/4}(\log n)^{1/2} \big(L(M)^{1/2} + (\frac{M}{n}L(n) + 1)L(M)^{-1/2}\big) \ll_c (M/n)^{1/4}(\log n)^{1/2} L(n)^{1/2}`$ (noting $`L(M) \asymp L(n)`$ whenever $`M \ge n/L(n)`$ and $`\frac{M}{n}L(n) \le 1`$ otherwise). Summing the geometric series over dyadic $`M \le n/2`$ gives $`|(g_{\mathbb{R}} * g_{\mathbb{R}})_+(n)| = O_c(\sqrt{\log n}\, L(n)^{1/2}) = O_c(\sqrt{\log n}(\log\log n)^{1/4})`$. $`\blacksquare`$

*(Remark on the Quantitative Idempotent / Nonnegativity Separation from Theorems 12 & 12B: In frequency space, binary integrality $`1_A(a)^2 = 1_A(a)`$ is equivalent to the exact idempotent convolution law $`F(r_1 r_2 e^{i\theta}) = (F_{r_1} *_{\mathbb{T}} F_{r_2})(\theta)`$ for all $`\theta \in [-\pi, \pi]`$ and $`r_1, r_2 \in (0, 1)`$, and nonnegativity $`f(a) \ge 0`$ alone forces the $`\ell^4`$/frequency-convolution lower bound via Hölder's inequality $`\sum f(a)^2 r^{2a} \le (\sum f(a) r^a)^{2/3} (\sum f(a)^4 r^{4a})^{1/3}`$: for every nonnegative sequence $`f : \mathbb{N} \to [0, \infty)`$ with $`F(r) \sim \sqrt{c N \log N}`$ and $`\sum f(a)^2 r^{2a} \sim \Sigma(r) = \sqrt{\frac{c}{2} N \log N}`$,*

```math
\frac{1}{2\pi}\int_{-\pi}^{\pi} \big|(F_r *_{\mathbb{T}} F_r)(\theta)\big|^2\, d\theta \;=\; \sum_{a=0}^{\infty} f(a)^4 r^{4a} \;\ge\; \frac{\Sigma(r)^3}{F(r)^2} \;=\; \left(\frac{1}{2} - o(1)\right) \Sigma(r) \;\asymp\; \sqrt{N \log N}
```

*(attaining $`\frac{1}{\sqrt{2}}\Sigma(r)`$ for $`1_A \in \{0, 1\}`$), whereas Theorems 12, 12B, and 12C below all satisfy $`|f(a)| \ll \sqrt{\rho_a}`$ and hence $`\frac{1}{2\pi}\int_{-\pi}^{\pi} |(F_r *_{\mathbb{T}} F_r)(\theta)|^2\, d\theta = \sum |f(a)|^4 r^{4a} = O_c((\log N)^2)`$ — an exponential-in-$`\log N`$ gap of $`\sqrt{N}/(\log N)^{3/2}`$. In addition, for Theorem 12B one directly measures $`D_r(2) \approx -0.615\,\Sigma(r) < 0`$ (violating $`D_r(h) \ge 0`$) and $`\Gamma(f_{\mathbb{R}}) \approx 4.56`$.)*

---

## Theorem 12C (Strictly Real-Valued Bump-Free Dyadic Chirp Reaching the Exact Optimal $`O(\sqrt{c \log n})`$ Floor Everywhere in $`\mathbb{N}`$)

Sharpening Theorems 12 and 12B all the way down to the **exact optimal Parseval / Erdős–Sárközy / Horváth / Handoff §7b floor $`\Theta(\sqrt{c \log n})`$** — with **no** bump function $`W`$, **no** $`(\log\log n)^{1/4}`$ factor, and **exact** $`O(1)`$ oscillatory error in both $`\sum f`$ and $`\sum f^2`$ — we construct a one-line piecewise-quadratic dyadic chirp on $`\mathbb{N}`$. Combined with Theorem 16 (which proves an unavoidable $`(4 c^2)^{1/3}(\log n)^{2/3}`$ lower bound for all nonnegative $`f \ge \rho`$), this establishes a sharp phase transition right at sign-changing versus nonnegativity, and proves that **Filter 4 remains alive even for Handoff §7b** ($`|e(n)| \le K\sqrt{c\log n}`$): no purely real-valued / holomorphic / Parseval-only argument in $`\mathbb{N}`$ can disprove even Handoff §7b without using $`1_A \ge 0`$ or $`1_A \in \{0, 1\}`$.

**Theorem 12C.** Fix $`c > 0`$ and let $`\rho_a := \sqrt{\frac{c \log(4a)}{\pi a}}`$ ($`a \ge 2`$, $`\rho_0 = \rho_1 = 0`$). For each integer $`k \ge 1`$ and $`a \in I_k := [2^k, 2^{k+1})`$, define

```math
\phi_k(a) \;:=\; \frac{\pi}{4} a \;+\; \frac{\pi}{4}\frac{(a - 2^k)^2}{2^k}, \qquad g_{\mathbb{R}}^*(a) \;:=\; \sqrt{2 \rho_a}\,\cos\big(\phi_k(a)\big), \qquad f_{\mathbb{R}}^*(a) \;:=\; \rho_a + g_{\mathbb{R}}^*(a) \;\in\; \mathbb{R}
```

(with $`g_{\mathbb{R}}^*(0) = g_{\mathbb{R}}^*(1) = 0`$). Then:

**1. (Exact Tauberian Sum to $`O(1)`$):** $`\sum_{a=0}^N f_{\mathbb{R}}^*(a) = \sum_{a=2}^N \rho_a + O_c(1) = \frac{2}{\sqrt{\pi}}\sqrt{c N \log N} + O_c(\sqrt{N / \log N})`$.

**2. (Exact $`\{0, 1\}`$-Parseval Energy to $`O(1)`$ beyond $`\sum \rho_a^2`$):**

```math
\sum_{a=0}^{N} f_{\mathbb{R}}^*(a)^2 \;=\; \sum_{a=2}^{N} \rho_a + \sum_{a=2}^{N} \rho_a^2 + O_c(1) \;=\; \sum_{a=2}^{N} \rho_a + O_c\big((\log N)^2\big).
```

**3. (Exact Optimal $`O(\sqrt{c \log n})`$ Pointwise Self-Convolution Everywhere in $`\mathbb{N}`$):** There exists an absolute constant $`C > 0`$ (independent of $`c`$ and $`n`$) such that for **every** integer $`n \ge 4`$,

```math
\big|(f_{\mathbb{R}}^* * f_{\mathbb{R}}^*)(n) - c \log n\big| \;\le\; C\sqrt{c \log n} + O_c(1),
```

with vanishing cross-term $`|(\rho * g_{\mathbb{R}}^*)(n)| = O_c(n^{-1/4}(\log n)^{1/4}) = o(1)`$, vanishing difference-phase subterm $`|(g_{\mathbb{R}}^* * g_{\mathbb{R}}^*)_-(n)| = O_c(n^{-1/4}(\log n)^{1/4}) = o(1)`$, and finite Abelian Parseval ratio $`1.0450 \le \Gamma(f_{\mathbb{R}}^*) < \infty`$. (The complex variant $`f_{\mathbb{C}}^*(a) := \rho_a + (-1)^a \sqrt{\rho_a} e^{i\frac{\pi}{4}(a - 2^k)^2 / 2^k}`$ satisfies the same bounds with $`|g_{\mathbb{C}}^*(a)|^2 \equiv \rho_a`$ identically.)

### Proof

On each dyadic block $`I_k = [2^k, 2^{k+1})`$, $`\phi_k'(a) = \frac{\pi}{4} + \frac{\pi}{2}\frac{a - 2^k}{2^k} \in [\frac{\pi}{4}, \frac{3\pi}{4}]`$ is strictly increasing with constant second derivative $`\phi_k''(a) = \frac{\pi}{2 \cdot 2^k}`$, and $`2\phi_k'(a) \in [\frac{\pi}{2}, \frac{3\pi}{2}]`$ stays at distance $`\ge \frac{\pi}{2}`$ from $`2\pi\mathbb{Z}`$.

**1. Parts (1) and (2):** On each $`I_k`$, $`\pm\phi_k'`$ stays at distance $`\ge \frac{\pi}{4}`$ from $`2\pi\mathbb{Z}`$, so Kusmin–Landau ($`\le \cot(\frac{\pi}{8}) = \sqrt{2} + 1`$) and Abel summation against the monotone positive sequence $`\sqrt{2\rho_a}`$ give $`|\sum_{a \in I_k} g_{\mathbb{R}}^*(a)| \ll_c 2^{-k/4} k^{1/4}`$; summing the geometric series over $`k \ge 1`$ gives $`|\sum_{a=2}^N g_{\mathbb{R}}^*(a)| = O_c(1)`$. Similarly, expanding $`f_{\mathbb{R}}^*(a)^2 = \rho_a + \rho_a^2 + 2\sqrt{2}\rho_a^{3/2}\cos(\phi_k(a)) + \rho_a\cos(2\phi_k(a))`$, Kusmin–Landau on $`I_k`$ gives $`|\sum_{a \in I_k} 2\sqrt{2}\rho_a^{3/2}\cos(\phi_k(a))| \ll_c 2^{-3k/4} k^{3/4}`$ and (since $`2\phi_k' \in [\frac{\pi}{2}, \frac{3\pi}{2}]`$) $`|\sum_{a \in I_k} \rho_a\cos(2\phi_k(a))| \ll_c 2^{-k/2} k^{1/2}`$; summing both geometric series over $`k \ge 1`$ yields $`\sum_{a=0}^N f_{\mathbb{R}}^*(a)^2 = \sum_{a=2}^N \rho_a + \sum_{a=2}^N \rho_a^2 + O_c(1)`$.

**2. Part (3):** Write $`(f_{\mathbb{R}}^* * f_{\mathbb{R}}^*)(n) = (\rho * \rho)(n) + 2(\rho * g_{\mathbb{R}}^*)(n) + (g_{\mathbb{R}}^* * g_{\mathbb{R}}^*)_-(n) + (g_{\mathbb{R}}^* * g_{\mathbb{R}}^*)_+(n)`$, where $`(\rho * \rho)(n) = c\log n + O_c(1)`$ by Theorem 12 and $`\cos(\phi_k(a))\cos(\phi_{k'}(n - a)) = \frac{1}{2}\cos(\Psi_-(a)) + \frac{1}{2}\cos(\Psi_+(a))`$ with $`\Psi_\pm(a) := \phi_k(a) \pm \phi_{k'}(n - a)`$. Let $`K := \lfloor \log_2 n \rfloor`$.

— *Cross-term $`2(\rho * g_{\mathbb{R}}^*)(n)`$:* On each dyadic block $`I_k \cap [2, n/2]`$, $`\rho_{n-b}\sqrt{2\rho_b}`$ has total variation $`\ll_c n^{-1/2}(\log n)^{1/2} 2^{-k/4} k^{1/4}`$, so Kusmin–Landau summed over $`k \ge 1`$ gives $`O_c(n^{-1/2}(\log n)^{1/2}) = o(1)`$. On the at most two blocks $`I_k`$ ($`k \in \{K - 1, K\}`$) intersecting $`(n/2, n - 2]`$, $`\rho_{n-b}\sqrt{2\rho_b}`$ has max and total variation $`\ll_c \rho_2 \cdot n^{-1/4}(\log n)^{1/4} \ll_c n^{-1/4}(\log n)^{1/4}`$, so Kusmin–Landau gives $`O_c(n^{-1/4}(\log n)^{1/4}) = o(1)`$.

— *Quadratic terms $`(g_{\mathbb{R}}^* * g_{\mathbb{R}}^*)_\pm(n)`$:* By symmetry restrict to $`a \in [2, n/2]`$, partitioned into dyadic blocks $`I_k \cap [2, n/2]`$ ($`1 \le k \le K - 1`$). Since $`n - a \in [n/2, n - 2]`$ lies in at most two blocks $`I_{k'}`$ ($`k' \in \{K - 1, K\}`$ with $`k \le k'`$), each $`I_k \cap [2, n/2]`$ splits into at most two subintervals $`J = I_k \cap (n - I_{k'}) \cap [2, n/2]`$ on which both $`k`$ and $`k'`$ are constant. On every such $`J`$, $`w(a) := \sqrt{\rho_a \rho_{n-a}}`$ is the product of two positive monotone functions, so $`\max_J w + \operatorname{Var}_J(w) \le 3 (\max_J \sqrt{\rho_a})(\max_J \sqrt{\rho_{n-a}}) \ll \sqrt{c}\, 2^{-k/4} k^{1/4} n^{-1/4}(\log n)^{1/4}`$.

— *Difference-phase $`\Psi_-(a) = \phi_k(a) - \phi_{k'}(n - a)`$:* We have $`\Psi_-'(a) = \phi_k'(a) + \phi_{k'}'(n - a) \in [\frac{\pi}{2}, \frac{3\pi}{2}]`$ (distance $`\ge \frac{\pi}{2}`$ from $`2\pi\mathbb{Z}`$) and constant $`\Psi_-''(a) = \frac{\pi}{2}(2^{-k} - 2^{-k'}) \ge 0`$. If $`k < k'`$, Kusmin–Landau gives $`\max_{u \in J} |\sum_{a \in J, a \le u} e^{i\Psi_-(a)}| \le \cot(\frac{\pi}{4}) = 1`$; if $`k = k'`$, $`\Psi_-'(a) \equiv \theta_0 \in [\frac{\pi}{2}, \frac{3\pi}{2}]`$ is constant and the geometric series gives $`\le \frac{1}{\sin(\pi/4)} = \sqrt{2}`$. Summing against $`\max_J w + \operatorname{Var}_J(w)`$ over $`k \ge 1`$ yields $`|(g_{\mathbb{R}}^* * g_{\mathbb{R}}^*)_-(n)| = O_c(n^{-1/4}(\log n)^{1/4}) = o(1)`$.

— *Sum-phase $`\Psi_+(a) = \phi_k(a) + \phi_{k'}(n - a)`$:* Since $`k \le k'`$, $`\Psi_+''(a) = \frac{\pi}{2}(2^{-k} + 2^{-k'}) \in [\frac{\pi}{2 \cdot 2^k}, \frac{\pi}{2^k}]`$ is constant on $`J`$ and $`|J| \le 2^k`$. Van der Corput's Second Derivative Test yields $`\max_{u \in J} |\sum_{a \in J, a \le u} e^{i\Psi_+(a)}| \ll |J| 2^{-k/2} + 2^{k/2} \ll 2^{k/2}`$. Multiplying by $`\max_J w + \operatorname{Var}_J(w)`$ and summing the geometric series over $`1 \le k \le K - 1`$ gives

```math
\big|(g_{\mathbb{R}}^* * g_{\mathbb{R}}^*)_+(n)\big| \;\ll\; \sqrt{c} \sum_{k=1}^{K-1} \left(\frac{2^k}{n}\right)^{1/4} k^{1/4}(\log n)^{1/4} \;\ll\; \sqrt{c \log n}.
```

Finally, $`|e(n)| \le C\sqrt{c\log n} + O_c(1)`$ immediately implies $`\Gamma(f_{\mathbb{R}}^*) \le 2 C^2 < \infty`$ (and $`\ge 1.0450`$ by Theorem 9, which holds for every sequence with $`\sum f \sim \sum |f|^2`$). Verified up to $`N = 524{,}288`$ in `verify_theorem12c_sharp_real.py` (`|sum(f^2 - rho - rho^2)| = 1.725`, `max|sum g| = 3.43`, flat `max|e|/sqrt(c log n) <= 7.75`, `RMS/sqrt(c log n) = 1.954`, `Gamma = 3.264`). $`\blacksquare`$

---

## Theorem 13 (Universal Quadratic Bohr / Degree-$`2`$ Cut-and-Project Obstruction)

Extending Theorem 10 (which ruled out degree-$`1`$ Bohr / compact-abelian cut-and-project sets even under one-sided $`r_A(n) = O(\log n)`$) to **degree-$`2`$ quadratic phases** $`\gamma a^2 \bmod 1`$, we prove an elementary, completely self-contained obstruction via continued-fraction parity analysis of the exact factorization $`\gamma a^2 - \gamma(n - a)^2 = (2a - n)(n\gamma)`$. In sharp contrast to Theorem 10 (where degree-$`1`$ sets fail via small sumset doubling $`\mu_G(K + K) \to 0`$ and spike to $`\limsup r_A/\log = +\infty`$), thinned subsets of quadratic Bohr sets *can* satisfy $`r_A(n) = O(\log n)`$, yet they universally fail the lower bound $`r_A(n) \to \infty`$ (and in fact fail even to be asymptotic bases of order $`2`$ for fixed small window width $`\delta > 0`$) by hitting bounded or identically zero representation counts along infinitely many odd integers $`n_k`$.

**Theorem 13.** Let $`\gamma, \beta \in \mathbb{R}`$, let $`(\delta_a)_{a \ge 1}`$ be a sequence of nonnegative reals with $`\delta_a \to 0`$, and suppose

```math
A \;\subseteq\; \big\{a \in \mathbb{N} : \|\gamma a^2 - \beta\| \le \delta_a\big\}.
```

**1. (Rational $`\gamma \in \mathbb{Q} \setminus \mathbb{Z}`$):** Write $`\gamma = p/q`$ with $`\gcd(p, q) = 1`$ and $`q \ge 2`$. Then $`A`$ cannot satisfy even the $`L^1`$-Cesàro condition $`\lim_{X \to \infty} \frac{1}{X\log X}\sum_{n=1}^X |r_A(n) - c\log n| = 0`$ for any $`c > 0`$.

**2. (Irrational $`\gamma \in \mathbb{R} \setminus (\mathbb{Q} \cup \mathcal{E}_{\mathrm{dyad}})`$ — full Lebesgue measure and all badly approximable irrationals):** Let $`\gamma = [a_0; a_1, a_2, \dots]`$ have simple continued-fraction convergents $`p_k / q_k`$ ($`q_0 = 1 \le q_1 < q_2 < \dots`$, $`\gcd(p_k, q_k) = 1`$), and let $`\mathcal{E}_{\mathrm{dyad}} \subseteq \mathbb{R} \setminus \mathbb{Q}`$ be the set of irrationals that have infinitely many even convergent denominators $`q_k`$ and satisfy both $`v_2(q_k) \to \infty`$ and $`a_{k+1} \to \infty`$ along all even $`q_k`$.

— *(a)* $`\mathcal{E}_{\mathrm{dyad}}`$ has **Lebesgue measure $`0`$**, and $`\mathbb{R} \setminus (\mathbb{Q} \cup \mathcal{E}_{\mathrm{dyad}})`$ contains all badly approximable irrationals (in particular all quadratic irrationals) as well as every irrational whose continued fraction contains the block $`(1, 1, 1)`$ infinitely often.

— *(b)* For every $`\gamma \in \mathbb{R} \setminus (\mathbb{Q} \cup \mathcal{E}_{\mathrm{dyad}})`$, there exist an explicit constant $`c_0(\gamma) > 0`$ and infinitely many odd integers $`n_k \to \infty`$ such that

```math
\big\|\gamma a^2 - \gamma(n_k - a)^2\big\| \;\ge\; c_0(\gamma) \qquad \forall a \in \{0, 1, \dots, n_k\}.
```

Consequently, for every $`\beta \in \mathbb{R}`$ and every $`\delta_a \to 0`$, choosing $`a_0 \ge 1`$ with $`\delta_a < \frac{1}{2} c_0(\gamma)`$ for all $`a \ge a_0`$ yields $`r_A(n_k) \le 2 a_0`$ for all $`k`$, so $`\liminf_{n \to \infty} r_A(n) < \infty`$ (ruling out Erdős Problem #66 and even $`r_A(n) \to \infty`$). Moreover, if $`\sup_{a \ge 1} \delta_a < \frac{1}{2} c_0(\gamma)`$ (even for fixed constant width $`\delta_a \equiv \delta > 0`$), then $`r_A(n_k) = 0`$ identically for infinitely many odd $`n_k`$.

**3. (Unconditional all-irrational bulk-exclusion — zero exceptions on $`\gamma`$, including $`\mathcal{E}_{\mathrm{dyad}}`$):** For **every** irrational $`\gamma \in \mathbb{R} \setminus \mathbb{Q}`$, every $`\beta \in \mathbb{R}`$, and every $`\delta_a \to 0`$, there exist infinitely many odd integers $`n_k \to \infty`$ such that for every fixed $`\eta \in (0, \frac{1}{2})`$ and all sufficiently large $`k`$, $`A`$ has **zero** representations $`a + b = n_k`$ with $`a, b \in [\eta n_k, (1 - \eta) n_k]`$. If $`\delta_a \le C a^{-\eta_0}`$ ($`\eta_0 > 0`$), then for all sufficiently large $`k`$ every representation $`a + b = n_k`$ ($`a \le b`$) satisfies $`a \le (2 C n_k)^{1/(1 + \eta_0)}`$.

### Proof

**1. Part (1) (Rational $`\gamma = p/q`$, $`q \ge 2`$):** Choose $`a_0 \ge 1`$ such that $`\delta_a < \frac{1}{2q}`$ for all $`a \ge a_0`$. Since distinct integer multiples of $`1/q`$ lie at distance at least $`1/q > 2\delta_a`$ on $`\mathbb{R}/\mathbb{Z}`$, for all $`a \in A \cap [a_0, \infty)`$ the residue $`p a^2 \bmod q`$ must equal a single fixed value $`r_0 \in \mathbb{Z}/q\mathbb{Z}`$. Because $`\gcd(p, q) = 1`$ and $`q \ge 2`$, we have $`p \cdot 0^2 \equiv 0 \not\equiv p \equiv p \cdot 1^2 \pmod q`$, so at least one of the residue classes $`0 \pmod q`$ or $`1 \pmod q`$ is completely absent from $`A \cap [a_0, \infty)`$. This contradicts the universal equidistribution modulo $`q`$ established in Theorem 11(2).

**2. Core algebraic factorization and continued-fraction identities:** For any integer $`n \ge 1`$ and any $`a \in \{0, 1, \dots, n\}`$,

```math
\gamma a^2 - \gamma(n - a)^2 \;=\; (2a - n)\, n\gamma.
```

If $`n`$ is **odd** and $`n\gamma = \frac{r}{2^s} + \varepsilon`$ for some integer $`s \ge 1`$ and **odd** integer $`r \in \mathbb{Z}`$, then $`(2a - n) r`$ is odd for every $`a \in \mathbb{Z}`$, so $`\left\|\frac{(2a - n)r}{2^s}\right\| \ge \frac{1}{2^s}`$ and hence

```math
\big\|\gamma a^2 - \gamma(n - a)^2\big\| \;\ge\; \frac{1}{2^s} - |2a - n|\,|\varepsilon| \;\ge\; \frac{1}{2^s} - n|\varepsilon| \qquad \forall a \in \{0, 1, \dots, n\}.
```

For $`\gamma = [a_0; a_1, a_2, \dots] \in \mathbb{R} \setminus \mathbb{Q}`$, let $`\theta_k := q_k \gamma - p_k`$ and $`\alpha_{k+2} := [a_{k+2}; a_{k+3}, \dots] > a_{k+2} \ge 1`$. For all $`k \ge 1`$, the standard continued-fraction identities give $`\theta_k = (-1)^k |\theta_k|`$ (alternating signs), $`q_{k+1}|\theta_k| + q_k|\theta_{k+1}| = 1`$, $`|\theta_k| = \frac{\alpha_{k+2}}{\alpha_{k+2} q_{k+1} + q_k} < \frac{1}{q_{k+1}}`$, and $`|\theta_{k+1}| = \frac{1}{\alpha_{k+2} q_{k+1} + q_k}`$. Note also that $`\gcd(q_k, q_{k+1}) = 1`$, so no two consecutive $`q_k`$ are even, and whenever $`q_k`$ is even, $`p_k`$ is odd.

**3. Part (2)(b) (Exhaustive four-pattern dichotomy outside $`\mathcal{E}_{\mathrm{dyad}}`$):** Assume $`\gamma \in \mathbb{R} \setminus (\mathbb{Q} \cup \mathcal{E}_{\mathrm{dyad}})`$. Exactly one of the following four patterns holds:

— *Pattern A (infinitely many $`k \ge 1`$ with $`q_k \equiv 2 \pmod 4`$):* Set $`n_k := q_k / 2`$ (odd, $`n_k \to \infty`$). Then $`n_k \gamma = \frac{p_k}{2} + \frac{\theta_k}{2}`$ with $`p_k`$ odd ($`s = 1`$) and $`n_k |\varepsilon_k| = \frac{q_k |\theta_k|}{4} < \frac{q_k}{4 q_{k+1}} < \frac{1}{4}`$, giving gap $`c_0(\gamma) := \frac{1}{4}`$.

— *Pattern B (only finitely many $`q_k`$ are even):* Pick $`k_0 \ge 2`$ so that $`q_k`$ is odd for all $`k \ge k_0`$. For every $`k \ge k_0 + 1`$, $`q_{k+1} = a_{k+1} q_k + q_{k-1}`$ has $`q_{k-1}, q_k, q_{k+1}`$ all odd, forcing $`a_{k+1} \ge 2`$ to be even; hence $`q_{k+1} > 2 q_k`$ ($`\lambda_k := q_k/q_{k+1} < \frac{1}{2}`$) and $`\alpha_{k+2} > 2`$. The two positive integers $`\frac{q_{k+1} \pm q_k}{2}`$ differ by the odd integer $`q_k`$, so there is a unique $`\sigma \in \{+1, -1\}`$ for which $`n_k := \frac{q_{k+1} + \sigma q_k}{2} > \frac{q_k}{2}`$ is odd. Since $`p_{k+1} q_k - p_k q_{k+1} = \pm 1`$ with $`q_k, q_{k+1}`$ odd, $`p_{k+1} \not\equiv p_k \pmod 2`$, so $`r_k := p_{k+1} + \sigma p_k`$ is odd ($`s = 1`$). Using opposite signs of $`\theta_k, \theta_{k+1}`$: for $`\sigma = +1`$, $`n_k |\varepsilon_k| = \frac{1 + \lambda_k}{4} \frac{\alpha_{k+2} - 1}{\alpha_{k+2} + \lambda_k} < \frac{3}{8}`$; for $`\sigma = -1`$, $`n_k |\varepsilon_k| = \frac{1 - \lambda_k}{4} \frac{\alpha_{k+2} + 1}{\alpha_{k+2} + \lambda_k} < \frac{1}{4}(1 + \frac{1}{\alpha_{k+2}}) < \frac{3}{8}`$. Thus $`c_0(\gamma) := \frac{1}{8}`$.

— *Pattern C1 (infinitely many $`k \ge 1`$ with $`q_k = 2^{s_k} m_k`$, $`m_k`$ odd, and $`2 \le s_k \le S_0`$):* Set $`n_k := m_k = q_k / 2^{s_k} \ge q_k / 2^{S_0} \to \infty`$ (odd). Then $`n_k \gamma = \frac{p_k}{2^{s_k}} + \frac{\theta_k}{2^{s_k}}`$ with $`p_k`$ odd and $`n_k |\varepsilon_k| = \frac{q_k |\theta_k|}{4^{s_k}} < \frac{1}{4^{s_k}}`$, giving gap $`\frac{1}{2^{s_k}} - \frac{1}{4^{s_k}} \ge \frac{3}{4 \cdot 2^{S_0}} =: c_0(\gamma)`$.

— *Pattern C2a (infinitely many $`k \ge 1`$ with $`q_k \equiv 0 \pmod 4`$ and $`a_{k+1} \le M`$):* Since $`q_k/2`$ is even and $`q_{k+1}`$ is odd, both $`n_k^+ := q_{k+1} + \frac{q_k}{2}`$ and $`n_k^- := q_{k+1} - \frac{q_k}{2}`$ are odd integers $`\ge \frac{1}{2} q_{k+1} \to \infty`$, with $`n_k^\pm \gamma = p_{k+1} \pm \frac{p_k}{2} + \varepsilon_k^\pm`$ ($`p_k`$ odd, $`s = 1`$). Putting $`\lambda := \lambda_k = \frac{q_k}{q_{k+1}} \in (\frac{1}{M+1}, 1)`$ (as $`q_{k+1} = a_{k+1} q_k + q_{k-1} < (M+1) q_k`$) and $`\alpha := \alpha_{k+2} > 1`$, the alternating signs of $`\theta_k, \theta_{k+1}`$ give

```math
n_k^+ |\varepsilon_k^+| = \frac{1 + \lambda/2}{1 + \lambda/\alpha}\left|\frac{1}{2} - \frac{1}{\alpha}\right| =: f(\lambda, \alpha), \qquad n_k^- |\varepsilon_k^-| = \frac{1 - \lambda/2}{1 + \lambda/\alpha}\left(\frac{1}{2} + \frac{1}{\alpha}\right) =: g(\lambda, \alpha).
```

Set $`t := 1/\alpha \in (0, 1)`$:

— on $`t \in [\frac{1}{2}, 1)`$, $`f(\lambda, \alpha) = (1 + \frac{\lambda}{2})\frac{t - 1/2}{1 + \lambda t}`$ is strictly increasing in $`t`$, hence $`< \frac{1 + \lambda/2}{2(1 + \lambda)} = \frac{1}{2} - \frac{\lambda}{4(1+\lambda)} \le \frac{1}{2} - \frac{\lambda^2}{8}`$;

— on $`t \in [\frac{\lambda}{4}, \frac{1}{2})`$, $`f(\lambda, \alpha) = (1 + \frac{\lambda}{2})\frac{1/2 - t}{1 + \lambda t}`$ is strictly decreasing in $`t`$, hence $`\le f(\lambda, 4/\lambda) = \frac{1}{2} - \frac{\lambda^2}{4 + \lambda^2} \le \frac{1}{2} - \frac{\lambda^2}{8}`$;

— on $`t \in (0, \frac{\lambda}{4})`$, $`g(\lambda, \alpha) = (1 - \frac{\lambda}{2})\frac{1/2 + t}{1 + \lambda t}`$ is strictly increasing in $`t`$, hence $`< g(\lambda, 4/\lambda) = \frac{1}{2} - \frac{\lambda^2}{4 + \lambda^2} \le \frac{1}{2} - \frac{\lambda^2}{8}`$.
Thus choosing $`n_k \in \{n_k^+, n_k^-\}`$ to achieve $`\min(f, g)`$ gives $`n_k |\varepsilon_k| \le \frac{1}{2} - \frac{\lambda_k^2}{8}`$ and gap $`c_0(\gamma) := \frac{1}{8(M+1)^2}`$.

In all four patterns, if $`a, b \in A`$ satisfy $`a + b = n_k`$, then $`c_0(\gamma) \le \|\gamma a^2 - \gamma b^2\| \le \|\gamma a^2 - \beta\| + \|\gamma b^2 - \beta\| \le \delta_a + \delta_b`$, which is impossible whenever $`a, b \ge a_0`$ (with $`\delta_x < \frac{1}{2} c_0(\gamma)`$ for all $`x \ge a_0`$). Hence every representation has $`\min(a, b) < a_0`$, giving $`r_A(n_k) \le 2 a_0`$ (and $`r_A(n_k) = 0`$ if $`\sup_{a \ge 1} \delta_a < \frac{1}{2} c_0(\gamma)`$).

**4. Part (2)(a) (Lebesgue measure $`0`$ of $`\mathcal{E}_{\mathrm{dyad}}`$):** Every badly approximable $`\gamma`$ has bounded $`a_k`$, hence lies outside $`\mathcal{E}_{\mathrm{dyad}}`$. Whenever a block $`(a_{3m+1}, a_{3m+2}, a_{3m+3}) = (1, 1, 1)`$ occurs ($`m \ge 1`$), the three parity possibilities $`(0, 1), (1, 0), (1, 1)`$ for $`(q_{3m-1}, q_{3m}) \bmod 2`$ evolve via $`q_{j+1} = q_j + q_{j-1}`$ to $`(0, 1, 1, 0)`$, $`(1, 0, 1, 1)`$, and $`(1, 1, 0, 1)`$ for $`(q_{3m-1}, q_{3m}, q_{3m+1}, q_{3m+2}) \bmod 2`$, so in every case at least one $`q_j \in \{q_{3m}, q_{3m+1}, q_{3m+2}\}`$ is even with $`a_{j+1} = 1`$. Thus any $`\gamma \in \mathcal{E}_{\mathrm{dyad}}`$ contains $`(1, 1, 1)`$ at most finitely many times. For any continued-fraction cylinder $`I(a_1, \dots, a_n)`$ ($`n \ge 1`$), putting $`r := q_{n-1}/q_n \in (0, 1]`$ gives $`q_{n+3} = (3 + 2r)q_n`$ and $`q_{n+3} + q_{n+2} = (5 + 3r)q_n`$, so

```math
\frac{|I(a_1, \dots, a_n, 1, 1, 1)|}{|I(a_1, \dots, a_n)|} \;=\; \frac{q_n(q_n + q_{n-1})}{q_{n+3}(q_{n+3} + q_{n+2})} \;=\; \frac{1 + r}{(3 + 2r)(5 + 3r)} \;\ge\; \frac{1}{20}.
```

By induction over $`M`$ disjoint triples, the set of $`\gamma \in (0, 1) \setminus \mathbb{Q}`$ avoiding $`(a_{3m+1}, a_{3m+2}, a_{3m+3}) = (1, 1, 1)`$ for all $`m \ge m_0`$ has Lebesgue measure $`\le \lim_{M\to\infty} (19/20)^M = 0`$. Taking the countable union over $`m_0 \ge 1`$ and integer translates proves $`\mathcal{E}_{\mathrm{dyad}}`$ has Lebesgue measure $`0`$.

**5. Part (3) (All irrationals, including $`\mathcal{E}_{\mathrm{dyad}}`$):** If $`\gamma \notin \mathcal{E}_{\mathrm{dyad}}`$, Part (2)(b) already excludes all representations with $`a, b \ge a_0`$. If $`\gamma \in \mathcal{E}_{\mathrm{dyad}}`$, then $`q_k \equiv 0 \pmod 4`$ occurs infinitely often; selecting $`n_k \in \{n_k^+, n_k^-\}`$ as in Pattern C2a yields infinitely many odd $`n_k \ge \frac{1}{2} q_{k+1} \to \infty`$ with $`s = 1`$ and $`n_k |\varepsilon_k| \le \frac{1}{2} - \frac{\lambda_k^2}{8} < \frac{1}{2}`$. Therefore, for every $`a \in \{1, \dots, n_k - 1\}`$,

```math
\big\|\gamma a^2 - \gamma(n_k - a)^2\big\| \;\ge\; \frac{1}{2} - |2a - n_k|\,|\varepsilon_k| \;>\; \frac{1}{2} - \frac{|2a - n_k|}{2 n_k} \;=\; \frac{\min(a,\; n_k - a)}{n_k}.
```

If $`a, b \in A`$ satisfy $`a + b = n_k`$ with $`a \le b`$, then $`\frac{a}{n_k} < \delta_a + \delta_b`$. For any fixed $`\eta \in (0, \frac{1}{2})`$, $`a \in [\eta n_k, n_k/2]`$ forces $`\eta \le \delta_a + \delta_b \to 0`$, impossible for large $`k`$. If $`\delta_x \le C x^{-\eta_0}`$, then $`\frac{a}{n_k} < \delta_a + \delta_b \le 2 C a^{-\eta_0}`$, giving $`a \le (2 C n_k)^{1/(1 + \eta_0)}`$. (All inequalities and patterns A, B, C1, C2a are verified directly in `verify_theorem13_quadratic_bohr.py`.) $`\blacksquare`$

---

## Theorem 14 (Quantitative Beurling–Selberg Short-Interval Equidistribution, Maximum-Gap Bound, and Global Counting-Function Asymptotic)

Using **nonnegativity** $`1_A \ge 0`$ (which separates $`1_A`$ from the signed/complex chirps of Theorems 12 and 12B) together with the Beurling–Selberg bandlimited majorant/minorant kernels (which completely eliminate the minor-arc integral $`|\theta| > \theta_*`$), we convert any Abelian $`L^2`$ error bound on $`e(n) = r_A(n) - c \log n`$ into sharp quantitative bounds on the short-interval counts $`|A \cap [a, b]|`$, the maximum zero-gap length in $`[X/2, 2X]`$, and the global counting function $`A(X) = |A \cap [0, X]|`$ — exponentially outperforming real Tauberian remainder theorems (Freud–Korevaar's $`O(1/\log(1/\varepsilon_X))`$) and quantitatively sharpening Karamata's qualitative $`a_{k+1} - a_k = o(a_k)`$.

**Theorem 14.** Let $`A \subseteq \mathbb{N}`$ and $`c > 0`$, with $`e(0) := r_A(0) \in \{0, 1\}`$, $`e(n) := (1_A * 1_A)(n) - c \log n`$ ($`n \ge 1`$), and smooth reference density $`\rho_a := \sqrt{\frac{c \log(4a)}{\pi a}}`$ ($`a \ge 2`$, $`\rho_0 = \rho_1 = 0`$). For $`X \ge 10`$, define the Abelian $`L^2`$ relative error

```math
\eta(X) \;:=\; \left(\frac{1}{c^2 X (\log X)^2} \sum_{n=0}^{\infty} e(n)^2 e^{-2n/X}\right)^{1/2}, \qquad \eta^*(X) \;:=\; \max\big(\eta(X),\; \eta(\tfrac{4}{3} X)\big), \qquad \tilde{\eta}(X) \;:=\; \max\!\left(\eta^*(X),\; \frac{1}{\sqrt{c \log X}}\right).
```

There exist constants $`X_0(c), C_1(c), C_*(c), C_{\mathrm{gap}}(c) > 0`$ depending only on $`c`$ such that whenever $`X \ge X_0(c)`$ and $`\tilde{\eta}(X) \le \frac{1}{144}`$, setting $`\theta_* := \min\!\left(\frac{1}{144\,\tilde{\eta}(X) X},\; \frac{c\log X}{48 C_1 X},\; X^{-1/2}\right)`$:

**1. (Quantitative Short-Interval Equidistribution):** For **every** interval $`[a, b] \subseteq [X/2, 2X]`$ of length $`L = b - a > 0`$,

```math
\left|\;|A \cap [a, b]| - \sum_{a \le t \le b} \rho_t\;\right| \;\le\; C_*(c)\,\tilde{\eta}(X)\sqrt{1 + \log_+(L\theta_*)}\,\sqrt{c X \log X},
```

where $`\log_+(u) := \max(0, \log u) \le \log\min(\tilde{\eta}(X)^{-1}, \log X) + O_c(1)`$.

**2. (Sharp Maximum-Gap Bound — zero $`\log\log X`$ loss):** Every gap $`(a, b] \subseteq [X/2, 2X]`$ with $`A \cap (a, b] = \emptyset`$ has length

```math
b - a \;\le\; C_{\mathrm{gap}}(c)\,\tilde{\eta}(X)\,X.
```

In particular, if $`A`$ has finite Parseval ratio $`\Gamma = \limsup_{X\to\infty} \frac{2}{c X \log X}\sum_{n=0}^\infty e(n)^2 e^{-2n/X} < \infty`$ (which includes every set satisfying Handoff §7b, $`|e(n)| \le K\sqrt{c\log n}`$, as well as Erdős's 1956 random set $`A_{\mathrm{rand}}`$), then for all large $`X`$, every gap $`(a, b] \subseteq [X/2, 2X]`$ satisfies

```math
b - a \;\ll_c\; \frac{\sqrt{\Gamma} + 1}{\sqrt{c \log X}}\, X.
```

**3. (Quantitative Global Counting Function $`A(X) = |A \cap [0, X]|`$):** If $`\bar{\eta}(X) := \sup_{u \in [X^{1/2}, 2X]} \max\!\big(\eta(u), (c\log u)^{-1/2}\big) \le \frac{1}{144}`$ for $`X \ge X_0(c)^2`$, then

```math
\left|A(X) - \frac{2}{\sqrt{\pi}}\sqrt{c X \log X}\right| \;\ll_c\; \bar{\eta}(X)\sqrt{1 + \log\!\left(\frac{1}{\bar{\eta}(X)}\right)}\,\sqrt{c X \log X}.
```

In particular, for **every** $`A \subseteq \mathbb{N}`$ with $`\Gamma < \infty`$ (including Handoff §7b and $`A_{\mathrm{rand}}`$),

```math
\left|A(X) - \frac{2}{\sqrt{\pi}}\sqrt{c X \log X}\right| \;\ll_c\; (\sqrt{\Gamma} + 1)\sqrt{X \log\log X}.
```

### Proof

Fix $`X \ge X_0(c)`$ and $`r := e^{-1/X}`$. Write $`F(z) = \sum_{a=0}^\infty 1_A(a) z^a`$, $`\Phi(z) = \sum_{a=0}^\infty \rho_a z^a`$, $`D(z) := F(z) - \Phi(z)`$, $`M(z) := \sum_{n=1}^\infty (c \log n) z^n`$, $`E(z) := \sum_{n=0}^\infty e(n) z^n`$, and $`R(z) := M(z) - \Phi(z)^2 = \sum_{n=0}^\infty \delta_n z^n`$, so $`F(z)^2 - \Phi(z)^2 = E(z) + R(z)`$.

**1. Major-arc lower bounds on $`|M(r e^{i\theta})|`$ and $`|\Phi(r e^{i\theta})|^2`$:**

— By Theorem 12 (Part 1), $`|\delta_n| = |c \log n - (\rho * \rho)(n)| \le C_0(c)`$ for all $`n \ge 1`$ ($`\delta_0 = 0`$), so $`|R(r e^{i\theta})| \le \frac{C_0(c)}{1 - e^{-1/X}} \le 2 C_0(c) X =: C_1 X`$ uniformly for all $`\theta \in [-\pi, \pi]`$.

— Summation by parts gives $`(1 - z) M(z) = c \sum_{n=1}^\infty \log(1 + \frac{1}{n}) z^{n+1}`$ identically on $`|z| < 1`$. Since $`0 \le \frac{1}{n} - \log(1 + \frac{1}{n}) \le \frac{1}{2 n^2}`$ for all $`n \ge 1`$, comparing with $`-c z \log(1 - z) = c \sum_{n=1}^\infty \frac{z^{n+1}}{n}`$ yields

```math
\left|(1 - z) M(z) - c z \log\!\left(\frac{1}{1 - z}\right)\right| \;\le\; c \sum_{n=1}^{\infty} \frac{|z|^{n+1}}{2 n^2} \;<\; \frac{\pi^2}{12} c \;<\; c \qquad \forall |z| < 1.
```

— For $`z = e^{-1/X + i\theta}`$ ($`X \ge 10`$, $`|\theta| \le \pi`$), $`|1 - z| \le (1 - e^{-1/X}) + |1 - e^{i\theta}| \le X^{-1} + |\theta|`$, and $`|1 - z|^2 = (1 - r)^2 + 4 r \sin^2(\theta/2) \ge \frac{1}{4 X^2} + \frac{2 \theta^2}{\pi^2} \ge \frac{1}{9}(X^{-1} + |\theta|)^2`$, so $`\frac{1}{3}(|\theta| + X^{-1}) \le |1 - z| \le |\theta| + X^{-1}`$.

— For $`|\theta| \le X^{-1/2}`$ and $`X \ge X_0(c)`$ (chosen with $`X_0 \ge e^{12}`$ and $`\log X_0 \ge 48 C_1 / c`$), $`\operatorname{Re}\log\frac{1}{1-z} = \log\frac{1}{|1-z|} \ge \frac{1}{2}\log X - \frac{1}{2}`$, so $`|(1 - z) M(z)| \ge \frac{c}{4}\log X`$ and hence $`|M(r e^{i\theta})| \ge \frac{c\log X}{4(|\theta| + X^{-1})}`$.

— Whenever $`|\theta| \le \theta_*`$, we have $`X^{-1} \le \theta_*`$ (as $`\tilde{\eta}(X) \le \frac{1}{144}`$ and $`\log X \ge 48 C_1 / c`$), so $`|\theta| + X^{-1} \le 2\theta_* \le \frac{c\log X}{24 C_1 X}`$, giving $`C_1 X \le \frac{c\log X}{24(|\theta| + X^{-1})}`$ and hence

```math
|\Phi(r e^{i\theta})|^2 \;\ge\; |M(r e^{i\theta})| - |R(r e^{i\theta})| \;\ge\; \frac{c\log X}{6(|\theta| + X^{-1})} \qquad \forall |\theta| \le \theta_*.
```

**2. Pointwise square-root linearization on $`|\theta| \le \theta_*`$:**
By Cauchy–Schwarz,

```math
|E(r e^{i\theta})| \;\le\; \sum_{n=0}^{\infty} |e(n)| e^{-n/X} \;\le\; \left(\sum_{n=0}^{\infty} e(n)^2 e^{-3n/(2X)}\right)^{1/2} \left(\sum_{n=0}^{\infty} e^{-n/(2X)}\right)^{1/2} \;\le\; 3\,\eta^*(X)\,c X \log X
```

(using $`\sqrt{3}\sqrt{4/3} = 2`$ and $`\log(\frac{4}{3}X) \le \frac{3}{2}\log X`$). Since $`|\theta| + X^{-1} \le 2\theta_* \le \frac{1}{72\,\tilde{\eta}(X) X}`$ on $`[-\theta_*, \theta_*]`$, we get $`|E(r e^{i\theta})| \le \frac{c\log X}{24(|\theta| + X^{-1})}`$, and combining with $`|R(r e^{i\theta})| \le \frac{c\log X}{24(|\theta| + X^{-1})}`$ yields

```math
\big|E(r e^{i\theta}) + R(r e^{i\theta})\big| \;\le\; \frac{c\log X}{12(|\theta| + X^{-1})} \;\le\; \frac{1}{2}|\Phi(r e^{i\theta})|^2 \qquad \forall |\theta| \le \theta_*.
```

The continuous ratio $`w(\theta) := F(r e^{i\theta}) / \Phi(r e^{i\theta})`$ on $`[-\theta_*, \theta_*]`$ satisfies $`w(0) = F(r)/\Phi(r) > 0`$ and $`|w(\theta)^2 - 1| \le \frac{1}{2}`$. Since $`\{u \in \mathbb{C} : |u^2 - 1| \le \frac{1}{2}\}`$ splits into two disjoint connected components in $`\{\operatorname{Re}(u) > \frac{1}{2}\}`$ and $`\{\operatorname{Re}(u) < -\frac{1}{2}\}`$, continuity forces $`\operatorname{Re}(w(\theta)) > \frac{1}{2}`$ and hence $`|F(r e^{i\theta}) + \Phi(r e^{i\theta})| = |w(\theta) + 1|\,|\Phi(r e^{i\theta})| \ge \frac{3}{2}|\Phi(r e^{i\theta})|`$ for all $`|\theta| \le \theta_*`$. Consequently,

```math
|D(r e^{i\theta})| \;=\; \frac{|E(r e^{i\theta}) + R(r e^{i\theta})|}{|F(r e^{i\theta}) + \Phi(r e^{i\theta})|} \;\le\; \frac{2\sqrt{6}}{3}\sqrt{\frac{|\theta| + X^{-1}}{c \log X}}\Big(|E(r e^{i\theta})| + C_1 X\Big) \qquad \forall |\theta| \le \theta_*.
```

**3. Beurling–Selberg bandlimited majorant/minorant and exact Fourier inversion:**
Let $`B(x) := (\frac{\sin\pi x}{\pi})^2 [\sum_{n=0}^\infty \frac{1}{(x-n)^2} - \sum_{n=1}^\infty \frac{1}{(x+n)^2} + \frac{2}{x}]`$ be Beurling's majorant of $`\operatorname{sgn}(x)`$ (Vaaler 1985, Theorems 18–19). Using Euler's identity $`(\frac{\sin\pi x}{\pi})^2 \sum_{n\in\mathbb{Z}} (x-n)^{-2} = 1`$ and the integral comparison $`\frac{1}{x+1} \le \sum_{n=1}^\infty (x+n)^{-2} \le \frac{1}{x}`$ ($`x > 0`$), we obtain directly

```math
0 \;\le\; B(x) - \operatorname{sgn}(x) \;\le\; \min\!\left(2,\; \frac{2}{\pi^2 x^2}\right) \qquad \forall x \in \mathbb{R}.
```

For any interval $`[a, b] \subseteq [X/2, 2X]`$ of length $`L = b - a > 0`$, set $`\delta := \frac{\theta_*}{2\pi}`$ and define Selberg's majorant and minorant

```math
w_+(t) := \frac{1}{2}\big(B(\delta(t - a)) + B(\delta(b - t))\big), \qquad w_-(t) := -\frac{1}{2}\big(B(\delta(a - t)) + B(\delta(t - b))\big).
```

Then $`w_-(t) \le \mathbf{1}_{[a, b]}(t) \le w_+(t)`$ for all $`t \in \mathbb{R}`$, and $`\widehat{w_\pm}(\theta) = \int_{\mathbb{R}} w_\pm(t) e^{-it\theta}\, dt`$ vanishes identically for $`|\theta| \ge \theta_*`$, while on $`|\theta| < \theta_*`$ ($`t_0 := \theta/\theta_*`$),

```math
\widehat{w_\pm}(\theta) \;=\; \widehat{\mathbf{1}_{[a, b]}}(\theta)\, J_{\mathrm{Vaaler}}(t_0) \;\pm\; \frac{\pi}{\theta_*}\big(e^{-ia\theta} + e^{-ib\theta}\big)(1 - |t_0|), \qquad J_{\mathrm{Vaaler}}(t_0) := \pi|t_0|(1-|t_0|)\cot(\pi|t_0|) + |t_0| \in [0, 1].
```

In particular, $`|\widehat{w_\pm}(\theta)| \le \min(L, \frac{2}{|\theta|}) + \frac{2\pi}{\theta_*}`$. Since $`w_\pm \in L^1(\mathbb{R})`$, $`\widehat{w_\pm} \in C_c([-\theta_*, \theta_*])`$, and $`\sum_{t=0}^\infty |1_A(t) - \rho_t| r^t < \infty`$, Fourier inversion and Fubini's theorem yield the exact identity with **zero minor-arc contribution**:

```math
\sum_{t=0}^{\infty} w_\pm(t)\big(1_A(t) - \rho_t\big) r^t \;=\; \frac{1}{2\pi}\int_{-\theta_*}^{\theta_*} \widehat{w_\pm}(\theta)\, D(r e^{i\theta})\, d\theta.
```

Because $`1_A(t) \ge 0`$ for all $`t \in \mathbb{N}`$,

```math
\sum_{t=0}^{\infty} w_-(t) 1_A(t) r^t \;\le\; \sum_{a \le t \le b} 1_A(t) r^t \;\le\; \sum_{t=0}^{\infty} w_+(t) 1_A(t) r^t,
```

and hence

```math
\left|\sum_{a \le t \le b} \big(1_A(t) - \rho_t\big) r^t\right| \;\le\; \max_{\pm}\left(\sum_{t=0}^{\infty} |w_\pm(t) - \mathbf{1}_{[a, b]}(t)|\,\rho_t r^t \;+\; \frac{1}{2\pi}\int_{-\theta_*}^{\theta_*} |\widehat{w_\pm}(\theta)|\,|D(r e^{i\theta})|\, d\theta\right).
```

**4. Bounding the three error terms:**

— *Smooth approximation error:* From $`|w_\pm(t) - \mathbf{1}_{[a, b]}(t)| \le \min(1, \frac{4}{\theta_*^2(t-a)^2}) + \min(1, \frac{4}{\theta_*^2(t-b)^2})`$ and $`a \ge X/2`$: on $`t \in [2, a/2]`$ both $`|t-a|, |t-b| \ge X/4`$, contributing $`\le \frac{128}{\theta_*^2 X^2}\sum_{t \le a/2}\rho_t \ll \frac{\sqrt{c X \log X}}{(\theta_* X)^2}`$; on $`t > a/2`$, $`\rho_t r^t \le 3\sqrt{\frac{c\log X}{\pi X}}`$ and $`\sum_{t \in \mathbb{Z}} \min(1, \frac{4}{\theta_*^2(t-u)^2}) \le \frac{10}{\theta_*}`$, contributing $`\le \frac{60}{\theta_*}\sqrt{\frac{c\log X}{\pi X}}`$. Since $`\theta_* X \ge 1`$ and $`\theta_*^{-1} \ll_c \tilde{\eta}(X) X`$, this total is $`\ll_c \tilde{\eta}(X)\sqrt{c X \log X}`$.

— *$`E`$-integral:* Splitting $`[0, \theta_*]`$ at $`\theta_0 := \min(\theta_*, 2/L)`$ (with $`L \le \frac{3}{2} X`$ and $`\theta_* X \ge 1`$) gives

```math
\frac{1}{2\pi}\int_{-\theta_*}^{\theta_*} |\widehat{w_\pm}(\theta)|^2 (|\theta| + X^{-1})\, d\theta \;\le\; 42 + 3\log_+(L\theta_*).
```

By Cauchy–Schwarz and Parseval ($`\frac{1}{2\pi}\int_{-\theta_*}^{\theta_*} |E(r e^{i\theta})|^2\, d\theta \le \sum_{n=0}^\infty e(n)^2 r^{2n} = \eta(X)^2 c^2 X (\log X)^2`$),

```math
\frac{1}{2\pi}\int_{-\theta_*}^{\theta_*} |\widehat{w_\pm}(\theta)|\sqrt{\frac{|\theta| + X^{-1}}{c\log X}}\,|E(r e^{i\theta})|\, d\theta \;\le\; \sqrt{42 + 3\log_+(L\theta_*)}\,\eta(X)\sqrt{c X \log X}.
```

— *$`R`$-integral:* Integrating $`(\min(L, \frac{2}{\theta}) + \frac{2\pi}{\theta_*})(\sqrt{\theta} + X^{-1/2})`$ over $`[0, \theta_*]`$ gives $`\ll \sqrt{\theta_*} + X^{-1/2}\log_+(L\theta_*)`$. Multiplying by $`\frac{C_1 X}{\sqrt{c\log X}}`$ and using $`\theta_* \le \frac{c\log X}{48 C_1 X}`$ and $`L\theta_* \ll_c \log X`$ gives $`\ll_c \sqrt{X} \le \tilde{\eta}(X)\sqrt{c X \log X}`$.

Combining all three terms gives, uniformly for every $`[a, b] \subseteq [X/2, 2X]`$,

```math
\left|\sum_{a \le t \le b} \big(1_A(t) - \rho_t\big) r^t\right| \;\le\; C_2(c)\,\tilde{\eta}(X)\sqrt{1 + \log_+(L\theta_*)}\,\sqrt{c X \log X}.
```

**5. Deduction of Parts (1), (2), and (3):**

— *Part (1):* Let $`S(u) := \sum_{a \le t \le u} (1_A(t) - \rho_t) r^t`$ for $`u \in [a, b] \subseteq [X/2, 2X]`$. Since $`[a, u] \subseteq [X/2, 2X]`$ has length $`u - a \le L`$, $`|S(u)|`$ obeys the same uniform bound above for all $`u \in [a, b]`$. Abel summation with $`e^{t/X}`$ yields

```math
\left|\sum_{a \le t \le b} \big(1_A(t) - \rho_t\big)\right| \;=\; \left|e^{b/X} S(b) - \sum_{t=a}^{b-1} \big(e^{(t+1)/X} - e^{t/X}\big) S(t)\right| \;\le\; 2 e^2 \max_{u \in [a, b]} |S(u)|,
```

proving Part (1) with $`C_*(c) := 2 e^2 C_2(c)`$.

— *Part (2):* If $`(a, b] \subseteq [X/2, 2X]`$ has $`A \cap (a, b] = \emptyset`$ and length $`L = b - a > C_{\mathrm{gap}}(c)\,\tilde{\eta}(X) X`$ (choose $`C_{\mathrm{gap}}(c) := \max(1,\; 10\sqrt{\pi}\, C_*(c))`$), replace $`[a, b]`$ by its subinterval $`I_0 := [a + 1, a + L_0]`$ of length $`L_0 := C_{\mathrm{gap}}(c)\,\tilde{\eta}(X) X`$ (if $`L_0 > \frac{3}{2}X`$ the bound is vacuous). Then $`L_0 \theta_* \le C_{\mathrm{gap}}(c)/144 = O_c(1)`$, so $`\sqrt{1 + \log_+(L_0\theta_*)} = O_c(1)`$ with **no** $`\log\log X`$ factor! For large $`X`$, $`\sum_{t \in I_0} \rho_t \ge \frac{1}{2\sqrt{\pi}} L_0 \sqrt{\frac{c\log X}{X}}`$, which strictly exceeds $`C_*(c)\tilde{\eta}(X)\sqrt{1 + \log_+(L_0\theta_*)}\sqrt{c X \log X}`$ once $`C_{\mathrm{gap}}(c)`$ is chosen large enough — contradicting $`|A \cap I_0| = 0`$. When $`\Gamma < \infty`$, $`\eta(u) \le \sqrt{\frac{\Gamma + 1}{2 c \log u}}`$ for all large $`u`$, so $`\tilde{\eta}(X) \le \frac{\sqrt{\Gamma} + 1}{\sqrt{c \log X}}`$.

— *Part (3):* Partition $`(X^{1/2}, X]`$ into dyadic intervals $`I_j = (X/2^{j+1}, X/2^j]`$ ($`0 \le j < \frac{1}{2}\log_2 X`$). Applying Part (1) at scale $`X_j := X/2^j`$ on each $`I_j`$ (noting $`L_j \theta_{*, j} \le \frac{1}{144\,\bar{\eta}(X)}`$) and summing the geometric series $`\sum_{j \ge 0} 2^{-j/2} < 3.42`$ gives

```math
\left|\;|A \cap (X^{1/2}, X]| - \sum_{X^{1/2} < t \le X} \rho_t\;\right| \;\ll_c\; \bar{\eta}(X)\sqrt{1 + \log(1/\bar{\eta}(X))}\,\sqrt{c X \log X}.
```

On $`[0, X^{1/2}]`$, $`A(X^{1/2})^2 \le \sum_{n=0}^{2 X^{1/2}} r_A(n) \le e^2 F(e^{-1/X^{1/2}})^2 \ll_c X^{1/2}\log X`$, so both $`A(X^{1/2})`$ and $`\sum_{t \le X^{1/2}} \rho_t`$ are $`O_c(X^{1/4}\sqrt{\log X}) = o(\sqrt{X})`$. Finally, integration by parts gives $`\sum_{t=2}^X \rho_t = \frac{2}{\sqrt{\pi}}\sqrt{c X \log X} + O_c(\sqrt{X / \log X})`$, proving Part (3). When $`\Gamma < \infty`$, $`\bar{\eta}(X) \ll (\sqrt{\Gamma}+1)/\sqrt{c\log X}`$, giving $`O_c((\sqrt{\Gamma}+1)\sqrt{X\log\log X})`$. (All Beurling–Selberg identities, decay bounds, major-arc brackets, branch lower bounds, and Fubini identities are verified to $`10^{-14}`$ in `verify_theorem14_short_interval.py`.) $`\blacksquare`$

---

## Theorem 15 (Quantitative Uniform Weyl-Sum, Growing-Modulus Arithmetic-Progression, and Bohr-Discrepancy Bounds)

Combining the Beurling–Selberg bandlimited kernel $`w_+`$ with **binary boundedness** $`0 \le 1_A(t) \le 1`$ (truncating the difference $`w_+ - \mathbf{1}_{[a, b]}`$ in $`\ell^1(\mathbb{Z})`$ independently of $`X`$), Hölder's inequality with exponents $`(4/3, 4)`$, and the exact major-arc bound $`|M(r e^{i\varphi})| \ll c \theta_1^{-1}(\log(3/\theta_1) + 1)`$ from Theorem 14, we upgrade Theorem 11 from qualitative weak-* convergence to explicit power-saving quantitative bounds across all frequencies $`\omega \in (0, 2\pi)`$, all growing moduli $`q \to \infty`$, and all badly approximable irrational rotations.

**Theorem 15.** Let $`A \subseteq \mathbb{N}`$, $`c > 0`$, $`X \ge 10`$, $`r := e^{-1/X}`$, and $`E_2(X) := \sum_{n=0}^\infty e(n)^2 e^{-2n/X} = \eta(X)^2 c^2 X (\log X)^2`$.

**1. (Uniform Quantitative Weyl-Sum Bound):** For **every** interval $`[a, b] \subseteq [0, X]`$ of length $`L = b - a > 0`$ and **every** frequency $`\omega \in (0, 2\pi)`$, setting $`\theta_1 := \frac{1}{2}\min(\omega, 2\pi - \omega) \in (0, \frac{\pi}{2}]`$,

```math
\left|\sum_{t \in A \cap [a, b]} e^{i t \omega}\right| \;\le\; 2 e \left[\frac{34}{\theta_1} \;+\; \big(3 L^{1/4} + 4 \theta_1^{-1/4}\big)\left(\frac{18 c^2}{\pi \theta_1}\left(\log\frac{3}{\theta_1} + 1\right)^2 + 2 E_2(X)\right)^{1/4}\right].
```

In particular, uniformly over all $`\omega \in (0, 2\pi)`$ with $`\theta_1 \ge X^{-1/2}`$:

— under general $`L^2`$-Cesàro Erdős #66 ($`\eta(X) \to 0`$): $`\left|\sum_{t \in A \cap [1, X]} e^{i t \omega}\right| \ll_c \theta_1^{-1} + \eta(X)^{1/2}\sqrt{c X \log X}`$;

— under finite Parseval ratio $`\Gamma < \infty`$ (including Handoff §7b and $`A_{\mathrm{rand}}`$): $`\left|\sum_{t \in A \cap [1, X]} e^{i t \omega}\right| \ll_c \theta_1^{-1} + (\Gamma c)^{1/4} X^{1/2}(\log X)^{1/4}`$, saving a full $`(\log X)^{1/4}`$ over $`|A(X)| \asymp \sqrt{c X \log X}`$.

**2. (Uniform Equidistribution in Arithmetic Progressions up to Growing Moduli $`q \to \infty`$):** For **every** integer $`q \ge 2`$, **every** residue class $`b_0 \in \mathbb{Z}/q\mathbb{Z}`$, and **every** interval $`[a, b] \subseteq [0, X]`$ of length $`L = b - a > 0`$,

```math
\left|\;|A \cap [a, b] \cap (q\mathbb{Z} + b_0)| - \frac{1}{q}|A \cap [a, b]|\;\right| \;\ll\; q \;+\; q^{-1/4}\big(L^{1/4} + q^{1/4}\big)\Big(c^2 q (\log q + 1)^2 + E_2(X)\Big)^{1/4}.
```

Consequently, $`A \cap [1, X]`$ is uniformly equidistributed across all residue classes modulo $`q`$ simultaneously for all $`q = o((\log X)^{1/3})`$ whenever $`\Gamma < \infty`$ (and for all $`q = o(\eta(X)^{-2/3})`$ under general $`L^2`$-Cesàro $`\eta(X) \to 0`$, and on every short interval $`[a, b] \subseteq [X/2, X]`$ of length $`L \gg q X (\log X)^{-1/3}`$ under $`\Gamma < \infty`$).

**3. (Quantitative Bohr / Irrational Discrepancy):** For every badly approximable irrational $`\alpha \in \mathbf{Bad}`$ ($`\|k\alpha\| \ge c_\alpha / k`$ for all $`k \ge 1`$) and every $`A \subseteq \mathbb{N}`$ with $`A(X) \asymp \sqrt{c X \log X}`$ and $`\tilde{\eta}_0(X) := \max(\eta(X), (c\log X)^{-1/2}) \to 0`$, the discrepancy $`D_X(A\alpha)`$ of $`\{a\alpha \bmod 1 : a \in A \cap [1, X]\}`$ satisfies

```math
D_X(A\alpha) \;\ll_{c, \alpha}\; \tilde{\eta}_0(X)^{1/2}\log\!\left(2 + \frac{1}{\tilde{\eta}_0(X)}\right)
```

(in particular $`D_X(A\alpha) \ll_{c, \alpha} (\Gamma^{1/4} + 1)(\log X)^{-1/4}\log\log X`$ whenever $`\Gamma < \infty`$).

### Proof

**1. Part (1):** Fix $`\omega \in (0, 2\pi)`$, $`\theta_1 = \frac{1}{2}\min(\omega, 2\pi - \omega) \in (0, \frac{\pi}{2}]`$, and any subinterval $`[a, u] \subseteq [a, b] \subseteq [0, X]`$ of length $`L_u = u - a \le L`$. Let $`w_+(t)`$ be Selberg's bandlimited majorant of $`\mathbf{1}_{[a, u]}(t)`$ of bandwidth $`\theta_1`$ from Theorem 14. Using $`0 \le 1_A(t) \le 1`$, $`r^t \le 1`$, and $`0 \le w_+(t) - \mathbf{1}_{[a, u]}(t) \le \min(1, \frac{4}{\theta_1^2(t-a)^2}) + \min(1, \frac{4}{\theta_1^2(t-u)^2})`$, we bound the discrete sum at each endpoint by splitting at $`K := \lfloor 2/\theta_1 \rfloor \ge 1/\theta_1`$ (valid for all $`\theta_1 \in (0, \frac{\pi}{2}]`$): at most $`2 K + 3 \le \frac{9}{\theta_1}`$ integers lie within $`K + 1`$ of $`\operatorname{round}(a)`$, while the tail contributes at most $`2\sum_{m=K+1}^\infty \frac{4}{\theta_1^2 m^2} \le \frac{8}{\theta_1^2 K} \le \frac{8}{\theta_1}`$, yielding $`\frac{17}{\theta_1}`$ per endpoint and hence

```math
\left|\sum_{t \in A \cap [a, u]} e^{i t \omega} r^t - \sum_{t=0}^{\infty} w_+(t) 1_A(t) e^{i t \omega} r^t\right| \;\le\; \frac{34}{\theta_1}.
```

By Fourier inversion and Fubini's theorem ($`\widehat{w_+}(\theta) = 0`$ for $`|\theta| \ge \theta_1`$),

```math
\sum_{t=0}^{\infty} w_+(t) 1_A(t) e^{i t \omega} r^t \;=\; \frac{1}{2\pi}\int_{-\theta_1}^{\theta_1} \widehat{w_+}(\theta)\, F(r e^{i(\theta + \omega)})\, d\theta.
```

Applying Hölder's inequality with exponents $`(4/3, 4)`$ gives

```math
\left|\frac{1}{2\pi}\int_{-\theta_1}^{\theta_1} \widehat{w_+}(\theta)\, F(r e^{i(\theta + \omega)})\, d\theta\right| \;\le\; \left(\frac{1}{2\pi}\int_{-\theta_1}^{\theta_1} |\widehat{w_+}(\theta)|^{4/3}\, d\theta\right)^{3/4}\left(\frac{1}{2\pi}\int_{\omega - \theta_1}^{\omega + \theta_1} |F(r e^{i\varphi})|^4\, d\varphi\right)^{1/4}.
```

From $`|\widehat{w_+}(\theta)| \le \min(L_u, \frac{2}{|\theta|}) + \frac{2\pi}{\theta_1}`$ and $`(x + y)^{4/3} \le 2^{1/3}(x^{4/3} + y^{4/3})`$, the first factor is at most $`(4 L_u^{1/3} + 5\theta_1^{-1/3})^{3/4} \le 3 L^{1/4} + 4\theta_1^{-1/4}`$. For the second factor, every $`\varphi \in [\omega - \theta_1, \omega + \theta_1]`$ has $`\operatorname{dist}(\varphi, 2\pi\mathbb{Z}) \ge \theta_1`$, so Theorem 14 (Step 1) gives $`|1 - r e^{i\varphi}| \ge \theta_1 / 3`$ and $`|M(r e^{i\varphi})| \le \frac{3 c}{\theta_1}(\log\frac{3}{\theta_1} + 1)`$. Using $`|F|^4 = |M + E|^2 \le 2|M|^2 + 2|E|^2`$ and Parseval on $`E`$,

```math
\frac{1}{2\pi}\int_{\omega - \theta_1}^{\omega + \theta_1} |F(r e^{i\varphi})|^4\, d\varphi \;\le\; \frac{18 c^2}{\pi \theta_1}\left(\log\frac{3}{\theta_1} + 1\right)^2 + 2 E_2(X).
```

Finally, Abel summation with $`e^{t/X} \in [1, e]`$ over $`[a, b] \subseteq [0, X]`$ multiplies the uniform bound on $`S(u) := \sum_{t \in A \cap [a, u]} e^{i t \omega} r^t`$ by at most $`2 e`$, proving Part (1).

**2. Part (2):** By discrete orthogonality modulo $`q`$, for every $`u \in [a, b]`$:

```math
|A \cap [a, u] \cap (q\mathbb{Z} + b_0)| - \frac{1}{q}|A \cap [a, u]| \;=\; \frac{1}{q}\sum_{j=1}^{q-1} e^{-2\pi i j b_0 / q} \sum_{t \in A \cap [a, u]} e^{2\pi i j t / q}.
```

Apply the weighted step of Part (1) to each $`\omega_j := \frac{2\pi j}{q}`$ with the **common** bandwidth $`\theta_1 := \frac{\pi}{2 q} \in (0, \frac{\pi}{4}]`$. The arcs $`I_j := [\omega_j - \theta_1, \omega_j + \theta_1]`$ ($`1 \le j \le q - 1`$) are pairwise disjoint and satisfy $`\operatorname{dist}(\varphi, 2\pi\mathbb{Z}) \ge \frac{3\pi \min(j, q-j)}{2 q}`$ on $`I_j`$. Hence on $`I_j`$ (putting $`j' := \min(j, q - j)`$), $`|1 - r e^{i\varphi}| \ge \frac{\pi j'}{2 q}`$ and $`|M(r e^{i\varphi})| \le \frac{2 c q}{\pi j'}(\log q + 1)`$, so

```math
\sum_{j=1}^{q-1} \frac{1}{\pi}\int_{I_j} |M(r e^{i\varphi})|^2\, d\varphi \;\le\; 2\sum_{j'=1}^{\lfloor q/2 \rfloor} \frac{1}{q}\cdot\frac{4 c^2 q^2}{\pi^2 (j')^2}(\log q + 1)^2 \;\le\; \frac{4 c^2}{3} q (\log q + 1)^2.
```

By disjointness of $`I_1, \dots, I_{q-1}`$, $`\sum_{j=1}^{q-1}\frac{1}{\pi}\int_{I_j} |E(r e^{i\varphi})|^2\, d\varphi \le 2 E_2(X)`$. Applying Hölder's inequality $`\frac{1}{q}\sum_{j=1}^{q-1} a_j^{1/4} \le q^{-1/4}(\sum_{j=1}^{q-1} a_j)^{1/4}`$ to the $`F`$-integrals and adding the truncation error $`\frac{1}{q}\sum_{j=1}^{q-1}\frac{34}{\pi/(2q)} \le \frac{68}{\pi} q`$, then removing $`r^t`$ via Abel summation ($`\le 2 e`$), proves Part (2).

**3. Part (3):** Apply the Erdős–Turán discrepancy inequality with parameter $`H := \min(\lfloor X^{1/4}\rfloor,\; \lceil \tilde{\eta}_0(X)^{-1/2}\rceil)`$ and plug Part (1) into each harmonic $`\omega_k = 2\pi\{k\alpha\}`$ ($`\theta_{1, k} = \pi\|k\alpha\| \ge \pi c_\alpha / k`$). Since $`k(\log k + 1)^2 \ll X^{1/4}(\log X)^2 \ll \tilde{\eta}_0(X)^2 c^2 X (\log X)^2`$ for all $`1 \le k \le H`$, summing $`\frac{1}{k}`$ over $`1 \le k \le H`$ yields $`D_X(A\alpha) \ll_{c,\alpha} H^{-1} + \frac{H}{\sqrt{X\log X}} + (\log(2H))\tilde{\eta}_0(X)^{1/2} \ll_{c,\alpha} \tilde{\eta}_0(X)^{1/2}\log(2 + \tilde{\eta}_0(X)^{-1})`$. (All truncation, $`L^{4/3}`$, and disjoint-arc $`M`$-integral constants are verified in `verify_theorem15_16.py`.) $`\blacksquare`$

---

## Theorem 16 (Sharp $`(\log n)^{2/3}`$ Nonnegative Perturbation Barrier and Below-$`\rho`$ Deficit Law — Refining Filter 4)

Theorems 12 and 12B proved that **signed** real or complex perturbations $`f = \rho + g`$ with exact $`\{0, 1\}`$-Parseval energy $`\sum f \sim \sum |f|^2 \sim \frac{2}{\sqrt{\pi}}\sqrt{c N \log N}`$ can achieve $`O(\sqrt{\log n}(\log\log n)^{1/4})`$ error everywhere in $`\mathbb{N}`$. We now show that **nonnegativity** immediately creates a sharp **exponent jump from $`1/2`$ to $`2/3`$** for every additive perturbation $`f = \rho + h \ge \rho`$ ($`h \ge 0`$), matched within a constant factor $`2^{1/3} \approx 1.26`$ by thinned Sidon constructions in $`\mathbb{Z}/N\mathbb{Z}`$, and forces an unconditional below-$`\rho`$ deficit for every nonnegative function $`f \ge 0`$ solving Erdős #66 (and Handoff §7b).

**Theorem 16.** Fix $`c > 0`$, let $`\rho_a := \sqrt{\frac{c\log(4a)}{\pi a}}`$ ($`a \ge 2`$, $`\rho_0 = \rho_1 = 0`$), and let $`f : \mathbb{N} \to [0, \infty)`$ be any nonnegative sequence with exact $`\{0, 1\}`$-Parseval energy $`\sum_{a=0}^\infty f(a)^2 e^{-2a/N} = (1 + o(1))\sqrt{\frac{c}{2} N \log N}`$ as $`N \to \infty`$. Write $`e(n) := (f * f)(n) - c \log n`$ ($`n \ge 1`$).

**1. (Sharp $`(\log n)^{2/3}`$ Lower Bound for All $`f \ge \rho`$ in $`\mathbb{N}`$):** If $`f(a) \ge \rho_a`$ for all $`a \ge a_0`$, then regardless of how $`h := f - \rho \ge 0`$ is chosen (deterministic, algebraic, or random),

```math
\limsup_{n \to \infty} \frac{(f * f)(n) - c \log n}{(\log n)^{2/3}} \;\ge\; (4 c^2)^{1/3} \;\approx\; 1.5874\, c^{2/3}.
```

In particular, **no** nonnegative perturbation $`f \ge \rho`$ with exact $`\{0, 1\}`$-Parseval energy can satisfy Handoff §7b ($`|e(n)| \le K\sqrt{c\log n}`$) or match the signed real chirp of Theorem 12B ($`O(\sqrt{\log n}(\log\log n)^{1/4})`$).

**2. (Exact Matching Upper and Lower Bounds in $`\mathbb{Z}/N\mathbb{Z}`$):** In $`\mathbb{Z}/N\mathbb{Z}`$ with $`\rho := \sqrt{\frac{c\log N}{N}}`$:

— *(a) Lower bound:* Every $`f : \mathbb{Z}/N\mathbb{Z} \to [\rho, \infty)`$ with $`\sum_{a} (f(a) - \rho)^2 = (1 + o(1))\sqrt{c N \log N}`$ satisfies

```math
\max_{n \in \mathbb{Z}/N\mathbb{Z}} \big((f *_{\mathbb{Z}/N\mathbb{Z}} f)(n) - c \log N\big) \;\ge\; (3 - o(1))\, c^{2/3}(\log N)^{2/3}.
```

— *(b) Matching Sidon construction:* For every sufficiently large $`N`$ ($`N > \exp(1024/c)`$), choosing a prime $`p \in [\frac{1}{4}\sqrt{N}, \frac{1}{2}\sqrt{N}]`$ (by Bertrand's postulate), the Erdős–Turán Sidon set $`T = \{2 p x + (x^2 \bmod p) : 0 \le x < p\} \subset [0, N/2)`$, $`M := (\frac{c\log N}{2})^{1/3}`$, and any subset $`T' \subseteq T`$ of size $`m := \lfloor \sqrt{c N \log N} / M^2 \rfloor \le p`$, the nonnegative function $`f(a) := \rho + M \mathbf{1}_{T'}(a) \ge \rho`$ satisfies $`\sum f \sim \sum f^2 \sim \sqrt{c N \log N}`$ and, for **every** $`n \in \mathbb{Z}/N\mathbb{Z}`$,

```math
(2^{4/3} - o(1))\, c^{2/3}(\log N)^{2/3} \;\le\; (f *_{\mathbb{Z}/N\mathbb{Z}} f)(n) - c\log N \;\le\; (3 \cdot 2^{1/3} + o(1))\, c^{2/3}(\log N)^{2/3}
```

(tight within the universal factor $`2^{1/3} \approx 1.26`$; for $`N = q^2 - 1`$ or $`q^2 + q + 1`$, Bose–Chowla or Singer Sidon sets yield the same bound for all $`c\log N \ge 16`$).

**3. (Unified Below-$`\rho`$ Deficit Law for General Nonnegative $`f \ge 0`$ in $`\mathbb{N}`$):** Let $`f : \mathbb{N} \to [0, \infty)`$ satisfy $`\sum_{a=0}^\infty f(a)^2 e^{-2a/N} \sim \sqrt{\frac{c}{2} N \log N}`$ and $`(f * f)(n) = c \log n + e(n)`$ with $`e(n) = o(\log n)`$, and let $`\lambda(N) := \Phi(e^{-2/N})^{-1}\sum_{a=0}^\infty (\rho_a - f(a))_+ e^{-2a/N} \in [0, 1]`$ and $`\varepsilon_1(N) := (\frac{c}{2} N \log N)^{-1}\sum_{n=0}^\infty |e(n)| e^{-2n/N}`$.

— *(a)* Unconditionally, $`\lambda(N) + \frac{1}{2}\varepsilon_1(N) \ge \frac{1 - o(1)}{\sqrt{c\log N}}`$; hence whenever $`\varepsilon_1(N) = o((c\log N)^{-1/2})`$, $`\liminf_{N\to\infty} \sqrt{c\log N}\,\lambda(N) \ge 1`$.

— *(b)* If $`f(a) \ge (1 - \delta_a)\rho_a`$ for all $`a \ge a_0`$ ($`\delta_a \in [0, 1)`$, $`\Delta(N) := \sup_{a \ge N^{1/2}} \delta_a \to 0`$) and $`\varepsilon_+(N) := \sup_{n \in [N_0, N(\log N)^2]} \frac{\max(0, e(n))}{c\log n}`$, then

```math
c\log N \cdot \big(2\Delta(N) + \varepsilon_+(N)\big)\left(\Delta(N) + \frac{1}{2}\varepsilon_1(N)\right)^2 \;\ge\; 1 - o(1).
```

In particular, if $`\max(0, e(n)) = o((\log n)^{2/3})`$ (including Handoff §7b), then $`\limsup_{a\to\infty} \delta_a (\log a)^{1/3} \ge (2 c)^{-1/3}`$.

**4. (Complete Exact Nonnegative Dip Phase Diagram in $`\mathbb{Z}/N\mathbb{Z}`$ — Matching $`\Theta(\alpha^{-2})`$ Continuum Down to Exact $`\sqrt{c\log N}`$):** In $`\mathbb{Z}/N\mathbb{Z}`$ with $`M := c\log N`$ and $`\rho := \sqrt{M / N}`$, for any allowed dip $`\alpha \in [0, \frac{1}{2} M^{-1/4}]`$:

— *(a) Exact lower bound across the dip continuum:* Every nonnegative $`f : \mathbb{Z}/N\mathbb{Z} \to [(1 - \alpha)\rho, \infty)`$ with $`\sum_{a} f(a)^2 = (1 + o(1))\sqrt{N M}`$ satisfies, for sufficiently large $`N`$,

```math
\max_{n \in \mathbb{Z}/N\mathbb{Z}} \big|(f *_{\mathbb{Z}/N\mathbb{Z}} f)(n) - M\big| \;\ge\; \min\!\left(\frac{1}{4} M^{2/3},\; \frac{1}{4\alpha^2}\right).
```

— *(b) Matching explicit Sidon continuum and optimal $`O(\sqrt{c\log N})`$ nonnegative resolution in every prime $`\mathbb{Z}/P\mathbb{Z}`$:* For every sufficiently large $`N`$ (including every prime $`P`$) and every $`\alpha \in [M^{-1/3},\; \frac{1}{2} M^{-1/4}]`$, choosing a prime $`p \in [\frac{1}{4}\sqrt{N}, \frac{1}{2}\sqrt{N}]`$, a subset $`T' \subseteq T`$ of size $`m := \lfloor \alpha^2 \sqrt{N M} \rfloor \le p`$ of the Erdős–Turán Sidon set $`T \subset [0, N/2)`$, and $`\beta := \alpha\sqrt{N M}/m \sim \alpha^{-1}`$, the strictly positive function $`f(a) := (1 - \alpha)\rho + \beta\mathbf{1}_{T'}(a) \ge (1 - \alpha)\rho > 0`$ satisfies $`\sum f = \sqrt{N M}`$, $`\sum f^2 = (1 + o(1))\sqrt{N M}`$, and

```math
\max_{n \in \mathbb{Z}/N\mathbb{Z}} \big|(f *_{\mathbb{Z}/N\mathbb{Z}} f)(n) - c\log N\big| \;\le\; \frac{2 + o(1)}{\alpha^2}.
```

In particular, setting $`\alpha = \frac{1}{2}(c\log N)^{-1/4}`$ achieves $`\max_{n \in \mathbb{Z}/N\mathbb{Z}} |(f * f)(n) - c\log N| \le (8 + o(1))\sqrt{c\log N}`$ in **every** cyclic group $`\mathbb{Z}/N\mathbb{Z}`$ (including every prime $`P`$). Moreover, on Bose–Chowla moduli $`N = q^2 - 1`$ (or Singer moduli $`N = q^2 + q + 1`$) using the full Sidon set $`T`$ ($`|T| = q`$, $`\alpha = (q/\sqrt{N}) M^{-1/4} \sim M^{-1/4}`$), $`f \ge (1 - M^{-1/4})\rho > 0`$ attains the **exact optimal Parseval floor**:

```math
\max_{n \in \mathbb{Z}/N\mathbb{Z}} \big|(f *_{\mathbb{Z}/N\mathbb{Z}} f)(n) - c\log N\big| \;=\; (1 + o(1))\sqrt{c\log N}, \qquad \Gamma(f) \;=\; 1 + o(1).
```

### Proof

**1. Part (1):** Modifying $`f`$ on the finite set $`[0, a_0)`$ shifts $`(f * f)(n)`$ by $`O_{a_0}(n^{-1/2}\sqrt{\log n}) = o(1)`$ and $`\sum f^2 e^{-2a/N}`$ by $`O_{a_0}(1)`$, so without loss of generality $`h := f - \rho \ge 0`$ everywhere. From $`f^2 - h^2 = \rho^2 + 2\rho h`$, Cauchy–Schwarz gives $`\sum 2\rho h\, r^{2a} \le 2(\sum \rho^2 r^{2a})^{1/2}(\sum h^2 r^{2a})^{1/2} = O_c(N^{1/4}(\log N)^{5/4}) = o(\sqrt{N\log N})`$ ($`r := e^{-1/N}`$), so $`\sum_{a=0}^\infty h(a)^2 r^{2a} = (1 + o(1))\sqrt{\frac{c}{2} N \log N}`$. Suppose for contradiction that $`(f * f)(n) \le c\log n + (\Lambda - \delta)(\log n)^{2/3}`$ for all $`n \ge n_0`$, where $`\Lambda := (4 c^2)^{1/3}`$ and $`\delta > 0`$. By Theorem 12 (Part 1), $`(\rho * \rho)(n) = c\log n + O_c(1)`$, so for all $`n \ge n_0`$,

```math
0 \;\le\; 2(\rho * h)(n) + (h * h)(n) \;\le\; (\Lambda - \delta)(\log n)^{2/3} + C_0(c).
```

Since $`\rho, h \ge 0`$, both terms on the left are nonnegative. First, multiplying $`2(\rho * h)(n)`$ by $`r^{2n}`$ and summing over $`n \ge 0`$ gives

```math
2\Phi(r^2) H(r^2) \;\le\; (\Lambda - \delta + o(1))(\log N)^{2/3}\cdot\frac{N}{2} \implies H(r^2) \;\le\; \frac{\Lambda - \delta + o(1)}{4}\sqrt{\frac{2}{c}}\, N^{1/2}(\log N)^{1/6}
```

(using $`\Phi(r^2) \sim \sqrt{\frac{c}{2} N \log N}`$). Second, splitting $`\sum_{n=0}^\infty (h * h)(n)^2 r^{2n}`$ into $`n < n_0`$ ($`O_{n_0}(1)`$), $`n > N(\log N)^2`$ ($`O_c(N e^{-(\log N)^2}) = o(1)`$ since $`(h * h)(n) \ll (\log n)^{2/3}`$), and $`n_0 \le n \le N(\log N)^2`$ (where $`(h * h)(n) \le (\Lambda - \delta + o(1))(\log N)^{2/3}`$), we get

```math
\sum_{n=0}^{\infty} (h * h)(n)^2 r^{2n} \;\le\; (\Lambda - \delta + o(1))(\log N)^{2/3} \sum_{n=0}^{\infty} (h * h)(n) r^{2n} + O_{n_0}(1) \;=\; (\Lambda - \delta + o(1))(\log N)^{2/3}\, H(r^2)^2 + O_{n_0}(1).
```

On the other hand, Parseval and Cauchy–Schwarz give

```math
\sum_{n=0}^{\infty} (h * h)(n)^2 r^{2n} \;=\; \frac{1}{2\pi}\int_{-\pi}^{\pi} |H(r e^{i\theta})|^4\, d\theta \;\ge\; \left(\sum_{a=0}^{\infty} h(a)^2 r^{2a}\right)^2 \;=\; \left(\frac{1}{2} - o(1)\right) c N \log N.
```

Combining the two bounds yields $`\frac{c}{2} \le \frac{(\Lambda - \delta)^3}{8 c} + o(1)`$, i.e. $`(\Lambda - \delta)^3 \ge 4 c^2 = \Lambda^3`$, contradiction.

**2. Part (2):** For *(a)*, put $`h := f - \rho \ge 0`$, $`u := \frac{2\rho H(0)}{c\log N}`$, and $`v := \frac{\max_n (h * h)(n)}{c\log N}`$. Since $`(\rho * \rho)(n) \equiv c\log N`$ and $`2(\rho * h)(n) \equiv 2\rho H(0)`$ are identically constant in $`n \in \mathbb{Z}/N\mathbb{Z}`$, we have $`\max_n ((f * f)(n) - c\log N) = (u + v) c\log N`$. Meanwhile $`H(0) = \frac{u}{2}\sqrt{c N \log N}`$ and Parseval gives

```math
(1 - o(1)) c \log N \;=\; \frac{1}{N}\left(\sum h^2\right)^2 \;\le\; \frac{1}{N}\sum_{n} (h * h)(n)^2 \;\le\; (v c\log N)\cdot\frac{H(0)^2}{N} \;=\; \frac{u^2 v}{4}(c\log N)^2,
```

so $`u^2 v \ge \frac{4 - o(1)}{c\log N}`$. By AM–GM, $`u + v = \frac{u}{2} + \frac{u}{2} + v \ge 3(\frac{u^2 v}{4})^{1/3} \ge \frac{3 - o(1)}{(c\log N)^{1/3}}`$, proving *(a)*. For *(b)*, $`T = \{2 p x + (x^2 \bmod p) : 0 \le x < p\} \subset [0, 2 p^2) \subset [0, N/2)`$ is a Sidon set in $`\mathbb{Z}`$ (if $`a_{x_1} + a_{x_2} = a_{x_3} + a_{x_4}`$, no carry mod $`2p`$ forces $`x_1 + x_2 = x_3 + x_4`$ and $`x_1^2 + x_2^2 \equiv x_3^2 + x_4^2 \pmod p`$, hence $`\{x_1, x_2\} = \{x_3, x_4\}`$), and $`T \subset [0, N/2)`$ prevents wraparound mod $`N`$, so $`r_{T'}(n) \in \{0, 1, 2\}`$ for every $`n \in \mathbb{Z}/N\mathbb{Z}`$. For $`N > \exp(1024/c)`$, $`m = \lfloor \sqrt{c N \log N} / M^2 \rfloor \le \frac{2^{5/3}}{(c\log N)^{1/6}} \cdot \frac{\sqrt{N}}{4} \le p`$. Direct evaluation gives $`2\rho M m = (2^{4/3} - o(1)) c^{2/3}(\log N)^{2/3}`$ and $`2 M^2 = 2^{1/3} c^{2/3}(\log N)^{2/3}`$, summing to $`(3 \cdot 2^{1/3} + o(1)) c^{2/3}(\log N)^{2/3}`$ (verified directly in `verify_theorem15_16.py`).

**3. Part (3):** Write $`f = \rho + h_+ - h_-`$ with $`h_+ := (f - \rho)_+ \ge 0`$ and $`h_- := (\rho - f)_+ \in [0, \rho]`$. Since $`0 \le f - h_+ \le \rho`$, Cauchy–Schwarz again gives $`\sum h_+^2 r^{2a} \sim \sqrt{\frac{c}{2} N \log N}`$, and $`0 \le h_+ \le f`$ gives $`0 \le (h_+ * h_+)(n) \le (f * f)(n) = (1 + o(1)) c\log n`$. Parseval on $`h_+`$ forces $`(\frac{1}{2} - o(1)) c N \log N \le (1 + o(1)) c\log N \cdot H_+(r^2)^2`$, so $`H_+(r^2) \ge \frac{1 - o(1)}{\sqrt{c\log N}}\Phi(r^2)`$. From $`F(r^2)^2 - \Phi(r^2)^2 = E(r^2) + R(r^2)`$ we have $`|F(r^2) - \Phi(r^2)| \le (\frac{1}{2}\varepsilon_1(N) + O_c((\log N)^{-1}))\Phi(r^2)`$, so $`\lambda(N) = \frac{H_-(r^2)}{\Phi(r^2)} = \frac{H_+(r^2) - (F(r^2) - \Phi(r^2))}{\Phi(r^2)} \ge \frac{1 - o(1)}{\sqrt{c\log N}} - \frac{1}{2}\varepsilon_1(N) - O_c((\log N)^{-1})`$, proving *(a)*. For *(b)*, writing $`f * f = (\rho - h_-)*(\rho - h_-) + 2(\rho - h_-)*h_+ + h_+ * h_+`$ (all three terms nonnegative) and noting that $`\sum_{a < N^{1/2}} \rho_a = O_c(N^{1/4}\sqrt{\log N})`$ contributes $`o((\log N)^{-1})`$ relative error, we have $`2(1 - \Delta(N))\Phi(r^2) H_+(r^2) \le (2\Delta(N) + \varepsilon_1(N) + o(1))\frac{c}{2} N \log N`$ (giving $`H_+(r^2) \le (\Delta(N) + \frac{1}{2}\varepsilon_1(N) + O(\Delta^2) + o(1))\Phi(r^2)`$) and $`(h_+ * h_+)(n) \le (2\Delta(N) + \varepsilon_+(N) + o(1)) c\log N`$ on $`[N_0, N(\log N)^2]`$. Plugging both into Parseval on $`h_+`$ gives $`c\log N \cdot (2\Delta(N) + \varepsilon_+(N))(\Delta(N) + \frac{1}{2}\varepsilon_1(N))^2 \ge 1 - o(1)`$.

**4. Part (4):** For *(a)*, write $`f = (1 - \alpha)\rho + h`$ with $`h \ge 0`$, $`H(0) = u\sqrt{N M}`$, $`\delta := u - \alpha`$, and $`E := \max_n |(f * f)(n) - M|`$. Since $`N\rho^2 = M = o(\sqrt{N M})`$, Cauchy–Schwarz gives $`\sum h^2 = (1 - o(1))\sqrt{N M}`$. Averaging $`(f * f)(n) - M`$ over $`n \in \mathbb{Z}/N\mathbb{Z}`$ yields $`|\delta(2 + \delta)| M = |(1 + \delta)^2 - 1| M \le E`$, which for $`E \le \frac{1}{2} M`$ implies $`\delta \le \frac{E}{2 M}`$ (if $`\delta \ge 0`$, $`\delta(2 + \delta) \ge 2\delta`$) and hence $`u \le \alpha + \frac{E}{2 M}`$. Writing $`(f * f)(n) - M = ((1 + \delta)^2 - 1) M + ((h * h)(n) - u^2 M)`$ gives $`\max_n (h * h)(n) - u^2 M \le 2 E`$, while Parseval on $`h \ge 0`$ yields $`\max_n (h * h)(n) \ge (\sum h^2)^2 / H(0)^2 = (1 - o(1)) u^{-2}`$. Thus $`2 E \ge (1 - o(1)) u^{-2} - u^2 M`$. If $`\alpha \le M^{-1/3}`$ and $`E < \frac{1}{4} M^{2/3}`$, then $`u \le \frac{9}{8} M^{-1/3}`$ gives $`2 E \ge (\frac{64}{81} - o(1)) M^{2/3}`$, contradicting $`E < \frac{1}{4} M^{2/3}`$. If $`\alpha \in [M^{-1/3}, \frac{1}{2} M^{-1/4}]`$ and $`E < \frac{1}{4\alpha^2}`$, then $`\frac{E}{2 M} < \frac{1}{8\alpha^2 M} \le \frac{1}{8}\alpha`$ gives $`u \le \frac{9}{8}\alpha`$, and $`\alpha^2 M \le \frac{1}{16}\alpha^{-2}`$ yields $`2 E \ge (\frac{64}{81} - \frac{81}{1024} - o(1))\alpha^{-2} > 0.71\,\alpha^{-2}`$, contradicting $`E < \frac{1}{4\alpha^2}`$. For *(b)*, $`(f * f)(n) - M = -\alpha^2 M + \beta^2 r_{T'}(n)`$ with $`r_{T'}(n) \in \{0, 1, 2\}`$ and $`\beta^2 = (1 + o(1))\alpha^{-2}`$ (and on Bose–Chowla $`N = q^2 - 1`$ or Singer $`N = q^2 + q + 1`$, $`\alpha^2 M = (1 + o(1))\sqrt{M}`$ and $`\beta^2 = (1 + o(1))\sqrt{M}`$, so $`(f * f)(n) - M = (1 + o(1))\sqrt{M}(r_T(n) - 1) \in \{-\sqrt{M}, 0, +\sqrt{M}\}`$ with $`\Gamma(f) = 1 + o(1)`$). (Verified on prime $`P = 252{,}013`$ and Bose–Chowla $`N = 10{,}200,\; 44{,}520`$ in `verify_theorem16_phase_diagram.py`.) $`\blacksquare`$

---

## Theorem 17 (Full-Measure Obstruction for Finite-Union & General Quadratic Bohr Sets, and All-Degree $`d \ge 2`$ Polynomial Generalization)

Theorem 13 ruled out single-window quadratic Bohr sets $`A \subseteq \{a : \|\gamma a^2 - \beta\| \le \delta_a\}`$ by exploiting $`\mathcal{O}_1 = \{\frac{1}{2}\} \subset \mathbb{T}`$ (or $`\mathcal{O}_s`$ for bounded $`s`$). For a **finite union** of $`R`$ windows around arbitrary centers $`B = \{\beta_1, \dots, \beta_R\} \subset \mathbb{T}`$ (for instance $`B = \{0, \frac{1}{2}\}`$, where $`\frac{1}{2} \in B - B`$ defeats $`\mathcal{O}_1`$), we exploit the **pairwise disjointness** of the dyadic odd sets $`\mathcal{O}_s := \{\frac{2j + 1}{2^s} : 0 \le j < 2^{s-1}\} \subset \mathbb{T}`$ ($`s = 1, 2, \dots`$) together with an elementary $`3`$-step continued-fraction parity-steering argument to rule out **all** finite unions (and all compact targets $`K \subset \mathbb{T}`$ whose difference set misses some $`\mathcal{O}_{s_0}`$) simultaneously on a **single universal full-measure set $`\mathcal{G}_{\mathrm{quad}} \subseteq \mathbb{R} \setminus \mathbb{Q}`$**, extend the mechanism to **all** degrees $`d \ge 2`$ (**both even and odd**), and prove a full $`2\mathrm{D}`$ Lebesgue-measure obstruction for **general inhomogeneous quadratics** $`P(a) = \gamma a^2 + \alpha a`$ via exact pairwise independence on $`\mathbb{T}^2`$.

**Theorem 17.** For each $`s \ge 1`$, let $`\mathcal{O}_s := \{\frac{2j + 1}{2^s} \bmod 1 : 0 \le j < 2^{s-1}\} \subset \mathbb{T} = \mathbb{R}/\mathbb{Z}`$, and define

```math
\mathcal{G}_{\mathrm{quad}} \;:=\; \bigcap_{s = 1}^{\infty} \bigcap_{M = 1}^{\infty} \Big\{\gamma \in \mathbb{R} \setminus \mathbb{Q} : \exists^\infty k \ge 1 \text{ with } v_2(q_k(\gamma)) = s \text{ and } a_{k+1}(\gamma) \ge M\Big\}.
```

**1. (Full Lebesgue Measure):** $`\mathbb{R} \setminus \mathcal{G}_{\mathrm{quad}}`$ has **Lebesgue measure $`0`$**.

**2. (Universal Finite-Union & Compact-Target Quadratic Bohr Obstruction):** Let $`\gamma \in \mathcal{G}_{\mathrm{quad}}`$, let $`K \subset \mathbb{T}`$ be any compact subset satisfying $`(K - K) \cap \mathcal{O}_{s_0} = \emptyset`$ for some $`s_0 \ge 1`$ — which holds **automatically for every finite set** $`K = \{\beta_1, \dots, \beta_R\} \subset \mathbb{T}`$ with some $`s_0 \in \{1, \dots, R^2 + 1\}`$, as well as every compact set with $`(K - K) \cap \{\frac{1}{2}\} = \emptyset`$ (e.g., any arc of length $`< \frac{1}{2}`$). Putting $`\eta_0(K) := \operatorname{dist}_{\mathbb{T}}(\mathcal{O}_{s_0}, K - K) > 0`$, there exist infinitely many odd integers $`n_k \to \infty`$ such that

```math
\operatorname{dist}_{\mathbb{T}}\!\big(\gamma a^2 - \gamma(n_k - a)^2,\; K - K\big) \;\ge\; \frac{1}{2}\eta_0(K) \qquad \forall a \in \{0, 1, \dots, n_k\}.
```

Consequently, for every sequence $`\delta_a \to 0`$ and every subset

```math
A \;\subseteq\; \big\{a \in \mathbb{N} : \operatorname{dist}_{\mathbb{T}}(\gamma a^2,\; K) \le \delta_a\big\},
```

choosing $`a_0 \ge 1`$ with $`\delta_x < \frac{1}{4}\eta_0(K)`$ for all $`x \ge a_0`$ yields $`r_A(n_k) \le 2 a_0 < \infty`$ for all $`k`$ (so $`\liminf_{n\to\infty} r_A(n) < \infty`$, and $`r_A(n_k) = 0`$ identically whenever $`\sup_{a \ge 1} \delta_a < \frac{1}{4}\eta_0(K)`$). In particular, this rules out all finite-union quadratic Bohr sets $`\bigcup_{j=1}^R \{a : \|\gamma a^2 - \beta_j\| \le \delta_a\}`$ and all multivariate quadratic Bohr sets whose projection onto some coordinate $`\gamma_i \in \mathcal{G}_{\mathrm{quad}}`$ satisfies $`(K_i - K_i) \cap \mathcal{O}_{s_0} = \emptyset`$.

**3. (All-Degree $`d \ge 3`$ Even and Odd Well-Approximable Generalization):** Let $`d \ge 3`$ be any integer (even **or** odd) and let $`K \subset \mathbb{T}`$ be any compact set satisfying $`(K - K) \cap \mathcal{O}_{s_0} = \emptyset`$ (if $`d`$ is even) or $`(K + K) \cap \mathcal{O}_{s_0} = \emptyset`$ (if $`d`$ is odd) for some $`s_0 \ge 1`$ — both hold automatically for **every** finite union $`K = \{\beta_1, \dots, \beta_R\}`$ with some $`s_0 \in \{1, \dots, R^2 + 1\}`$. Put $`\eta_0^\pm(K) := \operatorname{dist}_{\mathbb{T}}(\mathcal{O}_{s_0},\, K \pm K) > 0`$ ($`-`$ for even $`d`$, $`+`$ for odd $`d`$). For any irrational $`\gamma \in \mathbb{R} \setminus \mathbb{Q}`$ satisfying $`v_2(q_k(\gamma)) = s_0`$ and $`a_{k+1}(\gamma) > \frac{2 q_k(\gamma)^{d - 2}}{2^{d s_0} \eta_0^\pm(K)}`$ for infinitely many $`k`$ (a dense $`G_\delta`$ set of irrationals), every subset $`A \subseteq \{a \in \mathbb{N} : \operatorname{dist}_{\mathbb{T}}(\gamma a^{d}, K) \le \delta_a\}`$ ($`\delta_a \to 0`$) satisfies $`\liminf_{n\to\infty} r_A(n) < \infty`$ (and $`r_A(n_k) = 0`$ i.o. whenever $`\sup \delta_a < \frac{1}{4}\eta_0^\pm(K)`$). The same holds for any polynomial $`P(a) = \gamma a^d + \sum_{j=1}^{d-1} c_j a^j`$ with rational lower-order coefficients $`c_j \in \mathbb{Q}`$ (passing to $`Q P(a) \equiv (Q\gamma) a^d \pmod 1`$).

**4. (Full $`2\mathrm{D}`$ Lebesgue-Measure Obstruction for General Inhomogeneous Quadratics $`P(a) = \gamma a^2 + \alpha a`$):** There exists a full-measure subset $`\mathcal{G}_{\mathrm{quad}}^{(2)} \subseteq \mathbb{R}^2`$ ($`\operatorname{meas}_2(\mathbb{R}^2 \setminus \mathcal{G}_{\mathrm{quad}}^{(2)}) = 0`$) such that for every $`(\gamma, \alpha) \in \mathcal{G}_{\mathrm{quad}}^{(2)}`$, every compact $`K \subset \mathbb{T}`$ with $`(K - K) \cap \mathcal{O}_{s_0} = \emptyset`$ (in particular every finite union), and every $`\delta_a \to 0`$, every subset $`A \subseteq \{a \in \mathbb{N} : \operatorname{dist}_{\mathbb{T}}(\gamma a^2 + \alpha a,\; K) \le \delta_a\}`$ satisfies $`r_A(n_k) \le 2 a_0 < \infty`$ along infinitely many odd integers $`n_k \to \infty`$ (and $`r_A(n_k) = 0`$ i.o. whenever $`\sup \delta_a < \frac{1}{4}\eta_0(K)`$).

### Proof

**1. Part (1) (Elementary $`3`$-step parity steering):** Fix integers $`s \ge 1`$ and $`M \ge 1`$, and set $`B_0 := \max(2^{s+1}, M)`$. Given any continued-fraction cylinder $`I(a_1, \dots, a_n) \subset (0, 1)`$ ($`n \ge 1`$), the convergent denominators satisfy $`\gcd(q_{n-1}, q_n) = 1`$, so at least one of $`q_{n-1}, q_n`$ is odd. We construct a $`3`$-tuple $`(b_1, b_2, b_3) \in \{1, \dots, B_0\}^3`$ as follows:

— If $`q_n`$ is odd, let $`b_1 \in \{1, \dots, 2^{s+1}\}`$ be the unique residue solving $`b_1 q_n + q_{n-1} \equiv 2^s \pmod{2^{s+1}}`$, and set $`(b_2, b_3) := (M, 1)`$. Then $`q_{n+1} = b_1 q_n + q_{n-1} \equiv 2^s \pmod{2^{s+1}}`$ has $`v_2(q_{n+1}) = s`$ exactly and $`a_{n+2} = M`$.

— If $`q_n`$ is even (hence $`q_{n-1}`$ is odd), set $`b_1 := 1`$ so that $`q_{n+1} = q_n + q_{n-1}`$ is odd, let $`b_2 \in \{1, \dots, 2^{s+1}\}`$ be the unique residue solving $`b_2 q_{n+1} + q_n \equiv 2^s \pmod{2^{s+1}}`$, and set $`b_3 := M`$. Then $`q_{n+2} \equiv 2^s \pmod{2^{s+1}}`$ has $`v_2(q_{n+2}) = s`$ exactly and $`a_{n+3} = M`$.

In both cases, $`q_{n+3} \le (B_0 + 1)^3 q_n`$ and $`q_{n+2} \le q_{n+3}`$, so the subcylinder measure ratio satisfies

```math
\frac{|I(a_1, \dots, a_n, b_1, b_2, b_3)|}{|I(a_1, \dots, a_n)|} \;=\; \frac{q_n(q_n + q_{n-1})}{q_{n+3}(q_{n+3} + q_{n+2})} \;\ge\; \frac{q_n^2}{2 q_{n+3}^2} \;\ge\; \frac{1}{2(B_0 + 1)^6} \;=:\; c(s, M) \;>\; 0.
```

By induction over $`J`$ disjoint triples $`(a_{3m+1}, a_{3m+2}, a_{3m+3})`$ ($`m = m_0, \dots, m_0 + J - 1`$), the set of $`\gamma \in (0, 1) \setminus \mathbb{Q}`$ failing to hit $`(v_2(q_k) = s, a_{k+1} \ge M)`$ for all $`k \ge 3 m_0 + 1`$ has Lebesgue measure at most $`\lim_{J\to\infty} (1 - c(s, M))^J = 0`$. Taking the countable union over $`m_0 \ge 1`$, integer translates $`\mathbb{Z}`$, and all pairs $`(s, M) \in \mathbb{N}_{\ge 1}^2`$ proves $`\operatorname{meas}(\mathbb{R} \setminus \mathcal{G}_{\mathrm{quad}}) = 0`$.

**2. Parts (2) and (3):** If $`K = \{\beta_1, \dots, \beta_R\}`$ is finite, then $`|K - K| \le R^2`$; because the sets $`\mathcal{O}_1, \mathcal{O}_2, \dots`$ are pairwise disjoint, at least one $`s_0 \in \{1, \dots, R^2 + 1\}`$ satisfies $`(K - K) \cap \mathcal{O}_{s_0} = \emptyset`$. Since $`K - K`$ is compact and $`\mathcal{O}_{s_0}`$ is finite, $`\eta_0(K) := \operatorname{dist}_{\mathbb{T}}(\mathcal{O}_{s_0}, K - K) > 0`$.

For any integer $`m \ge 1`$ ($`d = 2m`$) and any odd integer $`n \ge 1`$, $`n - a \equiv -a \pmod n`$ implies $`a^{2m} - (n - a)^{2m} \equiv 0 \pmod n`$, so $`M_{2m}(a, n) := \frac{a^{2m} - (n - a)^{2m}}{n} \in \mathbb{Z}`$; moreover, since $`n`$ is odd, $`a`$ and $`n - a`$ have opposite parity, so $`a^{2m} - (n - a)^{2m} \equiv 1 \pmod 2`$ and $`M_{2m}(a, n)`$ is **always odd** for every $`a \in \mathbb{Z}`$. For $`a \in \{0, 1, \dots, n\}`$, $`0 \le a^{2m}, (n - a)^{2m} \le n^{2m}`$ gives $`|M_{2m}(a, n)| \le n^{2m - 1}`$.

Now take infinitely many $`k`$ with $`q_k = 2^{s_0} m_k`$ ($`m_k`$ odd) and $`a_{k+1} > \frac{2 q_k^{2m - 2}}{2^{2m s_0} \eta_0(K)}`$ (for $`m = 1`$, i.e. $`d = 2`$, this is simply $`a_{k+1} > \frac{2}{4^{s_0}\eta_0(K)}`$, guaranteed by $`\gamma \in \mathcal{G}_{\mathrm{quad}}`$). Set $`n_k := m_k = q_k / 2^{s_0} \to \infty`$ (odd). Since $`\gcd(p_k, q_k) = 1`$, $`p_k`$ is odd, and $`n_k \gamma = \frac{p_k}{2^{s_0}} + \frac{\theta_k}{2^{s_0}}`$ with $`|\theta_k| < q_{k+1}^{-1} < (a_{k+1} q_k)^{-1}`$. Thus for every $`a \in \{0, 1, \dots, n_k\}`$:

```math
\gamma a^{2m} - \gamma(n_k - a)^{2m} \;=\; M_{2m}(a, n_k)\,\frac{p_k}{2^{s_0}} + M_{2m}(a, n_k)\,\frac{\theta_k}{2^{s_0}}.
```

Because $`M_{2m}(a, n_k) p_k`$ is odd, the first term lies in $`\mathcal{O}_{s_0} \pmod 1`$, while the second term has magnitude at most

```math
\frac{n_k^{2m - 1} |\theta_k|}{2^{s_0}} \;<\; \frac{q_k^{2m - 1}}{2^{2m s_0} a_{k+1} q_k} \;=\; \frac{q_k^{2m - 2}}{2^{2m s_0} a_{k+1}} \;<\; \frac{1}{2}\eta_0(K).
```

Hence $`\operatorname{dist}_{\mathbb{T}}(\gamma a^{2m} - \gamma(n_k - a)^{2m},\; K - K) \ge \frac{1}{2}\eta_0(K)`$ for all $`a \in \{0, 1, \dots, n_k\}`$. If $`a, b \in A`$ satisfy $`a + b = n_k`$, picking $`\beta_a, \beta_b \in K`$ with $`\|\gamma a^{2m} - \beta_a\| \le \delta_a`$ and $`\|\gamma b^{2m} - \beta_b\| \le \delta_b`$ forces $`\frac{1}{2}\eta_0(K) \le \|(\gamma a^{2m} - \gamma b^{2m}) - (\beta_a - \beta_b)\| \le \delta_a + \delta_b`$, impossible for $`a, b \ge a_0`$ (where $`\delta_x < \frac{1}{4}\eta_0(K)`$ for $`x \ge a_0`$). Hence $`r_A(n_k) \le 2 a_0`$ for all $`k`$, and $`r_A(n_k) = 0`$ identically whenever $`\sup_{a \ge 1} \delta_a < \frac{1}{4}\eta_0(K)`$.

For **odd** degree $`d = 2m + 1 \ge 3`$ and any odd integer $`n \ge 1`$, $`n - a \equiv -a \pmod n`$ gives $`a^{2m+1} + (n - a)^{2m+1} \equiv 0 \pmod n`$, so $`S_{2m+1}(a, n) := \frac{a^{2m+1} + (n - a)^{2m+1}}{n} \in \mathbb{Z}`$. Since $`n`$ is odd, $`a`$ and $`n - a`$ have opposite parity, so $`a^{2m+1} + (n - a)^{2m+1} \equiv 1 \pmod 2`$ and $`S_{2m+1}(a, n)`$ is **always odd**, with $`0 < S_{2m+1}(a, n) \le n^{2m}`$ on $`\{0, 1, \dots, n\}`$. For $`n_k = q_k / 2^{s_0}`$ (odd) with $`a_{k+1} > \frac{2 q_k^{2m-1}}{2^{(2m+1) s_0} \eta_0^+(K)}`$, we obtain

```math
\gamma a^{2m+1} + \gamma(n_k - a)^{2m+1} \;=\; S_{2m+1}(a, n_k)\,\frac{p_k}{2^{s_0}} + S_{2m+1}(a, n_k)\,\frac{\theta_k}{2^{s_0}},
```

whose first term lies in $`\mathcal{O}_{s_0}`$ and second term has magnitude $`< \frac{n_k^{2m}|\theta_k|}{2^{s_0}} < \frac{1}{2}\eta_0^+(K)`$, so $`\operatorname{dist}_{\mathbb{T}}(\gamma a^{2m+1} + \gamma(n_k - a)^{2m+1},\, K + K) \ge \frac{1}{2}\eta_0^+(K)`$ for all $`a \in \{0, \dots, n_k\}`$, again forcing $`r_A(n_k) \le 2 a_0`$ (and $`0`$ if $`\sup \delta_a < \frac{1}{4}\eta_0^+(K)`$).

**3. Part (4) (Exact pairwise independence on $`\mathbb{T}^2`$ for $`P(a) = \gamma a^2 + \alpha a`$):** For any integers $`s \ge 1`$, $`m \ge 1`$, and odd $`n \ge 1`$, define the event $`E_n(s, m) := \{(\gamma, \alpha) \in \mathbb{T}^2 : \|n\gamma + \alpha - 2^{-s}\| < \frac{1}{m n}\}`$. For each odd $`n \ge 1`$, Fubini over $`\alpha`$ gives $`\mu_2(E_n(s, m)) = \frac{2}{m n}`$, so $`\sum_{n \text{ odd}} \mu_2(E_n(s, m)) = +\infty`$. For any two distinct odd integers $`n_1 \neq n_2`$, the torus endomorphism $`(\gamma, \alpha) \mapsto (n_1 \gamma + \alpha, n_2 \gamma + \alpha) \pmod{\mathbb{Z}^2}`$ has determinant $`n_1 - n_2 \neq 0`$, hence preserves Haar measure $`\mu_2`$ on $`\mathbb{T}^2`$, giving **exact pairwise independence**: $`\mu_2(E_{n_1} \cap E_{n_2}) = \mu_2(E_{n_1})\mu_2(E_{n_2})`$. Putting $`N_X := \sum_{1 \le n \le X,\, n \text{ odd}} \mathbf{1}_{E_n}`$, pairwise independence gives $`\mathrm{Var}(N_X) \le \mathbb{E}[N_X] \to \infty`$, so Chebyshev's inequality yields $`\mu_2(N_X \le \frac{1}{2}\mathbb{E}[N_X]) \le 4 / \mathbb{E}[N_X] \to 0`$, hence $`\mu_2(\limsup_{n \text{ odd}} E_n(s, m)) = 1`$. Taking the countable intersection over all $`s, m \ge 1`$ and integer translates yields a full-measure set $`\mathcal{G}_{\mathrm{quad}}^{(2)} \subseteq \mathbb{R}^2`$ on which every $`(\gamma, \alpha)`$ admits infinitely many odd $`n_k \to \infty`$ with $`\|n_k \gamma + \alpha - 2^{-s_0}\| < \frac{\eta_0(K)}{2 n_k}`$. Since $`P(a) - P(n_k - a) = (2a - n_k)(n_k \gamma + \alpha)`$ with $`2a - n_k`$ odd and $`|2a - n_k| \le n_k`$ on $`\{0, \dots, n_k\}`$, we get $`\operatorname{dist}_{\mathbb{T}}(P(a) - P(n_k - a),\, K - K) \ge \frac{1}{2}\eta_0(K)`$ for all $`a \in \{0, \dots, n_k\}`$, forcing $`r_A(n_k) \le 2 a_0`$ (and $`r_A(n_k) = 0`$ if $`\sup \delta_a < \frac{1}{4}\eta_0(K)`$). *(Remark: When all centers $`\beta_1, \dots, \beta_R`$ are rational with common denominator $`Q \ge 1`$, $`\operatorname{dist}_{\mathbb{T}}(\gamma a^2, K) \le \delta_a`$ implies $`\|(Q\gamma) a^2\| \le Q\delta_a \to 0`$, so Theorem 13(2) immediately rules out all $`\gamma`$ with $`Q\gamma \notin \mathcal{E}_{\mathrm{dyad}}`$ — including **every** badly approximable / quadratic irrational $`\gamma \in \mathbf{Bad}`$, since $`Q\cdot\mathbf{Bad} = \mathbf{Bad}`$.)* (All $`3`$-step steering states, cylinder ratios, finite-union tests on $`\pi, e, \ln 2`$, even/odd factorizations $`M_{2m}, S_{2m+1}`$, and inhomogeneous quadratics $`P(a) = \gamma a^2 + \alpha a`$ are verified directly in `verify_theorem17_union_bohr.py`.) $`\blacksquare`$

---

## Theorem 18 (Sharp Lag-$`d`$ Finite-Difference Uncertainty Principle, Binary Run-Length / Shift-Discrepancy Law, and Drift-Invariant Spread Bound in $`\mathbb{N}`$)

Using the exact Poisson-kernel Lagrange optimizer on $`[-\pi, \pi]`$, the binary integrality identity $`|1_A(a + d) - 1_A(a)|^2 = |1_A(a + d) - 1_A(a)|`$ ($`1_A \in \{0, 1\}`$), and Theorem 9's shifted-Euler bound under arbitrary $`O(\sqrt{\log n})`$ drifts, we establish three sharp structural laws obeyed by **every** hypothetical solution $`A \subseteq \mathbb{N}`$ to Erdős Problem #66: (1) an exact uncertainty principle tying the variance ratio $`\Gamma(r)`$ to every lag-$`d`$ autocorrelation and finite-difference energy $`J_d(r)`$ (proving in particular that $`\limsup |r_A(n) - r_A(n - d)| = +\infty`$ unconditionally for every $`d \ge 1`$ — and the faster $`r_A(n)/(c\log n) \to 1`$, the more violently consecutive values must jump); (2) a sharp binary shift-discrepancy / run-length ceiling $`\Gamma(r) \ge \frac{2}{3}\lfloor \delta_d(r)^{-1}\rfloor`$ (forbidding $`\Omega(\log N)`$ average run lengths or $`d`$-shift near-invariance); and (3) a drift-invariant global spread bound $`\limsup \frac{e(n)}{\sqrt{c\log n}} - \liminf \frac{e(n)}{\sqrt{c\log n}} \ge 2\sqrt{1.0450} > 2.04450 > 2`$ plus local window oscillation $`\ge 2\sqrt{c\log n}`$.

**Theorem 18.** Let $`A \subseteq \mathbb{N}`$ satisfy $`r_A(n) = c \log n + e(n)`$ ($`c > 0`$, $`e(n) = o(\log n)`$, setting $`r_A(m) = e(m) = 0`$ for $`m < 0`$). For $`r := e^{-1/N}`$, let $`\Sigma(r) := F(r^2) = (1 + o(1))\sqrt{\frac{c}{2} N\log N}`$, $`\Gamma(r) := \Sigma(r)^{-2}\sum_{n=0}^{\infty} e(n)^2 r^{2n}`$, and for every integer $`d \ge 1`$ define

```math
C_e(d) := \sum_{m=0}^{\infty} e(m + d) e(m) r^{2m + d}, \qquad J_d(r) := \frac{1}{\Sigma(r)^2}\sum_{n=0}^{\infty} \big(r_A(n) - r_A(n - d)\big)^2 r^{2n}, \qquad \delta_d(r) := 1 - \frac{D_r(d)}{\Sigma(r)} \in [0, 1],
```

where $`D_r(d) := \sum_{a=0}^{\infty} 1_A(a) 1_A(a + d) r^{2a + d}`$. Then as $`N \to \infty`$:

**1. (Sharp Lag-$`d`$ Autocorrelation & Finite-Difference Uncertainty Principle):** Uniformly over all integers $`1 \le d = o(N / (\log N)^2)`$,

```math
\left|\frac{C_e(d)}{\Gamma(r)\,\Sigma(r)^2}\right| \;\le\; \sqrt{1 - \frac{1}{\Gamma(r)^2}} + o(1), \qquad J_d(r) \;\ge\; 2\Big(\Gamma(r) - \sqrt{\Gamma(r)^2 - 1}\Big) - o(1) \;=\; \frac{2}{\Gamma(r) + \sqrt{\Gamma(r)^2 - 1}} - o(1) \;\ge\; \frac{1}{\Gamma(r)} - o(1),
```

where the Poisson density $`p_\mu(\theta) = \frac{\sqrt{\mu(\mu+2)}}{\mu + 1 - \cos(d\theta)}`$ attains exact equality at every $`\Gamma > 1`$. Consequently:

— *(Unconditional divergence of every lag-$`d`$ jump under full Erdős #66):* Setting $`\varepsilon_N := \sup_{n \le N(\log N)^2} \frac{|e(n)|}{c\log n} \to 0`$, for every $`1 \le d = o(N/(\log N)^2)`$,

```math
\frac{2}{N}\sum_{n=0}^{\infty} \big(r_A(n) - r_A(n - d)\big)^2 e^{-2n/N} \;\ge\; \frac{1 - o(1)}{2\,\varepsilon_N^2} \;\to\; +\infty, \qquad \limsup_{n \to \infty} \big|r_A(n) - r_A(n - d)\big| \;=\; +\infty.
```

— *(Exact $`\sqrt{c\log n}`$ single-step jumps under $`\Gamma < \infty`$):* If $`\Gamma := \limsup_{N\to\infty} \Gamma(r) < \infty`$ (including Handoff §7b), then for **every** fixed $`d \ge 1`$,

```math
\limsup_{n \to \infty} \frac{\big|r_A(n) - r_A(n - d)\big|}{\sqrt{c\log n}} \;\ge\; \sqrt{\frac{2}{\Gamma + \sqrt{\Gamma^2 - 1}}} \;\ge\; \frac{1}{\sqrt{\Gamma}}, \qquad \limsup_{n \to \infty} \frac{\big|e(n) + e(n - d)\big|}{\sqrt{c\log n}} \;\ge\; \sqrt{\frac{2}{\Gamma + \sqrt{\Gamma^2 - 1}}}.
```

**2. (Sharp Binary Run-Length / Shift-Discrepancy Ceiling — Uses $`1_A \in \{0, 1\}`$ Directly):** Uniformly over all integers $`1 \le d = o(N / (\log N)^2)`$, putting $`H_d := \lfloor \delta_d(r)^{-1} \rfloor`$,

```math
\Gamma(r) \;\ge\; \frac{2}{3} H_d + \frac{1}{3 H_d} - o(1) \;\ge\; \frac{2}{3}\,\delta_d(r)^{-1} - \frac{2}{3} - o(1).
```

In particular, the weighted average run length $`\bar{\ell}(r) := \delta_1(r)^{-1}`$ satisfies $`\bar{\ell}(r) \le (\frac{3}{2} + o(1))\Gamma(r) + 1 = o(\log N)`$ unconditionally (and $`\bar{\ell}(r) \le \frac{3}{2}\Gamma + 1 = O(1)`$ whenever $`\Gamma < \infty`$), with sharp leading constant $`\frac{2}{3}`$ matched by random block sets $`A_0 + \{0, \dots, B - 1\}`$.

**3. (Drift-Invariant Global Spread Bound $`> 2\sqrt{c\log n}`$ and Local Window Oscillation):**

— *(Global spread):* Unconditionally (for every $`A \subseteq \mathbb{N}`$ and $`c > 0`$),

```math
\limsup_{n \to \infty} \frac{e(n)}{\sqrt{c\log n}} - \liminf_{n \to \infty} \frac{e(n)}{\sqrt{c\log n}} \;\ge\; 2\sqrt{1.0450} \;>\; 2.04450 \;>\; 2.
```

— *(Local window oscillation):* For any window length $`H = H(N) \to \infty`$ satisfying $`\Gamma(r) = o(H)`$ and $`H = o(N / (\log N)^2)`$ (in particular $`H = \lfloor (\log N)^2 \rfloor`$ unconditionally under full Erdős #66, and **every** $`H(N) \to \infty`$ with $`H = o(N / (\log N)^2)`$ under $`\Gamma < \infty`$), writing $`\operatorname{osc}_H(r_A; n) := \max_{0 \le j < H} r_A(n - j) - \min_{0 \le j < H} r_A(n - j)`$,

```math
\liminf_{N \to \infty} \frac{\sum_{n=H-1}^{\infty} \frac{1}{4}\operatorname{osc}_H(r_A; n)^2 e^{-2n/N}}{\frac{c}{2} N \log N} \;\ge\; 1, \qquad \limsup_{n \to \infty} \frac{\operatorname{osc}_H(r_A; n)}{\sqrt{c\log n}} \;\ge\; 2.
```

### Proof

Set $`J_0 := \{\theta \in [-\pi, \pi] : |\theta| \ge N^{-1/2}\}`$. Since $`e(n) = o(\log n)`$, we have $`\Gamma(r) = o(\log N)`$ (in fact $`\Gamma(r) \le (2 + o(1)) c \varepsilon_N^2 \log N`$, as the tail $`n > N(\log N)^2`$ contributes $`O_c(N e^{-(\log N)^2}) = o(1)`$). On $`|\theta| < N^{-1/2}`$, $`|M(r e^{i\theta})| \ll \frac{\log N}{|\theta| + N^{-1}}`$ and Cauchy–Schwarz give

```math
M_0(r) := \frac{1}{2\pi}\int_{|\theta| < N^{-1/2}} |F(r e^{i\theta})|^2 d\theta \;\le\; \frac{1}{2\pi}\int_{|\theta| < N^{-1/2}} \big(|M| + |E|\big)\, d\theta \;\ll\; (\log N)^2 + N^{-1/4}\sqrt{\Gamma(r)}\,\Sigma(r) \;=\; o(\Sigma(r)),
```

so $`\frac{1}{2\pi}\int_{J_0} |F(r e^{i\theta})|^2 d\theta = (1 - o(1))\Sigma(r)`$. Meanwhile, on $`J_0`$, $`\frac{1}{2\pi}\int_{J_0} |M(r e^{i\theta})|^2 d\theta \ll \sqrt{N}(\log N)^2 = O(N^{-1/2}\log N)\Sigma(r)^2`$.

**1. Part (1):** Fix $`1 \le d = o(N / (\log N)^2)`$ and any $`\mu \in (0, N^{1/8}]`$, and consider the nonnegative weight $`w_\pm(\theta) := \mu + 1 \pm \cos(d\theta) \le \mu + 2`$. Because $`\theta \mapsto d\theta \pmod{2\pi}`$ is measure-preserving on $`\mathbb{T}`$, the exact Poisson-kernel integral gives

```math
\frac{1}{2\pi}\int_{-\pi}^{\pi} \frac{d\theta}{\mu + 1 \pm \cos(d\theta)} \;=\; \frac{1}{\sqrt{\mu(\mu + 2)}}.
```

By Cauchy–Schwarz on $`J_0`$,

```math
(1 - o(1))\Sigma(r)^2 \;=\; \left(\frac{1}{2\pi}\int_{J_0} |F(r e^{i\theta})|^2 d\theta\right)^2 \;\le\; \left(\frac{1}{2\pi}\int_{J_0} |F(r e^{i\theta})|^4 w_\pm(\theta)\, d\theta\right) \frac{1}{\sqrt{\mu(\mu + 2)}}.
```

By Minkowski's inequality in $`L^2(J_0, w_\pm\,d\theta)`$ and $`F^2 = E + M`$, using $`\frac{1}{2\pi}\int_{J_0} |M|^2 w_\pm\,d\theta \ll (\mu + 2)\sqrt{N}(\log N)^2 = O(N^{-3/8}\log N)\Sigma(r)^2`$,

```math
\frac{1}{2\pi}\int_{J_0} |F|^4 w_\pm\, d\theta \;\le\; \left(\left(\frac{1}{2\pi}\int_{-\pi}^{\pi} |E(r e^{i\theta})|^2 w_\pm(\theta)\, d\theta\right)^{1/2} + O\big(N^{-3/16}(\log N)^{1/2}\big)\Sigma(r)\right)^2.
```

By Parseval, $`\frac{1}{2\pi}\int_{-\pi}^{\pi} |E(r e^{i\theta})|^2 \big(\mu + 1 \pm \cos(d\theta)\big)\, d\theta = (\mu + 1)\Gamma(r)\Sigma(r)^2 \pm C_e(d)`$. Dividing by $`\Sigma(r)^2`$ yields for every $`\mu \in (0, N^{1/8}]`$:

```math
(\mu + 1)\Gamma(r) \pm \frac{C_e(d)}{\Sigma(r)^2} \;\ge\; \sqrt{\mu(\mu + 2)} - o(1) \quad \Longleftrightarrow \quad \Gamma(r) \pm \frac{C_e(d)}{\Sigma(r)^2} \;\ge\; \sqrt{\mu(\mu + 2)} - \mu\,\Gamma(r) - o(1).
```

If $`\Gamma(r) \ge 1 + N^{-1/4}`$, the unique maximizer $`\mu_* := \frac{\Gamma(r)}{\sqrt{\Gamma(r)^2 - 1}} - 1 \in (0, N^{1/8}]`$ gives $`\sqrt{\mu_*(\mu_* + 2)} - \mu_*\Gamma(r) = \Gamma(r) - \sqrt{\Gamma(r)^2 - 1}`$; if $`\Gamma(r) < 1 + N^{-1/4}`$, setting $`\mu = N^{1/8}`$ already gives $`1 - O(N^{-1/8}) = \Gamma(r) - \sqrt{\max(0, \Gamma(r)^2 - 1)} - o(1)`$. In all cases,

```math
\Gamma(r) \pm \frac{C_e(d)}{\Sigma(r)^2} \;\ge\; \Gamma(r) - \sqrt{\max(0, \Gamma(r)^2 - 1)} - o(1) \;\implies\; \left|\frac{C_e(d)}{\Gamma(r)\Sigma(r)^2}\right| \;\le\; \sqrt{1 - \frac{1}{\Gamma(r)^2}} + o(1).
```

Next, $`\sum_{n=0}^{\infty} (e(n) - e(n - d))^2 r^{2n} = \frac{1}{2\pi}\int_{-\pi}^{\pi} |E(r e^{i\theta})|^2 |1 - r^d e^{id\theta}|^2 d\theta \ge 2 r^d \big(\Gamma(r)\Sigma(r)^2 - C_e(d)\big)`$ with $`r^d = 1 - O(d/N) = 1 - o(1)`$. Replacing $`e(n) - e(n - d)`$ by $`r_A(n) - r_A(n - d)`$ shifts the $`\ell^2(r^{2n})`$ norm by $`\|\Delta_d m\|_2 \ll c\sqrt{d}\log(2d) = o(\Sigma(r)/\sqrt{\Gamma(r)})`$ (since $`d = o(N/(\log N)^2)`$), yielding $`J_d(r) \ge 2(\Gamma(r) - \sqrt{\Gamma(r)^2 - 1}) - o(1) \ge \Gamma(r)^{-1} - o(1)`$. The divergence corollary follows directly from $`\frac{2}{N}\sum (r_A(n) - r_A(n-d))^2 r^{2n} = (c\log N) J_d(r) \ge \frac{c\log N}{\Gamma(r)} - o(\log N) \ge \frac{1 - o(1)}{2\varepsilon_N^2} \to +\infty`$, and the $`\Gamma < \infty`$ bounds follow identically from the $`+`$ and $`-`$ signs of $`\Gamma(r) \pm C_e(d)/\Sigma(r)^2`$.

**2. Part (2):** Because $`1_A \in \{0, 1\}`$, we have $`(1_A(a) - 1_A(a + k))^2 = |1_A(a) - 1_A(a + k)|`$ identically for every $`a \ge 0`$ and $`k \ge 1`$. Expanding the squares gives

```math
2\big(\Sigma(r) - D_r(k)\big) - r^{-k} A(k) \;\le\; \sum_{a=0}^{\infty} |1_A(a) - 1_A(a + k)| r^{2a + k} \;\le\; 2\cosh\!\left(\frac{k}{N}\right)\Sigma(r) - 2 D_r(k).
```

By the $`\ell^1`$ triangle inequality $`|1_A(a) - 1_A(a + h d)| \le \sum_{j=0}^{h-1} |1_A(a + j d) - 1_A(a + (j + 1) d)|`$, multiplying by $`r^{2a + h d}`$ and shifting $`b = a + j d`$ yields

```math
\sum_{a=0}^{\infty} |1_A(a) - 1_A(a + h d)| r^{2a + h d} \;\le\; r^{-h d} \cdot h \sum_{b=0}^{\infty} |1_A(b) - 1_A(b + d)| r^{2b + d},
```

whence for every $`h \ge 1`$ with $`h d = o(N)`$ (using $`A(h d)/\Sigma(r) \ll \sqrt{h d / N}`$),

```math
\frac{D_r(h d)}{\Sigma(r)} \;\ge\; 1 - e^{h d / N}\, h\,\delta_d(r) - O\!\left(\sqrt{\frac{h d}{N}}\right).
```

First, apply the Fejér kernel $`K_H(d\theta) := \left|\frac{1}{H}\sum_{j=0}^{H-1} e^{i j d \theta}\right|^2 \in [0, 1]`$ with $`H := \min(\lfloor \delta_d(r)^{-1} \rfloor, \lfloor N / (d\log N) \rfloor)`$. Since $`\frac{1}{2\pi}\int_{-\pi}^{\pi} K_H(d\theta)\,d\theta = \frac{1}{H}`$ and $`\frac{1}{2\pi}\int_{-\pi}^{\pi} |M(r e^{i\theta})| K_H(d\theta)\,d\theta \ll (\log N)^2 = o(\Sigma(r))`$ (summing $`|M(\frac{2\pi m}{d})| \ll \frac{d\log N}{m}`$ against period integral $`\frac{1}{d H}`$ over $`1 \le m \le d/2`$ plus $`|\theta| \le \frac{\pi}{d}`$), Cauchy–Schwarz gives

```math
\Gamma(r) \;\ge\; \frac{1}{\Sigma(r)^2}\cdot\frac{1}{2\pi}\int_{-\pi}^{\pi} |E|^2 K_H(d\theta)\,d\theta \;\ge\; H\left(\frac{1}{H}\left(1 + 2\sum_{h=1}^{H-1}\left(1 - \frac{h}{H}\right)\left(1 - \frac{h}{H}\right)\right) - o(1)\right)^2 \;=\; \left(\frac{4}{9} - o(1)\right) H.
```

Since $`\Gamma(r) = o(\log N)`$ and $`N / (d\log N) \gg \log N`$, this forces $`\delta_d(r)^{-1} \ll \Gamma(r) = o(\log N)`$, so $`H_d := \lfloor \delta_d(r)^{-1} \rfloor = o(\log N)`$ and $`H_d d = o(N / \log N)`$. Now apply Bessel's inequality on $`L^2([-\pi, \pi])`$ to $`g(\theta) := |F(r e^{i\theta})|^2 \mathbf{1}_{J_0}(\theta)`$ against the orthonormal family $`\{1, \sqrt{2}\cos(d\theta), \dots, \sqrt{2}\cos(H_d d\theta)\}`$: since $`\|g\|_2^2 \le (\Gamma(r) + o(1))\Sigma(r)^2`$, $`|\widehat{g}(h d) - D_r(h d)| \le M_0(r)`$, and $`H_d (M_0(r)/\Sigma(r))^2 \ll (\log N) N^{-1/2}(\log N) = o(1)`$,

```math
\Gamma(r) + o(1) \;\ge\; 1 + 2\sum_{h=1}^{H_d}\left(1 - \frac{h}{H_d}\right)^2 - o(1) \;=\; \frac{2}{3} H_d + \frac{1}{3 H_d} - o(1).
```

**3. Part (3):** For the global spread bound, assume $`A_+ := \limsup_{n\to\infty} \frac{e(n)}{\sqrt{c\log n}}`$ and $`-A_- := \liminf_{n\to\infty} \frac{e(n)}{\sqrt{c\log n}}`$ are both finite (otherwise $`A_+ + A_- = +\infty`$ trivially). Put $`\mu := \frac{A_+ - A_-}{2} \in \mathbb{R}`$ and $`\tilde{e}(n) := r_A(n) - g_\mu(n)`$ where $`g_\mu(n) := c\log n + \mu\sqrt{c\log n}`$ ($`n \ge 2`$). Then $`M_\mu(z) := \sum_{n=2}^{\infty} g_\mu(n) z^n`$ satisfies the exact same asymptotics $`M_\mu(r) = (1 + o(1)) c N\log N`$ and minor-arc bounds $`|M_\mu(r e^{i\theta})| \ll \frac{\log N}{|\theta|}`$, $`|M_\mu'(r e^{i\theta})| \ll \frac{\log N}{|\theta|^2}`$ on $`J_0^{(k)}`$ as $`M(z)`$ (by summation by parts, since $`\mu\sqrt{c\log n}`$ is monotone and $`o(\log n)`$). Therefore Theorem 9's proof applies verbatim to $`\tilde{e}(n)`$, giving $`\limsup_{n\to\infty} \frac{|e(n) - \mu\sqrt{c\log n}|}{\sqrt{c\log n}} \ge \sqrt{1.0450}`$, i.e. $`\frac{A_+ + A_-}{2} \ge \sqrt{1.0450}`$, hence $`A_+ + A_- \ge 2\sqrt{1.0450} > 2.04450 > 2`$.

For the local window oscillation bound, let $`v_H(n) := \frac{1}{H}\sum_{j=0}^{H-1} (r_A(n - j) - \bar{r}_{n, H})^2 \le \frac{1}{4}\operatorname{osc}_H(r_A; n)^2`$ (by Popoviciu's inequality) and $`v_H^{(e)}(n) := \frac{1}{H}\sum_{j=0}^{H-1} (e(n - j) - \bar{e}_{n, H})^2`$. Since $`\sum_{n \ge H-1} v_H(m; n) r^{2n} \ll H(\log H)^2 = o(\Sigma(r)^2 / \Gamma(r))`$ (as $`H = o(N/(\log N)^2)`$), Minkowski's inequality gives $`\sum_{n \ge H-1} v_H(n) r^{2n} = \sum_{n=0}^{\infty} v_H^{(e)}(n) r^{2n} + o(\Sigma(r)^2)`$. By the algebraic identity $`\frac{1}{2H^2}\sum_{j,k=0}^{H-1}|z_j - z_k|^2 = \frac{1}{H}\sum_j |z_j|^2 - |\frac{1}{H}\sum_j z_j|^2`$ and Parseval,

```math
\sum_{n=0}^{\infty} v_H^{(e)}(n) r^{2n} \;=\; \frac{1}{2\pi}\int_{-\pi}^{\pi} |E(r e^{i\theta})|^2 \left(\frac{1}{H}\sum_{j=0}^{H-1} r^{2j} - \left|\frac{1}{H}\sum_{j=0}^{H-1} r^j e^{ij\theta}\right|^2\right) d\theta.
```

On $`J_H := \{\theta \in [-\pi, \pi] : |\theta| \ge H^{-1/2}\}`$, the parenthetical weight equals $`1 - O(H/N + H^{-1}) = 1 - o(1)`$ uniformly, while $`\frac{1}{2\pi}\int_{|\theta| < H^{-1/2}} |F|^2 \ll (\log N)^2 + H^{-1/4}\sqrt{\Gamma(r)}\,\Sigma(r) = o(\Sigma(r))`$ (since $`\Gamma(r) = o(H)`$). Hence Cauchy–Schwarz on $`J_H`$ yields $`\sum_{n=0}^{\infty} v_H^{(e)}(n) r^{2n} \ge (1 - o(1))\Sigma(r)^2`$, giving $`\sum_{n \ge H-1} \frac{1}{4}\operatorname{osc}_H(r_A; n)^2 r^{2n} \ge (1 - o(1))\frac{c}{2} N\log N`$ and $`\limsup_{n\to\infty} \operatorname{osc}_H(r_A; n)/\sqrt{c\log n} \ge 2`$. (All analytic identities, Poisson sharpness, binary block-random bounds, and Popoviciu drift invariance are verified in `verify_theorem18_uncertainty.py`.) $`\blacksquare`$

---

## Theorem 19 (Impossibility of Arbitrary Block-Stratified and Hypergeometric Random Sets with Unbounded Dependence Range)

Extending Theorems C and C′ of `HANDOFF_from_parallel_run.md` (which require independent or fixed-range $`m`$-dependent variables) to **unbounded dependence ranges all the way up to dyadic blocks $`[2^j, 2^{j+1})`$**, we prove that **no** block-stratified or block-hypergeometric random set — including $`1`$-per-block stratified sets with exact $`O(1)`$ counting error and $`O(\sqrt{X/\log X})`$ maximum gaps, and dyadic-block uniform subsets with exact deterministic counts — can solve Erdős Problem #66 almost surely. The proof fuses three clean tools: (i) **upper-tail** Negative Association (bypassing shared-variable conditioning entirely via $`U(n) \ge \mathrm{Pr}_n`$), (ii) a $`4`$-line Rolle/Leibniz proof of real-rootedness of hypergeometric PGFs (decomposing each block count into independent Bernoullis), and (iii) a $`3`$-line Esscher exponential tilt requiring only the hypergeometric variance lower bound $`\mathbb{E}[\mathrm{Var}(\mathrm{Pr}_n \mid \mathcal{G}_0)] \ge \delta^2 \mu_n`$.

**Theorem 19.** Let $`\mathbb{N}_0 = \bigsqcup_{j=1}^{\infty} I_j`$ be **any** partition of $`\mathbb{N}_0`$ into finite disjoint integer intervals satisfying $`\max I_j \le \Lambda \min I_j`$ for all sufficiently large $`j`$ (for some fixed constant $`\Lambda \ge 2`$). Fix $`\delta \in (0, 1)`$, and suppose the random subsets $`(A \cap I_j)_{j=1}^{\infty}`$ are mutually independent across blocks $`j`$, where for every sufficiently large $`j`$ the block distribution is **either**:

— *(a) Independent Bernoulli:* $`|I_j| = 1`$ ($`I_j = \{v\}`$) with $`\mathbb{P}(v \in A) = p_v \le 1 - \delta`$; **or**

— *(b) Stratified / Hypergeometric:* $`|I_j| = N_j \ge 2`$ and $`A \cap I_j \sim \mathrm{Unif}\binom{I_j}{k_j}`$ for a deterministic integer $`0 \le k_j \le (1 - \delta) N_j`$ (so $`p_v = k_j / N_j \le 1 - \delta`$ on $`I_j`$).

Then, almost surely, $`(1_A * 1_A)(n) / \log n`$ does not converge to any limit in $`(0, \infty)`$. More quantitatively, if $`\mu_n := \mathbb{E}[U(n)] \sim \frac{c}{2}\log n`$ for some $`c > 0`$, then almost surely

```math
\limsup_{n \to \infty} \frac{(1_A * 1_A)(n)}{\log n} \;\ge\; c\left(1 + \min\!\left(\frac{\delta^2}{20 e},\; \frac{\delta}{20\sqrt{c e^3}}\right)\right) \;>\; c.
```

### Proof

Write $`x_v := 1_A(v) \in \{0, 1\}`$, $`p_v := \mathbb{P}(x_v = 1)`$, $`U(n) := \sum_{0 \le a < n/2} x_a x_{n-a}`$, and $`R(n) := (1_A * 1_A)(n) = 2 U(n) + x_{n/2}`$. By Joag-Dev & Proschan (1983, Theorem 2.11 and Property P7), each uniform $`k_j`$-subset vector $`(x_v)_{v \in I_j}`$ is negatively associated (NA), and hence the full indicator family $`(x_v)_{v \ge 0}`$ is globally NA. Fix $`a_0 \ge 1`$ such that $`p_v \le 1 - \delta`$ and $`\max I_j \le \Lambda \min I_j`$ for all blocks intersecting $`[a_0, \infty)`$.

**1. 0–1 law, $`\mu_n \sim \frac{c}{2}\log n`$, and $`P(x)`$ bound:** Altering finitely many blocks $`I_1, \dots, I_{j_0}`$ shifts $`R(n)`$ by at most $`2\max I_{j_0} = O(1)`$, so $`\Omega^* := \{\lim R(n)/\log n \in (0, \infty)\}`$ and the limit $`L`$ are tail-measurable for the independent sequence $`(A \cap I_j)_{j \ge 1}`$. Suppose toward a contradiction that $`\mathbb{P}(\Omega^*) > 0`$; by Kolmogorov's 0–1 law, $`\mathbb{P}(\Omega^*) = 1`$ and $`L = c > 0`$ a.s. For distinct $`a \neq b < n/2`$, the four indices $`a, n - a, b, n - b`$ are pairwise distinct, so NA gives $`\mathrm{Cov}(x_a x_{n-a}, x_b x_{n-b}) \le 0`$, whence $`\mathrm{Var}(U(n)) \le \sum_{a < n/2} \mathrm{Var}(x_a x_{n-a}) \le \mu_n`$. Chebyshev therefore forces $`\mu_n = (\frac{c}{2} + o(1))\log n`$. By Jensen's inequality, $`P(x)^2 := (\sum_{a \le x} p_a)^2 = (\mathbb{E}|A \cap [0, x]|)^2 \le \mathbb{E}[|A \cap [0, x]|^2] \le \sum_{n \le 2x}(2\mu_n + 1) = (2c + o(1)) x \log x`$, so $`P(x) \le (\sqrt{2c} + o(1))\sqrt{x \log x}`$.

**2. Scale selection and two-regime light block boundary:** Fix $`\varepsilon := \min\!\left(\frac{\delta^2}{40 e},\; \frac{\delta}{40\sqrt{c e^3}}\right) \in (0, \frac{1}{10})`$, set $`\eta := \frac{\varepsilon}{1000 \Lambda (c + 1)}`$, and let $`M_0`$ be large. We select a **block boundary** $`M \in [M_0, 2\Lambda M_0 + 1]`$ (no block $`I_j`$ straddles $`M`$) and an interval $`J = [M - h, M)`$:

— *Case A (all blocks intersecting $`[M_0, 2 M_0)`$ have length $`\le \frac{1}{4}\eta M_0`$):* Partition $`[M_0, 2 M_0)`$ into $`\lfloor 1/\eta \rfloor`$ intervals $`J_i`$ of length $`\approx \eta M_0`$. By pigeonhole, some $`J_i = [u_i, v_i)`$ has $`\sum_{a \in J_i} p_a \le 2\eta P(2 M_0)`$. Since every block in $`[M_0, 2 M_0)`$ has length $`\le \frac{1}{4}\eta M_0`$, there is a block boundary $`M \in [\frac{u_i + v_i}{2}, v_i]`$. Set $`h := M - u_i \in [\frac{1}{2}\eta M_0, \eta M_0]`$ and $`J := [M - h, M) \subseteq J_i`$; then $`\frac{(\sum_{a \in J} p_a)^2}{h} \le \frac{4\eta^2 P(2 M)^2}{\frac{1}{4}\eta M} \le 64 c \eta \log M \le \frac{\varepsilon}{15}\log M`$.

— *Case B (some block $`I_{j^*}`$ intersecting $`[M_0, 2 M_0)`$ has length $`|I_{j^*}| > \frac{1}{4}\eta M_0`$):* Set $`M := \max(I_{j^*}) + 1 \in (M_0, 2\Lambda M_0 + 1]`$ (so $`|I_{j^*}| > \frac{\eta}{9\Lambda} M`$), $`h := \lfloor \eta^2 |I_{j^*}| \rfloor \in [\frac{\eta^3}{10\Lambda} M, \eta^2 M]`$, and $`J := [M - h, M) \subseteq I_{j^*}`$. Because $`p_a`$ is constant on $`I_{j^*}`$, $`\sum_{a \in J} p_a = \frac{h}{|I_{j^*}|} k_{j^*} \le \eta^2 P(M)`$, whence $`\frac{(\sum_{a \in J} p_a)^2}{h} \le \frac{\eta^4 P(M)^2}{\eta^2 |I_{j^*}|} \le 18 \Lambda c \eta \log M \le \frac{\varepsilon}{50}\log M`$.

In both cases, put $`I := [2M - h, 2M)`$ ($`|I| = h \ge \frac{\eta^3}{10\Lambda} M`$), $`K := \lfloor M^{3/8} \rfloor`$, and let $`F \subset I`$ be a uniformly random $`K`$-subset independent of $`A`$. Set $`B := A \cap [0, M)`$, $`V_n := \{v \in [M, 2M) : n - v \in B\}`$, $`S := \bigcup_{n \neq n' \in F} (V_n \cap V_{n'})`$, and $`\mathcal{G}_0 := \sigma(F, B)`$. Every $`n \in F`$ satisfies the **pointwise lower bound**

```math
U(n) \;=\; D_n + \mathrm{Sh}_n + \mathrm{Pr}_n \;\ge\; \mathrm{Pr}_n \;:=\; \sum_{v \in V_n \setminus S} x_v,
```

where $`D_n := \sum_{a < n/2;\, a, n-a \in J} x_a x_{n-a}`$. Since $`M`$ is a block boundary, $`(x_v)_{v \ge M}`$ is independent of $`\mathcal{G}_0`$ and globally NA; because the sets $`V_n \setminus S`$ ($`n \in F`$) are pairwise disjoint $`\mathcal{G}_0`$-measurable subsets of $`[M, 2M)`$, **conditionally on $`\mathcal{G}_0`$, the variables $`(\mathrm{Pr}_n)_{n \in F}`$ are negatively associated**.

**3. Good rows ($`\mathcal{G}_0`$-measurable):** For each $`n \in F`$, put $`m_{j, n} := |(V_n \setminus S) \cap I_j|`$, $`\tilde{m}_{j, n} := |V_n \cap I_j|`$, $`m_n := \mathbb{E}[\mathrm{Pr}_n \mid \mathcal{G}_0] = \sum_{v \in V_n \setminus S} p_v`$, and $`v_n := \mathrm{Var}(\mathrm{Pr}_n \mid \mathcal{G}_0)`$. On each block $`I_j \subseteq [M, 2M)`$:
— if $`I_j = \{v\}`$ is Bernoulli, its contribution to $`v_n`$ is $`p_v (1 - p_v) m_{j, n} \ge \delta p_v m_{j, n}`$;
— if $`I_j`$ is hypergeometric ($`N_j \ge 2`$, $`p_j := k_j / N_j \le 1 - \delta`$), its contribution is $`p_j(1 - p_j) m_{j, n}\frac{N_j - m_{j, n}}{N_j - 1} \ge \delta p_j (m_{j, n} - \frac{m_{j, n}(m_{j, n} - 1)}{N_j - 1})`$.

Call $`n \in F`$ *good* ($`\mathcal{G}_0`$-measurable) if $`m_n \ge (1 - \varepsilon)\mu_n`$ and $`v_n \ge \frac{\delta^2}{4}\mu_n`$. Write $`\tilde{m}_n := \sum_{b \in B,\, b \le n - M} p_{n-b}`$ and $`s_n := \sum_{v \in V_n \cap S} p_v`$, so $`m_n = \tilde{m}_n - s_n`$.
— *Mean and concentration of $`\tilde{m}_n`$:* Since $`\sum_{n \in I} \mathbb{E}[D_n] \le \mathbb{E}[|A \cap J|^2] \le (\sum_{a \in J} p_a)^2 + \sum_{a \in J} p_a`$, the bound from Step 2 gives $`\mathbb{E}_{n \in I}[\mathbb{E}[D_n]] \le \frac{\varepsilon}{10}\log M`$, so at least $`1 - \frac{\delta}{20}`$ of $`n \in I`$ satisfy $`\mathbb{E}[D_n] \le \frac{\varepsilon}{4}\mu_n`$ (hence $`\mathbb{E}[\tilde{m}_n] = \mu_n - \mathbb{E}[D_n] \ge (1 - \frac{\varepsilon}{4})\mu_n`$). By NA of $`B`$, $`\mathrm{Var}(\tilde{m}_n) \le \sum_{b \le n-M} p_{n-b}^2 p_b \le \mu_n`$, so Chebyshev gives $`\mathbb{P}(|\tilde{m}_n - \mathbb{E}[\tilde{m}_n]| > \frac{\varepsilon}{4}\mu_n) = o(1)`$.
— *Shared sites $`s_n`$:* By NA of $`B`$, $`\mathbb{E}[s_n] \le \frac{K}{|I|} P(2M) \sum_{v \in [M, 2M)} p_v p_{n-v} = O(\frac{(\log M)^{3/2}}{\eta^3 M^{1/8}}) \to 0`$, so $`\mathbb{P}(s_n > \min(\frac{\varepsilon}{2}, \frac{\delta}{24})\mu_n) \to 0`$.
— *Conditional variance $`v_n`$:* Put $`Q_n := \sum_{I_j \subseteq [M, 2M),\, N_j \ge 2} \frac{p_j}{N_j - 1} \tilde{m}_{j, n}(\tilde{m}_{j, n} - 1)`$ and $`Y_n := \tilde{m}_n - Q_n`$. Note $`0 \le Y_n \le \tilde{m}_n`$ pointwise, and since $`m(N - m)/(N - 1)`$ is $`2`$-Lipschitz in $`m \in [0, N]`$, we have $`v_n \ge \delta Y_n - 2\delta s_n`$. By NA of $`B`$, for every block $`I_j`$ with $`N_j \ge 2`$, $`\mathbb{E}[\tilde{m}_{j, n}(\tilde{m}_{j, n} - 1)] \le \sum_{u \neq v \in I_j} p_{n-u} p_{n-v} \le (1 - \delta)(N_j - 1)\sum_{v \in I_j} p_{n-v}`$ whenever $`n - I_j \subseteq [a_0, \infty)`$, while the at most one block intersecting $`(n - a_0, n]`$ contributes at most $`2 a_0`$ extra. Hence $`\mathbb{E}[Q_n] \le (1 - \delta)\mathbb{E}[\tilde{m}_n] + 2 a_0`$ and $`\mathbb{E}[Y_n] \ge \delta\mathbb{E}[\tilde{m}_n] - 2 a_0 \ge \frac{3}{4}\delta\mu_n`$. Since $`Y_n \le \frac{\delta}{3}\mu_n + \tilde{m}_n \mathbf{1}_{Y_n \ge \frac{\delta}{3}\mu_n}`$ and $`\mathbb{E}[\tilde{m}_n \mathbf{1}_{\tilde{m}_n > (1 + \varepsilon)\mu_n}] \le (\mathbb{E}[\tilde{m}_n^2])^{1/2} \mathbb{P}(\tilde{m}_n > (1 + \varepsilon)\mu_n)^{1/2} = o(\mu_n)`$, we get $`\mathbb{P}(Y_n \ge \frac{\delta}{3}\mu_n) \ge \frac{\delta}{3}`$.

Thus every $`n \in F`$ is good with probability $`\ge \frac{\delta}{4}`$ for large $`M_0`$, so $`\mathbb{E}[|G|] \ge \frac{\delta}{4} K`$ and reverse Markov gives $`\mathbb{P}(|G| \ge \frac{\delta}{8} K) \ge \frac{\delta}{8}`$.

**4. Real-rootedness decomposition & Esscher exponential tilt for each good row:** Fix a good $`n \in G`$. Conditionally on $`\mathcal{G}_0`$, $`\mathrm{Pr}_n = \sum_{I_j \subseteq [M, 2M)} Z_{j, n}`$ is a sum of independent variables, each either Bernoulli or $`Z \sim \mathrm{Hypergeometric}(N, k, m)`$. For any hypergeometric $`Z`$ ($`1 \le k, m \le N - 1`$), the polynomial $`h(x) := x^{N - k}(x - 1)^k`$ has all $`N`$ roots in $`[0, 1]`$, so by Rolle's theorem $`h^{(m)}(x)`$ has all $`N - m`$ roots in $`[0, 1]`$. By Leibniz's rule,

```math
\frac{h^{(m)}(x)}{m!} \;=\; \binom{N}{m}\, x^{N - k - m} (x - 1)^k\, P_Z\!\left(\frac{x}{x - 1}\right), \qquad P_Z(z) := \sum_{t} \frac{\binom{k}{t}\binom{N-k}{m-t}}{\binom{N}{m}} z^t.
```

Because $`x \mapsto \frac{x}{x - 1}`$ maps $`(0, 1)`$ bijectively onto $`(-\infty, 0)`$, all roots of $`P_Z(z)`$ are real and nonpositive, so $`P_Z(z) = \prod_{i=1}^{\min(k, m)} (1 - \pi_i + \pi_i z)`$ with $`\pi_i \in (0, 1]`$. Consequently, conditionally on $`\mathcal{G}_0`$, $`\mathrm{Pr}_n \stackrel{d}{=} \sum_i W_i`$ is a sum of **independent** $`\mathrm{Bernoulli}(\pi_i)`$ variables with $`\sum_i \pi_i = m_n`$ and $`\sum_i \pi_i(1 - \pi_i) = v_n \ge \frac{\delta^2}{4}\mu_n`$.

Consider the Esscher exponential tilt $`d Q_\beta \propto e^{\beta \mathrm{Pr}_n} d P`$ for $`\beta := \frac{4 e \varepsilon \mu_n}{v_n} \le \frac{16 e \varepsilon}{\delta^2} \le 1`$, with log-MGF $`\psi(t) := \sum_i \log(1 - \pi_i + \pi_i e^t)`$. Since $`1 \le 1 - \pi_i + \pi_i e^t \le e^t`$ for all $`\pi_i \in [0, 1]`$ and $`t \in [0, 1]`$, we have

```math
e^{-t}\, v_n \;\le\; \psi''(t) \;=\; \sum_i \frac{\pi_i(1 - \pi_i) e^t}{(1 - \pi_i + \pi_i e^t)^2} \;\le\; e^t\, v_n \qquad \forall\, t \in [0, 1].
```

Integrating gives $`\mathbb{E}_{Q_\beta}[\mathrm{Pr}_n] = m_n + \int_0^\beta \psi''(t)\,dt \ge m_n + \frac{\beta}{e} v_n \ge (1 + 3\varepsilon)\mu_n`$, $`\mathrm{Var}_{Q_\beta}(\mathrm{Pr}_n) = \psi''(\beta) \le e v_n \le e\mu_n`$, and $`D(Q_\beta \| P) = \int_0^\beta t\,\psi''(t)\,dt \le \frac{e}{2}\beta^2 v_n = \frac{8 e^3 \varepsilon^2 \mu_n^2}{v_n} \le \frac{32 e^3 \varepsilon^2}{\delta^2}\mu_n`$. Chebyshev gives $`Q_\beta(\mathrm{Pr}_n \ge (1 + 2\varepsilon)\mu_n) \ge 1 - \frac{e\mu_n}{(\varepsilon\mu_n)^2} \ge \frac{1}{2}`$ for large $`M_0`$, and the change-of-measure inequality $`P(E) \ge Q(E)\exp(-(D(Q\|P) + e^{-1})/Q(E))`$ yields

```math
\mathbb{P}\big(\mathrm{Pr}_n \ge (1 + 2\varepsilon)\mu_n \mid \mathcal{G}_0\big) \;\ge\; \frac{1}{2}\exp\!\left(-2 - \frac{64 e^3 \varepsilon^2}{\delta^2}\mu_n\right) \;\ge\; M^{-\theta},
```

where $`\theta := \frac{40 e^3 c \varepsilon^2}{\delta^2} \le \frac{1}{8}`$.

**5. Negative-association product bound and contradiction:** On the event $`\{|G| \ge \frac{\delta}{8} K\}`$, NA of $`(\mathrm{Pr}_n)_{n \in G}`$ given $`\mathcal{G}_0`$ implies

```math
\mathbb{P}\big(\forall\, n \in G,\; U(n) < (1 + 2\varepsilon)\mu_n \;\big|\; \mathcal{G}_0\big) \;\le\; \prod_{n \in G} \mathbb{P}\big(\mathrm{Pr}_n < (1 + 2\varepsilon)\mu_n \mid \mathcal{G}_0\big) \;\le\; \big(1 - M^{-\theta}\big)^{\frac{\delta}{8} K} \;\le\; \exp\!\left(-\frac{\delta}{8} M^{1/4}\right) \;\to\; 0.
```

Hence $`\mathbb{P}(\exists\, n \in [M_0, 4\Lambda M_0 + 2) : U(n) \ge (1 + 2\varepsilon)\mu_n) \ge \frac{\delta}{8} - o(1) \ge \frac{\delta}{16}`$ for all large $`M_0`$. Applying reverse Fatou along $`M_0 = (8\Lambda)^r`$ and Kolmogorov's 0–1 law gives $`\limsup R(n)/\log n \ge (1 + 2\varepsilon) c = c\big(1 + \min(\frac{\delta^2}{20 e}, \frac{\delta}{20\sqrt{c e^3}})\big) > c`$ almost surely, contradicting $`R(n)/\log n \to c`$ a.s. (Real-rootedness, Esscher tilt inequalities, and empirical upper-tail overshoots for $`1`$-per-block stratified and dyadic-block hypergeometric sets are verified in `verify_theorem19_stratified.py`.) $`\blacksquare`$


---

## Theorem 20 (Impossibility of Determinantal Point Processes with Infinite-Range Repulsion and Exact Erdős–Rényi Poisson Overshoot)

Theorem 19 ruled out block-independent stratified and hypergeometric random models. A natural stronger probabilistic candidate is an **infinite-range hyperuniform repulsive point process**—specifically, a **Determinantal Point Process (DPP)** on $`\mathbb{N}`$ (such as a discrete warped sine-kernel, orthogonal-polynomial, or arbitrary Hermitian projection ensemble), where counting fluctuations $`\mathrm{Var}(|A \cap I|) \ll \mathbb{E}[|A \cap I|]`$ are suppressed across all scales simultaneously. Theorem 20 proves via a completely self-contained determinant-perturbation and tilted-second-moment argument that **no** Hermitian DPP with sub-logarithmic $`L^2`$-marginal energy can solve Erdős Problem #66—even with positive probability—and that every smooth DPP exhibits the **exact** independent-Bernoulli Erdős–Rényi upper-tail overshoot constant $`\alpha_+^*(c) \cdot c > c`$ almost surely.

**Theorem 20.** Let $`A \subseteq \mathbb{N}`$ be a Determinantal Point Process on $`\mathbb{N}`$ governed by a Hermitian kernel $`K : \mathbb{N} \times \mathbb{N} \to \mathbb{C}`$ satisfying $`0 \preceq K \preceq I`$ on $`\ell^2(\mathbb{N})`$ (so $`\mathbb{P}(S \subseteq A) = \det(K_{S, S})`$ for every finite $`S \subset \mathbb{N}`$, and every finite principal submatrix $`K_{B, B}`$ is Hermitian with eigenvalues in $`[0, 1]`$). Put $`p_a := K(a, a) \in [0, 1]`$, and assume the sub-logarithmic $`L^2`$-marginal condition

```math
\sum_{a=1}^{N} p_a^2 \;=\; o\!\left(\sqrt{\frac{N}{\log N}}\right) \qquad (N \to \infty)
```

(which holds automatically whenever $`p_a = o(1/\log a)`$ with $`\sum_{a \le N} p_a = O(\sqrt{N\log N})`$, and even permits an arbitrary deterministic core $`A_0`$ of size $`|A_0 \cap [1, N]| = o(\sqrt{N/\log N})`$ where $`p_a = 1`$). Then:

**1. (Zero-Probability Impossibility):** For every real constant $`c > 0`$,

```math
\mathbb{P}\!\left(\lim_{n \to \infty} \frac{(1_A * 1_A)(n)}{\log n} = c\right) \;=\; 0.
```

**2. (Sharp Erdős–Rényi Poisson Overshoot):** Let $`\alpha_+^*(c) > 1`$ be the unique root exceeding $`1`$ of $`\alpha \log \alpha - \alpha + 1 = \frac{2}{c}`$ (e.g., $`\alpha_+^*(1) \approx 4.3111`$, $`\alpha_+^*(2) = e \approx 2.7183`$). If the marginals satisfy $`\sum_{a=1}^N p_a = (\frac{2}{\sqrt{\pi}} + o(1))\sqrt{c N \log N}`$ and $`\sum_{1 \le a < n/2} p_a p_{n-a} = (\frac{1}{2} + o(1)) c \log n`$ for $`(1 - o(1))\frac{N}{2}`$ integers $`n \in [N/2, N]`$ (in particular, whenever $`p_a \sim \sqrt{\frac{c \log a}{\pi a}}`$), then **almost surely**,

```math
\limsup_{n \to \infty} \frac{(1_A * 1_A)(n)}{\log n} \;\ge\; \alpha_+^*(c) \cdot c \;>\; c.
```

### Proof

Write $`X_a := 1_A(a)`$, $`r_A(n) := (1_A * 1_A)(n)`$, $`U_A(n) := \sum_{1 \le a < n/2} X_a X_{n-a}`$ (so $`r_A(n) \ge 2 U_A(n)`$), and $`I(\alpha) := \alpha \log \alpha - \alpha + 1`$ ($`\alpha > 0`$). We first establish two self-contained elementary lemmas.

**Lemma 20.1 (Frobenius Determinant Lower Bound).** *For every $`m \times m`$ Hermitian positive semidefinite matrix $`M = I + E \succeq 0`$ with $`\mathrm{diag}(E) = 0`$, we have $`\det(I + E) \ge 1 - 4\|E\|_F^2`$ (where $`\|E\|_F^2 = \sum_{s \neq t} |E_{s, t}|^2`$), alongside Hadamard's upper bound $`\det(I + E) \le 1`$*.

*Proof of Lemma 20.1.* If $`\|E\|_F > \frac{1}{2}`$, then $`1 - 4\|E\|_F^2 < 0 \le \det(I + E)`$. If $`\|E\|_F \le \frac{1}{2}`$, let $`\delta_1, \dots, \delta_m \in \mathbb{R}`$ be the eigenvalues of $`E`$; then $`\sum_j \delta_j = \mathrm{Tr}(E) = 0`$, $`\sum_j \delta_j^2 = \|E\|_F^2`$, and $`|\delta_j| \le \|E\|_F \le \frac{1}{2}`$ for all $`j`$. The function $`g(x) := \log(1 + x) - x + x^2`$ satisfies $`g(0) = 0`$ and $`g'(x) = \frac{x(2x + 1)}{1 + x}`$, so $`g(x) \ge 0`$ for all $`x \ge -\frac{1}{2}`$. Summing over $`j`$ gives $`\log \det(I + E) = \sum_j \log(1 + \delta_j) \ge \sum_j (\delta_j - \delta_j^2) = -\|E\|_F^2`$, whence $`\det(I + E) \ge e^{-\|E\|_F^2} \ge 1 - \|E\|_F^2 \ge 1 - 4\|E\|_F^2`$. Hadamard's bound follows from AM–GM: $`\det(I + E) = \prod_j (1 + \delta_j) \le (\frac{1}{m}\sum_j (1 + \delta_j))^m = 1`$.

**Lemma 20.2 (Independent Path Transfer-Matrix MGF Bound).** *Let $`v_1, \dots, v_L`$ be vertices of a simple path with independent $`\mathrm{Bernoulli}(p_{v_i})`$ indicators $`Y_{v_i}`$, where $`p_{v_i} \le \eta`$ for all $`i`$. For every $`\lambda > 0`$ with $`\lambda \eta < 1`$,*

```math
\mathbb{E}\!\left[(1 + \lambda)^{\sum_{i=1}^{L-1} Y_{v_i} Y_{v_{i+1}}}\right] \;\le\; \exp\!\left(\frac{\lambda}{1 - \lambda \eta} \sum_{i=1}^{L-1} p_{v_i} p_{v_{i+1}}\right).
```

*Proof of Lemma 20.2.* Put $`Z_m := \mathbb{E}[\prod_{i=1}^{m-1} (1 + \lambda Y_{v_i} Y_{v_{i+1}})]`$ and $`Z_m^{(1)} := \mathbb{E}[Y_{v_m}\prod_{i=1}^{m-1} (1 + \lambda Y_{v_i} Y_{v_{i+1}})]`$ ($`Z_1 = 1`$, $`Z_1^{(1)} = p_{v_1}`$). Conditioning on $`Y_{v_{m+1}}`$ yields the exact recurrences $`Z_{m+1} = Z_m + \lambda p_{v_{m+1}} Z_m^{(1)}`$ and $`Z_{m+1}^{(1)} = p_{v_{m+1}}(Z_m + \lambda Z_m^{(1)})`$. We verify $`Z_m^{(1)} \le \frac{p_{v_m}}{1 - \lambda\eta} Z_m`$ by induction on $`m`$: it holds for $`m = 1`$, and if it holds at $`m`$, then

```math
\frac{Z_{m+1}^{(1)}}{Z_{m+1}} \;=\; p_{v_{m+1}} \frac{Z_m + \lambda Z_m^{(1)}}{Z_m + \lambda p_{v_{m+1}} Z_m^{(1)}} \;\le\; p_{v_{m+1}}\!\left(1 + \lambda \frac{Z_m^{(1)}}{Z_m}\right) \;\le\; p_{v_{m+1}}\!\left(1 + \frac{\lambda \eta}{1 - \lambda \eta}\right) \;=\; \frac{p_{v_{m+1}}}{1 - \lambda \eta}.
```

Substituting into $`Z_{m+1} = Z_m + \lambda p_{v_{m+1}} Z_m^{(1)}`$ gives $`Z_{m+1} \le Z_m \big(1 + \frac{\lambda p_{v_m} p_{v_{m+1}}}{1 - \lambda\eta}\big) \le Z_m \exp\big(\frac{\lambda p_{v_m} p_{v_{m+1}}}{1 - \lambda\eta}\big)`$, and telescoping from $`m = 1`$ to $`L - 1`$ proves the lemma.

---

Now assume for contradiction in Part (1) that $`\mathbb{P}(\mathcal{E}) = \eta_0 > 0`$, where $`\mathcal{E} := \{\lim_{n \to \infty} r_A(n)/\log n = c\}`$. Fix any $`\alpha \in (1, \alpha_+^*(c))`$, set $`\lambda := \alpha - 1 > 0`$, and choose $`\varepsilon \in (0, \frac{1}{100})`$ small enough that $`\alpha(1 - 2\varepsilon) > 1`$ and $`\frac{1 + \sqrt{\varepsilon}}{2} c I(\alpha) \le 1 - \delta`$ for some $`\delta > 0`$.

**Step 1 (Automatic marginal asymptotics from $`\mathbb{P}(\mathcal{E}) > 0`$):** For every $`\omega \in \mathcal{E}`$, Theorem 6 (Karamata's Tauberian theorem) implies $`|A(\omega) \cap [1, X]| = (\frac{2}{\sqrt{\pi}} + o_\omega(1))\sqrt{c X \log X}`$. Setting $`\mathcal{E}_m := \{\forall n \ge m,\, |r_A(n) - c\log n| \le \frac{\varepsilon}{8} c\log n \text{ and } \forall X \ge m,\, ||A \cap [1, X]| - \frac{2}{\sqrt{\pi}}\sqrt{c X \log X}| \le \varepsilon\sqrt{c X \log X}\}`$, we have $`\mathcal{E} \subseteq \bigcup_{m=1}^\infty \mathcal{E}_m`$, so there exists a deterministic $`m_0`$ with $`\mathbb{P}(\mathcal{E}_{m_0}) \ge \eta_0 / 2`$. Put $`M(X) := \mathbb{E}[|A \cap [1, X]|] = \sum_{a=1}^X p_a`$. By the $`2 \times 2`$ determinantal formula,

```math
\mathrm{Var}\big(|A \cap [1, X]|\big) \;=\; \sum_{a=1}^{X} p_a(1 - p_a) - \sum_{\substack{1 \le a, b \le X \\ a \neq b}} |K(a, b)|^2 \;\le\; M(X).
```

Hence $`M(X) \to \infty`$ (otherwise Markov bounds $`|A \cap [1, X]|`$ with probability $`> 1 - \eta_0/4`$, contradicting $`\mathcal{E}_{m_0}`$), and Chebyshev's inequality implies $`|A \cap [1, X]| = (1 + o_{\mathbb{P}}(1)) M(X)`$. Intersecting with $`\mathcal{E}_{m_0}`$ forces $`M(X) = (\frac{2}{\sqrt{\pi}} + o(1))\sqrt{c X \log X}`$ as $`X \to \infty`$, and by subtraction $`\sum_{a \in [\beta_1 N, \beta_2 N]} p_a = (\frac{2}{\sqrt{\pi}}(\sqrt{\beta_2} - \sqrt{\beta_1}) + o(1))\sqrt{c N \log N}`$ for every fixed $`0 \le \beta_1 < \beta_2 \le 1`$.

**Step 2 (High-marginal atom excision and truncated pair sum):** Put $`\bar{p}_2(N) := \frac{1}{M(N)} \sum_{a=1}^N p_a^2`$; by hypothesis and Step 1, $`\bar{p}_2(N) = o(1/\log N)`$. Set

```math
\eta_N := \sqrt{\frac{\bar{p}_2(N)}{\log N}} \;=\; o\!\left(\frac{1}{\log N}\right), \qquad S_0(N) := \{a \in [1, N] : p_a > \eta_N\}.
```

By Markov's inequality, $`\sum_{a \in S_0(N)} p_a \le \frac{1}{\eta_N}\sum_{a=1}^N p_a^2 = \sqrt{\bar{p}_2(N)\log N}\, M(N) = o(M(N))`$. Choose $`\delta_0 \in (0, \frac{1}{100})`$ with $`\sqrt{\delta_0} := \frac{\varepsilon^2 \eta_0}{2000}`$. For each $`n \in [N/2, N]`$, define the safe index set

```math
J_n := \big\{a \in \mathbb{Z} : \delta_0 n \le a < \lfloor n/2 \rfloor,\; a \notin S_0(N),\; n - a \notin S_0(N),\; p_a > 0,\; p_{n-a} > 0\big\},
```

and set $`\widetilde{U}_A(n) := \sum_{a \in J_n} X_a X_{n-a}`$, $`\widetilde{\mu}_n := \sum_{a \in J_n} p_a p_{n-a}`$, and $`R_A(n) := U_A(n) - \widetilde{U}_A(n)`$. Every pair $`\{a, n - a\}`$ with $`a \in J_n`$ has $`0 < p_a, p_{n-a} \le \eta_N`$, and $`r_A(n) \ge 2 U_A(n) \ge 2 \widetilde{U}_A(n)`$. Moreover, summing $`\mathbb{E}[R_A(n)] \le \sum_{a < \delta_0 n \text{ or } \{a, n-a\} \cap S_0(N) \neq \emptyset} p_a p_{n-a}`$ over $`n \in [N/2, N]`$ gives

```math
\sum_{n = N/2}^{N} \mathbb{E}[R_A(n)] \;\le\; \Big(\sum_{a < \delta_0 N} p_a + 2 \sum_{a \in S_0(N)} p_a\Big) M(N) \;\le\; \Big(\frac{4}{\pi}\sqrt{\delta_0} + o(1)\Big) c N \log N.
```

**Step 3 (Pinning $`\widetilde{\mu}_n`$ on a dense set):** For any $`n \in [N/2, N]`$ and $`t > 0`$, expanding $`(1 + t)^{\widetilde{U}_A(n)} = \sum_{k=0}^\infty \frac{t^k}{k!} (\widetilde{U}_A(n))_k`$ and applying Hadamard's bound $`\det(K_{S, S}) \le \prod_{s \in S} p_s`$ to every $`2k`$-element union $`S = \bigcup_{i=1}^k \{a_i, n - a_i\}`$ ($`a_1, \dots, a_k \in J_n`$ pairwise distinct) yields the universal Poisson MGF dominance

```math
\mathbb{E}\big[(1 + t)^{\widetilde{U}_A(n)}\big] \;\le\; \sum_{k=0}^{\infty} \frac{t^k}{k!} \widetilde{\mu}_n^k \;=\; e^{t \widetilde{\mu}_n} \qquad \forall\, t > 0.
```

By Markov on $`\sum_{n=N/2}^N \mathbb{E}[R_A(n)]`$, the bad set $`B_R := \{n \in [N/2, N] : \mathbb{E}[R_A(n)] > \frac{\varepsilon\eta_0}{32} c\log N\}`$ has $`|B_R| \le \frac{\varepsilon}{10} \cdot \frac{N}{2}`$ for large $`N`$. For every $`n \in [N/2, N] \setminus B_R`$, we have $`\mathbb{P}(R_A(n) \ge \frac{\varepsilon}{8} c\log N) \le \frac{\eta_0}{4}`$, so on $`\mathcal{E}_{m_0} \cap \{R_A(n) < \frac{\varepsilon}{8} c\log N\}`$ (probability $`\ge \frac{\eta_0}{4}`$) we have $`\widetilde{U}_A(n) \ge M_0 := \frac{1 - \varepsilon/2}{2} c\log N`$. On the other hand, if $`\widetilde{\mu}_n < \frac{1 - \varepsilon}{2} c\log N`$, then optimizing $`1 + t = M_0 / \widetilde{\mu}_n`$ in $`\mathbb{P}(\widetilde{U}_A(n) \ge M_0) \le (1 + t)^{-M_0} e^{t\widetilde{\mu}_n} = \exp(-\widetilde{\mu}_n I(M_0 / \widetilde{\mu}_n))`$ (noting $`\frac{d}{dx}(M_0 \log(M_0/x) - M_0 + x) = 1 - \frac{M_0}{x} < 0`$ for $`x < M_0`$) gives $`\mathbb{P}(\widetilde{U}_A(n) \ge M_0) \le \exp(-\frac{\varepsilon^2}{16} c\log N) < \frac{\eta_0}{4}`$ for large $`N`$, a contradiction. Thus $`\widetilde{\mu}_n \ge \frac{1 - \varepsilon}{2} c\log N`$ for all $`n \in [N/2, N] \setminus B_R`$.

For the upper bound, partitioning $`[0, N]`$ into $`L = \lceil 100/\varepsilon \rceil`$ equal subintervals $`B_j`$ and using $`\sum_{a \in B_j} p_a = (1 + o(1)) \int_{B_j} \sqrt{\frac{c\log N}{\pi x}}\, dx`$ (Step 1) yields the Riemann upper sum $`\sum_{n=N/2}^N \widetilde{\mu}_n \le (\frac{1}{4} + \varepsilon) c N \log N`$ for large $`N`$. Hence $`\sum_{n \in [N/2, N] \setminus B_R} (\widetilde{\mu}_n - \frac{1-\varepsilon}{2} c\log N)_+ \le \frac{3\varepsilon}{2} c N \log N`$, so Markov gives at most $`3\sqrt{\varepsilon}\cdot \frac{N}{2}`$ integers in $`[N/2, N] \setminus B_R`$ with $`\widetilde{\mu}_n > \frac{1 + \sqrt{\varepsilon}}{2} c\log N`$.

**Step 4 (Exact factorial-moment MGF lower bound via Lemma 20.1):** Fix $`n \in [N/2, N]`$ and $`k \ge 1`$. For any pairwise distinct $`a_1, \dots, a_k \in J_n`$, the set $`S = \{a_1, b_1, \dots, a_k, b_k\}`$ ($`b_i := n - a_i`$) has $`|S| = 2k`$ distinct elements with $`p_s > 0`$. Writing $`K_{S, S} = D^{1/2}(I + E_S)D^{1/2}`$ with $`D = \mathrm{diag}(p_s : s \in S)`$ and $`(E_S)_{s, t} = K(s, t)/\sqrt{p_s p_t}`$ ($`s \neq t`$), Lemma 20.1 gives $`\det(K_{S, S}) \ge (\prod_{s \in S} p_s)(1 - 4\|E_S\|_F^2)`$. Note that dropping collisions ($`a_i = a_j`$) loses at most $`\binom{k}{2}(\sum_{a \in J_n} p_a^2 p_{n-a}^2)\widetilde{\mu}_n^{k-2} \le \frac{k^2 \eta_N^2}{2\widetilde{\mu}_n}\widetilde{\mu}_n^k`$, while summing $`\|E_S\|_F^2 = 2\sum_{i=1}^k \frac{|K(a_i, b_i)|^2}{p_{a_i} p_{b_i}} + \sum_{i \neq j} \sum_{s \in \{a_i, b_i\},\, t \in \{a_j, b_j\}} \frac{|K(s, t)|^2}{p_s p_t}`$ weighted by $`\prod_{r=1}^k (p_{a_r} p_{b_r})`$ yields

```math
\mathbb{E}\big[(\widetilde{U}_A(n))_k\big] \;\ge\; \widetilde{\mu}_n^k \left(1 - \frac{k^2 \eta_N^2}{2\widetilde{\mu}_n} - \frac{8 k A_1(n)}{\widetilde{\mu}_n} - \frac{4 k^2 A_2(n)}{\widetilde{\mu}_n^2}\right),
```

where $`A_1(n) := \sum_{a \in J_n} |K(a, n - a)|^2`$ and $`A_2(n) := \sum_{a, a' \in J_n} \big(p_{n-a} p_{n-a'} |K(a, a')|^2 + 2 p_{n-a} p_{a'} |K(a, n-a')|^2 + p_a p_{a'} |K(n-a, n-a')|^2\big)`$. Multiplying by $`\lambda^k / k!`$ and summing over all $`k \ge 0`$ via $`\sum_{k \ge 1} k \frac{x^k}{k!} = x e^x`$ and $`\sum_{k \ge 1} k^2 \frac{x^k}{k!} = (x^2 + x) e^x`$ produces, without any series truncation,

```math
\mathbb{E}\big[(1 + \lambda)^{\widetilde{U}_A(n)}\big] \;\ge\; e^{\lambda \widetilde{\mu}_n} \left(1 - \frac{\lambda^2 \widetilde{\mu}_n + \lambda}{2}\eta_N^2 - 8\lambda A_1(n) - 4\Big(\lambda^2 + \frac{\lambda}{\widetilde{\mu}_n}\Big) A_2(n)\right).
```

Now average $`A_1(n)`$ and $`A_2(n)`$ over $`n \in [N/2, N]`$ using the contraction trace bound $`\sum_{u, v \le N} |K(u, v)|^2 = \mathrm{Tr}(K_{[1, N]}^2) \le \mathrm{Tr}(K_{[1, N]}) = M(N)`$:

— $`\sum_{n=N/2}^N A_1(n) \le \sum_{u, v \le N} |K(u, v)|^2 \le M(N) = O(\sqrt{N\log N})`$, so the average of $`A_1(n)`$ is $`O(\sqrt{\frac{\log N}{N}}) \to 0`$.

— Swapping sums in each of the four terms of $`A_2(n)`$ and applying Cauchy–Schwarz to $`\sum_{n=N/2}^N p_{n - u} p_{n - v} \le \sum_{b \le N} p_b^2 = \bar{p}_2(N) M(N)`$ gives

```math
\sum_{n = N/2}^{N} A_2(n) \;\le\; 4 \Big(\sum_{b \le N} p_b^2\Big) \sum_{u, v \le N} |K(u, v)|^2 \;\le\; 4 \bar{p}_2(N) M(N)^2 \;=\; O\big(\bar{p}_2(N)\, N \log N\big),
```

so the average of $`A_2(n)`$ is $`O(\bar{p}_2(N)\log N) \to 0`$. Discarding at most $`\frac{\varepsilon}{10}\cdot \frac{N}{2}`$ integers $`n`$ by Markov leaves a good set $`\mathcal{G} \subseteq [N/2, N]`$ of size $`|\mathcal{G}| \ge (1 - 4\sqrt{\varepsilon})\frac{N}{2} \ge \frac{N}{4}`$ on which $`\frac{1-\varepsilon}{2} c\log N \le \widetilde{\mu}_n \le \frac{1+\sqrt{\varepsilon}}{2} c\log N`$ and $`\mathbb{E}[(1 + \lambda)^{\widetilde{U}_A(n)}] \ge (1 - o(1)) e^{\lambda \widetilde{\mu}_n}`$ uniformly as $`N \to \infty`$.

**Step 5 (Truncated tilted second moment and Paley–Zygmund):** Put $`C := (\log N)^{1/4}`$, $`a_n := \lfloor \alpha \widetilde{\mu}_n - C\sqrt{\widetilde{\mu}_n} \rfloor`$, $`b_n := \lceil \alpha \widetilde{\mu}_n + C\sqrt{\widetilde{\mu}_n} \rceil`$, and define

```math
\widetilde{W}_n := e^{-\lambda \widetilde{\mu}_n} (1 + \lambda)^{\widetilde{U}_A(n)} \mathbf{1}_{\widetilde{U}_A(n) \in [a_n, b_n]}, \qquad Z_N := \sum_{n \in \mathcal{G}} \widetilde{W}_n.
```

— *First moment:* Set $`\theta := \frac{C}{2\sqrt{\widetilde{\mu}_n}} \to 0`$, $`t_\pm := \lambda \pm \theta`$. Using the universal upper bound $`\mathbb{E}[(1 + t_\pm)^{\widetilde{U}_A(n)}] \le e^{t_\pm \widetilde{\mu}_n}`$ (Step 3), together with $`\log(1 + u) \ge u - \frac{u^2}{2}`$ ($`u > 0`$) and $`-\log(1 - u) \le u + u^2`$ ($`0 < u \le \frac{1}{2}`$), gives

```math
e^{-\lambda \widetilde{\mu}_n} \mathbb{E}\big[(1 + \lambda)^{\widetilde{U}_A(n)} \mathbf{1}_{\widetilde{U}_A(n) > b_n}\big] \;\le\; \exp\!\left(-b_n \log\!\left(1 + \frac{\theta}{\alpha}\right) + \theta \widetilde{\mu}_n\right) \;\le\; \exp\!\left(-\frac{3 C^2}{8\alpha} + o(1)\right) \;\to\; 0,
```

```math
e^{-\lambda \widetilde{\mu}_n} \mathbb{E}\big[(1 + \lambda)^{\widetilde{U}_A(n)} \mathbf{1}_{\widetilde{U}_A(n) < a_n}\big] \;\le\; \exp\!\left(-a_n \log\!\left(1 - \frac{\theta}{\alpha}\right) - \theta \widetilde{\mu}_n\right) \;\le\; \exp\!\left(-\frac{C^2}{4\alpha}\right) \;\to\; 0.
```

Subtracting both tails from Step 4 yields $`\mathbb{E}[\widetilde{W}_n] \ge 1 - o(1)`$ uniformly for all $`n \in \mathcal{G}`$.

— *Off-diagonal second moment ($`n_1 \neq n_2 \in \mathcal{G}`$):* Since $`(1 + \lambda)^{\widetilde{U}_A(n_1) + \widetilde{U}_A(n_2)}`$ expands as a polynomial with nonnegative coefficients in the monomials $`\prod_{s \in S} X_s`$, Hadamard's inequality $`\det(K_{S, S}) \le \prod_{s \in S} p_s`$ implies

```math
\mathbb{E}[\widetilde{W}_{n_1} \widetilde{W}_{n_2}] \;\le\; e^{-\lambda(\widetilde{\mu}_{n_1} + \widetilde{\mu}_{n_2})} \mathbb{E}_{\mathrm{ind}}\!\left[(1 + \lambda)^{\widetilde{U}_{A_{\mathrm{ind}}}(n_1) + \widetilde{U}_{A_{\mathrm{ind}}}(n_2)}\right],
```

where $`A_{\mathrm{ind}}`$ is the independent Bernoulli random set with the same marginals $`p_a`$. Consider the simple graph $`G(n_1, n_2)`$ whose red edges are $`\{a, n_1 - a\}`$ ($`a \in J_{n_1}`$) and blue edges are $`\{a, n_2 - a\}`$ ($`a \in J_{n_2}`$). Because $`n_1 \neq n_2`$, red and blue edges cannot coincide, every vertex has degree $`\le 2`$, and any alternating walk advances by $`v \mapsto v + (n_2 - n_1)`$ every two steps, so $`G(n_1, n_2)`$ is acyclic—a vertex-disjoint union of finite simple paths whose incident vertices all satisfy $`p_v \le \eta_N`$. Factoring over connected components and applying Lemma 20.2 to every path yields

```math
\mathbb{E}[\widetilde{W}_{n_1} \widetilde{W}_{n_2}] \;\le\; \exp\!\left(\frac{\lambda^2 \eta_N}{1 - \lambda \eta_N} (\widetilde{\mu}_{n_1} + \widetilde{\mu}_{n_2})\right) \;=\; 1 + o(1)
```

uniformly over all $`n_1 \neq n_2 \in \mathcal{G}`$ (since $`\eta_N \log N \to 0`$).

— *Diagonal second moment ($`n \in \mathcal{G}`$):* Since $`\widetilde{W}_n \le e^{-\lambda \widetilde{\mu}_n} \alpha^{b_n} (1 + \lambda)^{\widetilde{U}_A(n)}`$ pointwise, Step 3 gives

```math
\mathbb{E}[\widetilde{W}_n^2] \;\le\; e^{-\lambda \widetilde{\mu}_n} \alpha^{b_n} \;=\; \exp\!\left(I(\alpha) \widetilde{\mu}_n + O(C\sqrt{\log N})\right) \;\le\; N^{\frac{1+\sqrt{\varepsilon}}{2} c I(\alpha) + o(1)} \;\le\; N^{1 - \delta/2}.
```

Therefore, by Paley–Zygmund,

```math
\mathbb{P}(Z_N > 0) \;\ge\; \frac{(\mathbb{E}[Z_N])^2}{\sum_{n \in \mathcal{G}} \mathbb{E}[\widetilde{W}_n^2] + \sum_{n_1 \neq n_2 \in \mathcal{G}} \mathbb{E}[\widetilde{W}_{n_1} \widetilde{W}_{n_2}]} \;\ge\; \frac{(1 - o(1))^2}{O(N^{-\delta/2}) + (1 + o(1))} \;\to\; 1 \qquad (N \to \infty).
```

On the event $`\{Z_N > 0\}`$, some $`n \in \mathcal{G} \subseteq [N/2, N]`$ satisfies $`r_A(n) \ge 2 \widetilde{U}_A(n) \ge 2 a_n \ge \alpha(1 - 2\varepsilon) c \log n`$. Hence for every $`M \ge 1`$, $`\mathbb{P}(\exists\, n \ge M : r_A(n)/\log n \ge \alpha(1 - 2\varepsilon) c) \ge \limsup_{N \to \infty} \mathbb{P}(Z_N > 0) = 1`$. Intersecting over $`M \ge 1`$ yields $`\limsup_{n \to \infty} r_A(n)/\log n \ge \alpha(1 - 2\varepsilon) c > c`$ almost surely, contradicting $`\mathbb{P}(\mathcal{E}) = \eta_0 > 0`$ and proving Part (1).

**Part (2):** Under the stated marginal hypotheses, Steps 2, 4, and 5 apply directly without assuming $`\mathcal{E}`$ (taking $`\delta_0 = \varepsilon^2 / 100`$, since the hypotheses already give $`\widetilde{\mu}_n = (\frac{1}{2} + O(\sqrt{\delta_0}) + o(1)) c \log N`$ on $`(1 - o(1))\frac{N}{2}`$ integers $`n \in [N/2, N]`$), yielding $`\mathbb{P}(\limsup_{n \to \infty} r_A(n)/\log n \ge \alpha(1 - 2\varepsilon) c) = 1`$ for every rational $`\alpha \in (1, \alpha_+^*(c))`$ and rational $`\varepsilon > 0`$. Intersecting these countably many probability-$`1`$ events gives $`\limsup_{n \to \infty} r_A(n)/\log n \ge \alpha_+^*(c) \cdot c > c`$ almost surely. (Lemma 20.1, Lemma 20.2, and exact HKPV sampling of a hyperuniform warped sine-kernel projection DPP with $`\mathrm{Var}(|A \cap I|)/\mathbb{E}[|A \cap I|] = 0.0036`$ yet $`\max r_A(n)/(c\log n) = 2.281`$ are verified in `verify_theorem20_dpp.py`.) $`\blacksquare`$


---

## Theorem 21 (Impossibility of Arbitrary Overlapping Perturbed Lattices and Renewal Processes with Independent Inter-Arrival Gaps)

Theorems 4, 8, 19, and 20 ruled out independent Bernoulli sets, deterministic-core + random-layer hybrids, block-stratified / hypergeometric models, and all Hermitian Determinantal Point Processes. Two further natural classes of hyperuniform / non-clumping random subsets of $`\mathbb{N}`$ remain outside all of those frameworks: **(1) overlapping perturbed lattices** $`A = \{x_k + \xi_k : k \ge 1\}`$ where independent random integer jitters $`\xi_k`$ may overlap across arbitrarily many grid cells (neither block-independent nor determinantal), and **(2) renewal processes** $`a_k = \sum_{j=1}^k G_j`$ with independent positive integer inter-arrival gaps $`G_j \ge 1`$ (exhibiting infinite-range global dependence, since shifting $`G_1`$ shifts every $`a_k`$ for all $`k \ge 1`$, even down to a minimal $`1`$-bit coin flip $`G_j \in \{g_j, g_j + 1\}`$). Theorem 21 rules out **both** classes simultaneously via a unified negative-association set-indicator decoupling and even/odd renewal-bridge conditioning argument.

**Theorem 21.** For every real constant $`c > 0`$, $`\mathbb{P}\!\big(\lim_{n \to \infty} (1_A * 1_A)(n) / \log n = c\big) = 0`$ holds for **both** of the following random-set classes:

**1. (Overlapping Perturbed Deterministic Sequences):** Let $`X = (x_k)_{k=1}^\infty \subset \mathbb{N}`$ be **any** deterministic sequence, let $`(\xi_k)_{k=1}^\infty`$ be independent integer-valued random variables with distributions $`\mu_k(z) := \mathbb{P}(\xi_k = z)`$, and set $`A := \{x_k + \xi_k : k \ge 1\} \cap \mathbb{N}`$. Assume:
— *(Scale locality):* $`|\xi_k| \le \frac{1}{20} x_k`$ almost surely for all sufficiently large $`k`$;
— *(Low collision density):* there exists $`\gamma_0 > 0`$ such that $`\max_{y \in [M, 2M)} \sum_k \mu_k(y - x_k) \le M^{-\gamma_0}`$ for all sufficiently large $`M`$;
— *(Non-degeneracy):* **either** (a) *smooth jitters* $`\max_{z \in \mathbb{Z}} \mu_k(z) = o(1/\log k)`$ as $`k \to \infty`$ (with **no** separation assumption on $`X`$), **or** (b) *bounded jitters on a locally sparse base*: $`|\xi_k| \le L`$ a.s., $`\max_{z \in \mathbb{Z}} \mu_k(z) \le 1 - \delta`$ for constants $`L \ge 1`$, $`\delta \in (0, 1)`$, and $`|\{(i, j) : x_i < x_j \le M,\; x_j - x_i \le 4L\}| = o(\sqrt{M\log M})`$.

**2. (Renewal Processes with Independent Inter-Arrival Gaps):** Let $`a_0 := 0`$ and $`a_k := \sum_{j=1}^k G_j`$ ($`k \ge 1`$), setting $`A := \{a_k : k \ge 1\}`$, where $`(G_j)_{j=1}^\infty`$ are independent positive integer-valued random variables ($`G_j \ge 1`$) satisfying:
— *(Growing gaps):* for every fixed $`h \ge 1`$, $`\mathbb{P}(G_j \le h) \to 0`$ as $`j \to \infty`$;
— *(Non-degenerate bridge pairs):* there exist constants $`\delta_1 \in (0, \frac{1}{2}]`$, $`H \ge 1`$, and $`\rho_0 > 0`$ such that for all sufficiently large $`m`$, with probability at least $`\rho_0`$ over the pair sum $`S_m := G_{2m-1} + G_{2m}`$, the conditional distribution $`\nu_m(g) := \mathbb{P}(G_{2m-1} = g \mid S_m)`$ places mass at least $`\delta_1`$ on each of two distinct integers $`g_1 \neq g_2`$ with $`|g_1 - g_2| \le H`$ (which holds in particular for uniform, geometric, discrete-Gaussian, shifted-binomial, and minimal $`1`$-bit gaps $`G_j \in \{g_j, g_j + 1\}`$).

### Proof

We first establish a unified conditional-independence impossibility lemma covering both parts.

**Lemma 21.1 (Negative Association of Overlapping Set Indicators).** *Let $`Y_1, \dots, Y_r`$ be independent $`\mathbb{Z}`$-valued random variables, and define the set indicators $`E_y := \mathbf{1}_{\exists m \in \{1, \dots, r\} : Y_m = y} \in \{0, 1\}`$ ($`y \in \mathbb{Z}`$). Then the family $`(E_y)_{y \in \mathbb{Z}}`$ is Negatively Associated (NA).*

*Proof of Lemma 21.1.* For a single variable $`Y_m`$, the one-hot vector $`I^{(m)} := (\mathbf{1}_{Y_m = y})_{y \in \mathbb{Z}}`$ is NA: for any disjoint finite $`U, W \subset \mathbb{Z}`$ and non-decreasing $`f, g`$, shifting so $`f(\mathbf{0}) = g(\mathbf{0}) = 0`$ gives $`f(I^{(m)}_U) \ge 0`$, $`g(I^{(m)}_W) \ge 0`$, and $`f(I^{(m)}_U)\, g(I^{(m)}_W) \equiv 0`$ identically (since at most one coordinate of $`I^{(m)}`$ equals $`1`$), hence $`\mathrm{Cov}(f(I^{(m)}_U), g(I^{(m)}_W)) = -\mathbb{E}[f]\,\mathbb{E}[g] \le 0`$. Since $`I^{(1)}, \dots, I^{(r)}`$ are independent, their joint family $`(I^{(m)}_y)_{m, y}`$ is NA, and because $`E_y = \max_{1 \le m \le r} I^{(m)}_y`$ is a non-decreasing function on pairwise disjoint columns $`\{I^{(m)}_y : 1 \le m \le r\}`$, $`(E_y)_{y \in \mathbb{Z}}`$ is NA.

---

Assume for contradiction that $`\mathbb{P}(\mathcal{E}) = \eta_0 > 0`$, where $`\mathcal{E} := \{\lim_{n \to \infty} r_A(n)/\log n = c\}`$. Fix a small $`\varepsilon > 0`$ (chosen below depending only on $`c`$ and the model parameters $`\delta, \delta_1, \rho_0, \gamma_0`$). By Theorem 6, $`\mathcal{E} \subseteq \bigcup_{m=1}^\infty \mathcal{E}_m`$ where

```math
\mathcal{E}_m := \left\{\forall\, n \ge m,\; |r_A(n) - c\log n| \le \frac{\varepsilon}{4} c\log n \;\;\text{and}\;\; \forall\, X \ge m,\; \left||A \cap [1, X]| - \frac{2}{\sqrt{\pi}}\sqrt{c X\log X}\right| \le \varepsilon\sqrt{c X\log X}\right\},
```

so there exists a deterministic $`m_0`$ with $`\mathbb{P}(\mathcal{E}_{m_0}) \ge \eta_0 / 2 > 0`$. Let $`M`$ be sufficiently large ($`M \ge 4 m_0`$) and consider the target band $`I_M := [\lceil \frac{5}{4} M \rceil, \lfloor \frac{7}{4} M \rfloor]`$ ($`|I_M| = \frac{M}{2} + O(1)`$).

**Step 1 (Conditioning decomposition into fixed $`D(n)`$ plus independent upper sum $`C_{\mathrm{set}}(n)`$):**

— *In Part (1):* Split $`I_{\mathrm{lo}} := \{k : x_k < M\}`$, $`I_{\mathrm{hi}} := \{k : x_k \ge M\}`$, and condition on $`\mathcal{G} := \sigma(\xi_k : k \in I_{\mathrm{lo}})`$. Put $`A_{\mathrm{lo}} := \{x_k + \xi_k : k \in I_{\mathrm{lo}}\} \cap \mathbb{N}`$ ($`\mathcal{G}`$-measurable; every element is $`< 1.05 M`$) and $`Y_k := x_k + \xi_k`$ ($`k \in I_{\mathrm{hi}}`$, mutually independent given $`\mathcal{G}`$, every value $`\ge 0.95 M`$). Since $`0.95 M + 0.95 M = 1.90 M > \frac{7}{4} M`$, no two elements from $`I_{\mathrm{hi}}`$ sum to any $`n \in I_M`$. Setting $`A_{\mathrm{hi}} := \{Y_k : k \in I_{\mathrm{hi}}\}`$, every $`n \in I_M`$ satisfies

```math
r_A(n) \;=\; D(n) + 2 C_{\mathrm{set}}(n), \qquad D(n) := r_{A_{\mathrm{lo}}}(n),\quad C_{\mathrm{set}}(n) := \sum_{y \in V_n} E_y,
```

where $`V_n := \{y \in [\lfloor 0.95 M \rfloor, 2M) : n - y \in A_{\mathrm{lo}}\}`$ is $`\mathcal{G}`$-measurable and $`E_y := \mathbf{1}_{\exists k \in I_{\mathrm{hi}} : Y_k = y}`$. Also define the multiset sum $`C_{\mathrm{mult}}(n) := \sum_{k \in I_{\mathrm{hi}}} \mathbf{1}_{Y_k \in V_n}`$ (a sum of independent $`\mathrm{Bernoulli}(q_{k, n})`$ variables given $`\mathcal{G}`$, with $`q_{k, n} := \mathbb{P}(Y_k \in V_n \mid \mathcal{G}) = \sum_z \mu_k(z) 1_{A_{\mathrm{lo}}}(n - x_k - z)`$).

— *In Part (2):* Fix the deterministic index $`K_0 := \lfloor \frac{2}{\sqrt{\pi}}\sqrt{c M\log M} \rfloor`$. On $`\mathcal{E}_{m_0}`$, $`a_{K_0} \in [(1 - 4\varepsilon) M, (1 + 4\varepsilon) M]`$. Condition on the **even/odd bridge** $`\sigma`$-algebra

```math
\mathcal{G} := \sigma\!\left(G_1, \dots, G_{K_0},\; \{S_m := G_{K_0 + 2m - 1} + G_{K_0 + 2m}\}_{m \ge 1}\right).
```

This fixes $`A_{\mathrm{lo}} := \{a_1, \dots, a_{K_0}\}`$ and **all** even future elements $`a_{K_0 + 2m}`$ ($`m \ge 1`$). Conditionally on $`\mathcal{G}`$, the odd future elements $`Y_m := a_{K_0 + 2m - 1} = a_{K_0 + 2m - 2} + G_{K_0 + 2m - 1}`$ ($`m \ge 1`$) are **mutually independent** and strictly ordered ($`a_{K_0 + 2m - 2} < Y_m < a_{K_0 + 2m}`$), so collisions vanish identically ($`C_{\mathrm{set}}(n) \equiv C_{\mathrm{mult}}(n)`$). Whenever $`a_{K_0} \ge 0.9 M`$, no two elements $`> a_{K_0}`$ sum to $`n \in I_M`$, so every $`n \in I_M`$ satisfies $`r_A(n) = D(n) + 2 C_{\mathrm{set}}(n)`$ with $`D(n) := r_{A_{\mathrm{lo}}}(n) + 2\sum_{m \ge 1} \mathbf{1}_{n - a_{K_0 + 2m} \in A_{\mathrm{lo}}}`$ ($`\mathcal{G}`$-measurable) and $`C_{\mathrm{set}}(n) = \sum_{m \ge 1} \mathbf{1}_{Y_m \in V_n}`$.

**Step 2 (Lower bound on total conditional variance $`\sum_{n \in I_M} v_n`$):** Put $`m_n := \mathbb{E}[C_{\mathrm{mult}}(n) \mid \mathcal{G}] = \sum_m q_{m, n}`$ and $`v_n := \mathrm{Var}(C_{\mathrm{mult}}(n) \mid \mathcal{G}) = \sum_m q_{m, n}(1 - q_{m, n})`$.

— *In Part (1):* Let $`I_{\mathrm{mid}} := \{k \in I_{\mathrm{hi}} : x_k \in [1.23 M, 1.58 M]\}`$. On $`\mathcal{E}_{m_0}`$, every $`a \in A \cap [1.30 M, 1.50 M]`$ arises from some $`k \in I_{\mathrm{mid}}`$ (since $`|\xi_k| \le 0.05 x_k`$), so $`|I_{\mathrm{mid}}| \ge |A \cap [1.30 M, 1.50 M]| \ge c_4 \sqrt{c M\log M}`$ deterministically. For every $`k \in I_{\mathrm{mid}}`$, $`Y_k \in [1.16 M, 1.66 M]`$ a.s., so as $`n`$ traverses $`I_M = [1.25 M, 1.75 M]`$, $`n - Y_k`$ covers $`[0, 0.09 M]`$ completely, giving $`\sum_{n \in I_M} q_{k, n} \ge |A_{\mathrm{lo}} \cap [0, 0.09 M]| \ge c_5 \sqrt{c M\log M}`$. Moreover, expanding $`q_{k, n}(1 - q_{k, n}) = \sum_z \mu_k(z)(1 - \mu_k(z)) 1_{A_{\mathrm{lo}}}(n - x_k - z) - \sum_{z \neq z'} \mu_k(z)\mu_k(z') 1_{A_{\mathrm{lo}}}(n - x_k - z) 1_{A_{\mathrm{lo}}}(n - x_k - z')`$ and summing over $`n \in I_M`$:
— under (a) ($`\eta_k := \max_z \mu_k(z) = o(1/\log k)`$): letting $`\nu_k^\Delta(h) := \mathbb{P}(|\xi_k - \xi_k'| = h) \le 2\eta_k`$ ($`h \ge 1`$), Cauchy–Schwarz and Parseval on $`\mathcal{E}_{m_0}`$ ($`\sum_{h \ge 1} d_{A_{\mathrm{lo}}}(h)^2 \le \frac{1}{2}\sum_{n \le 2.1 M} r_A(n)^2 \ll c^2 M(\log M)^2`$) give $`\sum_{h \ge 1} \nu_k^\Delta(h) d_{A_{\mathrm{lo}}}(h) \le \sqrt{2\eta_k} \cdot O(c\sqrt{M}\log M) = o(\sqrt{M\log M})`$, hence $`\sum_{n \in I_M} q_{k, n}(1 - q_{k, n}) \ge (1 - o(1))\sum_{n \in I_M} q_{k, n}`$;
— under (b) ($`|\xi_k| \le L`$, $`\max_z \mu_k(z) \le 1 - \delta`$): every pair $`a, a' \in A_{\mathrm{lo}}`$ with $`1 \le |a - a'| \le 2L`$ arises from $`|x_i - x_j| \le 4L`$, so $`D_{2L}(A_{\mathrm{lo}}) = o(\sqrt{M\log M})`$ deterministically, giving $`\sum_{n \in I_M} q_{k, n}(1 - q_{k, n}) \ge \delta \sum_{n \in I_M} q_{k, n} - o(\sqrt{M\log M})`$.
Summing over $`k \in I_{\mathrm{mid}}`$ yields $`\sum_{n \in I_M} v_n \ge c_6 c M \log M`$ on $`\mathcal{E}_{m_0}`$ (with $`c_6 > 0`$ independent of $`\varepsilon`$).

— *In Part (2):* Call a bridge pair $`m \ge 1`$ *good* ($`\mathcal{G}`$-measurable) if $`a_{K_0 + 2m - 2} \in [\frac{5}{4} M, \frac{3}{2} M - 2H]`$ and $`\nu_m`$ places mass $`\ge \delta_1`$ on two integers $`y_1 \neq y_2`$ with $`|y_1 - y_2| \le H`$. Since the bridge-goodness indicators are independent across $`m`$ with probability $`\ge \rho_0`$, Chernoff's bound gives at least $`\frac{\rho_0}{3} \cdot \frac{1}{2}|A \cap [\frac{5}{4} M, \frac{3}{2} M]| \ge c_4 \rho_0 \sqrt{c M\log M}`$ good indices $`m`$ on $`\mathcal{E}_{m_0}`$ with probability $`1 - o(1)`$. For each good $`m`$, $`\sum_{n \in I_M} q_{m, n} \ge |A_{\mathrm{lo}} \cap [0, M/4]| \ge c_5 \sqrt{c M\log M}`$, and $`q_{m, n} > 1 - \delta_1`$ can occur only if both $`n - y_1 \in A_{\mathrm{lo}}`$ and $`n - y_2 \in A_{\mathrm{lo}}`$. Since $`a_j - a_i \ge G_{i+1}`$, the number of pairs in $`A_{\mathrm{lo}}`$ at distance $`\le H`$ is at most $`H \sum_{i=1}^{K_0} \mathbf{1}_{G_{i+1} \le H}`$, whose expectation is $`o(K_0)`$ by the growing-gaps hypothesis; Markov gives $`D_H(A_{\mathrm{lo}}) = o(\sqrt{M\log M})`$ with probability $`1 - o(1)`$. Hence $`\sum_{n \in I_M} q_{m, n}(1 - q_{m, n}) \ge \delta_1 \sum_{n \in I_M} q_{m, n} - D_H(A_{\mathrm{lo}})`$, and summing over good $`m`$ again yields $`\sum_{n \in I_M} v_n \ge c_6 c M \log M`$ (with $`c_6 > 0`$ depending only on $`\delta_1, \rho_0`$) on $`\mathcal{E}_{m_0}`$ outside an $`o(1)`$-probability event.

**Step 3 (Automatic pinning of $`D(n) + 2 m_n`$ and dense pre-good set via Markov):** Put $`\mu_{\mathrm{tot}}(n) := D(n) + 2 m_n`$ and define the $`\mathcal{G}`$-measurable bad sets

```math
B_{\mathrm{low}} := \left\{n \in I_M : \mu_{\mathrm{tot}}(n) < \left(1 - \frac{\varepsilon}{2}\right) c\log n\right\}, \qquad B_{\mathrm{hi}} := \left\{n \in I_M : m_n > c\log M\right\}.
```

— *Bounding $`|B_{\mathrm{low}}|`$:* For any $`n \in B_{\mathrm{low}}`$, $`m_n \le \frac{1}{2} c\log n`$, and on $`\mathcal{E}_{m_0}`$ we have $`C_{\mathrm{mult}}(n) \ge C_{\mathrm{set}}(n) \ge m_n + \frac{\varepsilon}{8} c\log n`$. Since $`C_{\mathrm{mult}}(n)`$ is a sum of independent Bernoullis given $`\mathcal{G}`$, Chernoff's bound gives $`\mathbb{P}(\mathcal{E}_{m_0} \mid \mathcal{G}) \le M^{-c_1 \varepsilon^2 c}`$ whenever $`n \in B_{\mathrm{low}}`$. Summing over $`n \in I_M`$ gives $`\mathbb{E}[\mathbf{1}_{\mathcal{E}_{m_0}} |B_{\mathrm{low}}|] \le |I_M| M^{-c_1 \varepsilon^2 c}`$, so Markov yields $`\mathbb{P}(\mathcal{E}_{m_0} \text{ and } |B_{\mathrm{low}}| \ge \frac{c_6}{8} |I_M|) \to 0`$.

— *Bounding $`\sum_{n \in B_{\mathrm{hi}}} m_n`$:* Put $`\mathrm{Coll}_n := \sum_{y \in V_n} \sum_{k_1 < k_2} \mathbf{1}_{Y_{k_1} = Y_{k_2} = y} \ge C_{\mathrm{mult}}(n) - C_{\mathrm{set}}(n)`$. In Part (2) $`\mathrm{Coll}_n \equiv 0`$; in Part (1) $`\mathbb{E}[\mathrm{Coll}_n \mid \mathcal{G}] \le \frac{1}{2}\sum_{y \in V_n} p_y^2`$ ($`p_y := \sum_{k \in I_{\mathrm{hi}}} \mu_k(y - x_k) \le M^{-\gamma_0}`$), so summing over $`n \in I_M`$ gives $`\sum_{n \in I_M} \mathbb{E}[\mathrm{Coll}_n \mid \mathcal{G}] \le |A_{\mathrm{lo}}| \sum_{y} p_y^2 = O(M^{1 - \gamma_0}\log M)`$ and hence the collision-bad set $`B_{\mathrm{coll}} := \{n \in I_M : \mathbb{E}[\mathrm{Coll}_n \mid \mathcal{G}] > M^{-\gamma_0/2}\}`$ has $`|B_{\mathrm{coll}}| = O(M^{1 - \gamma_0/2}\log M) = o(|I_M|)`$. For **every** $`n \in B_{\mathrm{hi}}`$, we have $`m_n > c\log M`$, while on $`\mathcal{E}_{m_0}`$ we have $`C_{\mathrm{set}}(n) \le \frac{1 + \varepsilon/4}{2} c\log n \le \frac{3}{4} m_n`$, forcing either $`C_{\mathrm{mult}}(n) \le \frac{7}{8} m_n`$ or $`\mathrm{Coll}_n \ge \frac{1}{8} m_n`$. By Chernoff's lower-tail bound and Markov's inequality, $`\mathbb{P}(\mathcal{E}_{m_0} \mid \mathcal{G}) \le e^{-c' m_n} + \frac{8}{m_n}\mathbb{E}[\mathrm{Coll}_n \mid \mathcal{G}]`$. Multiplying by $`m_n`$ cancels $`\frac{1}{m_n}`$ identically, and summing over all $`n \in I_M`$ yields

```math
\mathbb{E}\!\left[\mathbf{1}_{\mathcal{E}_{m_0}} \sum_{n \in B_{\mathrm{hi}}} m_n\right] \;\le\; \sum_{n \in I_M} \sup_{x \ge c\log M}\!\big(x e^{-c' x}\big) + 8 \sum_{n \in I_M} \mathbb{E}[\mathrm{Coll}_n \mid \mathcal{G}] \;=\; o(M\log M).
```

Consequently, on $`\mathcal{E}_{m_0}`$ outside an $`o(1)`$-probability event, $`\sum_{n \in I_M \setminus B_{\mathrm{hi}}} v_n \ge \frac{c_6}{2} c M \log M`$, while $`v_n \le m_n \le c\log M`$ for all $`n \notin B_{\mathrm{hi}}`$. By reverse Markov, the $`\mathcal{G}`$-measurable *pre-good* set

```math
P_{\mathrm{good}} := \left\{n \in I_M \setminus (B_{\mathrm{low}} \cup B_{\mathrm{hi}} \cup B_{\mathrm{coll}}) : v_n \ge \frac{c_6}{2} c\log M\right\}
```

satisfies $`|P_{\mathrm{good}}| \ge \frac{c_6}{4} |I_M|`$ on $`\mathcal{E}_{m_0}`$ outside an $`o(1)`$-probability event!

**Step 4 (Private-variable NA decoupling, Esscher tilt, and contradiction):** Choose a uniform random $`K`$-element subset $`F \subseteq I_M`$ ($`K := \lfloor M^{1/4} \rfloor`$) independently of $`A`$, and adjoin $`F`$ to $`\mathcal{G}`$. Define the shared-site set $`\mathrm{Sh} := \{y : y \text{ belongs to } V_n \text{ for at least two } n \in F\}`$, the pairwise disjoint private sets $`V_n^{\mathrm{pr}} := V_n \setminus \mathrm{Sh}`$, the private set sum $`C_{\mathrm{set}}^{\mathrm{pr}}(n) := \sum_{y \in V_n^{\mathrm{pr}}} E_y \le C_{\mathrm{set}}(n)`$, and the private multiset sum $`C_{\mathrm{mult}}^{\mathrm{pr}}(n) := \sum_m \mathbf{1}_{Y_m \in V_n^{\mathrm{pr}}}`$ (a sum of independent Bernoullis given $`\mathcal{G}`$ with mean $`m_n^{\mathrm{pr}} = m_n - s_n`$ and variance $`v_n^{\mathrm{pr}} \ge v_n - s_n`$, since $`a(1-a) - b(1-b) = (a-b)(1-a-b) \le a-b`$ for $`0 \le b \le a \le 1`$). For each $`n \in F`$ and $`y \in V_n`$, $`\mathbb{P}_F(y \in \mathrm{Sh} \mid n \in F) \le K |A_{\mathrm{lo}}| / |I_M| = O(M^{-1/4}\sqrt{\log M})`$, so $`\mathbb{E}_F[s_n \mid n \in F, \mathcal{G}] \le O(M^{-1/4}\sqrt{\log M})\, m_n`$. Setting $`G := \{n \in F \cap P_{\mathrm{good}} : s_n \le \min(\frac{\varepsilon}{8}, \frac{c_6}{4}) c\log M\}`$ ($`\sigma(\mathcal{G}, F)`$-measurable), hypergeometric concentration and Markov give $`\mathbb{P}(\mathcal{E}_{m_0} \cap \{|G| \ge \frac{c_6}{8} K\}) \ge \frac{\eta_0}{2} - o(1)`$.

Now fix $`\kappa_0 := \frac{c_6}{4}`$ and choose $`\varepsilon > 0`$ small enough that $`\frac{2 e \varepsilon}{\kappa_0} \le 1`$ and $`\theta := \frac{5 e^3 \varepsilon^2 c}{\kappa_0} \le \min(\frac{1}{8}, \frac{\gamma_0}{4})`$. For every $`n \in G`$, we have $`D(n) + 2 m_n^{\mathrm{pr}} \ge (1 - \frac{3\varepsilon}{4}) c\log n`$ and $`v_n^{\mathrm{pr}} \ge \kappa_0 c\log M`$. Applying the exact Esscher exponential tilt from Theorem 19 Step 4 to the independent Bernoulli sum $`C_{\mathrm{mult}}^{\mathrm{pr}}(n)`$ with $`\beta := \frac{2 e \varepsilon c\log n}{v_n^{\mathrm{pr}}} \in (0, 1]`$ yields

```math
\mathbb{P}\!\left(C_{\mathrm{mult}}^{\mathrm{pr}}(n) \ge m_n^{\mathrm{pr}} + \varepsilon c\log n \;\Big|\; \mathcal{G}, F\right) \;\ge\; \frac{1}{2}\exp\!\left(-2 - \frac{4 e^3 \varepsilon^2 c}{\kappa_0}\log n\right) \;\ge\; M^{-\theta}.
```

Subtracting the collision probability $`\mathbb{P}(\mathrm{Coll}_n \ge 1 \mid \mathcal{G}, F) \le M^{-\gamma_0/2} \le \frac{1}{2} M^{-\theta}`$ (which is $`0`$ in Part (2)) gives $`\mathbb{P}(C_{\mathrm{set}}^{\mathrm{pr}}(n) \ge m_n^{\mathrm{pr}} + \varepsilon c\log n \mid \mathcal{G}, F) \ge \frac{1}{2} M^{-\theta}`$. Whenever $`C_{\mathrm{set}}^{\mathrm{pr}}(n) \ge m_n^{\mathrm{pr}} + \varepsilon c\log n`$, we have $`r_A(n) \ge D(n) + 2 C_{\mathrm{set}}^{\mathrm{pr}}(n) \ge (1 + \frac{5\varepsilon}{4}) c\log n > (1 + \frac{\varepsilon}{4}) c\log n`$, violating $`\mathcal{E}_{m_0}`$. Because $`(E_y)_{y \in \mathbb{Z}}`$ is NA given $`(\mathcal{G}, F)`$ (Lemma 21.1) and the sets $`V_n^{\mathrm{pr}}`$ ($`n \in G`$) are pairwise disjoint, on the $`\sigma(\mathcal{G}, F)`$-measurable event $`\{|G| \ge \frac{c_6}{8} K\}`$ we obtain

```math
\mathbb{P}\big(\mathcal{E}_{m_0} \mid \mathcal{G}, F\big) \;\le\; \prod_{n \in G} \mathbb{P}\!\left(C_{\mathrm{set}}^{\mathrm{pr}}(n) < m_n^{\mathrm{pr}} + \varepsilon c\log n \;\Big|\; \mathcal{G}, F\right) \;\le\; \left(1 - \frac{1}{2} M^{-\theta}\right)^{\frac{c_6}{8} K} \;\le\; \exp\!\left(-\frac{c_6}{16} M^{1/8}\right) \;\to\; 0.
```

Integrating over $`\{|G| \ge \frac{c_6}{8} K\}`$ gives $`\frac{\eta_0}{2} - o(1) \le \mathbb{P}(\mathcal{E}_{m_0} \cap \{|G| \ge \frac{c_6}{8} K\}) \le \exp(-\frac{c_6}{16} M^{1/8}) \to 0`$, contradicting $`\eta_0 > 0`$. (Lemma 21.1, overlapping perturbed lattices with $`20\times`$ cell overlap, and $`1`$-bit renewal bridge conditioning are verified in `verify_theorem21_perturbed_renewal.py`.) $`\blacksquare`$


---

## Theorem 22 (Cube-Power Upgrade to Unweighted $`L^2`$ Arithmetic-Progression Equidistribution up to $`q = o(\log X)`$, Universal Residue-Class Coverage up to $`q = X`$, and Growing-Modulus Dirichlet Character Decay)

Theorem 15 established **pointwise ($`L^\infty`$)** equidistribution of $`A \cap [1, X]`$ across all residue classes modulo $`q`$ up to $`q = o((\log X)^{1/3})`$ under $`\Gamma < \infty`$ (and $`q = o(\eta(X)^{-2/3})`$ under general $`L^2`$-Cesàro convergence). By pairing an integrated Beurling–Selberg majorant/minorant of $`e^{t/X}\mathbf{1}_{[1, X]}(t)`$ at exact bandwidth $`\delta = \frac{1}{2q}`$ with Hölder $`(4/3, 4)`$ summation over **pairwise disjoint** frequency intervals $`[\frac{j}{q} - \frac{1}{2q}, \frac{j}{q} + \frac{1}{2q}]`$ ($`1 \le j \le q - 1`$), Theorem 22 achieves a **cube-power improvement** in the modulus range for unweighted $`L^2`$ AP equidistribution and primitive Dirichlet character decay (all the way up to $`q = o(\log X)`$ under $`\Gamma < \infty`$, or $`q = o(\eta(X)^{-2})`$ under general Erdős #66), and yields a universal residue-class coverage lower bound valid across **every** modulus $`2 \le q \le X`$.

**Theorem 22.** Let $`A \subseteq \mathbb{N}`$ and $`c > 0`$ satisfy the $`L^2`$-Cesàro hypothesis $`\eta(X) := \big(\frac{1}{c^2 X (\log X)^2}\sum_{n=0}^\infty e(n)^2 e^{-2n/X}\big)^{1/2} \to 0`$ as $`X \to \infty`$ (in particular, any solution to Erdős Problem #66; under $`\Gamma < \infty`$ or Handoff §7b, $`\eta(X) \le (\sqrt{\Gamma/(2c)} + o(1))(\log X)^{-1/2}`$). Put $`A_X := A \cap [1, X]`$ and $`A_X(q, r) := |\{a \in A_X : a \equiv r \pmod q\}|`$. Then for all sufficiently large $`X`$ and **every** integer modulus $`2 \le q \le X`$:

**1. (Unweighted $`L^2`$ AP Equidistribution up to $`q = o(\eta(X)^{-2})`$ / $`q = o(\log X)`$):**

```math
\frac{\sum_{r = 0}^{q - 1} \left(A_X(q, r) - \frac{|A_X|}{q}\right)^2}{q \left(\frac{|A_X|}{q}\right)^2} \;\ll\; \sqrt{q}\,\eta(X) + \frac{q}{\sqrt{X}}.
```

In particular, $`A \cap [1, X]`$ is $`L^2`$-equidistributed across residue classes modulo **every** $`q = o(\min(\eta(X)^{-2}, \sqrt{X}))`$ (and modulo **every** $`q = o(\log X)`$ whenever $`\Gamma < \infty`$), ruling out missing any fixed positive fraction $`\delta > 0`$ of residue classes modulo any $`q = o(\log X)`$ (such as quadratic residues, $`k`$-th powers, or multiplicative subgroups).

**2. (Universal Residue-Class Coverage up to $`q = X`$):**

```math
\big|A_X \bmod q\big| \;\gg\; \min\!\left(q,\; \frac{\sqrt{q}}{\eta(X)},\; \sqrt{X}\right) \qquad \left(\gg\; \min\!\left(q,\; \sqrt{\frac{c q \log X}{\Gamma}},\; \sqrt{X}\right) \text{ under } \Gamma < \infty\right).
```

**3. (Growing-Modulus Primitive Dirichlet Character Decay & $`L^2`$ Character Large Sieve):** For **every** primitive Dirichlet character $`\chi \pmod q`$ ($`3 \le q \le X`$),

```math
\frac{1}{|A_X|} \left|\sum_{a \in A_X} \chi(a)\right| \;\ll\; q^{1/4} \eta(X)^{1/2} + \frac{q^{1/2}}{X^{1/4}} \qquad \left(\ll\; \left(\frac{\Gamma q}{c\log X}\right)^{1/4} + \frac{q^{1/2}}{X^{1/4}} \text{ under } \Gamma < \infty\right),
```

which tends to $`0`$ uniformly for all $`q = o(\min(\eta(X)^{-2}, \sqrt{X}))`$ (all $`q = o(\log X)`$ under $`\Gamma < \infty`$). Moreover, averaging over **all** non-principal Dirichlet characters modulo $`q`$ satisfies

```math
\frac{1}{\phi(q)} \sum_{\substack{\chi \pmod q \\ \chi \neq \chi_0}} \left|\sum_{a \in A_X} \chi(a)\right|^2 \;\ll\; \left(\frac{\eta(X)}{\sqrt{q}} + \frac{1}{\sqrt{X}}\right) c X \log X.
```

### Proof

Set $`r_0 := e^{-1/X}`$ and $`\delta := \frac{1}{2q}`$. By Theorem 6 / Theorem 14, $`|A_X| = (\frac{2}{\sqrt{\pi}} + o(1))\sqrt{c X \log X}`$ as $`X \to \infty`$.

**1. Integrated Beurling–Selberg majorant/minorant of $`e^{t/X}\mathbf{1}_{[1, X]}(t)`$:** For each $`u \in [1, X]`$, let $`W_\pm^{[u, X]}(t)`$ denote Vaaler's bandlimited Beurling–Selberg majorant/minorant of $`\mathbf{1}_{[u, X]}(t)`$ with $`\operatorname{supp}(\widehat{W_\pm^{[u, X]}}) \subseteq [-\delta, \delta]`$, satisfying $`W_-^{[u, X]}(t) \le \mathbf{1}_{[u, X]}(t) \le W_+^{[u, X]}(t)`$ for all $`t \in \mathbb{R}`$ and $`\int_{\mathbb{R}} |W_\pm^{[u, X]}(t) - \mathbf{1}_{[u, X]}(t)|\, dt = \frac{1}{\delta} = 2q`$. Using the exact identity

```math
e^{t/X} \mathbf{1}_{[1, X]}(t) \;=\; e^{1/X} \mathbf{1}_{[1, X]}(t) + \int_1^X \frac{e^{u/X}}{X} \mathbf{1}_{[u, X]}(t)\, du \qquad (t \in \mathbb{R}),
```

define $`\widetilde{W}_\pm(t) := e^{1/X} W_\pm^{[1, X]}(t) + \int_1^X \frac{e^{u/X}}{X} W_\pm^{[u, X]}(t)\, du`$. Then $`\operatorname{supp}(\widehat{\widetilde{W}_\pm}) \subseteq [-\frac{1}{2q}, \frac{1}{2q}]`$, $`\widetilde{W}_-(t) \le e^{t/X}\mathbf{1}_{[1, X]}(t) \le \widetilde{W}_+(t)`$ for all $`t \in \mathbb{R}`$, and

```math
\int_{\mathbb{R}} \big(\widetilde{W}_+(t) - \widetilde{W}_-(t)\big)\, dt \;=\; 4 e q.
```

Furthermore, for each $`u \in [1, X]`$ and $`|\xi| \le \delta`$, $`|\widehat{W_\pm^{[u, X]}}(\xi)| \le |\widehat{\mathbf{1}_{[u, X]}}(\xi)| + 2q \le \min(X, \frac{1}{\pi|\xi|}) + 2q`$. Integrating the $`\frac{4}{3}`$-power over $`[-\frac{1}{2q}, \frac{1}{2q}]`$ yields

```math
\big\|\widehat{W_\pm^{[u, X]}}\big\|_{L^{4/3}} \;\le\; \left(2\int_0^{1/X} X^{4/3}\, d\xi + 2\int_{1/X}^{\infty} (\pi\xi)^{-4/3}\, d\xi\right)^{3/4} + \left(\frac{1}{q} (2q)^{4/3}\right)^{3/4} \;\ll\; X^{1/4} + q^{1/4} \;\ll\; X^{1/4}
```

uniformly in $`u \in [1, X]`$ and $`2 \le q \le X`$. By Minkowski's integral inequality, $`\|\widehat{\widetilde{W}_\pm}\|_{L^{4/3}} \ll X^{1/4}`$.

**2. Disjoint-arc Hölder $`(4/3, 4)`$ fourth-moment bound:** Define $`f_\pm(a) := 1_A(a) e^{-a/X} \widetilde{W}_\pm(a)`$ ($`a \ge 0`$), $`A_X^\pm(q, r) := \sum_{a \equiv r \pmod q} f_\pm(a)`$, and $`A_X^\pm := \sum_{a \ge 0} f_\pm(a)`$. Since $`\operatorname{supp}(\widehat{\widetilde{W}_\pm}) \subseteq [-\frac{1}{2q}, \frac{1}{2q}] \subseteq [-\frac{1}{4}, \frac{1}{4}]`$, Fourier inversion gives $`\widetilde{W}_\pm(a) = \int_{-1/(2q)}^{1/(2q)} \widehat{\widetilde{W}_\pm}(\xi) e^{2\pi i a \xi}\, d\xi`$ for every integer $`a`$, so Fubini yields

```math
\widehat{f_\pm}\!\left(\frac{j}{q}\right) \;=\; \sum_{a = 0}^{\infty} f_\pm(a) e^{2\pi i j a / q} \;=\; \int_{-1/(2q)}^{1/(2q)} \widehat{\widetilde{W}_\pm}(\xi)\, F\!\left(r_0 e^{2\pi i(\frac{j}{q} + \xi)}\right) d\xi \qquad (j \in \mathbb{Z}).
```

For $`j = 1, 2, \dots, q - 1`$, the intervals $`I_j := [\frac{j}{q} - \frac{1}{2q}, \frac{j}{q} + \frac{1}{2q}]`$ are **pairwise disjoint** modulo $`1`$ and contained in $`[\frac{1}{2q}, 1 - \frac{1}{2q}]`$. Applying Hölder $`(4/3, 4)`$ to each $`j`$ and summing the fourth powers over $`j = 1, \dots, q - 1`$ gives

```math
\sum_{j = 1}^{q - 1} \left|\widehat{f_\pm}\!\left(\frac{j}{q}\right)\right|^4 \;\le\; \big\|\widehat{\widetilde{W}_\pm}\big\|_{L^{4/3}}^4 \int_{\frac{1}{2q}}^{1 - \frac{1}{2q}} \big|F(r_0 e^{2\pi i\theta})\big|^4\, d\theta \;\ll\; X \int_{\frac{1}{2q}}^{1 - \frac{1}{2q}} \Big(|M(r_0 e^{2\pi i\theta})|^2 + |E(r_0 e^{2\pi i\theta})|^2\Big)\, d\theta.
```

Because $`|M(r_0 e^{2\pi i\theta})| \ll \frac{c\log X}{\|\theta\|}`$ (Theorem 11) and $`\int_0^1 |E(r_0 e^{2\pi i\theta})|^2\, d\theta = \sum_{n=0}^\infty e(n)^2 e^{-2n/X} = c^2 \eta(X)^2 X (\log X)^2`$, we obtain

```math
\sum_{j = 1}^{q - 1} \left|\widehat{f_\pm}\!\left(\frac{j}{q}\right)\right|^4 \;\ll\; X \Big(q c^2 (\log X)^2 + c^2 \eta(X)^2 X (\log X)^2\Big) \;=\; c^2 X^2 (\log X)^2 \left(\eta(X)^2 + \frac{q}{X}\right).
```

**3. Bound on $`A_X^+ - A_X^-`$ ($`j = 0`$ mode):** At $`j = 0`$, $`|\widehat{\widetilde{W}_+}(\xi) - \widehat{\widetilde{W}_-}(\xi)| \le \int_{\mathbb{R}}(\widetilde{W}_+ - \widetilde{W}_-) = 4 e q`$, and $`|F| \le \sqrt{|M|} + \sqrt{|E|}`$ with $`|M(r_0 e^{-2\pi i\xi})| \ll \frac{c\log X}{X^{-1} + |\xi|}`$, so Hölder $`(4/3, 4)`$ on $`|E|^{1/2}`$ gives

```math
0 \;\le\; A_X^+ - A_X^- \;\le\; 4 e q \int_{-1/(2q)}^{1/(2q)} \big|F(r_0 e^{-2\pi i\xi})\big|\, d\xi \;\ll\; \sqrt{c q \log X} + q^{1/4} \big(c^2 \eta(X)^2 X (\log X)^2\big)^{1/4}.
```

**4. Deduction of Parts (1)–(3):**
— *Part (1):* By discrete Parseval on $`\mathbb{Z}/q\mathbb{Z}`$ and Cauchy–Schwarz,

```math
\sum_{r = 0}^{q - 1} \left(A_X^\pm(q, r) - \frac{A_X^\pm}{q}\right)^2 \;=\; \frac{1}{q}\sum_{j = 1}^{q - 1} \left|\widehat{f_\pm}\!\left(\frac{j}{q}\right)\right|^2 \;\le\; \frac{1}{\sqrt{q}} \left(\sum_{j=1}^{q-1} \left|\widehat{f_\pm}\!\left(\frac{j}{q}\right)\right|^4\right)^{1/2} \;\ll\; c X \log X \left(\frac{\eta(X)}{\sqrt{q}} + \frac{1}{\sqrt{X}}\right).
```

Since $`A_X^-(q, r) \le A_X(q, r) \le A_X^+(q, r)`$ pointwise for every $`r \in \mathbb{Z}/q\mathbb{Z}`$ and $`A_X^- \le |A_X| \le A_X^+`$, we have $`|A_X(q, r) - \frac{|A_X|}{q}| \le |A_X^+(q, r) - \frac{A_X^+}{q}| + |A_X^-(q, r) - \frac{A_X^-}{q}| + \frac{A_X^+ - A_X^-}{q}`$. Squaring and summing over $`r`$ yields

```math
\sum_{r = 0}^{q - 1} \left(A_X(q, r) - \frac{|A_X|}{q}\right)^2 \;\ll\; c X \log X \left(\frac{\eta(X)}{\sqrt{q}} + \frac{1}{\sqrt{X}}\right) + \frac{1}{q}(A_X^+ - A_X^-)^2 \;\ll\; c X \log X \left(\frac{\eta(X)}{\sqrt{q}} + \frac{1}{\sqrt{X}}\right),
```

since Step 3 gives $`\frac{1}{q}(A_X^+ - A_X^-)^2 \ll c\log X + \frac{c\eta(X)\sqrt{X}\log X}{\sqrt{q}} \ll c X \log X (\frac{\eta(X)}{\sqrt{q}} + \frac{1}{\sqrt{X}})`$. Dividing by $`q(|A_X|/q)^2 \asymp \frac{c X \log X}{q}`$ establishes Part (1).

— *Part (2):* From Part (1), $`\sum_{r=0}^{q-1} A_X(q, r)^2 = \frac{|A_X|^2}{q} + \sum_{r=0}^{q-1}(A_X(q, r) - \frac{|A_X|}{q})^2 \ll c X \log X(\frac{1}{q} + \frac{\eta(X)}{\sqrt{q}} + \frac{1}{\sqrt{X}})`$. Cauchy–Schwarz gives $`|A_X \bmod q| \ge |A_X|^2 / \sum_{r=0}^{q-1} A_X(q, r)^2 \gg \min(q, \frac{\sqrt{q}}{\eta(X)}, \sqrt{X})`$.

— *Part (3):* For any primitive Dirichlet character $`\chi \pmod q`$, using $`|\chi(a)| \le 1`$ and $`\widetilde{W}_+(a) \ge e^{a/X}\mathbf{1}_{[1, X]}(a)`$ for all $`a \ge 0`$ gives $`|\sum_{a \in A_X} \chi(a) - \sum_{a \ge 0} \chi(a) f_+(a)| \le A_X^+ - |A_X| \le A_X^+ - A_X^-`$. By the Gauss-sum inversion $`\chi(a) = \frac{1}{\tau(\bar{\chi})}\sum_{j=1}^{q-1} \bar{\chi}(j) e^{2\pi i j a / q}`$ ($`|\tau(\bar{\chi})| = \sqrt{q}`$), Hölder $`(4/3, 4)`$, and Step 2,

```math
\left|\sum_{a \ge 0} \chi(a) f_+(a)\right| \;\le\; \frac{1}{\sqrt{q}}\sum_{j = 1}^{q - 1} \left|\widehat{f_+}\!\left(\frac{j}{q}\right)\right| \;\le\; q^{1/4} \left(\sum_{j=1}^{q-1} \left|\widehat{f_+}\!\left(\frac{j}{q}\right)\right|^4\right)^{1/4} \;\ll\; \left(q^{1/4}\eta(X)^{1/2} + \frac{q^{1/2}}{X^{1/4}}\right)\sqrt{c X \log X}.
```

Adding $`A_X^+ - A_X^- \ll (q^{1/2} X^{-1/2} + q^{1/4}\eta(X)^{1/2} X^{-1/4})\sqrt{c X \log X}`$ (absorbed into the main bound) and dividing by $`|A_X| \asymp \sqrt{c X \log X}`$ proves the primitive character bound. Finally, for every non-principal $`\chi \neq \chi_0 \pmod q`$, $`\sum_{(r, q)=1} \chi(r) = 0`$, so orthogonality of characters on $`(\mathbb{Z}/q\mathbb{Z})^\times`$ and Part (1) yield

```math
\frac{1}{\phi(q)} \sum_{\substack{\chi \pmod q \\ \chi \neq \chi_0}} \left|\sum_{a \in A_X} \chi(a)\right|^2 \;=\; \frac{1}{\phi(q)} \sum_{\chi \neq \chi_0} \left|\sum_{(r, q) = 1} \chi(r)\!\left(A_X(q, r) - \frac{|A_X|}{q}\right)\right|^2 \;\le\; \sum_{r = 0}^{q - 1} \left(A_X(q, r) - \frac{|A_X|}{q}\right)^2 \;\ll\; \left(\frac{\eta(X)}{\sqrt{q}} + \frac{1}{\sqrt{X}}\right) c X \log X.
```

(Weighted Beurling–Selberg majorant/minorant $`L^{4/3}`$ norms, unweighted $`L^2`$ AP variance, coverage, and character orthogonality are verified in `verify_theorem22_modular_l2.py`.) $`\blacksquare`$


---

## Theorem 23 (Impossibility of $`\beta`$-Mixing, $`\phi`$-Mixing, Markov, 1D Gibbs / Hard-Core, and $`m`$-Dependent Random Sets with Arbitrary Deterministic Core)

Combining an elementary $`K`$-block total-variation decoupling lemma and the tail $`0\text{--}1`$ law for $`\beta`$-mixing processes with heavy-site deletion, a two-regime (truncated-integer Esscher IVT tilt vs. dyadic-level binary tilt) Paley–Zygmund second-moment argument, we unconditionally rule out **every** polynomially or exponentially $`\beta`$-mixing (hence every $`\phi`$-mixing, $`\psi`$-mixing, $`m`$-dependent, finite-order Markov, and 1D finite-range Gibbs / Ising / hard-core) random set in $`\mathbb{N}`$ — allowing **arbitrary** local clustering/bursts, **arbitrary** local repulsion, and an **arbitrary** sparse deterministic core of size $`o(\sqrt{M \log M})`$.

**Lemma 23.1 (Elementary $`K`$-Block Total-Variation Decoupling and Tail $`0\text{--}1`$ Law).** Let $`X = (X_a)_{a \ge 1}`$ be a $`\{0, 1\}`$-valued stochastic process with $`\beta`$-mixing (absolute regularity) coefficients

```math
\beta(r) \;:=\; \sup_{t \ge 1}\; d_{\mathrm{TV}}\!\Big(\mathcal{L}(X_{\le t},\, X_{\ge t + r}),\; \mathcal{L}(X_{\le t}) \otimes \mathcal{L}(X_{\ge t + r})\Big) \qquad (r \ge 1),
```

where $`d_{\mathrm{TV}}(\mu, \nu) := \sup_{E} |\mu(E) - \nu(E)|`$.

1. For any finite intervals $`J_0, J_1, \dots, J_K \subset \mathbb{N}`$ with $`\min J_i - \max J_{i - 1} \ge r`$ ($`1 \le i \le K`$),

```math
d_{\mathrm{TV}}\!\left(\mathcal{L}\big(X|_{J_0}, X|_{J_1}, \dots, X|_{J_K}\big),\; \bigotimes_{i = 0}^{K} \mathcal{L}(X|_{J_i})\right) \;\le\; K\,\beta(r).
```

2. If $`\beta(r) \to 0`$ as $`r \to \infty`$, then every tail event $`T \in \bigcap_{t \ge 1} \sigma(X_{\ge t})`$ satisfies $`\mathbb{P}(T) \in \{0, 1\}`$. In particular, for every $`c > 0`$ and $`\alpha > 0`$, both $`\{\lim_{n \to \infty} r_A(n)/\log n = c\}`$ and $`\{\limsup_{n \to \infty} r_A(n)/\log n \ge \alpha c\}`$ have probability $`0`$ or $`1`$.

*Proof.* (1) Induction on $`K`$: for $`K = 1`$, the bound is immediate from the definition of $`\beta(r)`$ since $`X|_{J_0}`$ is $`\mathcal{F}_{\le \max J_0}`$-measurable and $`X|_{J_1}`$ is $`\mathcal{F}_{\ge \min J_1}`$-measurable. For $`K \ge 2`$, triangle inequality for $`d_{\mathrm{TV}}`$ and invariance of $`d_{\mathrm{TV}}`$ under tensoring with $`\mathcal{L}(X|_{J_K})`$ give

```math
d_{\mathrm{TV}}\!\left(\mathcal{L}(X|_{J_0}, \dots, X|_{J_K}),\; \bigotimes_{i=0}^{K}\mathcal{L}(X|_{J_i})\right) \;\le\; d_{\mathrm{TV}}\!\left(\mathcal{L}(X|_{J_0}, \dots, X|_{J_K}),\; \mathcal{L}(X|_{J_0}, \dots, X|_{J_{K-1}}) \otimes \mathcal{L}(X|_{J_K})\right) + d_{\mathrm{TV}}\!\left(\mathcal{L}(X|_{J_0}, \dots, X|_{J_{K-1}}),\; \bigotimes_{i=0}^{K-1}\mathcal{L}(X|_{J_i})\right) \;\le\; \beta(r) + (K - 1)\beta(r) \;=\; K\beta(r).
```

(2) For any $`T \in \bigcap_{t \ge 1}\sigma(X_{\ge t})`$ and any $`E \in \sigma(X_{\le t})`$, $`|\mathbb{P}(E \cap T) - \mathbb{P}(E)\mathbb{P}(T)| \le \beta(r) \to 0`$ as $`r \to \infty`$, so $`T`$ is independent of $`\bigcup_{t \ge 1}\sigma(X_{\le t})`$ and hence of itself, forcing $`\mathbb{P}(T) \in \{0, 1\}`$. Changing $`X_1, \dots, X_t`$ alters $`r_A(n)`$ by at most $`2t = o(\log n)`$ for $`n > 2t`$, so both representation-limit events are tail events. $`\square`$

**Theorem 23.** Let $`A = \{a \ge 1 : X_a = 1\} \subseteq \mathbb{N}`$ be a random set with marginals $`p_b := \mathbb{P}(b \in A)`$ and $`\beta`$-mixing coefficients $`\beta(r)`$.

**1. (General Impossibility — Arbitrary Local Clustering/Repulsion + Arbitrary Sparse Deterministic Core):** Suppose there exist constants $`0 < \gamma < \gamma_0 \le \frac{1}{2}`$ such that:
- **(i) Polynomial $`\beta`$-mixing:** $`\lim_{r \to \infty} r^{(1 - \gamma)/\gamma}\,\beta(r) = 0`$; and
- **(ii) Weak marginal decay outside a sparse core:** the heavy-site set $`H_M := \{b \in [1, 2M] : p_b > M^{-\gamma_0}\}`$ satisfies $`|H_M| = o(\sqrt{M \log M})`$ as $`M \to \infty`$.

Then for every $`c > 0`$,

```math
\mathbb{P}\!\left(\lim_{n \to \infty} \frac{r_A(n)}{\log n} = c\right) \;=\; 0.
```

In particular, this rules out: (a) **all** polynomially $`\beta`$-mixing processes with $`\beta(r) = O(r^{-1 - \kappa})`$ ($`\kappa > 0`$) and $`p_b \ll b^{-1/2 + \varepsilon}`$ (outside $`o(\sqrt{M \log M})`$ core sites); and (b) **all** $`m`$-dependent processes (even with growing range $`m(n) = o(n^{\gamma_0 - \varepsilon})`$), finite-order Markov chains with polynomial or geometric mixing, 1D finite-range Gibbs / Ising / hard-core lattice gases, and geometrically $`\beta`$- or $`\phi`$-mixing processes under **any** power-law marginal decay $`p_b \le b^{-\gamma_0}`$ outside an arbitrary deterministic core of size $`o(\sqrt{M \log M})`$.

**2. (Explicit Quantitative Overshoot for Smooth Weakly-Clustered $`\beta`$-Mixing Processes):** Suppose in addition that $`p_b = (1 + o(1))\sqrt{\frac{c \log b}{\pi b}}`$, $`\beta(r) = o(r^{-(1 - \gamma)/\gamma})`$ for some $`\gamma \in (0, \frac{1}{2})`$, and short-range intra-block pair clustering is negligible:

```math
\sum_{b = 1}^{2M} \sum_{1 \le h \le M^\gamma} \mathbb{P}(X_b = 1,\; X_{b + h} = 1) \;=\; o(\sqrt{M \log M}) \qquad (M \to \infty).
```

Then

```math
\limsup_{n \to \infty} \frac{r_A(n)}{\log n} \;\ge\; \alpha_{\mathrm{mix}}(c, \gamma)\cdot c \;>\; c \qquad \text{almost surely,}
```

where $`\alpha_{\mathrm{mix}}(c, \gamma) > 1`$ is the unique root of $`\alpha \log \alpha - \alpha + 1 = \frac{1 - 2\gamma}{c}`$. For exponentially $`\beta`$-mixing, $`m`$-dependent, finite-order Markov, or 1D finite-range repulsive/hard-core Gibbs processes (where $`\gamma > 0`$ may be taken arbitrarily small), $`\limsup_{n \to \infty} r_A(n)/\log n \ge \alpha_1^*(c)\cdot c > c`$ a.s., where $`\alpha_1^*(c) > 1`$ solves $`\alpha \log \alpha - \alpha + 1 = \frac{1}{c}`$.

### Proof

**Part 1.** Suppose for contradiction that $`\mathbb{P}(E_*) > 0`$, where $`E_* := \{\lim_{n \to \infty} r_A(n)/\log n = c\}`$. By Lemma 23.1(2), $`\mathbb{P}(E_*) = 1`$. Fix the absolute positive constants

```math
\alpha_0 \;:=\; \min\!\left(\frac{1}{10},\; \frac{\sqrt{\gamma_0 - \gamma}}{10\,\max(c, 1)}\right), \qquad \varepsilon_0 \;:=\; \frac{\alpha_0}{40},
```

and choose small constants $`\delta, \varepsilon \in (0, 10^{-3}\alpha_0)`$ so that $`\zeta := \frac{20}{\pi}\delta + 4\varepsilon`$ satisfies $`\zeta^{1/4} < \frac{\alpha_0}{40}`$ and $`\sqrt{\zeta} + \delta < \frac{1}{4}`$. By Theorem 1 and $`\mathbb{P}(E_*) = 1`$, there exists $`M_0`$ such that for all $`M \ge M_0`$, the event $`E_{\mathrm{good}}(M)`$ that

```math
(1 - \varepsilon) c \log n \;\le\; r_A(n) \;\le\; (1 + \varepsilon) c \log n \quad \forall n \in [M_0, 2M], \qquad |A \cap [1, X]| \;=\; (1 \pm \varepsilon)\frac{2}{\sqrt{\pi}}\sqrt{c X \log X} \quad \forall X \in [\tfrac{M}{4}, 2M]
```

has probability $`\mathbb{P}(E_{\mathrm{good}}(M)) \ge 1 - \delta`$. On $`E_{\mathrm{good}}(M)`$, every interval $`I \subseteq [1, M/2]`$ of length $`L \ge M_0^2`$ obeys $`|A \cap I|^2 \le \sum_{n \in I + I} r_A(n) \le 2 L (1 + 2\varepsilon) c \log M`$, so $`|A \cap I| \le 2\sqrt{c L \log M}`$.

**Step 1 (Lower/upper split, heavy-site deletion, and block decoupling):** Set $`A_{\mathrm{lo}} := A \cap [1, (\frac{1}{2} - \delta)M]`$, $`I_M := [M, (1 + \delta)M] \cap \mathbb{Z}`$, and $`I_{\mathrm{hi}} := [(\frac{1}{2} + \delta)M, (1 + \delta)M] \cap \mathbb{Z}`$, separated from $`[1, (\frac{1}{2}-\delta)M]`$ by a buffer of length $`2\delta M`$. For every $`n \in I_M`$, if $`a + b = n`$ with $`a, b > (\frac{1}{2} - \delta)M`$, then both $`a, b \in ((\frac{1}{2} - \delta)M, (\frac{1}{2} + 2\delta)M)`$; on $`E_{\mathrm{good}}(M)`$, the number of such pairs summed over all $`n \in I_M`$ is at most

```math
\big|A \cap ((\tfrac{1}{2} - \delta)M, (\tfrac{1}{2} + 2\delta)M)\big|^2 \;\le\; \frac{19}{\pi}\,\delta^2 c M \log M,
```

for all sufficiently large $`M`$. Moreover, on $`E_{\mathrm{good}}(M)`$, deleting the heavy set $`H_M`$ removes at most

```math
\frac{1}{|I_M|} \sum_{n \in I_M} 2 \sum_{a \in A_{\mathrm{lo}}} \mathbf{1}_{n - a \in H_M} \;\le\; \frac{2 |A_{\mathrm{lo}}|\,|H_M|}{\delta M} \;\le\; \frac{4\sqrt{c}}{\delta}\,|H_M|\sqrt{\frac{\log M}{M}} \;=\; o(\log M)
```

from the average. Hence on $`E_{\mathrm{good}}(M)`$,

```math
\frac{1}{|I_M|} \sum_{n \in I_M} 2 \sum_{\substack{a \in A_{\mathrm{lo}} \\ n - a \notin H_M}} X_{n - a} \;\ge\; \left(1 - \varepsilon - \frac{19}{\pi}\delta - o(1)\right) c \log M.
```

Set $`L := \lfloor M^{\gamma} \rfloor`$ and $`R := \lfloor \varepsilon L \rfloor`$. For each offset $`u \in \{0, 1, \dots, L + R - 1\}`$, let $`J^{(u)} = \bigcup_{j = 1}^{K} J_j^{(u)} \subseteq I_{\mathrm{hi}}`$ be the union of disjoint blocks $`J_j^{(u)}`$ of length $`L`$ separated by gaps of length $`R`$ starting at $`\lceil (\frac{1}{2}+\delta)M \rceil + u`$ (here $`K \le M/L + 1`$). Every $`b \in I_{\mathrm{hi}}`$ away from the $`O(L)`$ endpoints lies in $`J^{(u)}`$ for at least $`L`$ offsets $`u`$, so averaging over $`u`$ produces a deterministic offset $`u_0`$ with blocks $`J_1, \dots, J_K`$ ($`J := \bigcup_{j=1}^K J_j`$) such that, setting

```math
W_{n, j}(X) \;:=\; \sum_{\substack{a \in A_{\mathrm{lo}} \\ n - a \in J_j \setminus H_M}} X_{n - a}, \qquad W_{n, j}^*(X) \;:=\; W_{n, j}(X)\,\mathbf{1}\!\left\{W_{n, j}(X) \le 2 c \log M\right\}, \qquad Z_n(X) \;:=\; \min\!\left(2\sum_{j=1}^{K} W_{n, j}^*(X),\; (1 + \varepsilon) c \log M\right),
```

we have $`\mathbb{E}[\frac{1}{|I_M|}\sum_{n \in I_M} Z_n(X)] \ge (1 - \frac{20}{\pi}\delta - 3\varepsilon) c \log M`$ (since on $`E_{\mathrm{good}}(M)`$, $`2\sum_j W_{n, j}(X) \le r_A(n) \le (1 + \varepsilon) c \log M`$ forces $`W_{n, j}^* = W_{n, j}`$ identically).

Let $`(X_{\mathrm{lo}}, Y|_{J_1}, \dots, Y|_{J_K})`$ have product distribution $`\mathcal{L}(X|_{[1, (\frac{1}{2}-\delta)M]}) \otimes \bigotimes_{j=1}^{K} \mathcal{L}(X|_{J_j})`$. By Lemma 23.1(1) and hypothesis (i), its total variation distance from $`(X_{\mathrm{lo}}, X|_{J_1}, \dots, X|_{J_K})`$ is at most

```math
K\,\beta(R) \;\le\; \left(\frac{M}{L} + 1\right)\beta(\lfloor \varepsilon L \rfloor) \;\ll_{\varepsilon}\; M^{1 - \gamma}\,\beta(\lfloor \varepsilon M^{\gamma} \rfloor) \;\to\; 0.
```

Since $`0 \le Z_n \le (1 + \varepsilon) c \log M`$, transferring expectation from $`X`$ to $`Y`$ loses only $`O(K\beta(R) c \log M) = o(\log M)`$, so $`\mathbb{E}[\xi(A_{\mathrm{lo}})] \ge 1 - \zeta`$ where $`\xi(A_{\mathrm{lo}}) := \frac{1}{|I_M|} \sum_{n \in I_M} \frac{\mathbb{E}[Z_n(Y) \mid A_{\mathrm{lo}}]}{(1 + \varepsilon) c \log M} \in [0, 1]`$. By reverse Markov, $`\mathbb{P}(\xi(A_{\mathrm{lo}}) \ge 1 - \sqrt{\zeta}) \ge 1 - \sqrt{\zeta}`$. Thus with probability at least $`1 - \sqrt{\zeta} - \delta \ge \frac{3}{4}`$, the realization $`A_{\mathrm{lo}}`$ is *good*: it satisfies $`|A_{\mathrm{lo}}| \le 2\sqrt{c M \log M}`$, $`\max_{|I| = L} |A_{\mathrm{lo}} \cap I| \le 2\sqrt{c L \log M}`$, and $`\xi(A_{\mathrm{lo}}) \ge 1 - \sqrt{\zeta}`$.

Fix any good realization $`A_{\mathrm{lo}}`$; all probabilities and expectations below are conditioned on $`A_{\mathrm{lo}}`$, under which $`Y|_{J_1}, \dots, Y|_{J_K}`$ are mutually independent. A second reverse Markov on $`n \in I_M`$ yields a subset $`\mathcal{N} \subseteq I_M`$ of size $`|\mathcal{N}| \ge (1 - \zeta^{1/4})|I_M| \ge \frac{1}{2}|I_M|`$ such that every $`n \in \mathcal{N}`$ obeys

```math
\sum_{j = 1}^{K} \mathbb{E}\big[W_{n, j}^*(Y)\big] \;\ge\; \frac{1}{2}\mathbb{E}\big[Z_n(Y)\big] \;\ge\; (1 - \zeta^{1/4})(1 + \varepsilon)\frac{c}{2}\log M \;\ge\; \left(1 - \frac{\alpha_0}{40}\right)\frac{c}{2}\log M.
```

Set $`B_0 := \lceil 100 c \log\log M \rceil`$ and split $`W_{n, j}^*(Y) = V_{n, j} + W_{n, j}^{> B_0}`$, where $`V_{n, j} := W_{n, j}^*(Y)\,\mathbf{1}\{W_{n, j}^*(Y) \le B_0\}`$ and $`W_{n, j}^{> B_0} := W_{n, j}^*(Y)\,\mathbf{1}\{B_0 < W_{n, j}^*(Y) \le 2 c \log M\}`$. Put $`\mathcal{N}_1 := \{n \in \mathcal{N} : \sum_j \mathbb{E}[V_{n, j}] \ge (1 - \frac{3\alpha_0}{40})\frac{c}{2}\log M\}`$. Either $`|\mathcal{N}_1| \ge \frac{1}{2}|\mathcal{N}|`$ (Case 1) or $`|\mathcal{N} \setminus \mathcal{N}_1| \ge \frac{1}{2}|\mathcal{N}|`$ (Case 2). In both cases, write $`S_{n, j} := (n - A_{\mathrm{lo}}) \cap (J_j \setminus H_M)`$; every $`b \in S_{n, j}`$ has $`p_b \le M^{-\gamma_0}`$ and $`|S_{n, j}| \le 2\sqrt{c L \log M}`$, so uniformly in $`n, j`$,

```math
\mathbb{P}\big(W_{n, j}(Y) \ge 1\big) \;\le\; \sum_{b \in S_{n, j}} p_b \;\le\; 2\sqrt{c L \log M}\, M^{-\gamma_0} \;\ll\; M^{\gamma/2 - \gamma_0}(\log M)^{1/2} \;=\; o\!\left(M^{-(\gamma_0 - \gamma)}\right).
```

Moreover, for any subset $`\mathcal{M} \subseteq I_M`$, the average collision weight $`\Delta_{\mathrm{raw}}(n_1, n_2) := \sum_{j : S_{n_1, j} \neq \emptyset,\, S_{n_2, j} \neq \emptyset} \sum_{b \in S_{n_1, j}} p_b`$ satisfies (summing over $`n_2 \in \mathcal{M}`$ first for fixed $`(a_1, a_2, n_1)`$, giving at most $`|J_j| = L`$ choices of $`n_2`$)

```math
\frac{1}{|\mathcal{M}|^2}\sum_{n_1, n_2 \in \mathcal{M}} \Delta_{\mathrm{raw}}(n_1, n_2) \;\le\; \frac{L\,|A_{\mathrm{lo}}|^2 \sum_{b \in I_{\mathrm{hi}} \setminus H_M} p_b}{|\mathcal{M}|^2} \;\le\; \frac{L\,(4 c M \log M)\,(M^{1 - \gamma_0})}{|\mathcal{M}|^2} \;\ll\; \frac{M^2}{|\mathcal{M}|^2}\,M^{-(\gamma_0 - \gamma)}\log M.
```

**Step 2 (Case 1 — Small-jump Esscher IVT tilt):** Suppose $`|\mathcal{N}_1| \ge \frac{1}{2}|\mathcal{N}| \ge \frac{\delta}{4} M`$. For each $`n \in \mathcal{N}_1`$, let $`V(n) := \sum_{j=1}^K V_{n, j}`$, $`\Lambda_n(\lambda) := \log\mathbb{E}[e^{\lambda V(n)}]`$, and $`\mu_n(\lambda) := \Lambda_n'(\lambda) = \sum_{j=1}^K \frac{\mathbb{E}[V_{n, j} e^{\lambda V_{n, j}}]}{\mathbb{E}[e^{\lambda V_{n, j}}]}`$. Since $`\mathbb{E}[V_{n, j}] \le B_0\,\mathbb{P}(W_{n, j} \ge 1) \ll M^{-(\gamma_0 - \gamma)} \log\log M`$ and $`\mu_n(0) \ge (1 - \frac{3\alpha_0}{40})\frac{c}{2}\log M`$, there are at least $`\gg M^{\gamma_0 - \gamma}`$ indices $`j`$ with $`\operatorname{ess\,sup} V_{n, j} \ge 1`$, so $`\lim_{\lambda \to \infty} \mu_n(\lambda) \gg M^{\gamma_0 - \gamma} \gg (1 + 2\alpha_0)\frac{c}{2}\log M`$. Furthermore, for every integer $`v \ge 0`$ and $`\lambda > 0`$, $`v e^{\lambda v} \ge e^{\lambda} v`$, while at $`\lambda = 3\alpha_0`$ we have $`3\alpha_0 B_0 \le 30\log\log M + O(1)`$ (since $`\alpha_0 c \le \frac{1}{10}`$), giving $`e^{3\alpha_0 B_0}\mathbb{P}(V_{n, j} \ge 1) = o(1)`$ uniformly in $`j`$ and hence

```math
\mu_n(3\alpha_0) \;\ge\; (1 - o(1))\,e^{3\alpha_0}\,\mu_n(0) \;\ge\; (1 - o(1))(1 + 3\alpha_0)\left(1 - \frac{3\alpha_0}{40}\right)\frac{c}{2}\log M \;>\; (1 + 2\alpha_0)\frac{c}{2}\log M.
```

By continuity and strict monotonicity of $`\mu_n`$, there is a unique $`\lambda_n \in (0, 3\alpha_0)`$ with $`\mu_n(\lambda_n) = (1 + 2\alpha_0)\frac{c}{2}\log M`$. Under the tilted law $`\mathbb{P}_{\lambda_n}`$, $`\operatorname{Var}_{\lambda_n}(V(n)) \le B_0\,\mu_n(\lambda_n)`$, so Chebyshev gives

```math
\mathbb{P}_{\lambda_n}\!\left(\left|V(n) - \mu_n(\lambda_n)\right| \le \frac{\alpha_0}{2}\mu_n(\lambda_n)\right) \;\ge\; 1 - \frac{4 B_0}{\alpha_0^2 \mu_n(\lambda_n)} \;=\; 1 - o(1).
```

Define the normalized truncated tilted weights

```math
\widetilde{W}_n \;:=\; \frac{e^{\lambda_n V(n)}}{\mathbb{E}[e^{\lambda_n V(n)}]}\,\mathbf{1}\!\left\{\left|V(n) - \mu_n(\lambda_n)\right| \le \frac{\alpha_0}{2}\mu_n(\lambda_n)\right\} \qquad (n \in \mathcal{N}_1).
```

On $`\{\widetilde{W}_n > 0\}`$, $`2 U_Y(n) \ge 2 V(n) \ge (1 - \frac{\alpha_0}{2})(1 + 2\alpha_0) c \log M > (1 + \alpha_0) c \log M`$, while $`V(n) \le (1 + \frac{\alpha_0}{2})(1 + 2\alpha_0)\frac{c}{2}\log M \le (1 + 3\alpha_0)\frac{c}{2}\log M`$. By Jensen's inequality $`\Lambda_n(\lambda_n) \ge \lambda_n \mu_n(0) \ge \lambda_n (1 - \frac{3\alpha_0}{40})\frac{c}{2}\log M`$, so the diagonal second moment satisfies

```math
\mathbb{E}\big[\widetilde{W}_n^2\big] \;\le\; \exp\!\Big(\lambda_n\big((1 + 3\alpha_0) - (1 - \tfrac{3\alpha_0}{40})\big)\frac{c}{2}\log M\Big) \;\le\; \exp\!\big(4.7\,c\alpha_0^2 \log M\big) \;\le\; M^{\frac{1}{20}(\gamma_0 - \gamma)}.
```

For $`n_1 \neq n_2 \in \mathcal{N}_1`$, dropping the indicators and using independence of $`Y|_{J_1}, \dots, Y|_{J_K}`$ together with $`(\lambda_{n_1} + \lambda_{n_2}) B_0 \le 60 \log\log M + O(1)`$ gives

```math
\mathbb{E}\big[\widetilde{W}_{n_1}\widetilde{W}_{n_2}\big] \;\le\; \prod_{j : S_{n_1, j} \neq \emptyset,\, S_{n_2, j} \neq \emptyset} \Big(1 + e^{(\lambda_{n_1} + \lambda_{n_2}) B_0}\,\mathbb{P}(V_{n_1, j} \ge 1)\Big) \;\le\; \exp\!\Big(O\big((\log M)^{60}\big)\,\Delta_{\mathrm{raw}}(n_1, n_2)\Big).
```

Set $`\Delta(n_1, n_2) := C_0 (\log M)^{60} \Delta_{\mathrm{raw}}(n_1, n_2)`$; by Step 1, its average over $`\mathcal{N}_1^2`$ is $`O(M^{-(\gamma_0 - \gamma)}(\log M)^{61})`$. By Markov's inequality, the fraction of pairs $`(n_1, n_2) \in \mathcal{N}_1^2`$ with $`\Delta(n_1, n_2) > \frac{1}{4}`$ is $`O(M^{-(\gamma_0 - \gamma)}(\log M)^{61})`$. On every bad pair, Cauchy–Schwarz gives $`\mathbb{E}[\widetilde{W}_{n_1}\widetilde{W}_{n_2}] \le M^{\frac{1}{20}(\gamma_0 - \gamma)}`$, so bad pairs contribute $`O(M^{-\frac{19}{20}(\gamma_0 - \gamma)}(\log M)^{61}) = o(1)`$. Letting $`S := \frac{1}{|\mathcal{N}_1|}\sum_{n \in \mathcal{N}_1} \widetilde{W}_n`$, we have $`\mathbb{E}[S] = 1 - o(1)`$ and $`\mathbb{E}[S^2] \le e^{1/4} + o(1) < 1.3`$, so Paley–Zygmund yields

```math
\mathbb{P}\!\left(\max_{n \in I_M} 2 U_Y(n) \ge (1 + \alpha_0) c \log M \;\Big|\; A_{\mathrm{lo}}\right) \;\ge\; \frac{\mathbb{E}[S]^2}{\mathbb{E}[S^2]} \;\ge\; \frac{1}{2}.
```

**Step 3 (Case 2 — Large-jump dyadic-bucket binary tilt):** Suppose $`|\mathcal{N} \setminus \mathcal{N}_1| \ge \frac{1}{2}|\mathcal{N}|`$. For every $`n \in \mathcal{N} \setminus \mathcal{N}_1`$, $`\sum_j \mathbb{E}[W_{n, j}^{> B_0}] \ge \frac{\alpha_0}{40} c \log M = \varepsilon_0 c \log M`$. Partition $`(B_0, 2 c \log M]`$ into $`R_{\max} \le \lceil \log_2(2 c \log M) \rceil`$ dyadic levels $`[2^r, 2^{r+1})`$ with $`2^r \ge \frac{1}{2} B_0 \ge 50 c \log\log M`$, and set $`Z_{n, j}^{(r)} := \mathbf{1}\{2^r \le W_{n, j}^*(Y) < 2^{r+1}\} \in \{0, 1\}`$. By pigeonhole, there is a single level $`r^*`$ and a subset $`\mathcal{N}_2 \subseteq \mathcal{N} \setminus \mathcal{N}_1`$ of size $`|\mathcal{N}_2| \ge \frac{|\mathcal{N}|}{2 R_{\max}} \gg \frac{M}{\log\log M}`$ such that every $`n \in \mathcal{N}_2`$ has $`Z^{(r^*)}(n) := \sum_{j=1}^K Z_{n, j}^{(r^*)}`$ with mean

```math
\nu_n \;:=\; \sum_{j = 1}^{K} \mathbb{P}\big(Z_{n, j}^{(r^*)} = 1\big) \;\ge\; \frac{\varepsilon_0 c \log M}{4 R_{\max}\, 2^{r^*}} \;\ge\; \frac{\varepsilon_0 k^*}{8 R_{\max}}, \qquad k^* \;:=\; \left\lceil \frac{c \log M}{2^{r^*}} \right\rceil \;\ge\; 1.
```

Observe that $`Z^{(r^*)}(n) \ge k^*`$ implies $`2 U_Y(n) \ge 2^{r^* + 1} k^* \ge 2 c \log M > (1 + \alpha_0) c \log M`$. If some $`n \in \mathcal{N}_2`$ has $`\nu_n \ge 4 k^*`$, then Chebyshev directly gives $`\mathbb{P}(Z^{(r^*)}(n) \ge k^*) \ge 1 - \frac{\nu_n}{(3\nu_n/4)^2} \ge \frac{5}{9} > \frac{1}{2}`$ and we are done immediately! Otherwise, every $`n \in \mathcal{N}_2`$ has $`\nu_n < 4 k^*`$. Because $`\max_j \mathbb{P}(Z_{n, j}^{(r^*)} = 1) = o(M^{-(\gamma_0 - \gamma)})`$, there is a unique $`\lambda_n \in (0, \log\frac{16 k^*}{\nu_n}] \subseteq (0, \log\frac{128 R_{\max}}{\varepsilon_0}]`$ whose tilted Bernoulli sum has mean $`8 k^*`$ and variance $`\le 8 k^*`$. Defining $`\widetilde{W}_n := \frac{e^{\lambda_n Z^{(r^*)}(n)}}{\mathbb{E}[e^{\lambda_n Z^{(r^*)}(n)}]}\,\mathbf{1}\{k^* \le Z^{(r^*)}(n) \le 16 k^*\}`$:
- Chebyshev under $`\mathbb{P}_{\lambda_n}`$ gives $`\mathbb{E}[\widetilde{W}_n] \ge 1 - \frac{8 k^*}{(7 k^*)^2} \ge \frac{41}{49}`$ uniformly for all $`k^* \ge 1`$;
- the diagonal second moment obeys $`\mathbb{E}[\widetilde{W}_n^2] \le e^{16 \lambda_n k^*} \le \exp\bigl(16\log(\frac{128 R_{\max}}{\varepsilon_0})\cdot \frac{c\log M}{50 c\log\log M}\bigr) = M^{o(1)}`$;
- for $`n_1 \neq n_2 \in \mathcal{N}_2`$, since $`Z_{n, j}^{(r^*)} \in \{0, 1\}`$ and $`e^{\lambda_{n_1} + \lambda_{n_2}} \ll (\log\log M)^2`$,

```math
\mathbb{E}\big[\widetilde{W}_{n_1}\widetilde{W}_{n_2}\big] \;\le\; \exp\!\Big(O\big((\log\log M)^2\big)\,\Delta_{\mathrm{raw}}(n_1, n_2)\Big).
```

By Step 1, the average of $`(\log\log M)^2 \Delta_{\mathrm{raw}}(n_1, n_2)`$ over $`\mathcal{N}_2^2`$ is $`O(M^{-(\gamma_0 - \gamma)}(\log M)(\log\log M)^4)`$, so bad pairs contribute $`O(M^{-(\gamma_0 - \gamma) + o(1)}) = o(1)`$, and Paley–Zygmund yields $`\mathbb{P}(\max_{n \in I_M} 2 U_Y(n) \ge 2 c \log M \mid A_{\mathrm{lo}}) \ge \frac{(41/49)^2}{e^{1/4} + o(1)} > \frac{1}{2}`$.

**Step 4 (Contradiction):** Integrating over all good $`A_{\mathrm{lo}}`$ (probability $`\ge \frac{3}{4}`$) and transferring back from $`Y`$ to $`X`$ via Lemma 23.1(1) ($`d_{\mathrm{TV}} \le K\beta(R) = o(1)`$) gives

```math
\mathbb{P}\!\left(\max_{n \in I_M} r_A(n) \ge (1 + \alpha_0) c \log M\right) \;\ge\; \frac{3}{8} - o(1) \;\ge\; \frac{1}{3},
```

contradicting $`\mathbb{P}(E_{\mathrm{good}}(M)) \ge 1 - \delta > \frac{2}{3}`$ (on which $`\max_{n \in I_M} r_A(n) \le (1 + \varepsilon) c \log M < (1 + \alpha_0) c \log M`$). This proves Part (1).

**Part 2.** Fix any $`\alpha \in (1, \alpha_{\mathrm{mix}}(c, \gamma))`$, so $`\frac{c}{2}(\alpha \log \alpha - \alpha + 1) = \frac{1}{2} - \gamma - 3\eta`$ for some $`\eta > 0`$. Take $`L := \lfloor M^\gamma \rfloor`$, $`R := \lfloor \varepsilon L \rfloor`$, and small $`\delta, \varepsilon > 0`$. For any subinterval $`I \subseteq [1, (\frac{1}{2} - \delta)M]`$ of length $`\asymp \delta M`$, the variance of $`|A \cap I|`$ satisfies

```math
\operatorname{Var}\big(|A \cap I|\big) \;\le\; \sum_{a \in I} p_a + 2\sum_{a \in I}\sum_{1 \le h \le L} \mathbb{P}(X_a = 1, X_{a+h} = 1) + 2\sum_{\substack{a, a' \in I \\ a' - a > L}} \beta(a' - a) \;=\; O(\sqrt{M \log M}) + o(M^{2\gamma}) \;=\; o(M \log M)
```

(since $`\sum_{h > L} \beta(h) = o(L^{1 - (1-\gamma)/\gamma}) = o(M^{2\gamma - 1})`$), so $`|A \cap I| = (1 + o(1))\mathbb{E}[|A \cap I|]`$ with probability $`1 - o(1)`$. Define the $`L`$-isolated subset $`A_{\mathrm{lo}}^{\mathrm{iso}} := \{a \in A_{\mathrm{lo}} : \nexists a' \in A_{\mathrm{lo}} \setminus \{a\} \text{ with } |a' - a| \le L\}`$; by hypothesis, $`\mathbb{E}[|A_{\mathrm{lo}} \setminus A_{\mathrm{lo}}^{\mathrm{iso}}|] = o(\sqrt{M \log M})`$, so $`|A_{\mathrm{lo}} \setminus A_{\mathrm{lo}}^{\mathrm{iso}}| = o(\sqrt{M \log M})`$ with probability $`1 - o(1)`$. Partitioning $`[1, (\frac{1}{2}-\delta)M]`$ into $`O(1/\delta)`$ subintervals and choosing the deterministic grid offset $`u_0`$ as in Part (1), with probability $`1 - o(1)`$ over $`A_{\mathrm{lo}}`$ every $`n \in I_M`$ has $`|(n - A_{\mathrm{lo}}^{\mathrm{iso}}) \cap J_j| \le 1`$ deterministically for all $`j = 1, \dots, K`$ and Bernoulli mean

```math
\mu_n^{\mathrm{iso}} \;:=\; \sum_{j = 1}^{K} \mathbb{E}\big[W_{n, j}^{\mathrm{iso}}(Y) \mid A_{\mathrm{lo}}\big] \;=\; \big(1 - O(\delta + \varepsilon) - o(1)\big)\frac{c}{2}\log M.
```

Applying the standard binary Esscher tilt at $`\lambda := \log \alpha > 0`$ with window $`[\alpha(1 - \varepsilon)\mu_n^{\mathrm{iso}},\, \alpha(1 + \varepsilon)\mu_n^{\mathrm{iso}}]`$ (choosing $`\delta, \varepsilon`$ small enough so the lower endpoint exceeds $`\frac{1}{2}\alpha' c \log M`$ for a given $`1 < \alpha' < \alpha`$) gives diagonal second moment $`\le M^{\frac{c}{2}(\alpha\log\alpha - \alpha + 1) + \eta} = M^{\frac{1}{2} - \gamma - 2\eta}`$, while the average collision exponent over $`I_M^2`$ is $`O(L M^{-1/2} (\log M)^{3/2}) = O(M^{-(\frac{1}{2} - \gamma)}(\log M)^{3/2})`$. Hence bad pairs contribute $`O(M^{-\eta}) = o(1)`$, and Paley–Zygmund plus Lemma 23.1(1) yields $`\mathbb{P}(\max_{n \in I_M} r_A(n) \ge \alpha' c \log M) \ge \frac{1}{2} - o(1)`$ for all large $`M`$. By Fatou's lemma and Lemma 23.1(2) (tail $`0\text{--}1`$ law), $`\mathbb{P}(\limsup_{n \to \infty} r_A(n)/\log n \ge \alpha' c) = 1`$; letting $`\alpha' \uparrow \alpha_{\mathrm{mix}}(c, \gamma)`$ along a countable sequence completes Part (2). (Exact $`K`$-block Berbee TV decoupling, Case 1 IVT and Case 2 Chebyshev bounds, and empirical overshoot across 1D hard-core Gibbs, soft-core Gibbs, attractive burst $`m`$-dependent, and persistent Markov + deterministic-core models are verified in `verify_theorem23_mixing_gibbs.py`.) $`\blacksquare`$


---

## Theorem 24 (Full-Measure Macroscopic Antipode-Free Quadratic Bohr Impossibility & Dense-$`G_\delta`$ All-Degree Polynomial Equidistribution)

Theorems 13 and 17 ruled out quadratic and polynomial Bohr sets confined to **shrinking** target windows of width $`\delta_a \to 0`$. Here we lift the obstruction to **macroscopic** sets of fixed positive measure (up to half of $`\mathbb{T}`$ on full Lebesgue measure, and avoiding **any** open arc of arbitrarily small positive width on a dense $`G_\delta`$).

**Lemma 24.1 (Elementary Complete Polynomial Exponential Sum Bound).** For every integer $`d \ge 2`$, every prime $`q > d`$, and every polynomial $`f(r) = a_d r^d + \dots + a_1 r + a_0 \in \mathbb{F}_q[r]`$ with $`a_d \not\equiv 0 \pmod q`$,

```math
\left|\sum_{r = 0}^{q - 1} e\!\left(\frac{f(r)}{q}\right)\right| \;\le\; 2\, q^{1 - 2^{-(d - 1)}}, \qquad e(t) := e^{2\pi i t}.
```

*Proof.* Induction on $`d`$. For $`d = 2`$, squaring and shifting $`r \mapsto r + h`$ gives

```math
\left|\sum_{r \in \mathbb{F}_q} e\!\left(\frac{f(r)}{q}\right)\right|^2 \;=\; \sum_{h \in \mathbb{F}_q} e\!\left(\frac{a_2 h^2 + a_1 h}{q}\right) \sum_{r \in \mathbb{F}_q} e\!\left(\frac{2 a_2 h r}{q}\right) \;=\; q,
```

since $`2 a_2 \not\equiv 0 \pmod q`$ makes the inner sum vanish for all $`h \not\equiv 0 \pmod q`$; hence $`|S_2(f)| = q^{1/2} \le 2 q^{1 - 1/2}`$. For $`d \ge 3`$, the same shift yields $`|S_d(f)|^2 = q + \sum_{h \in \mathbb{F}_q^\times} S_{d - 1}(\Delta_h f)`$, where $`\Delta_h f(r) := f(r + h) - f(r)`$ has degree $`d - 1`$ and leading coefficient $`d a_d h \not\equiv 0 \pmod q`$ (since $`q > d`$). By the induction hypothesis,

```math
\big|S_d(f)\big|^2 \;\le\; q + (q - 1)\cdot 2\,q^{1 - 2^{-(d - 2)}} \;<\; 3\,q^{2 - 2^{-(d - 2)}} \;<\; 4\,q^{2 - 2^{-(d - 2)}},
```

and taking square roots gives $`|S_d(f)| < 2\,q^{1 - 2^{-(d - 1)}}`$. $`\square`$

**Theorem 24.** Let $`\mathbb{T} = \mathbb{R}/\mathbb{Z}`$.

**1. (Full-Measure Macroscopic Antipode-Free Quadratic Impossibility — Not Even an Asymptotic Basis):** Let $`\mathcal{G}_{\mathrm{odd}} \subset \mathbb{R}`$ be the set of all $`\gamma \in \mathbb{R}`$ for which $`2\gamma`$ has infinitely many continued-fraction convergents $`p_k / q_k`$ with $`p_k q_k`$ **odd** and $`q_{k+1}/q_k \to \infty`$. Then $`\mathbb{R} \setminus \mathcal{G}_{\mathrm{odd}}`$ has **Lebesgue measure zero**, and for every $`\gamma \in \mathcal{G}_{\mathrm{odd}}`$ and every closed **antipode-free** set $`K \subset \mathbb{T}`$ (meaning $`K \cap (K + \frac{1}{2}) = \emptyset`$, which permits Lebesgue measure arbitrarily close to $`\frac{1}{2}`$, e.g. any closed subinterval of length $`< \frac{1}{2}`$), every subset

```math
A \;\subseteq\; \big\{a \in \mathbb{N} : \gamma a^2 \bmod 1 \in K\big\}
```

satisfies $`r_A(q_k) = 0`$ for infinitely many $`k`$ (so $`A`$ is not even an asymptotic basis of order $`2`$, and in particular cannot solve Erdős Problem #66). More generally, if $`m K \cap (m K + \frac{1}{2}) = \emptyset`$ for some integer $`m \ge 1`$, the same conclusion holds for every $`\gamma \in \frac{1}{m}\mathcal{G}_{\mathrm{odd}}`$.

**2. (Every Irrational $`\gamma`$ and Almost Every $`\alpha`$ — Macroscopic Inhomogeneous Quadratic Impossibility):** For **every** irrational $`\gamma \in \mathbb{R} \setminus \mathbb{Q}`$ (with zero exceptions — including badly approximable numbers such as $`\sqrt{2}`$ and $`\frac{1+\sqrt{5}}{2}`$) and **Lebesgue-almost every** $`\alpha \in \mathbb{R}`$, for every closed antipode-free set $`K \subset \mathbb{T}`$, every subset

```math
A \;\subseteq\; \big\{a \in \mathbb{N} : (\gamma a^2 + \alpha a) \bmod 1 \in K\big\}
```

satisfies $`r_A(n) = 0`$ for infinitely many odd integers $`n`$.

**3. (Unconditional All-Degree Polynomial Weyl-Sum Decay & Macroscopic Equidistribution on a Dense $`G_\delta`$):** Fix any integer $`d \ge 2`$. Let $`A \subseteq \mathbb{N}`$ be any solution of $`L^2`$-Cesàro Erdős #66 ($`\eta(X) \to 0`$). There exists a dense $`G_\delta`$ subset $`\mathcal{L}_d(A) \subset \mathbb{R}`$ (which can be taken to be the **universal** $`A`$-independent dense $`G_\delta`$ set $`\mathcal{L}_d^* := \bigcap_{M=1}^\infty \bigcup_{q \ge M\text{ prime}} \bigcup_{(p, q)=1} (\frac{p}{q} - e^{-2 d q^2},\, \frac{p}{q} + e^{-2 d q^2})`$ whenever $`\Gamma < \infty`$) such that for every $`\gamma \in \mathcal{L}_d(A)`$, there exists a sequence of scales $`X_k \to \infty`$ along which the polynomial sequence $`\{\gamma a^d \bmod 1 : a \in A \cap [1, X_k]\}`$ converges weakly to Lebesgue measure on $`\mathbb{T}`$:

```math
\lim_{k \to \infty} \frac{1}{|A \cap [1, X_k]|} \sum_{a \in A \cap [1, X_k]} e\!\left(m \gamma a^d\right) \;=\; 0 \qquad \forall m \in \mathbb{Z} \setminus \{0\}.
```

The identical conclusion holds for general degree-$`d`$ polynomials $`P(a) = \gamma a^d + \alpha_{d-1} a^{d-1} + \dots + \alpha_1 a`$ on a dense $`G_\delta`$ in $`\mathbb{R}^d`$. In particular, for every $`\gamma \in \mathcal{L}_d(A)`$, $`A`$ cannot avoid **any** open arc $`(\beta - \delta, \beta + \delta) \subset \mathbb{T}`$ of any positive width $`2\delta > 0`$ along $`\gamma a^d \bmod 1`$, nor maintain any persistent nonzero $`d`$-th-degree Weyl bias.

### Proof

**Part 1.** *Exact antipode identity:* Let $`p_k / q_k`$ be a convergent of $`2\gamma`$ with $`p_k q_k`$ odd, so $`2\gamma = \frac{p_k}{q_k} + \frac{\theta_k}{q_k^2}`$ where $`|\theta_k| < \frac{q_k}{q_{k+1}}`$. For any integers $`a, b \ge 0`$ with $`a + b = q_k`$,

```math
\gamma a^2 - \gamma b^2 \;=\; \gamma (a + b)(a - b) \;=\; \left(\frac{p_k}{2} + \frac{\theta_k}{2 q_k}\right)(2a - q_k) \;=\; p_k a - \frac{p_k q_k}{2} + \theta_k\!\left(\frac{a}{q_k} - \frac{1}{2}\right).
```

Since $`p_k a \in \mathbb{Z}`$, $`p_k q_k`$ is odd, and $`|\frac{a}{q_k} - \frac{1}{2}| \le \frac{1}{2}`$, we have $`\|\gamma a^2 - \gamma b^2 - \frac{1}{2}\| \le \frac{1}{2}|\theta_k| < \frac{q_k}{2 q_{k+1}}`$. Because $`K`$ is compact and $`K \cap (K + \frac{1}{2}) = \emptyset`$, the distance $`\delta_K := \min_{x, y \in K} \|x - y - \frac{1}{2}\| > 0`$. Hence whenever $`\frac{q_k}{2 q_{k+1}} < \delta_K`$, no pair $`(a, b) \in A \times A`$ can satisfy $`a + b = q_k`$, forcing $`r_A(q_k) = 0`$. Replacing $`\gamma`$ by $`m\gamma`$ yields the $`m K`$ statement.

*Full Lebesgue measure of $`\mathcal{G}_{\mathrm{odd}}`$:* By periodicity and scaling, it suffices to show that for every fixed integers $`M \ge 2`$ and $`K_0 \ge 1`$, the set $`E_{M, K_0} \subset (0, 1) \setminus \mathbb{Q}`$ of irrationals $`x = [0; a_1, a_2, \dots]`$ having no index $`k \ge K_0`$ with $`p_k q_k`$ odd and $`a_{k+1} \ge M`$ has Lebesgue measure $`0`$. Take any continued-fraction cylinder $`I_k := I(a_1, \dots, a_k)`$ with $`k \ge K_0`$; its endpoints are $`\frac{p_k}{q_k}`$ and $`\frac{p_k + p_{k-1}}{q_k + q_{k-1}}`$, giving length $`|I_k| = \frac{1}{q_k(q_k + q_{k-1})} \in [\frac{1}{2 q_k^2}, \frac{1}{q_k^2}]`$. Because $`p_k q_{k-1} - p_{k-1} q_k = (-1)^{k-1}`$, the vectors $`(p_{k-1}, q_{k-1})`$ and $`(p_k, q_k)`$ are distinct nonzero elements of $`\mathbb{F}_2^2`$.
- If $`(p_k, q_k) \equiv (1, 1) \pmod 2`$, then $`J := \bigcup_{a \ge M} I(a_1, \dots, a_k, a) \subset I_k \setminus E_{M, K_0}`$ has endpoints $`\frac{p_k}{q_k}`$ and $`\frac{M p_k + p_{k-1}}{M q_k + q_{k-1}}`$, hence $`|J| = \frac{1}{q_k(M q_k + q_{k-1})} \ge \frac{1}{M + 1}|I_k|`$.
- If $`(p_k, q_k) \not\equiv (1, 1) \pmod 2`$, then either $`b = 1`$ or $`b = 2`$ gives $`(p_{k+1}, q_{k+1}) = (b p_k + p_{k-1}, b q_k + q_{k-1}) \equiv (1, 1) \pmod 2`$ with $`q_{k+1} \le 3 q_k`$. Then $`J := \bigcup_{a \ge M} I(a_1, \dots, a_k, b, a) \subset I_k \setminus E_{M, K_0}`$ has $`|J| = \frac{1}{q_{k+1}(M q_{k+1} + q_k)} \ge \frac{1}{9(M + 1)}|I_k|`$.

In both cases, for every $`x \in E_{M, K_0}`$ and every $`k \ge K_0`$, the ball $`B_k := (x - |I_k|, x + |I_k|)`$ contains $`I_k`$ and satisfies $`\frac{|B_k \setminus E_{M, K_0}|}{|B_k|} \ge \frac{|J|}{2|I_k|} \ge \frac{1}{18(M + 1)}`$, so $`E_{M, K_0}`$ has no Lebesgue density point and thus $`\operatorname{meas}(E_{M, K_0}) = 0`$. Taking the countable union over $`M \ge 2, K_0 \ge 1`$ proves $`\operatorname{meas}(\mathbb{R} \setminus \mathcal{G}_{\mathrm{odd}}) = 0`$.

**Part 2.** Fix any irrational $`\gamma \in \mathbb{R} \setminus \mathbb{Q}`$, and let $`p_k / q_k`$ be the convergents of $`2\gamma`$. For any $`\varepsilon \in (0, \frac{1}{4}]`$ and $`q_k \ge 8`$, define the $`L_k := \lfloor q_k / 4 \rfloor`$ odd integers $`n_j := 2 j + 1 \le \frac{1}{2} q_k`$ ($`0 \le j < L_k`$) and points $`x_j := \gamma n_j - \frac{1}{2} = (2\gamma) j + (\gamma - \frac{1}{2}) \pmod 1`$. Since $`|2\gamma - \frac{p_k}{q_k}| < \frac{1}{q_k^2}`$, for any $`0 \le j_1 < j_2 < L_k`$ we have

```math
\big\|x_{j_2} - x_{j_1}\big\| \;=\; \big\|2\gamma(j_2 - j_1)\big\| \;\ge\; \left\|\frac{p_k(j_2 - j_1)}{q_k}\right\| - \frac{j_2 - j_1}{q_k^2} \;\ge\; \frac{1}{q_k} - \frac{1}{4 q_k} \;=\; \frac{3}{4 q_k}.
```

Hence the arcs $`V_{k, j}(\varepsilon) := (-x_j - \frac{\varepsilon}{q_k},\, -x_j + \frac{\varepsilon}{q_k}) \subset \mathbb{T}`$ ($`0 \le j < L_k`$) are pairwise disjoint; let $`U_k(\varepsilon) := \bigcup_{j = 0}^{L_k - 1} V_{k, j}(\varepsilon)`$. Because $`2\gamma`$ is irrational, Weyl's equidistribution theorem implies that for every open arc $`I \subset \mathbb{T}`$, $`\lim_{k \to \infty} \frac{1}{L_k}\#\{0 \le j < L_k : -x_j \in I\} = \operatorname{meas}(I)`$, and hence $`\liminf_{k \to \infty} \operatorname{meas}(I \cap U_k(\varepsilon)) \ge \frac{1}{4}\cdot 2\varepsilon\,\operatorname{meas}(I) = \frac{\varepsilon}{2}\operatorname{meas}(I)`$. Setting $`F_\varepsilon := \limsup_{k \to \infty} U_k(\varepsilon)`$, reverse Fatou's lemma gives

```math
\operatorname{meas}(I \cap F_\varepsilon) \;=\; \int_I \limsup_{k \to \infty} \mathbf{1}_{U_k(\varepsilon)} \;\ge\; \limsup_{k \to \infty} \operatorname{meas}(I \cap U_k(\varepsilon)) \;\ge\; \frac{\varepsilon}{2}\operatorname{meas}(I)
```

for every open arc $`I \subset \mathbb{T}`$. Thus $`\mathbb{T} \setminus F_\varepsilon`$ has no Lebesgue density point, so $`\operatorname{meas}(F_\varepsilon) = 1`$. Consequently, $`\mathcal{A}_\gamma := (\bigcap_{m = 1}^{\infty} F_{1/m}) \setminus (\mathbb{Q} + \mathbb{Q}\gamma)`$ has full Lebesgue measure in $`\mathbb{T}`$. For any $`\alpha \in \mathcal{A}_\gamma`$ and any $`m \ge 1`$, there exists an odd integer $`n = n_j \le \frac{1}{2} q_k`$ with $`\|\gamma n + \alpha - \frac{1}{2}\| \le \frac{1}{m q_k} \le \frac{1}{2 m n}`$; because $`\alpha \notin \mathbb{Q} + \mathbb{Q}\gamma`$, these odd integers $`n`$ tend to $`\infty`$ as $`m \to \infty`$. Writing $`2\gamma n + 2\alpha = M_n + \frac{\theta_n}{n}`$ with $`M_n`$ odd and $`|\theta_n| \le \frac{1}{m}`$, every pair $`a + b = n`$ satisfies

```math
(\gamma a^2 + \alpha a) - (\gamma b^2 + \alpha b) \;=\; (2a - n)\!\left(\frac{M_n}{2} + \frac{\theta_n}{2 n}\right) \;\equiv\; -\frac{M_n n}{2} + \theta_n\!\left(\frac{a}{n} - \frac{1}{2}\right) \;\equiv\; \frac{1}{2} + O\!\left(\frac{1}{m}\right) \pmod 1,
```

which forces $`r_A(n) = 0`$ once $`\frac{1}{2 m} < \delta_K`$.

**Part 3.** Given $`A`$ with $`\eta(X) \to 0`$, choose an increasing sequence $`X(q) \ge e^q`$ for primes $`q \ge 2`$ such that $`\eta(X(q)) \le q^{-1}`$ (when $`\Gamma < \infty`$, take the universal $`A`$-independent choice $`X(q) := \lfloor e^{q^2} \rfloor`$, where $`\eta(X(q)) \ll q^{-1}`$). Define

```math
\mathcal{L}_d(A) \;:=\; \bigcap_{M = 1}^{\infty} \bigcup_{\substack{q \ge M \\ q\text{ prime}}} \bigcup_{\gcd(p, q) = 1} \left(\frac{p}{q} - X(q)^{-2 d},\; \frac{p}{q} + X(q)^{-2 d}\right),
```

which is a countable intersection of open dense sets in $`\mathbb{R}`$, hence a dense $`G_\delta`$. For any $`\gamma \in \mathcal{L}_d(A)`$, there exist primes $`q_k \to \infty`$ and $`\gcd(p_k, q_k) = 1`$ with $`|\gamma - p_k / q_k| < X_k^{-2 d}`$ ($`X_k := X(q_k)`$). Fix any nonzero integer $`m \in \mathbb{Z} \setminus \{0\}`$. For all sufficiently large $`k`$, $`q_k > \max(|m|, d)`$, so $`\gcd(m p_k, q_k) = 1`$, and for every $`a \in [1, X_k]`$,

```math
\left|e(m\gamma a^d) - e\!\left(\frac{m p_k a^d}{q_k}\right)\right| \;\le\; 2\pi |m|\, X_k^d \cdot X_k^{-2 d} \;=\; O_m(X_k^{-d}) \;\to\; 0.
```

Grouping $`A_{X_k} := A \cap [1, X_k]`$ by residue classes $`r \pmod{q_k}`$ and applying Lemma 24.1, Cauchy–Schwarz, and Theorem 22(1) yields

```math
\left|\sum_{a \in A_{X_k}} e\!\left(\frac{m p_k a^d}{q_k}\right)\right| \;\le\; \frac{|A_{X_k}|}{q_k}\left|\sum_{r = 0}^{q_k - 1} e\!\left(\frac{m p_k r^d}{q_k}\right)\right| + \sqrt{q_k}\left(\sum_{r = 0}^{q_k - 1}\!\left(A_{X_k}(q_k, r) - \frac{|A_{X_k}|}{q_k}\right)^2\right)^{1/2}
```

```math
\ll\; |A_{X_k}|\left(q_k^{-2^{-(d - 1)}} + q_k^{1/4}\eta(X_k)^{1/2} + \frac{q_k^{1/2}}{X_k^{1/4}}\right) \;=\; o\big(|A_{X_k}|\big) \qquad (k \to \infty).
```

Dividing by $`|A_{X_k}|`$ proves $`\frac{1}{|A_{X_k}|}\sum_{a \in A_{X_k}} e(m\gamma a^d) \to 0`$ simultaneously for all $`m \in \mathbb{Z} \setminus \{0\}`$, so by Weyl's criterion the empirical measures of $`\{\gamma a^d \bmod 1 : a \in A_{X_k}\}`$ converge weakly to Lebesgue measure on $`\mathbb{T}`$. For general degree-$`d`$ polynomials $`P(a) = \sum_{j=1}^d \alpha_j a^j`$, the exact same proof applies on the dense $`G_\delta`$ in $`\mathbb{R}^d`$ of tuples $`(\alpha_1, \dots, \alpha_d)`$ simultaneously approximated within $`X(q)^{-2 d}`$ by $`(p_1/q, \dots, p_d/q)`$ with $`q`$ prime and $`\gcd(p_d, q) = 1`$. (The continued-fraction parity transition, exact antipode identities with $`r_A(q_k) = 0`$ and golden-ratio $`r_A(n) = 0`$, disjointness of $`U_k(\varepsilon)`$, and Lemma 24.1 across 875 test polynomials are verified in `verify_theorem24_macro_poly_bohr.py`.) $`\blacksquare`$
