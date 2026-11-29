# Handoff: results from a parallel Erdős #66 attempt

**From:** a separate autonomous run in `D:\Projects\Math\erdos66\` (2026-11-27).
**Status:** that run did **not** solve #66 either. This file has only what is likely to be useful to the Neon run, chosen after reading `results.md` and `notes.md`.

Labels follow that run's convention:
- **PROVED** means a complete proof is written below.
- "Reviewed" means an independent subagent referee checked the proof line by line, and its fixes are incorporated.
- Treat everything as unverified by you until you have checked it.

Convention: R(n) = 1_A∗1_A(n) counts **ordered** pairs, the same as your r_A.

---

## 0. Why each item matters for your program

1. **Theorems C, C′ and C1: random layers cannot reach power-width scales.**
   - **Theorem C.** Every *independent* random set with P(a∈A) = p_a ≤ 1−δ fails #66 almost surely. This holds for arbitrary p_a, with no regularity, and every c.
   - **Theorem C′.** The same holds for finite-range dependent models x_a = f_a(ξ_a,…,ξ_{a+m}), under a mild neighbour-correlation condition (H*).
   - **Corollary C1.** Quantitatively, c − liminf R(n)/log n ≥ √(δc/160) almost surely.
   - *Your Filter 1.* You state that Erdős's random set stays within (1±ε)c log n once cε² > 6. C1 is the matching lower bound, so the random set's gap is Θ(√c) from both sides.
   - *Your Theorem 2C.* The random top block J₂ works on short windows because there r_{J₂} ≫ log m (Táfula's regime). To stretch the window to [X^θ, X], the random layer must have representation counts ≍ log m, which is exactly the regime where Theorem C forces failure. Your sandwich identity makes the trade-off explicit: B₁'s relative error O(μ₁^{−1/10}) needs μ₁ → ∞, while J₂'s lower-tail control over L₂ = X^θ values needs ε²T ≫ θ log X with T ≈ c log X/μ₁. So *the top layer must be deterministic*.
   - *Technique.* The proof conditions on A∩[0,M) and on the few variables shared between rows. That leaves about M^{3/8} rows with exactly independent private parts, which then get a change-of-measure lower tail. This decoupling may also upgrade your Theorem 4 (which covers no-patching of one random set) or help analyse other random steps.

2. **Theorem B: no k-automatic set works**, for any base k ≥ 2.
   - This complements your Prop 5B. 5B handles infinite mixed-radix *product* sets, including non-constant radices, which B does not cover. B handles *every* set recognised by a finite automaton, including non-product digit rules such as evil/odious numbers and arbitrary DFAs.
   - Your numerical rejection of "base-B Cantor/digit sets" therefore has a rigorous counterpart.
   - The proof chains three steps:
     1. The carry automaton makes R k-regular.
     2. The limit constant c·log k must be rational.
     3. The Bell–Coons–Hare minimal-growth theorem then forces |R − (p/q)ℓ_k| bounded, which Corollary A2 (essentially your Theorem 3 at H = 1, but for the digit-count target ℓ_k) forbids.

3. **Two framing points (NOTES §3c and §7, appended at the end).**
   - **§7b, the intermediate target: is |R(n) − c log n| ≤ K√(log n) possible for a constant K?**
     - A YES answers #66.
     - Theorem A / your Theorem 3 rule out K < 1.
     - Random constructions give only ≍ log n.
     - Your Theorem 6 already gets (log n)^{0.55} errors on a density-1 set, and Corollary 6A gets below √(log n) in the bipartite case. So this question sits right at your frontier.
     - §7a shows that bounded-alphabet digit-additive structures cannot reach it.
   - **§3c, a check any counting-based disproof must pass.** Centre the target windows on the values of an actual set S₀. The random set then hits all windows with probability ≥ exp(−N^{1/2+o(1)}), far above the row-independence prediction. So no entropy/first-moment argument alone can prove NO.

**Not included (you already have it):** Theorem A is the Abel-weighted mean-square floor; it is your Theorem 3 at H = 1. It is kept below only because Theorem B's last step uses Corollary A2 with the digit-count target ℓ_k. Also omitted: annealing numerics (bulk variance at the floor, kurtosis ≈ 2, the same picture as your SA) and the failed random+correction and Spencer routes.

**Literature notes.**
- Bell–Coons–Hare is arXiv:1410.5517.
- Halberstam–Roth, *Sequences* Ch. III, has **not** been checked for a prior general form of Theorem C.
- Whether Horváth 2007 counts ordered pairs is unverified.

---

# Part I: Proofs (copied verbatim from `erdos66/proofs/theorems.md`)


Notation used throughout:

- A ⊆ ℕ₀, and R(n) = 1_A ∗ 1_A(n) = #{(a,b) ∈ A² : a+b = n}, counting ordered pairs.
- 𝒜(z) = Σ_{a∈A} z^a, so 𝒜(z)² = Σ_n R(n) zⁿ.
- F : ℕ₀ → [0,∞) is nondecreasing with F(n) = O(n^C) for some C, which is needed for convergence. G(z) = Σ_n F(n) zⁿ, and e_n = R(n) − F(n).
- For 0 < r < 1, t = r².

Status labels: **PROVED** means a complete proof is written here. Cited theorems are named exactly.

---

## Lemma 1 (circle inequality, Erdős–Sárközy mechanism). PROVED

For every 0 < r < 1:

  𝒜(r²) ≤ g(r) + S(r)^{1/2},

where g(r) := (1/2π)∫₀^{2π} |G(re^{iφ})| dφ and S(r) := Σ_n e_n² r^{2n}.

*Proof.*

1. Set E(z) = Σ e_n zⁿ. As power series, 𝒜(z)² = G(z) + E(z). All three converge for |z| < 1, since R(n) ≤ n+1 and we assume F(n) = O(n^C).
2. Hence |𝒜(z)|² = |𝒜(z)²| ≤ |G(z)| + |E(z)|.
3. Integrate over z = re^{iφ}.
   - By Parseval and 1_A² = 1_A (**the only place the 0/1 nature of A is used**), (1/2π)∫|𝒜|² = Σ_{a∈A} r^{2a} = 𝒜(r²).
   - By Cauchy–Schwarz and Parseval, (1/2π)∫|E| ≤ ((1/2π)∫|E|²)^{1/2} = S(r)^{1/2}. ∎

## Lemma 2 (size of g). PROVED

Write Δ_n = F(n) − F(n−1) ≥ 0, with F(−1) = 0, and H(z) = Σ Δ_n zⁿ. Then G(z) = H(z)/(1−z) and |H(re^{iφ})| ≤ H(r) = (1−r)G(r).

For r ≥ 1/2 we have |1 − re^{iφ}|² = (1−r)² + 4r sin²(φ/2) ≥ (1−r)² + 2φ²/π² on |φ| ≤ π. Integrating gives

  g(r) ≤ (1−r)G(r) · (1/√2)·log(4/(1−r)).

For F(n) = β·log(n+2), or F(n) = β·ℓ_k(n) where ℓ_k is the number of base-k digits (with ℓ_k(0) = 0): (1−r)G(r) = O(log(1/(1−r))), so g(r) = O(log²(1/(1−r))).

To see this:
- for log, Δ_n ≤ β/(n+1);
- for ℓ_k, Δ_n = β·1[n = k^j], and Σ_j r^{k^j} ≤ log_k(1/(1−r)) + O(1). ∎

## Theorem A (the variance is at least the Poisson value). PROVED

Assume the following:

- F is nondecreasing with F(n) → ∞;
- g(r) = o(G(r²)^{1/2}) as r → 1⁻;
- (1−t)G(t) → ∞.

All three hold for F = β log(n+2) and F = βℓ_k with β > 0. Then for every A ⊆ ℕ₀:

  liminf_{t→1⁻} Σ_n (R(n) − F(n))² tⁿ / Σ_n F(n) tⁿ ≥ 1.

*Proof.* Let S = S(r) = Σ e_n² tⁿ. If S ≥ G(t) there is nothing to prove, so assume S < G(t).

1. Since 𝒜(t)² = G(t) + Σ e_n tⁿ, Cauchy–Schwarz gives

   𝒜(t)² ≥ G(t) − (S/(1−t))^{1/2} ≥ G(t) − (G(t)/(1−t))^{1/2} = G(t)(1 − ((1−t)G(t))^{−1/2}) = G(t)(1 − o(1)).

2. By Lemma 1, S^{1/2} ≥ 𝒜(t) − g(r) ≥ G(t)^{1/2}(1 − o(1)) − o(G(t)^{1/2}). ∎

**Corollary A1 (contains Horváth 2007).** Let F be as in Theorem A and ε > 0. Then |R(n) − F(n)| ≤ (1−ε)·F(n)^{1/2} cannot hold for all large n.

*Proof.* Otherwise Σ e_n² tⁿ ≤ (1−ε)² Σ F(n) tⁿ + O(1), and Σ F(n) tⁿ → ∞, which contradicts Theorem A. ∎

In particular |R(n) − c·log n| ≤ (1−ε)√(c log n) is impossible for the ordered count R.

This is Horváth's theorem (Pollack Periodica 2007, stated for c = 1) *if* Horváth's r counts ordered pairs, as Erdős–Sárközy's R_A does. I have not been able to read Horváth's paper to check his convention. If his r is unordered, Corollary A1 is only the ordered-pair analogue, and applying Theorem A to unordered counts gives the weaker constant 1/√2.

**Corollary A2.** Let F be as in Theorem A. Then R(n) − F(n) cannot be bounded. Indeed, then S ≤ B²/(1−t) = o(G(t)).

**Sharpness (corrected after review).** Take the independent random set with P(n ∈ A) = C√(log n / n).

- R = 2U + (diagonal term), where U, the unordered count, is a sum of independent Bernoulli variables with mean ≈ (πC²/2) log n.
- So Var R ≈ 4 E U ≈ 2 E R, and the ratio in Theorem A tends to **2** for this set. Numerically it is 1.99 at 1−t = 10⁻⁵ with N = 2²¹.
- Theorem A is therefore sharp up to a factor of at most 2. Whether the constant 1 is attained is open.
- Numerically, a greedy squared-error construction reaches about 1.3–1.5. Local search reaches an in-window mean z² ≈ 1 (NOTES §4).

What Theorem A cannot do: it only controls second moments. The random set has sup_n |e_n| / log n ≍ 1, yet it satisfies Theorem A with room to spare. So no argument that uses only this circle inequality can resolve #66.

---

## Theorem B (no automatic set answers YES). PROVED, modulo the cited theorems

**Theorem B.** Let k ≥ 2 and let A ⊆ ℕ₀ be k-automatic. Then R(n)/log n does not tend to a nonzero limit.

The proof cites three results:

- **[AS 5.2.3]** Allouche–Shallit, *Automatic Sequences*, Thm 5.2.3. A set is k-automatic in msd-first reading iff it is k-automatic in lsd-first reading. The automaton may be taken insensitive to leading zeros.
- **[AS 16.2.3]** Allouche–Shallit, Thm 16.2.3. f : ℕ → ℤ is k-regular iff there exist a row vector λ, a column vector γ and matrices μ(0..k−1) over ℤ such that f(n) = λ μ(w) γ for every base-k representation w of n, msd-first, leading zeros allowed.
- **[BCH]** J. P. Bell, M. Coons, K. G. Hare, "The minimal growth of a k-regular sequence", Bull. Aust. Math. Soc. 90 (2014) 195–203 (arXiv:1410.5517), Theorem 1. If f : ℕ → ℤ is an unbounded k-regular sequence, then there is c > 0 such that |f(n)| > c log n infinitely often.

### Step B1: R is k-regular, with an explicit integer linear representation

Let D = (Q, {0..k−1}, δ, q₀, F_A) be a DFA that reads lsd-first and is insensitive to leading zeros, and recognizes A ([AS 5.2.3]).

Take the state set Q × Q × {0,1}. For each digit d of n, define the matrix

  M_d[(p,q,κ),(p',q',κ')] = #{(x,y) ∈ {0..k−1}² : x + y + κ = d + kκ', δ(p,x) = p', δ(q,y) = q'}.

Let n have lsd-first digits d₀…d_{L−1}. Then each pair (a,b) ∈ A² with a+b = n corresponds to exactly one run:

- a, b ≤ n, so both have L-digit representations;
- the digits of a and b, and the carries, determine the run;
- the run starts at (q₀,q₀,0) and ends in F_A × F_A × {0}.

Hence R(n) = e_{(q₀,q₀,0)}ᵀ M_{d₀}⋯M_{d_{L−1}} v, where v is the indicator of F_A × F_A × {0}.

Padding n with a top digit 0 does not change the count:

- the extra step either has x = y = κ = κ' = 0, which by insensitivity to leading zeros keeps acceptance;
- or it produces a final carry 1, which v rejects.

Transposing gives an msd-first representation R(n) = vᵀ M_{d_{L−1}}ᵀ⋯M_{d₀}ᵀ e_{(q₀,q₀,0)}. By [AS 16.2.3], R is k-regular and integer-valued.

### Step B2: rationality of the constant

Suppose R(n)/log n → c > 0. Put s_j = R(k^j) = α M^j β, where M = μ(0) and α = λμ(1), all over ℤ. Then s_j/j → γ := c log k.

Its generating function S(x) = α(I − xM)^{−1}β lies in ℚ(x). Expand s_j = Σ_λ P_λ(j)λ^j. Two facts follow:

- A nonzero sum Σ c_λ e^{ijθ_λ} with distinct θ_λ does not tend to 0, because its mean square over j tends to Σ|c_λ|².
- So s_j = O(j) forces P_λ = 0 for |λ| > 1, and deg P_λ ≤ 1 for |λ| = 1.

Applying the same fact to s_j/j − γ: the only degree-1 term is at λ = 1, with coefficient γ. So S has a pole of order exactly 2 at x = 1, and (1−x)²S(x) → γ.

Write S = P/((1−x)²Q₁) with P, Q₁ ∈ ℚ[x] and Q₁(1) ≠ 0. Then γ = P(1)/Q₁(1) ∈ ℚ. Write γ = p/q.

### Step B3: reduction to a bounded error

ℓ_k(n), the number of base-k digits, is k-regular, so h := q·R − p·ℓ_k is an integer-valued k-regular sequence.

Since ln n = (ln k)·ℓ_k(n) + O(1), we have R(n) = γ ℓ_k(n) + o(log n), so h(n) = o(log n). By [BCH], h is bounded. Hence |R(n) − (p/q)ℓ_k(n)| ≤ B for all n.

### Step B4: contradiction

F := (p/q)ℓ_k is nondecreasing and tends to ∞, and it satisfies the hypotheses of Theorem A (Lemma 2). Corollary A2 forbids R − F from being bounded. ∎

**Remarks.**

1. Theorem B applies to digit-restricted sets, Moser–de Bruijn-type complementing constructions, and any set recognized by a finite automaton in some integer base.
2. HEURISTIC, not proved: the intuition is that finite-state counts are sums of digit-local contributions. Those either stay within O(1) of β·ℓ_k(n), which Theorem A forbids, or deviate by ≫ log n infinitely often, which follows from BCH.

**Review notes, incorporated.**
- B2: the expansion s_j = Σ P_λ(j)λ^j holds for j ≥ dim M, because of the nilpotent part. This only adds a polynomial to S(x) and changes no poles.
- B2: the "s_j = O(j)" step means the following. Take ρ = max|λ| over λ with P_λ ≠ 0, and let d be the top degree among those with |λ| = ρ. Then s_j/(j^d ρ^j) is a nonzero trigonometric sum plus o(1), so |s_j| ≥ δ j^d ρ^j infinitely often.
- B1: insensitivity to leading zeros can be made self-contained. Use the product automaton (q, s), where s is the state after the last nonzero digit.
- B1: only the trivial direction of [AS 16.2.3] (linear representation ⇒ k-regular) is used.
- B1 was checked numerically against brute force, with zero mismatches, for:
  - base-4 digits {0,1};
  - evil and odious numbers, n < 5000;
  - a random 7-state base-3 DFA, n < 3000.
- Notation: γ in B2 (= c log k) is unrelated to the vector γ in [AS 16.2.3].

---

## Theorem C (independent random sets fail almost surely). PROVED. Reviewed: correct with minor fixes, which are incorporated below

**Setting.** The x_a (a ∈ ℕ₀) are independent Bernoulli(p_a) variables, A = {a : x_a = 1}, and R(n) = 2U(n) + x_{n/2}, where U(n) = Σ_{a<n/2} x_a x_{n−a} (take x_{n/2} = 0 for odd n).

**Theorem C.** Suppose there is δ > 0 with p_a ≤ 1−δ for all large a. Then, almost surely, R(n)/log n does not converge to a limit in (0,∞).

This answers #66 in the negative *within the class of independent random sets*. Deterministic sets (p_a ∈ {0,1}) are exactly what the hypothesis excludes, so this does **not** solve #66.

### Step C0: reduction to a constant limit and μ_n ~ (c/2) log n

1. Changing x_0,…,x_{m−1} changes every R(n) by at most 2m. So the event Ω* = {lim R(n)/log n exists in (0,∞)} and the limit L on Ω* are tail-measurable.
2. By Kolmogorov's 0-1 law, if P(Ω*) > 0 then P(Ω*) = 1 and L = c a.s. for a constant c > 0. Assume this, aiming for a contradiction.
3. Then U(n)/log n → c/2 almost surely, hence in probability.
4. U(n) is a sum of independent Bernoulli(q_a) variables with q_a = p_a p_{n−a}. Its mean is μ_n = Σ_{a<n/2} q_a and Var U(n) ≤ μ_n.
5. Chebyshev excludes both μ_n ≥ (c/2+η)log n and μ_n ≤ (c/2−η)log n along any subsequence:
   - in the first case P(U < (c/2+η/2)log n) ≤ μ_n/(μ_n − (c/2+η/2)log n)² → 0, uniformly even if μ_n/log n → ∞;
   - in the second, P(U ≥ (c/2−η/2)log n) ≤ μ_n/(η log n/2)² → 0.
   So **μ_n ~ (c/2) log n**.
6. Let P(x) = Σ_{a≤x} p_a. Then P(x)² ≤ Σ_{n≤2x}(2μ_n + 1) = (2c+o(1)) x log x.

### Step C1: choice of scale and rows

Fix ε ∈ (0, 1/10), small (chosen in C4). Put η := 1/⌈1000/ε⌉ (so η ≤ ε/1000 and 1/η ∈ ℕ), K = ⌊M₀^{3/8}⌋, and let M₀ be large.

1. Split [M₀, 2M₀) into 1/η consecutive integer intervals J₁, …, J_{1/η}, each of length ⌊ηM₀⌋ or ⌈ηM₀⌉. The sums Σ_{a∈J_i} p_a add up to at most P(2M₀). So at least half of the J_i satisfy Σ_{a∈J_i} p_a ≤ 2ηP(2M₀). Fix such an interval J = [M − |J|, M); M is its right endpoint.
2. The rows are I = [2M − |J|, 2M) ∩ ℤ, so |I| = |J| ≈ ηM₀ and I ⊂ [2M₀, 4M₀).
3. Let F be a uniformly random K-subset of I, independent of the x's.

For n ∈ I and a < n/2 we have a < M. Exactly one of two cases holds:
- n − a ≥ M, so a ≤ n − M; or
- n − a < M, so both a and n − a lie in [n − M, M) ⊂ J.

Write B = {a < M : x_a = 1} and V_n = {v ∈ [M, n] : n − v ∈ B}. Then U(n) = D_n + Σ_{v∈V_n} x_v, where D_n = Σ_{a<n/2, a, n−a ∈ J} x_a x_{n−a}.

Let S = ⋃_{n≠n′∈F} (V_n ∩ V_{n′}) be the shared variables. For n ∈ F, write U(n) = D_n + Sh_n + Pr_n, where:
- Sh_n = Σ_{v∈V_n∩S} x_v;
- Pr_n = Σ_{v∈V_n∖S} x_v.

The sets V_n ∖ S, n ∈ F, are pairwise disjoint subsets of [M, 2M), and B, F and S are independent of (x_v)_{v≥M}. So **conditionally on 𝒢 := σ(F, B, (x_v·1[v∈S])_{v∈[M,2M)}), the variables Pr_n (n ∈ F) are independent**, and each is a sum of independent Bernoulli(p_v) variables, v ∈ V_n ∖ S.

Formally: (F, B) is a discrete variable independent of (x_v)_{v≥M}. On each atom {F = f, B = β} the set S = s is fixed. Conditioning further on (x_v)_{v∈s} leaves (x_v)_{v∈[M,2M)∖s} independent Bernoulli(p_v), and the sets V_n ∖ s (n ∈ f) are fixed and pairwise disjoint.

### Step C2: most rows of F are good

Call n ∈ F *good* if all three of the following hold. All three are 𝒢-measurable.
- (i) D_n ≤ εμ_n/3;
- (ii) Sh_n = 0;
- (iii) m_n := Σ_{v∈V_n∖S} p_v ≤ (1+ε)μ_n.

We bound each failure probability.

- **(i).** Σ_{n∈I} E D_n ≤ (Σ_{a∈J} p_a)² ≤ 4η² P(2M₀)² ≤ (16c+o(1)) η² M₀ log M₀. For uniform n ∈ I this gives E D_n ≤ (16c+o(1)) η log M₀ ≤ 33η μ_n, since μ_n ~ (c/2) log M₀. By Markov, P(D_n > εμ_n/3) ≤ 99η/ε < 1/10.
- **(ii).** v ∈ V_n ∩ V_{n′} requires n−v and n′−v ∈ B, and x_v is independent of B. So
  E Sh_n ≤ Σ_{n′∈F∖{n}} Σ_v p_{n−v} p_{n′−v} p_v.
  Averaging over F, E Sh_n ≤ (K/|I|) Σ_v p_{n−v} p_v Σ_{n′} p_{n′−v} ≤ (K/(ηM₀))(2μ_n+1) P(2M) = O(K log^{3/2} M₀ /(η √M₀)) → 0. Since Sh_n is an integer, P(Sh_n ≠ 0) → 0.
- **(iii).** m_n ≤ m̃_n := Σ_{b∈B, b≤n−M} p_{n−b}.
  - Each pair {b, n−b} with b ≤ n−M < M ≤ n−b appears once in U(n), so E m̃_n ≤ μ_n.
  - Var m̃_n ≤ Σ_b p_b p_{n−b}² ≤ μ_n.
  - Chebyshev: P(m̃_n > (1+ε)μ_n) ≤ 1/(ε² μ_n) → 0.

So E #{bad n ∈ F} ≤ K/5 for large M₀. By Markov, the set G of good rows satisfies P(|G| ≥ K/2) ≥ 3/5.

### Step C3: lower tail for one good row, given 𝒢

Let n be good and set t = (1−2ε)μ_n.

- **Case m_n ≤ (1−3ε)μ_n.** Chebyshev gives P(Pr_n ≤ t | 𝒢) ≥ 1 − m_n/(ε μ_n)² ≥ 1/2.
- **Case m_n > (1−3ε)μ_n.** Let Q be the product measure with p_v replaced by λp_v, where λ = (1−3ε)μ_n/m_n ∈ [(1−3ε)/(1+ε), 1].
  - Under Q, Pr_n has mean (1−3ε)μ_n and variance ≤ μ_n, so Q(Pr_n ≤ t) ≥ 1 − 1/(ε²μ_n) ≥ 1/2.
  - Bounding KL by χ², with p_v ≤ 1−δ (true once M is large):
    D(Q‖P) ≤ Σ_v (1−λ)² p_v/(1−p_v) ≤ (1−λ)² m_n/δ ≤ (4ε)²(1+ε)μ_n/δ.
  - The change-of-measure inequality P(E) ≥ Q(E)·exp(−(D(Q‖P)+e^{−1})/Q(E)) then gives
    **P(Pr_n ≤ t | 𝒢) ≥ ½ exp(−2 − 32(1+ε)ε² μ_n/δ) ≥ M₀^{−θ}** for large M₀,
    with θ := 20cε²/δ, using μ_n ≤ (c/2+o(1)) log(4M₀).

### Step C4: conclusion

Choose ε so small that θ ≤ 1/8.

On a good row with Pr_n ≤ t:
U(n) = D_n + 0 + Pr_n ≤ εμ_n/3 + (1−2ε)μ_n ≤ (1−ε)μ_n.

By conditional independence, on {|G| ≥ K/2}:
P(no n ∈ G has Pr_n ≤ t | 𝒢) ≤ (1 − M₀^{−θ})^{K/2} ≤ exp(−M₀^{3/8−1/8}/2) → 0.

Hence for all large M₀:
P(∃ n ∈ [2M₀, 4M₀) : U(n) ≤ (1−ε)μ_n) ≥ 3/5 − o(1) ≥ 1/2.

Take M₀ = 4^j. By reverse Fatou, P(U(n) ≤ (1−ε)μ_n for infinitely many n) ≥ 1/2. On that event,
liminf R(n)/log n ≤ liminf (2U(n)+1)/log n ≤ (1−ε)c < c,
which contradicts L = c almost surely. ∎

**Corollary C1 (quantitative gap). PROVED, from the same proof.** In the setting of Theorem C, suppose μ_n ~ (c/2) log n for some c > 0. This assumption replaces C0 and needs no a.s. convergence. Then, almost surely,

  liminf R(n)/log n ≤ c·(1 − √(δ/(160c))).

The proof only used θ = 20cε²/δ ≤ 1/8 and ε < 1/10. So c − liminf R(n)/log n ≥ √(δc/160). This matches the √c-scale gap predicted by the first-moment heuristic (NOTES §3c). C1 follows from C1–C4 with probability ≥ 1/2, upgraded to probability 1 because "liminf ≤ x" is a tail event.

**Remarks.**
- The hypothesis μ_n ≍ log n enters only through θ = O(cε²/δ). Write K = M₀^κ. The proof needs θ < κ < 1/2: κ < 1/2 makes Sh_n → 0, and θ < κ is used in C4. Here κ = 3/8 and θ ≤ 1/8. When F/log n → ∞, θ is unbounded, consistent with Táfula's Theorem 1.1.
- Sanity simulation (reviewer): p_a = min(1/2, C√(log a/a)), M up to 2¹⁹. The minimum of U(n)/μ_n over [M,2M] is 0.1–0.46, with no drift toward 1.
- Novelty (reviewer's assessment): a clean general statement of folklore heuristics, using decoupling through private variables, a χ² bound on KL and change of measure. It is not a substantial advance. Its contribution over Táfula's Thm 1.5 is generality: any p_a ≤ 1−δ, no regularity, any c. A literature check (Halberstam–Roth Ch. III) is still needed before claiming priority.
- Why this works when the deterministic counting of NOTES §3c/§6 failed: here each private variable is genuinely random, with the KL cost ≈ θ log M per row paid against K ≈ M^{3/8} independent trials. For a deterministic set there is nothing to pay against. (HEURISTIC remark.)
- p_a ≤ 1−δ cannot simply be dropped: p ∈ {0,1} is the full problem. The proof uses the bound only on private variables, so it extends to p_a ≤ 1−δ for all but o(…) suitably sparse exceptions. (Not pursued.)

---

## Theorem C′ (finite-range dependent random sets). PROVED. Reviewed: correct with minor fixes, listed at the end of this section

**Setting.**
- (ξ_j)_{j∈ℕ₀} are i.i.d. in any measurable space, and m ≥ 0 is fixed.
- x_a = f_a(ξ_a,…,ξ_{a+m}) ∈ {0,1}, so x_a depends only on the window W_a = [a, a+m].
- p_a = P(x_a = 1). Families of x's with pairwise disjoint windows are independent.

**Hypotheses.**
- (H0) p_a ≤ 1−δ for large a.
- (H1) E[x_a x_b] ≤ C p_a p_b whenever 0 < |a−b| ≤ 2m. Positive dependence between neighbours is allowed up to a constant.
- (H2) Σ_{b≤M} p_b² = o(√(M/log M)).
- (H*) Σ_{b≤M} E[x_b x_{b+w}] = o(√(M/log M)) for 1 ≤ w ≤ m. This is the only property used. (H1)+(H2) imply it. (H1) is needed only for |a−b| ≤ m, since it is automatic for m < |a−b| ≤ 2m. This holds, for example, if p_b = O(b^{−γ}) with γ > 1/4, and in particular for the natural density C√(log b/b).

**Theorem C′.** Under (H0) and (H*), almost surely R(n)/log n has no limit in (0,∞).

*Proof (changes to C0–C4 only).*

**C0′.**
- The 0-1 law is applied to the ξ's.
- y_a = x_a x_{n−a} is dependent only on y_{a′} with |a−a′| ≤ m, or with a, a′ both within m of n/2. So Var U(n) ≤ (4m+2)μ_n + O(m²), and μ_n ~ (c/2) log n follows as before.
- P(x)² ≤ Σ_{|a−b|>2m} E x_a x_b + (4m+1)P(x) ≤ (2c+o(1)) x log x.

**C1′.** Same M, J, I and V_n. F is uniform among K-subsets of I with pairwise gaps > 5m; this has probability 1−o(1), and marginals are ≤ (1+o(1))K/|I|.

Define the private set
  T_n := {v ∈ V_n : v ≥ M+m; |v−v′| > 2m for all v′ ∈ V_n∖{v}; |v−v′| > 2m for all v′ ∈ V_{n′}, n′ ∈ F∖{n}}.

Put W := ⋃_{n∈F, v∈T_n} W_v and 𝒢 := σ(F, (ξ_j)_{j∉W}).

**Claim.** For every non-private v ∈ V_n ∖ T_n, the window W_v is disjoint from W. So x_v, B and D_n are 𝒢-measurable.

*Proof of claim.* Every private v″ is more than 2m from every other element of ⋃_{n∈F} V_n, and windows have length m. Also B and D_n depend only on ξ_{<M+m}, while W ⊂ [M+m, ∞). ∎

The windows W_v (v ∈ ⋃T_n) are pairwise disjoint and lie inside W. So **conditionally on 𝒢 the variables x_v, v ∈ ⋃T_n, are independent Bernoulli(p_v)**, and U(n) = D_n + N_n + Pr_n with N_n := Σ_{v∈V_n∖T_n} x_v (𝒢-measurable) and Pr_n := Σ_{v∈T_n} x_v.

**C2′.** Good rows are defined by (i) D_n ≤ εμ_n/3, (ii) N_n = 0, and (iii) m_n := Σ_{v∈T_n} p_v ≤ (1+ε)μ_n. Averages over n ∈ I use avg_n p_{n−b} ≤ P(2M)/|I| = O(√(log M/M)/η).

- **(i)** As before. Pairs with |n−2a| ≤ m add O(m) = o(εμ).
- **(ii)** N_n ≠ 0 requires one of three things.
  - *(a)* x_v = 1 for some v ∈ V_n ∩ [M, M+m). The expectation is ≤ Σ_{v∈[M,M+m)} avg_n p_{n−v} = O(m√(log M/M)/η) → 0.
  - *(b)* x_v = 1 with v within 2m of some v′ ∈ V_{n′}. For |n−n′| > 5m the indices n−v, n′−v′ and v are pairwise more than m apart (they lie in [0,M) and [M+m, 2M)). So the expectation factorizes, and the C2(ii) bound times (4m+1) still → 0.
  - *(c)* x_v = 1 with v = n−b where b ∈ B has a B-neighbour b′ with 0 < |b−b′| ≤ 2m. The expectation is ≤ Σ_b Σ_{0<|w|≤2m} E[x_b x_{b+w}] · avg_n p_{n−b}. Here x_{n−b} is independent of (x_b, x_{b+w}), because n−b ≥ M+m > b+2m+m except for O(m) values of b handled as in (a). By (H1) and (H2) this is ≤ C(4m)·Σ_b p_b² · O(√(log M/M)/η) → 0.
- **(iii)** m_n ≤ m̃_n = Σ_{b∈B, b≤n−M} p_{n−b}, a sum of m-dependent terms. E m̃_n ≤ μ_n + O(m) and Var m̃_n ≤ (2m+1)μ_n + O(m). Chebyshev gives → 0.

**C3′, C4′.** Verbatim as C3 and C4, since given 𝒢, Pr_n is a sum of independent Bernoulli(p_v) with p_v ≤ 1−δ. ∎

**Remarks.**
- (H1) cannot simply be dropped. If f forces x_a = x_{a+1}, then B is a union of adjacent pairs and every row is a sum of "doubled" variables. The same proof then works with clusters as super-variables, but it needs a cluster-level tilt; this is not written.
- (H2) is only used in C2(ii)(c).
- Like Theorem C, this does **not** address deterministic sets.

**Review fixes (incorporated by reference).**
1. **𝒢, formally.** 𝒢 := σ(F, (Ξ_j)_j), where Ξ_j = ξ_j for j ∉ W and Ξ_j = ∂ otherwise. Since [0, M+m) ⊂ Wᶜ always, B is 𝒢-measurable and W is a function of (F, B).
   - **Lemma.** On each atom {F = f, B = β}, the conditional law of ξ_W is the product law. Hence the private x_v are conditionally independent Bernoulli(p_v).
2. **Pair marginals of the gap-conditioned F.** P(n, n′ ∈ F) ≤ (1+o(1))K²/|I|². This is the ratio to the uniform K-subset, used in (ii)(b).
3. **Meaning of μ_n.** μ_n = E U(n) differs from Σ_{a<n/2} p_a p_{n−a} by at most m+1. That difference only matters for |n−2a| ≤ m, and it is used in (i), (ii)(b) and (iii).
4. **The independence condition in (ii)(c)** is n−b > b+3m. The exceptional b ∈ [M−2m, M) number O(m) and are bounded as in (a). Then use p_b p_{b+w} ≤ (p_b² + p_{b+w}²)/2.
5. **Constants.** Var m̃_n ≤ (2m+1)μ_n + O(m²), and Var U(n) ≤ (2m+1)μ_n + (m+1)².

---

# Part II: Framing notes (copied from `erdos66/NOTES.md`)

**3c. The first-moment heuristic, and why it is not a proof. HEURISTIC plus PROVED counterexample.**
- Entropy of A ∩ [0,N]: H ≈ |A| log(N/|A|) ≈ C √N log^{3/2} N.
- Constraints: about N rows, each "bad" at z standard deviations with probability ≈ e^{−z²/2}.
- If the rows were independent, good sets would exist only if N e^{−z²/2} ≲ H, i.e. z² ≳ log N − 3 log log N.
- That gives sup-deviation ≈ √(F log N) ≍ log N, i.e. NO, with relative deviation ≈ 1/√c.

*But the independence assumption fails rigorously in general.* Take windows centred on the values of any fixed set S₀ of size N^{1/2+o(1)}. Then P(all rows good) ≥ P(A = S₀) ≥ exp(−N^{1/2+o(1)}), which is far larger than the independent prediction exp(−N^{1−θ}).

The map S ↦ (R_S(n))_n has image of size exp(N^{1/2+o(1)}). Counting alone therefore cannot show that this image misses the tube around c log n. I tried to make the counting rigorous in three ways (product measure; conditioning on B and on shared variables; choosing a sub-family F of rows). All of them collapse because private supports are empty once |F| ≫ √N. Details are in §6.


## 7. Additive digit structures, and the √F window (2026-11-27)

**7a. PROVED (elementary).** Suppose R(n) − F(n) = Σ_i g_i(d_i(n)) + O(1), with independent "positions" i (for example, digits in a mixed radix with no carries). Write a_i = max|g_i − mean g_i|.

- For R/F → 1 at n of the form "all digits extremal", we need Σ_i a_i = o(F).
- Theorem A needs the mean square, at least Σ_i Var g_i ≥ (1−o(1))F.
- Since Var g_i ≤ a_i², we get Σ a_i² ≤ (max a_i)·Σ a_i.

So max_i a_i → ∞. Some single "position" has to carry fluctuations of size ≫ 1, at least F/Σa_i. Every bounded-alphabet digit-additive structure is therefore ruled out, which is consistent with Theorem B. A YES needs a component whose fluctuation is ≍ √F but never more than o(F).

**7b. Open sub-question (not in the literature as far as I can find).** Is |R(n) − c log n| ≤ K√(log n) possible for some large constant K?
- Horváth and Theorem A exclude K < 1.
- Random constructions give only ≍ log n.
- A YES at K = O(1) would answer #66 in the affirmative.
- A NO at every K would be strictly weaker than NO for #66.
This is the natural intermediate target.
