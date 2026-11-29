> Copied from the parallel run (D:/Projects/Math/erdos66/SIR_analysis.md). Paths like `code/sir_check.py` and `data/A_c4_N32768.txt` refer to that folder, not this one. Same author as HANDOFF_from_parallel_run.md.

# "Sparse Inverse Sub-Gaussian Rigidity": analysis

**Date.** 2026-11-27. **Goal given.** "Prove Sparse Inverse Sub-Gaussian Rigidity" (the "Sparse Inverse Platykurtosis Lemma" plus step 3 of the pasted plan from the Neon run).

**Bottom line.**
- **Not proved, and not provable as stated.** The lemma's conclusion ("quantitative scale-N additive/quadratic/Bohr correlation, e.g. nontrivial U³/nilsequence or low-rank bilinear phase rigidity") is not a mathematical statement until "structure" is quantified. I cannot prove or disprove an unquantified claim.
- **Step 3 fails as written (PROVED, Prop 1).** The cross-term between scales N^{1/2} and N vanishes on all but an O(N^{-1/4} log N) fraction of n ∈ [N/2, N]. So structures at those two scales cannot collide through R on [N/2, N]. Any such argument has to go through *adjacent* scales (within polylog factors), which is the gluing regime Neon's Theorem 6 already handles off a density-0 set.
- **The natural precise form of the hypothesis-side content is an identity (PROVED, Prop 2 / Cor 2.1).** The moment hypothesis *implies*, by algebra alone, a deficit of weighted 2k-point correlation counts below their Poisson values. This is a physical-space analogue of Neon's Theorem 7(2), not new structure.
- **Why the structural step is out of reach (HEURISTIC, §4).** The anomaly is a *deficit* at relative size (log N)^{-m}, at the level of diagonal/Poisson fluctuations. Inverse theorems convert *excess* correlation of constant relative size into structure.
- **Pivot reduction (PROVED, Prop 0).** "Pivot NO ⇒ #66 NO" is correct. The §7b stepping stone does not have this property: §7b NO does not imply #66 NO.

Labels follow PROMPT.md: PROVED / HEURISTIC / CONJECTURED / NUMERICAL.

---

## 0. Notation and the statements being analysed

- A ⊆ ℕ, R(n) = R_A(n) = #{(a,b) ∈ A² : a+b = n} (ordered).
- U(n) = #{a < b : a, b ∈ A, a+b = n} (unordered, distinct), so R(n) = 2U(n) + 1_A(n/2) (the last term is 0 for odd n).
- λ_n = (c/2) log n and e(n) = R(n) − c log n = 2(U(n) − λ_n) + 1_A(n/2).
- (x)_k = x(x−1)⋯(x−k+1) is the falling factorial, and S(j,k) are Stirling numbers of the second kind.
- (U(n))_k is the number of ordered k-tuples of *distinct* unordered representations of n.
- μ_r(λ) = E(X−λ)^r for X ~ Poisson(λ).

**Pivot (as pasted).** Fix c > 0. Do there exist A_N ⊆ [0,N] with max_{n∈[N^{1/2},N]} |R_{A_N}(n)/log n − c| → 0?
- §7b stepping stone: max_{n∈[N^{1/2},N]} |R_{A_N}(n) − c log n| ≤ K√(log n).

**Lemma (as pasted).** Suppose A ⊆ [0,N] has |A| ≍ √(N log N), RMS_{[N/2,N]}(e) ≳ √(c log N), and (1/N) Σ_{n∈[N/2,N]} e(n)^{2m} ≤ (K√(log N))^{2m} with m = ⌈48K²/c⌉. Then A "must exhibit quantitative scale-N structure".

**Step 3 (as pasted).** Apply the lemma at scales N^{1/2} and N. This "forces two incompatible scale-locked structures into the cross-term 1_{A∩[0,N^{1/2}]} ∗ 1_{A∩[N^{1/2},N]}", which is supposed to give a contradiction.

---

## 1. Proposition 0 (pivot reduction). PROVED

**Claim.**
- (i) If A ⊆ ℕ satisfies R_A(n)/log n → c, then A_N := A ∩ [0,N] answers the pivot YES. Hence pivot NO ⇒ #66 NO.
- (ii) Similarly, if some A ⊆ ℕ has |R_A(n) − c log n| ≤ K√(log n) for all large n, then A_N := A ∩ [0,N] answers §7b YES.

**Proof.** For n ≤ N every representation n = a + b with a, b ≥ 0 has a, b ≤ N, so R_{A_N}(n) = R_A(n). Then
- max_{n∈[√N,N]} |R_A(n)/log n − c| ≤ sup_{n≥√N} |R_A(n)/log n − c| → 0. ∎

**Remarks.**
- The converses do not hold as implications. A pivot YES gives finite sets A_N that need not be initial segments of one infinite set (compare Neon's Theorems 2C and 6).
- §7b NO is weaker than pivot NO. A #66 solution may have |e| of size (log n)^{0.9}, which §7b does not see. So the "easier stepping stone" is only a stepping stone toward pivot NO, and does not by itself decide #66.

---

## 2. Proposition 1 (scale locality of R). PROVED

**Claim.** Let C ≥ 1, x ≥ 4 an integer, and 1 ≤ y ≤ x/2. (For non-integer x, the mean bound below picks up a factor 1 + O(1/x).) Let A ⊆ ℕ satisfy
- |A ∩ [0,y]| ≤ C√(y log(y+2)), and
- |A ∩ [0,2x]| ≤ C√(2x log 2x).

Put X_y(n) := #{a ∈ A ∩ [0,y] : n − a ∈ A}. Then:
- (a) for every n > 2y, R_A(n) = R_{A∩(y,∞)}(n) + 2X_y(n);
- (b) #{n ∈ [x,2x] : X_y(n) ≠ 0} ≤ Σ_{n∈[x,2x]} X_y(n) ≤ |A∩[0,y]| · |A∩[0,2x]| ≤ √2 C² √(y/x) · x log(2x).

So on [x,2x], R_A and R_{A∩(y,∞)} differ only on a set of at most √2 C² √(y/x) log(2x) · x integers. Their mean absolute difference there is at most 2√2 C² √(y/x) log(2x).

**Proof.**
- (a) If a + b = n > 2y, then a and b cannot both be ≤ y. The ordered pairs with a ≤ y number X_y(n). By the symmetry (a,b) ↦ (b,a), so do the pairs with b ≤ y. These two sets are disjoint. The remaining pairs are exactly those of A ∩ (y,∞).
- (b) The first inequality holds because X_y is integer-valued and nonnegative.
  - For the second, the map (a, b) ↦ a + b from (A∩[0,y]) × (A∩[0,2x]) covers every pair counted by Σ_{n∈[x,2x]} X_y(n), since b = n − a ≤ n ≤ 2x, and each such pair is counted once.
  - For the third, |A∩[0,y]| · |A∩[0,2x]| ≤ C² √(2xy · log(y+2) · log 2x) ≤ √2 C² √(xy) log(2x), using y + 2 ≤ 2x. Then write √(xy) = √(y/x) · x. ∎

**When the hypotheses hold.**
- They hold automatically under #66, or under any bound R(n) ≤ C′ log n for n ≥ 2. Indeed, |A∩[0,t]|² ≤ Σ_{n≤2t} R(n).
- They also hold under the pasted lemma's own hypothesis |A ∩ [0,t]| ≍ √(t log t) at the two scales t = N^{1/2} and N where step 3 applies it.

**Consequence for step 3.** Take x = N/2 and y = N^{1/2}. The cross-term 1_{A∩[0,N^{1/2}]} ∗ 1_{A∩(N^{1/2},N]} equals X_y on [N/2,N]. It is nonzero on at most a fraction O(C² N^{-1/4} log N) of n ∈ [N/2,N], and its mean there is O(C² N^{-1/4} log N) → 0.
- Compare the typical size of e, which is ≍ √(log N).
- So, outside a vanishing-density set, e on [N/2,N] is a function of A ∩ (N^{1/2}, N] alone. Whatever structure A ∩ [0,N^{1/2}] has, it can be swapped for any other set of comparable size without changing e there.
  - Precisely, e is unchanged pointwise off the union of the old and new exceptional sets, both of density O(N^{-1/4} log N).
  - A swap does not automatically preserve an L^{2m} hypothesis. On the exceptional set X_y can be as large as |A∩[0,y]| ≍ N^{1/4}, unless a sup bound such as §7b is also in force.
- Step 3's "collision of two scale-locked structures in the cross-term" therefore has no mechanism at n ∈ [N/2,N].
- More generally, by (b), the scale-y part of A affects R(n) at a positive fraction of n only when n ≲ y (log n)². Interaction between scales is confined to factors of polylog size.
- Neon's Theorem 6 proof uses exactly this Markov bound, in its conditions (3) and (4), to discard distant-scale cross terms. Its construction then glues adjacent scales successfully off a density-0 set.
- A NO argument must therefore beat gluing at *adjacent* scales. Step 3 does not address that.
- **Caveat.** Step 3 does not say at which n the contradiction is extracted. Prop 1 refutes the reading "at n ∈ [N/2,N]", the window where the lemma is applied at scale N. An argument chaining through the intermediate scales N^{1/2} < x < N is not ruled out; that is target (T2) in §5.

**Finite-N caveat (NUMERICAL, `code/sir_check.py`).** The decay N^{-1/4} log N is slow. For the annealed set A_c4_N32768, with c = 4:
- |A∩[0,181]| = 57;
- the mean of X on [N/2,N] is 1.44, against c log N ≈ 41.6;
- X > 0 at 80% of n.

So at N = 2^15 the cross-term is a ~7% correction, not negligible. Prop 1 is an asymptotic statement and should not be quoted as a finite-N one.

---

## 3. Proposition 2 (physical-space form of the moment hypothesis). PROVED

**Identity.** For every integer U ≥ 0, every real λ and every m ≥ 1,

  (U − λ)^{2m} = μ_{2m}(λ) + Σ_{k=1}^{2m} w_k(λ) ((U)_k − λ^k),  where  w_k(λ) := Σ_{j=k}^{2m} C(2m,j) S(j,k) (−λ)^{2m−j}.

Here μ_{2m}(λ) = Σ_k w_k(λ) λ^k is the Poisson central moment. For λ ≥ 0 it satisfies μ_{2m}(λ) ≥ (2m−1)!! λ^m.

**Proof.**
- Expand (U−λ)^{2m} = Σ_j C(2m,j) U^j (−λ)^{2m−j} and U^j = Σ_k S(j,k)(U)_k. Collecting terms gives (U−λ)^{2m} = Σ_{k=0}^{2m} w_k(λ) (U)_k.
- Apply the same expansion to X ~ Poisson(λ). Using E(X)_k = λ^k gives μ_{2m}(λ) = Σ_k w_k(λ) λ^k.
- Subtract. The k = 0 terms cancel because (U)_0 = λ^0 = 1.
- For the lower bound: Poisson cumulants all equal λ, so μ_r(λ) = Σ_π λ^{|π|} over set partitions π of [r] with no singleton block. All terms are ≥ 0, and the (2m−1)!! perfect matchings each contribute λ^m. ∎
- Machine check: exact rational arithmetic for m ≤ 6, three values of λ, and U < 30 (`code/sir_check.py`).

**Corollary 2.1 (moment hypothesis ⇒ correlation-count deficit). PROVED.** Let I = [N/2,N] ∩ ℤ, K > 0, m ≥ 2, m ≥ eK²/c, and N ≥ N₀(c,K,m). Suppose

  (1/|I|) Σ_{n∈I} e(n)^{2m} ≤ 2 (K² log N)^m.

This covers the pasted normalization (1/N)Σ_{n∈I}, since |I| ≥ N/2. Then

  (1/|I|) Σ_{n∈I} Σ_{k=1}^{2m} w_k(λ_n) ((U(n))_k − λ_n^k) ≤ −½ · (1/|I|) Σ_{n∈I} μ_{2m}(λ_n) ≤ −½ (2m−1)!! λ_min^m,  where λ_min = (c/2) log(N/2).

**Proof.**
- Since e = 2(U−λ) + 1_A(n/2), we have |U(n) − λ_n| ≤ (|e(n)|+1)/2. By Minkowski in L^{2m}(I, uniform),
  avg_I (U−λ)^{2m} ≤ ((‖e‖_{2m} + 1)/2)^{2m} ≤ 2((1+η)K² log N / 4)^m  for any η > 0, once N ≥ N₀(η,K,m).
- On the other side, (2m−1)!! ≥ (2m/e)^m and λ_n ≥ λ_min give
  ½(2m−1)!! λ_min^m ≥ ½ (mc log(N/2)/e)^m.
- With m ≥ 2, 4^{1/m} ≤ 2, so the first quantity is ≤ the second as soon as mc/e ≥ (1+η)K² log N / (2 log(N/2)). That holds for m ≥ eK²/c, η small and N large.
- Hence avg_I (U−λ)^{2m} ≤ ½(2m−1)!!λ_min^m ≤ ½ avg_I μ_{2m}(λ_n).
- Subtract avg_I μ_{2m}(λ_n) from both sides and apply the identity pointwise. ∎

Neon's m = ⌈48K²/c⌉ satisfies m ≥ eK²/c. It also satisfies m ≥ 2 as soon as K² > c/48. Whether the RMS hypothesis guarantees that depends on the constant hidden in "≳": RMS ≥ κ√(c log N) gives K² ≳ κ²c/2^{1/m}, so it works for κ > about 0.2. The simplest fix is to take m = max(2, ⌈48K²/c⌉).

**What this says.** Σ_{n∈I} (U(n))_k counts 2k-tuples (a_1,b_1,…,a_k,b_k) of elements of A with a_1+b_1 = ⋯ = a_k+b_k ∈ I, the k pairs distinct and a_i < b_i. Corollary 2.1 says these counts, combined with the signed weights w_k, fall below the Poisson prediction by at least half the Poisson 2m-th moment.
- This is a physical-space analogue of Neon's Theorem 7(2), the near-complete non-pairing Fourier cancellation. Both express "‖e‖_{2m} is far below the Gaussian/Poisson prediction". They are not the same statement:
  - Theorem 7(2) compares with the *empirical* distinct-pairing term built from σ_N². It therefore needs the L² floor and the no-spike alternative.
  - Cor 2.1 compares with the *model* Poisson moment μ_{2m}(λ_n). It is unconditional and does not use the RMS hypothesis.
  - The windows and constants differ.
- It is a consequence of the hypothesis by algebra alone, and only one-directional: a deficit gives back a moment bound only with a much larger K. No structural information about A enters.

---

## 4. Why "deficit ⇒ structure" is out of reach. HEURISTIC

1. **Deficit, not excess.** Inverse theorems (Gowers U^k inverse, Green–Tao–Ziegler; sparse/transference versions; Freiman-type results) take a normalized correlation count that *exceeds* its random value by a constant factor and output structure. Corollary 2.1 gives an *upper* bound, i.e. fewer coincidences than Poisson, on a signed combination.
2. **Precision.** The top term avg (U)_{2m} ≈ λ^{2m} ≍ (log N)^{2m}, while the deficit is ≍ (2m−1)!!λ^m. Detecting it needs relative precision (log N)^{-m} in a count of 4m-tuples in a set of density δ ≍ √(log N / N).
   - At this density even the random model's diagonal terms are of relative size 1/log N. Additive energy has main term ≍ |A|⁴/N ≍ N log² N and diagonal ≍ 2|A|² ≍ N log N.
   - So the anomaly lives at the Poisson/diagonal level, below the resolution at which inverse theorems produce structure.
3. **A Poisson deficit is not by itself abnormal.**
   - At m = 1, Theorem A's floor is avg e² ≳ c log n, i.e. avg(U−λ)² ≳ λ/2. That is half the Poisson value, because ordered pairs come in twos.
   - Annealed sets reach ratio avg(U−λ)^{2}/avg μ_2 ≈ 0.61–0.64 (below).
   - So any version of the lemma must quantify a deficit *beyond* what unstructured sets can reach. That threshold is exactly what is unknown; it is essentially the pivot question itself.
4. **Possible vacuity.** If, for fixed K, no A ⊆ [0,N] with large N satisfies the §7b moment bound on [N/2,N] at all, the lemma is vacuously true and also useless for #66. Whether the single-window version max_{n∈[N/2,N]} |R(n) − c log n| ≤ K√(log n) is achievable for large N is itself open, as far as I know.
   - Neon's Theorem 1-sharp gives O(√log) only in 𝔽_q².
   - Theorem 2A-sharp gives (log N)^{3/4+o(1)} in ℤ/Nℤ.

**Finite-N data (NUMERICAL, `code/sir_check.py`, `code/sir_fourier.py`).** For A_c4_N32768 (c = 4, N = 2^15, |A| = 1271):
- K = max_{[N/2,N]} |e| / √(log N) = 5.58 = 2.79√c, so the pasted hypotheses hold with m = ⌈48K²/c⌉ = 374. The RMS ratio is 1.12.
- avg(U−λ)^{2m} / avg μ_{2m}(λ) = 0.64, 0.30, 0.10, 0.028, 0.0011 for m = 1, 2, 3, 4, 6, and 0.0000 (to 4 decimals) at m = 8 and 12, the only larger values computed. The deficit of Cor 2.1 is plainly present.
- The balanced Fourier transform (1_A minus the density profile ∝ √(log a / a)) has max_{ξ≠0} |f̂(ξ)| = 2.48√|A|. That is at or below the ≈ √(ln N)·√|A| ≈ 3.2√|A| expected for a random set, so there is no visible U² structure. The unbalanced transform has 8.65√|A| at ξ = ±1, which is just the nonuniform density.
- The A_c4_N16384 set gives the same picture (K = 2.67√c).

This is **not** a counterexample. The lemma is asymptotic and unquantified, and these optimizers do not scale: max z grows with N (REPORT §4). It shows only that the lemma's hypotheses are met at accessible N by sets with no detectable Fourier structure, so its conclusion would have to be higher-order or appear only at larger N.

---

## 5. What a precise, possibly useful target would look like. CONJECTURED / suggestions

- **(T1) Quantified deficit ⇒ Fourier spike.**
  - Statement: there are η(K,c) > 0 and m₀(K,c) such that, for m ≥ m₀ and N large, the hypothesis of Cor 2.1 implies max_{ξ≠0} |f̂(ξ)| ≥ η|A| for the balanced function f.
  - This is testable numerically at moderate N, but single-N data can only rule out large η. The data above (2.48√|A| ≈ 0.07|A|) rule out η > 0.07 at N = 2^15. The normalized spike goes 0.085|A| → 0.070|A| from N = 2^14 to 2^15, consistent with √|A| scaling, i.e. no spike. Two data points prove nothing.
- **(T2) Adjacent-scale version of step 3.** Replace scales (N^{1/2}, N) by (N/(log N)^B, N). By Prop 1 these are the only scales that interact. Any contradiction must beat Theorem 6-style gluing there.
- **(T3) Single-window §7b.** Decide whether max_{n∈[N/2,N]} |R(n) − c log n| ≤ K√(log n) is achievable for large N.
  - If not, the §7b pivot is NO and the lemma is vacuous.
  - If so, the construction is a test case for any rigidity lemma.

None of these is a known path to #66. In particular, (T3) NO would not imply #66 NO (Prop 0 remark).

---

## 6. Status

- **PROVED:** Prop 0, Prop 1, Prop 2, Cor 2.1. All are elementary. Cor 2.1 is a physical-space analogue of Neon's Theorem 7(2).
- **Review.** An independent referee subagent checked all PROVED items (2026-11-27). Verdict: none wrong. Its minor fixes are incorporated (integer x and the swap caveat in Prop 1; the step-3 scope caveat; K > 0 and m = max(2, ·) in Cor 2.1; "implies" and "analogue" in place of "equivalent" and "same content"; the softened T1 evidence claim). It re-ran both scripts and confirmed every quoted number.
- **Not proved:** the Sparse Inverse Platykurtosis Lemma, in any form with a structural conclusion, and step 3.
- Step 3 as written is refuted in the sense of Prop 1: the claimed mechanism is absent asymptotically.
- Erdős #66 remains **unsolved**. Nothing here changes REPORT.md §1.
