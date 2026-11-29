# PatternMiner Kazhdan–Lusztig conjectures (arXiv:2611.33966): B.6.1 is false, B.4.7 is true

**Paper.** *PatternMiner: Automated Mathematical Discovery Through LLM-Guided Training and Interpretation of Small Models*,
[arXiv:2611.33966](https://arxiv.org/abs/2611.33966) (26 Nov 2026), Appendix B.6.2.

- **Conjecture B.6.1** (genus-0 odd intervals have μ ≤ 1) is **false**. The smallest counterexample is in S₁₀ and has μ = 4.
- **Conjecture B.4.7** (S₁₂, d = 13 bound μ(x,w) − μ(xs,ws) ≤ 4) is **true**, by exhaustive computation, and the bound 4 is sharp.

## Building

```
g++ -O3 -march=native -fopenmp -std=c++17 -o klint klint.cpp     # likewise for dcand, reduce, klr, genus0, b47
./klint 3210876594 6781923450          # 0-indexed one-line notation, a=10, b=11
./b47 12 13 b47_12.txt                 # S_12, d=13 enumeration + LS reduction (about 4.3 GB RAM, 91 min on 20 threads)
./b47 diff 12 pairs_with_mu.txt out.txt
```

# Part 1. Counterexample to Conjecture B.6.1

**Target.** *PatternMiner: Automated Mathematical Discovery Through LLM-Guided Training and Interpretation
of Small Models*, arXiv 2611.33966, announced 26 Nov 2026, the newest arXiv mailing as of 29 Nov 2026.
Appendix B.6.2, "Two remaining Kazhdan–Lusztig conjectures", says of B.6.1 and B.4.7: "Both remain open."

> **Conjecture B.6.1.** For every uncompressible type-A interval [x,w] with connected transposition graph and odd
> length d, if G(x,w)=0 then [q^{(d-1)/2}] P_{x,w}(q) ≤ 1,
> where G(x,w) = (d − m − c + 2)/2, m = number of positions, c = number of cycles of x⁻¹w (fixed points included).

The coefficient [q^{(d-1)/2}]P_{x,w} is the Kazhdan–Lusztig μ(x,w).

## The counterexample (smallest possible: S₁₀, d = 11)

One-line notation, 1-indexed:

```
x = (4, 3, 2, 1, 9, 8, 7, 6, 10, 5)
w = (7, 8, 9, 2, 10, 3, 4, 5, 6, 1)
```
(0-indexed, as used by the code: `x = 3210876594`, `w = 6781923450`.)

| quantity | value |
|---|---|
| x ≤ w in Bruhat order | yes |
| d = ℓ(w) − ℓ(x) | 11 (odd) |
| m (positions) | 10 |
| c = #cycles(x⁻¹w) | 3 |
| G = (d − m − c + 2)/2 | **0** |
| uncompressible (App. B.4.3 definition) | yes |
| transposition graph | connected (chain-independent) |
| extremal (rds(w) ⊆ rds(x), lds(w) ⊆ lds(x)) | yes |
| |[x,w]| | 6832 |
| **P_{x,w}(q)** | **1 + 11q + 38q² + 56q³ + 33q⁴ + 4q⁵** |
| **μ(x,w) = [q⁵]P** | **4 > 1** |

The conjecture is false.

**This is minimal.** M(n) = {1} for n ≤ 9 (Warrington 2011), so no counterexample exists in S_{≤9}.
In S₁₀, every irreducible G=0 pair with d = 9 has μ = 1. So m = 10, d = 11 is the smallest possible.

### All counterexamples found

**S₁₀: 20 canonical pairs**, one per orbit of the 8-element symmetry group of Warrington's Fact 6. All have d=11, c=3, μ=4.
They form 2 LS-classes (sizes 16 and 256) and are listed in `hits10.txt`, with polynomials in `irr10_mu.txt`.

**S₁₁: 493 canonical genus-0 pairs with μ ≥ 2.**
- **73 with μ=3.** These are irreducible in S₁₁. Example, 1-indexed: x=(4,3,2,1,10,9,8,7,6,11,5),
  w=(7,9,10,2,11,3,8,4,5,6,1), d=13, c=4, P = 1+7q+21q²+38q³+46q⁴+27q⁵+3q⁶.
- **420 with μ=4.** Each is LS-equivalent to a compressible pair whose compression is one of the S₁₀ hits.

So under G=0 the μ-coefficient takes the values 3 and 4, not only 0 and 1.
(The paper's own Table 20 already showed an **even**-length G=0 interval in S₁₀ with top coefficient 8.)

## Verification

1. **Hypotheses.** `verify_hyp.py` is independent pure Python. It checks:
   - Bruhat order by the tableau criterion;
   - uncompressibility with the paper's D_{x,w}(i,j);
   - connectivity over 6 random saturated chains (and that they agree);
   - G.
   As a sanity check it reproduces the paper's Table 20 pair exactly as stated (d=10, c=2, connected, G=0).
2. **P_{x,w}, engine 1** (`klint.cpp`). Builds the interval by covers, gets R̃ from Dyer's increasing-path formula with the
   lex reflection order, then applies KL inversion. Arithmetic is exact in Z/2⁶⁴.
   Validated against:
   - Warrington's published S₁₀ polynomials, (0432187659, 4678091235) → 1,14,60,96,43,4 and
     (2106543987, 5678901234) → 1,10,43,86,84,37,5;
   - PatternMiner Table 20 → 1,10,29,29,8;
   - brute-force full KL tables on S₄, S₅, S₆ (3000 random pairs each, 0 mismatches).
3. **P_{x,w}, engine 2** (`klr.cpp`). Shares no code with engine 1. It finds the interval by brute-force scan of S_n,
   computes R by the classical recursion, and uses signed 64-bit with overflow traps. At every node it checks the *full*
   identity q^d P(1/q) − P(q) = Σ R·P, not just its low part. It gives the identical polynomial
   1,11,38,56,33,4 for the main counterexample and 1,11,38,56,33,4 for the second (2108754936, 7819245603).
   It also reproduces Warrington's control pair.
   The S₁₁ μ=3 example (|[x,w]| = 25 232) is too large for engine 2's memo on a 32 GB machine.
   The S₁₁ values therefore rest on engine 1 alone, together with the hypothesis checks.

## Search method (code in this folder)

| step | tool | n=9 | n=10 | n=11 |
|---|---|---|---|---|
| enumerate odd, d = n+c−2, uncompressible, extremal pairs (orbit reps) | `dcand.cpp` | 0.5 s / 51 k | 6 s / 1.38 M | 140 s / 49.2 M |
| keep connected (G = 0) | | 49 389 | 1 273 535 | 41 446 570 |
| LS-class μ-reduction (Facts 5–8) | `reduce.cpp` | 2 irreducible | 39 irreducible | 428 distinct pairs need μ |
| exact μ | `klint.cpp` | — | 20 with μ=4 | 73 μ=3 + 102 μ=4 (S₁₀-reduced) |

Key ideas:
- **Genus.** G is the genus of the transposition factorization along any saturated chain. It is monotone along chains,
  and d = n+c−2 with μ>0 forces genus 0 (Lemma B.4.3).
- **Extremality.** Fact 5 forces w into a cell (A′,B′) of descent sets with A′ ⊆ Des_R(x) and B′ ⊆ Des_L(x).
  So `dcand` holds S_n bucketed by (Des_R, Des_L, length) and joins x-cells with sub-cells inside the length window
  [ℓ(x)+n−1, ℓ(x)+2n−3].
  This is about 60× less work than the genus-pruned BFS (`genus0.cpp`). The two agree exactly for n ≤ 9.
- **Reduction.** In S₁₀ any pair with μ ≥ 2 is irreducible (M(9) = {1}), so `reduce` BFSes each candidate's
  LS-class. It stops at the first member that is incomparable, a cover, non-extremal, or compressible. Compressible
  members are recursed into S_{n−1}. Of 1.27M S₁₀ candidates, only 39 need the KL engine.

Files: `dcand.cpp`, `genus0.cpp`, `reduce.cpp`, `klint.cpp`, `klr.cpp`, `verify_hyp.py`, `ls_link.py`, `table2.py`,
`refkl.py`, `estimate.py`, `hits10.txt`, `irr10_mu.txt`, `irr11_mu.txt`, `irr11_mu_map.txt`, `irr11_pairs.txt`,
`klr_cex1.txt`, `klr_cex2.txt`, `klr_ctrl.txt`, `refkl6.log`.
The full candidate and reduction lists (`dc*.txt`, `red*.txt`, up to 1.5 GB) are not included; `dcand` and `reduce`
regenerate them. Literature data: Warrington, [arXiv:1010.3961](https://arxiv.org/abs/1010.3961), Table 2.


---

# Part 2. Conjecture B.4.7: TRUE, checked exhaustively in S₁₂, and the bound 4 is sharp

> **Conjecture B.4.7.** For every uncompressible pair x ≤ w in S₁₂ with length difference 13, connected transposition
> graph, three cycles in x⁻¹w, and μ(x,w) > 0, every common right descent s satisfies μ(x,w) − μ(xs,ws) ≤ 4.

This is a finite statement, and its hypotheses are exactly G = 0 with m = 12, d = 13. μ > 0 forces extremality
(Fact 5), so the descent-cell enumeration covers every pair the conjecture is about.

**Result.** Every pair satisfying the hypotheses has μ(x,w) ≤ 4. Since μ(xs,ws) ≥ 0, the inequality follows
immediately. It is attained: 74 972 (pair image, s) instances have μ(x,w) = 4 and μ(xs,ws) = 0. Example, 1-indexed:

```
x  = (8, 2, 1, 7, 6, 5, 4, 12, 11, 10, 9, 3)      w  = (12, 7, 2, 8, 9, 10, 3, 11, 4, 5, 6, 1)
s  = s₂ (swap positions 2,3)
P_{x,w}   = 1 + 12q + 49q² + 94q³ + 89q⁴ + 37q⁵ + 4q⁶     → μ(x,w)   = 4
P_{xs,ws} = 1 + 11q + 38q² + 56q³ + 33q⁴ + 4q⁵             → μ(xs,ws) = [q⁶] = 0
```
(0-indexed: `7106543ba982 b617892a3450`, s at index 1.) `verify_hyp.py` confirms the hypotheses:
d=13, c=3, uncompressible, connected, G=0.

| step | tool | result |
|---|---|---|
| enumerate canonical d=13, c=3, uncompressible, extremal pairs in S₁₂ | `b47.cpp` (lean 2-pass bucketing, 4.3 GB) | 1 419 727 436 candidates, 91 min on 20 threads |
| keep connected (G = 0) | | 996 983 329 |
| LS-class reduction, fused in | | Z (μ=0): 923 439 043; L (reduces into S_≤9, μ≤1): 73 517 378; need exact μ: 26 908 |
| exact μ of the 957 distinct class representatives (45 in S₁₀, 182 in S₁₁, 730 in S₁₂) | `klint.cpp` | μ=0: 67, 1: 480, 2: 223, 3: 91, **4: 96**, none ≥ 5 |
| μ(xs,ws) for all 8 symmetry images × common right descents of the 7 949 pairs with μ ≥ 3 | `b47 diff` + `klint` | 256 734 (image, s) cases, max difference **4** |

The 26 908 pairs needing exact μ split as μ=0: 340, 1: 15 075, 2: 3 544, 3: 1 132, 4: 6 817.

**Checks.**
- `b47` reproduces the old dcand→reduce pipeline exactly: S₁₀, d=11 gives Z/L/I = 404 348 / 381 357 / 31; S₁₁, d=13 gives
  10 043 716 / 2 398 169 / 699.
- *Class-member cross-check.* For 880 of the 957 classes, μ was recomputed by `klint` on a different member, the
  original S₁₂ pair rather than the reduced representative in S₁₀/S₁₁/S₁₂. There were 0 mismatches.
  This exercises the engine on different intervals as well as the LS and compression reductions.
- `diff` reduction codes were spot-checked against direct `klint` (Z → μ=0, O → μ=1).
- Every symmetry image passed the hypothesis re-check (63 592 images).

**What it rests on.**
- The exactness of `klint` (validated above). Engine 2 (`klr`) cannot hold intervals of this size (N ≈ 30–60k).
- Warrington's facts 5, 7 and 8.
- M(n) = {1} for n ≤ 9, used for the 73.5M "L" pairs.

Files: `b47.cpp` (`b47 n d out`, and `b47 diff n in out`), `b47_join.py`, `mu_of.awk`, `b47_12.txt` (26 908 pairs + reps),
`b47_reps_mu.txt`, `b47_reps_kl.txt`, `b47_mu.txt`, `b47_alt.txt`, `b47_alt_mu.txt`, `b47_diff.txt.gz`, `b47_diff_kl.txt`, `b47_12.log`.

**Context.** B.6.1 is false: G=0 does not force μ ≤ 1. B.4.7 is true, for the simple reason that μ ≤ 4 throughout
this S₁₂ class.
