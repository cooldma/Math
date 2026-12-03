# Math
Mathematical proofs and counter examples all done almost entirely by LLMs.
* [`A000139-parity/`](A000139-parity/): proof, with a Lean 4 formalization, of Peter Bala's OEIS
  conjecture that A000139(n) = 2·(3n)!/((2n+1)!·(n+1)!) is odd iff n is an odd fibbinary number (A022341).
* [`Erdos504-blumenthal/`](Erdos504-blumenthal/): Lean 4 formalization of Blumenthal's problem
  (Erdős #504): every 2^n points in the plane determine an angle of at least π(1 − 1/n), and this
  is sharp (Erdős–Szekeres 1960).
* [`Erdos216-horton/`](Erdos216-horton/): Lean 4 formalization of Horton's theorem (Erdős #216):
  arbitrarily large point sets in general position have no empty convex k-gon for any k ≥ 7.
* [`Erdos617-r6/`](Erdos617-r6/): elementary, SAT-free proof and standalone Lean 4 formalization
  of Erdős Problem #617 at r = 6 (every 6-coloring of E(K₃₇) has a 7-vertex subset missing at
  least one color), plus general-r structural theorems and a disproof of the single-graph
  relaxation for r = 7, 9 and all r ≥ 11.
* [`A006579-ordowski/`](A006579-ordowski/): computer search showing that n = 23492890653051 is the
  smallest counterexample to Ordowski's conjecture that Σ_{k<n} gcd(n,k) ≢ −1 (mod n) for composite n
  (OEIS A006579), and the only one below 10¹⁵.
* [`TriangularDn-2611.25270/`](TriangularDn-2611.25270/): multi-threaded bitset-vectorized C++20
  counterexample search for Conjecture 1.3 of Filipin, Fujita, and Jurasić (arXiv:2611.25270v1) on
  the non-extendibility of triangular D(n)-pairs {n, 2n} with n = 2k² ± k; 549.77 billion pairs
  checked across 5.54 million primes (k ≤ 5 × 10⁷) with 0 counterexamples.
* [`FibIntegralMeans-2611.32519/`](FibIntegralMeans-2611.32519/): disproof of Conjecture 1.28 of Mandal and Mohan
  (arXiv:2611.32519) that F_m ∉ 𝒜 = {n : n | F₁+⋯+Fₙ} for odd m ≥ 5. The counterexamples are m = 743 · 1579991745839949349 and
  m = 197 · 222087470150943658753, found by a structured m = k·P search that factors F_k ± t. An exhaustive sieve shows there is no
  counterexample below 10¹³.
* [`Erdos66-log-reps/`](Erdos66-log-reps/): 34 audited theorems and 25 verification scripts on Erdős Problem #66
  (whether $`(1_A * 1_A)(n)/\log n \to c \neq 0`$ for some $`A \subseteq \mathbb{N}`$, which remains open), including optimal
  $`(3+o(1))\sqrt{c\log N}`$ resolutions in $`\mathbb{F}_{q_0^r}^2`$, $`O((\log N)^{2/3})`$ in all prime $`\mathbb{F}_p^2`$,
  $`O((\log N)^{2/3}(\log\log N)^{1/3})`$ in cyclic $`\mathbb{Z}/(L_1 L_3 p^2)\mathbb{Z}`$, $`O((\log P)^{3/4}(\log\log P)^{1/4})`$ in all prime $`\mathbb{Z}/P\mathbb{Z}`$,
  global sharp $`\limsup = c`$ and dual global sharp $`\liminf = c`$ + quantitative density-$`1`$ constructions in $`\mathbb{N}`$,
  unconditional $`\Gamma \ge 1.0450 > 1`$ beating Erdős–Sárközy/Horváth via closed-form Cayley–Szegő Parseval, Beurling–Selberg short-interval/gap/Weyl-sum/AP/Dirichlet-character bounds (up to $`q = o(\log X)`$ in $`L^2`$),
  a sharp nonnegative dip phase diagram down to $`\sqrt{c\log N}`$ vs. a strictly real $`O(\sqrt{c\log n})`$ dyadic chirp, full-measure
  shrinking & macroscopic antipode-free quadratic Bohr obstructions + dense-$`G_\delta`$ all-degree polynomial equidistribution, and impossibilities for block-stratified/hypergeometric sets, all Hermitian Determinantal
  Point Processes, overlapping perturbed lattices, renewal processes, and all $`\beta`$-mixing / $`\phi`$-mixing / Markov / 1D Gibbs / hard-core / $`m`$-dependent random sets.
* [`PatternMinerKL-2611.33966/`](PatternMinerKL-2611.33966/): settles both open Kazhdan–Lusztig conjectures of arXiv:2611.33966
  (PatternMiner, App. B.6.2). **B.6.1 is false.** The S₁₀ pair x = (4,3,2,1,9,8,7,6,10,5), w = (7,8,9,2,10,3,4,5,6,1) has genus
  G = 0, odd length 11, is uncompressible with connected transposition graph, and has
  P_{x,w} = 1+11q+38q²+56q³+33q⁴+4q⁵, so μ = 4 > 1. It is the smallest possible counterexample, and it is confirmed by two
  independent KL engines. **B.4.7 is true.** An exhaustive search of all 997 million genus-0, d = 13 pairs in S₁₂ shows μ ≤ 4,
  so μ(x,w) − μ(xs,ws) ≤ 4, and the bound is sharp (μ = 4 against 0).
* [`SpectralCorpus-2611.03879/`](SpectralCorpus-2611.03879/): three exactly verified counterexamples to automatically generated inequalities marked open in the Duhamel-Cazenave corpus (IDs 1128, 1053896, 1055221), on 60, 11, and 21 vertices, with elementary proofs, explicit edge lists, source provenance, and two independent Python verifiers.
* [`SpectralCorpus-SecondAdjacency/`](SpectralCorpus-SecondAdjacency/) contains proofs, edge lists, and an exact Python verifier for three Duhamel–Cazenave conjectures on finite simple connected graphs with at least two vertices. Let $A$ be the adjacency matrix, $L$ the Laplacian, $\lambda_1\ge\lambda_2$ the two largest adjacency eigenvalues counted with multiplicity, and $R$ the Randić index. The logarithm is natural.
  * **#121071** asserts $\lambda_2\le\mathrm{tr}(L)/R$. A 60-vertex graph made from two cliques joined by a path refutes it.
  * **#722460** asserts $\lambda_2\le(\mathrm{rank}(A)+\lambda_1)/2$. A 32-vertex graph made from two copies of $K_{8,8}$ joined by an edge refutes it.
  * **#1053551** asserts $\lambda_2\le R\sqrt{\log(\mathrm{diam}(G))}$. A 24-vertex graph made from two cliques joined by a perfect matching refutes it.
