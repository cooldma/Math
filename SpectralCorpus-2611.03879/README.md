# Three counterexamples to open spectral graph corpus inequalities

Three **distinct automatically generated conjectures** in the Duhamel–Cazenave corpus are false. Their IDs are **1128, 1053896, and 1055221**. Each is marked `ouverte` in the proof archive retrieved on December 2, 2026 (America/Chicago), and each also appears in the original corpus's `open.txt`.

The sources are Elie Duhamel and Tristan Cazenave, [*Spectral Graph Theory Conjecture Generation*](https://www.lamsade.dauphine.fr/~cazenave/papers/SpectralGraphTheoryConjectureGeneration.pdf), and Tristan Cazenave, [*Lemmas and Conjectures in Spectral Graph Theory*, arXiv:2611.03879v1](https://arxiv.org/abs/2611.03879v1), Section 8 and its [proof archive](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip). These are corpus IDs, separate from the paper's highlighted numbered conjectures.

Here A is the adjacency matrix; lambda1 and lambda2 are its largest and second largest eigenvalues, with multiplicity. R is the Randić index, the sum of 1/sqrt(deg(u)deg(v)) over edges. The source uses the natural logarithm. All witnesses are finite simple connected undirected graphs, as required.

| Corpus ID | Conjectured inequality | Witness | Exact failure |
|---|---|---|---|
| 1128 | rank(A) ≤ 3R | K30 with one private leaf per vertex; 60 vertices, 465 edges | 60 > 3(29/2 + sqrt(30)) |
| 1053896 | lambda2 ≤ lambda1 log(diameter) | Two K6's sharing one vertex; 11 vertices, 30 edges | 4 > (2 + sqrt(14)) log(2) |
| 1055221 | lambda2 ≤ rank(A)^radius − 1 | A universal vertex over two disjoint K5,5's; 21 vertices, 70 edges | 5 > 5^1 − 1 = 4 |

## Proofs

### 1128: a clique with private leaves

For a clique of size k with one distinct leaf adjacent to each clique vertex, the adjacency matrix is

```text
A = [ J-I  I ]
    [  I   0 ].
```

If A(x,y)=0, its lower block gives x=0, and then its upper block gives y=0. Thus rank(A)=2k. Each clique vertex has degree k and each leaf degree 1, so

```text
R = binomial(k,2)/k + k/sqrt(k) = (k-1)/2 + sqrt(k).
```

At k=30, sqrt(30)<11/2, so 3R<3(29/2+11/2)=60=rank(A). More generally, this family violates the conjecture for every k≥30: the required strict inequality is equivalent to (k+3)^2>36k. Its rank-to-R ratio tends to 4.

### 1053896: two cliques with a common vertex

Join a universal vertex to two disjoint K5's. Vectors of sum zero within either K5 give eigenvalue −1 with total multiplicity eight. Vectors constant on each K5 and zero at the universal vertex, with opposite constants on the two cliques, give eigenvalue 4. On the remaining two-dimensional space, the quotient matrix is

```text
[ 0  10 ]
[ 1   4 ],
```

whose eigenvalues are 2±sqrt(14). Consequently the characteristic polynomial is

```text
(x+1)^8 (x-4) (x^2-4x-10).
```

Thus lambda1=2+sqrt(14), lambda2=4, and the diameter is 2.

For a fully rational certificate, sqrt(14)<1871/500 and log(2)<347/500. The first follows by squaring. The second follows because the degree-six exponential Taylor polynomial at 347/500 exceeds 2; all omitted terms are positive. Therefore

```text
(2+sqrt(14)) log(2) < (2871/500)(347/500)
                       = 996237/250000 < 4.
```

### 1055221: two bipartite components under a universal vertex

Start with two disjoint copies of the complete bipartite graph K5,5, and add a vertex adjacent to all twenty other vertices. Vertices within each of the four bipartition classes have identical neighborhoods, giving sixteen zero eigenvalues. On vectors constant on each class, the remaining eigenvalues are

```text
5, -5, -5, (5+sqrt(105))/2, (5-sqrt(105))/2.
```

The characteristic polynomial is therefore

```text
x^16 (x-5) (x+5)^2 (x^2-5x-20).
```

It follows that rank(A)=5 and lambda2=5. The universal vertex makes the radius 1, so the conjectured right side is 5^1−1=4.

This also extends to a family: a universal vertex over two disjoint Kt,t's has rank 5 and second largest eigenvalue t. Every t≥5 violates this inequality.

## Reproduce the checks

Python 3.9 or later, standard library only:

```sh
python verify.py
python independent_verify.py
```

`witnesses.json` contains the three explicit edge lists, with vertices labeled from zero. `verify.py` reads those lists and checks connectivity, distances, exact rational ranks, characteristic polynomials by Newton identities, eigenvalue ordering, and rational strict inequalities. The independently written `independent_verify.py` constructs the graphs separately and checks characteristic polynomials by integer determinant interpolation using Bareiss elimination. Neither uses floating-point decisions. `verification_results.json` records both successful runs.

`source_claims.csv` preserves the three original index rows. `source_provenance.json` records source URLs, archive hashes, original `open.txt` lines, and the logarithm convention. Targeted searches found no earlier refutation of these exact IDs; source status and that limited search do not establish worldwide priority. The certificates are exact computational checks and elementary proofs; no Lean formalization or independent human peer review is claimed.
