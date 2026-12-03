# Three counterexamples to open spectral graph inequalities

The three inequalities below are listed as `ouverte` in the Duhamel–Cazenave spectral graph index and appear in the original corpus's `open.txt`. Each fails on a different finite simple connected graph. The identifiers refer to entries in the machine-generated corpus. [Cazenave's report and archive description](https://arxiv.org/abs/2611.03879v1) · [Proof index archive](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip) · [Original corpus](https://www.lamsade.dauphine.fr/~cazenave/papers/Conjectures.zip)

Write $A$ for the adjacency matrix, $L$ for the ordinary Laplacian, and $\lambda_1\ge\lambda_2$ for the two largest adjacency eigenvalues, counted with multiplicity. The Randić index is $R=\sum_{uv\in E}1/\sqrt{d(u)d(v)}$. The logarithm is natural.

| Corpus ID | Conjectured bound | Counterexample | Certified failure |
| --- | --- | --- | --- |
| 121071 | $\lambda_2\le \operatorname{tr}(L)/R$ | Two $K_7$ graphs linked by a path with 46 internal vertices | $\lambda_2R>1248/7>178=\operatorname{tr}(L)$ |
| 722460 | $\lambda_2\le(\operatorname{rank}A+\lambda_1)/2$ | Two $K_{8,8}$ graphs joined by a bridge | $\lambda_2\ge 127/16>15/2\ge(\operatorname{rank}A+\lambda_1)/2$ |
| 1053551 | $\lambda_2\le R\sqrt{\log(\operatorname{diam}G)}$ | Two $K_{12}$ graphs joined by a perfect matching | $\lambda_2^2=100>144\log 2=R^2\log(\operatorname{diam}G)$ |

## 121071

Choose a vertex in each of two disjoint copies of $K_7$ and connect the chosen vertices by a path with 46 new internal vertices. The resulting graph has 60 vertices and $42+47=89$ edges. On the two-dimensional span of the two clique indicator vectors, every nonzero vector has adjacency Rayleigh quotient 6. The cliques have no edges directly between them. By the max–min characterization, $\lambda_2\ge6$.

There are 30 edges joining degree-6 vertices in the cliques, 12 clique edges joining degrees 6 and 7, 45 path edges joining degree-2 vertices, and two path edges joining degrees 2 and 7. Using $\sqrt{42}<7$ and $\sqrt{14}<4$ gives

$$
R > \frac{30}{6}+\frac{12}{7}+\frac{45}{2}+\frac{2}{4}=\frac{208}{7}.
$$

Hence $\lambda_2R>1248/7>178=2|E|$. With $t\ge46$ internal vertices the same argument gives $\lambda_2R>3t+282/7>2t+86=2|E|$, so this is an infinite family.

## 722460

Join two disjoint copies of $K_{8,8}$ by one edge. The graph has 32 vertices and 129 edges. Each bipartite adjacency block has rank two, and the two symmetric entries for the bridge add a matrix of rank two. Thus $\operatorname{rank}A\le6$. The maximum degree gives $\lambda_1\le9$.

The normalized indicator vectors of the two copies have entries $1/4$ on their respective copies and zero elsewhere. They are orthonormal. The adjacency form restricted to their span has diagonal entries 8 and off-diagonal entries $1/16$, from the bridge. Its smallest eigenvalue is $8-1/16=127/16$, so the max–min characterization gives $\lambda_2\ge127/16>15/2$.

More generally, two copies of $K_{q,q}$ joined by a single edge give bounds $\lambda_2\ge q-1/(2q)$ and $(\operatorname{rank}A+\lambda_1)/2\le(q+7)/2$. These are strictly separated for every $q\ge8$.

Eriksson's work on corpus entries 631 and 642 gives a different low-rank graph family that also yields violations of 722460. [Eriksson's preprint](https://airr.science/papers/ARR-2026-78FH04CDV39EFB35/)

## 1053551

Join corresponding vertices in two disjoint copies of $K_{12}$. The graph has 24 vertices and 144 edges. It is 12-regular and has diameter 2, so $R=144/12=12$.

Let $B$ be the adjacency matrix of $K_{12}$. On vectors $(x,x)$ the adjacency matrix acts by $B+I$, and on $(x,-x)$ it acts by $B-I$. Since $B$ has eigenvalues 11 and $-1$ with multiplicities 1 and 11, the full spectrum is $12,10,0^{(11)},(-2)^{(11)}$. In particular, $\lambda_2=10$.

For a rational certificate, put $s=347/500$. The degree-four exponential Taylor sum at $s$ is $3000289173281/1500000000000>2$, so $\log 2<s$. It follows that $144\log 2<144s=49968/500<100$.

## Reproduce the certificates

Run `python verify.py` with Python 3.9 or later. The script reads the explicit zero-based edge lists in `witnesses.json`, checks the graph hypotheses, and verifies the violations using rational arithmetic. It counts eigenvalues above rational thresholds through exact symmetric elimination and checks the Randić bounds using integer degree products. The proofs above provide direct checks on the same witnesses.

`source_provenance.json` records the three index rows, original `open.txt` entries, and archive hashes. Targeted searches by identifier and formula found no earlier reports naming these three entries as refuted. Worldwide priority and minimum witness orders remain undetermined.
