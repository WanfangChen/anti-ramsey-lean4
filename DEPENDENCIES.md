# External results and proof dependencies

## Theorem 2.3 and six-vertex stability

Theorem 2.3 of the paper follows from Theorems 1.1 and 1.3 of Chen, Hou, Liu, Zhang, and Zhao (CHLZZ). This project proves the required stability result for edge-deleted tight cycles starting from the six-vertex case. The exhaustive check for the integer inequality in CHLZZ Appendix A.2 represents each six-vertex 4-graph by 15 bits, one for each complementary pair. Among the graphs with no edge-deleted tight cycle, equality holds exactly for the odd-bipartite templates. The Lean proof of the averaging argument in Appendix A.3 gives an explicit finite-sum bound that allows a small number of copies of the six-vertex edge-deleted tight cycle. [CHLZZ, Theorems 1.1 and 1.3, Lemma 3.7, and Appendix A](https://arxiv.org/html/2606.22828v1)

The six-vertex density bound, the blow-up embedding from CHLZZ Lemma 2.5, a construction in which two copies meet exactly in their common omitted edge, and quantitative reconstruction from local parity together give stability for every cycle length covered by the paper. The Lean results are `chlzzStability`, `denseTwoPageStability`, and `antiRamsey_tightEvenCycle`. The finite six-vertex checks use `decide +native` and depend on `Lean.ofReduceBool` and `Lean.trustCompiler`. The averaging, relabeling, blow-up, and remaining proof steps are deductive. [CHLZZ, Lemmas 2.5 and 3.3](https://arxiv.org/html/2606.22828v1)

## Vertex links

Lemma 2.6 of the paper corresponds to CHLZZ Lemma 4.10. The Lean result `chlzzLocalExtension` holds for all $k\geq 1$. Proposition 2.7 of the paper corresponds to CHLZZ Proposition 4.2. The Lean proof `chlzzLinkStability` uses finite double counting, Cauchy–Schwarz, and deletion of the edges corresponding to the smaller color class in each pair link. [CHLZZ, Section 4](https://arxiv.org/html/2606.22828v1#S4)

## Hypergraph removal and the Erdős–Simonovits–Sós asymptotic formula

`AntiRamsey.partiteHypergraphRemoval r` proves the partite removal lemma with equal-sized parts for every uniformity $r$. `AntiRamsey.hypergraphRemoval r` proves the ordinary non-induced hypergraph removal lemma. The proof follows Tao's strong regularity and counting arguments. `TaoRegularity` gives a uniform bound on the complexity of the coarse and fine partitions constructed by face size. `TaoCountingComplete` proves the good-atom counting estimate by induction on hypergraph bundles. `TaoAtomCountingBridge` connects the discrepancy estimates and the initial partite assignment to the counting lemma. `TaoRemoval` lifts bad faces to edge coordinates and deletes the resulting tuples, and `PartiteRemoval` derives the ordinary removal lemma. Theorem 2.4 of the paper is the case $r=4$. [Tao, Theorem 1.13, Corollary 1.14, and Sections 2–4](https://arxiv.org/pdf/math/0503572)

`AntiRamsey.erdosSimonovitsSos` applies the general removal lemma through `erdosSimonovitsSos_of_removal` to prove Theorem 1.1 of the paper. In a representative subgraph of a coloring with no rainbow $F$, any two copies of a deleted-edge pattern with the same image of the omitted edge must intersect outside that image. The proof uses this observation to bound the number of copies and applies removal to each pattern in turn. `turanDeletionFamily_le_antiRamsey` gives the corresponding lower bound. [Erdős–Simonovits–Sós, Theorem 2](https://www.renyi.hu/~p_erdos/1975-05.pdf)

For `partiteHypergraphRemoval`, `hypergraphRemoval`, and `erdosSimonovitsSos`, `Audit.lean` reports only `propext`, `Classical.choice`, and `Quot.sound`. For the main theorem, it also reports `Lean.ofReduceBool` and `Lean.trustCompiler`, which are used in the six-vertex checks.
