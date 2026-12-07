# Anti-Ramsey numbers of 4-uniform tight even cycles in Lean 4

This project formalizes the manuscript *Anti-Ramsey numbers of 4-uniform tight even cycles*. The theorem numbering follows the revision whose abstract uses “may help solve” in its final sentence. The formalization represents edges as four-element subsets of a finite vertex set and defines tight cycles using injective cyclic orderings.

## Main theorem

`AntiRamsey.antiRamsey_tightEvenCycle k hk` proves Theorem 1.3. For every $k \geq 1$ and all sufficiently large $n$, the anti-Ramsey number for the 4-uniform tight cycle of length $4k+2$ is $b(n)+3$. The theorem also characterizes all extremal colorings. `antiRamsey_tightEvenCycle_extremal` extends the characterization to any color type with decidable equality.

The proof starts from a six-vertex stability certificate. A positive density of copies of the six-vertex tight cycle with one edge deleted yields a blow-up containing two pages that meet exactly in the common omitted edge. This gives two-page stability for every $k \geq 1$. The proof then uses the minimum-degree reduction and the manuscript’s local arguments. Lean checks the finite enumeration in the six-vertex certificate using `decide +native`. The axiom audit records the corresponding dependencies on `Lean.ofReduceBool` and `Lean.trustCompiler`.

## Hypergraph removal and the Erdős–Simonovits–Sós formula

- `AntiRamsey.hypergraphRemoval r` proves the non-induced hypergraph removal lemma for arbitrary uniformity $r$. Taking $r=4$ gives Theorem 2.4. `AntiRamsey.partiteHypergraphRemoval r` gives the partite version with all parts of the same size.
- `AntiRamsey.erdosSimonovitsSos` proves Theorem 1.1. For every fixed $r$-uniform hypergraph $F$ with a nonempty edge set and $r \geq 2$, it gives $\operatorname{ar}(n,F)=\operatorname{ex}(n,F^{-})+o(n^r)$, where $F^{-}=\{F-e:e\in F\}$.

The axiom audit for both proofs lists only `propext`, `Classical.choice`, and `Quot.sound`.

## Correspondence with the manuscript

| Manuscript | Lean modules and proof steps |
| --- | --- |
| Definition 1.2 and Lemma 2.1 | `Basic` defines the odd-bipartite template and extremal colorings, proves the existence and extension of representative graphs, and rules out the two-page obstruction. |
| Lemma 2.2 | `Intersecting` counts labeled pages with a fixed omitted edge and a prescribed set of omitted-edge vertices. |
| Theorem 2.3 and Lemma 2.5 | `CycleBlowup`, `DenseGrid`, `PageRotation`, `SixVertexParity`, `SixVertexStability`, `C6DensityCertificate`, `SixPageTransfer`, and `Theorem` derive stability for one-edge-deleted tight cycles and two-page stability at all relevant lengths from the quantitative six-vertex estimate. |
| Theorem 2.4 | `TaoRegularity`, `TaoCountingComplete`, `TaoRemoval`, `PartiteRemoval`, and `HypergraphRemoval` cover strong regularity by face size, counting good atoms, deleting edges in the partite setting, and passing to ordinary hypergraph removal. |
| Lemma 2.6 | `LocalExtensionBase`, `EmbeddingCompletion`, and `LocalExtension` verify the six-vertex certificates for four two-colored configurations, extend them to every $k \geq 1$, and prove the quantitative lower bound. |
| Proposition 2.7 | `ExternalLink` proves two-colored link stability by counting conflicting pairs, deleting edges, and establishing stability when every pair has a monochromatic link. |
| Lemma 3.1 | `Successor` constructs completions for vertex replacements in the two part-size cases, counts missing edges and color conflicts, and verifies the degree conditions for the new set. |
| Lemma 3.2 | `Reachability` bounds the number of unordered four-sets of the same part size that can have a different color after four replacement steps. |
| Lemma 4.1 | `CyclicParity` and `LowerBound` verify the parity of cyclic windows, count template edges, and prove the lower bound $b(n)+3$. |
| Lemma 4.2 | `ProgressiveInduction` and `Reduction` track the surplus under vertex deletion and prove the minimum-degree reduction, including the equality case. |
| Claim 4.3 | `BestPartition` bounds the edit distance for a partition maximizing template overlap, controls its balance, and gives a lower bound on link density. |
| Claim 4.4 | `LinkStability` and `VertexDegree` double-count labeled pages using the two-colored configurations and bound the missing-template degree at each vertex. |
| Claim 4.5 | `Propagation` and `Finish` show that the good even four-sets of each part size have one color. A representative graph therefore contains at most one good edge of each part size. |
| Claim 4.6 | `PairDegree` bounds the number of bad edges containing a pair, for pairs within a part and pairs across parts. |
| Claims 4.7 and 4.8 and Theorem 1.3 | `Charging`, `Finish`, `Assemble`, and `Theorem` handle the potential-function count, the light and heavy cases, the choice of parameters, and the upper bound with its equality characterization. |
| Theorem 1.1 | `ErdosSimonovitsSos` and `HypergraphRemoval` derive the asymptotic formula from general non-induced hypergraph removal. |

For proof sources and the scope of the computational trust assumptions, see [DEPENDENCIES.md](DEPENDENCIES.md).

## Build and audit

The project uses Lean 4.27.0-rc1 and the corresponding release of Mathlib.

```sh
lake build
lake env lean Audit.lean
```

On Windows, you can also build against precompiled dependencies for the same Mathlib release. Pass the Lake packages directory containing `mathlib` and `batteries` to `-MathlibPackages`. If a different Lean version is the system default, pass the required executable using `-Lean`.

```powershell
./verify.ps1 -MathlibPackages "path/to/.lake/packages"
```

`Audit.lean` prints the axiom dependencies of key theorems. Use `import AntiRamsey` to access the main theorem, the hypergraph removal lemma, and the asymptotic formula.
