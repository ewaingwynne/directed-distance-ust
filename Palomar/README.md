# Directed distances in spanning-tree-decorated planar maps

How long is a shortest path when one must follow the arrows on a random planar map?
For maps decorated by a uniform spanning tree, an upper bound on the directed
diameter scales like the cube root of the map size times a logarithmic factor.
For uniform meandric systems and the $\sqrt 2$-mated-CRT map, upper and lower
bounds give distance exponent $1/3$. On an infinite map, differences of
distances to faraway vertices define a Busemann function whose fluctuations
converge to a stable process.

For researchers in probability and random planar maps, the comparison
estimates explain how the distance bounds pass from spanning-tree models
to meanders and the $\sqrt 2$-mated-CRT map.

This is a **draft Palomar interface** for the Lean formalization of Jacopo Borga,
Ewain Gwynne, and Yuanzheng Wang, [*Directed distances in spanning-tree-decorated
planar maps: exact exponent, scaling limit and universality*, arXiv:2609.22514v2](https://arxiv.org/abs/2609.22514v2).
This subproject uses the proofs in the parent directory of this checkout.
The [reviewed source revision][ust] is `362c2700a117681b6402671a510bd7a5471d5296`.

## Submission status

The `palomar` branch keeps this interface separate from the main development.
Select `Palomar` as the project, `Palomar/formalization.yaml` as the metadata
and `Palomar/comparator.json` as the Comparator configuration. All three paths
are relative to the repository root.

* The 31 intentional holes in Challenge are the comparison targets. The
  repository-wide frozen-anchor check rejects them. Keep this interface on
  the submission branch. The proof library and its checks are unchanged.
* The MIT licence in this directory covers the new interface material only.
  [Palomar requires a repository-root licence][guide] even for a nested
  project. The reviewed revision has none. Obtain approval for that licence
  and check the metadata against it before submitting.
* The [manual workflow template](palomar-preflight.yml) is inactive here.
  Full verification, editorial review and registration remain pending.

## What the comparison covers

[Challenge.lean](Challenge.lean) states the claims and defines their objects
using Lean and Mathlib. [Solution.lean](Solution.lean) supplies the proofs
from DirectedUST and its pinned dependencies. Read the modules separately. They use the same names
for the statements under comparison. [comparator.json](comparator.json) selects
20 paper statements, five path lemmas and six path-space definitions.

DirectedUST distributes its definitions across separate modules. To preserve
the names of auxiliary proofs and pattern matchers in one file, Challenge uses
`run_cmd` to clear Lean's local caches for proof terms, matchers and sparse
case analysis at selected boundaries. For the two nested matches in the
geodesic definitions this preserves the same generated case names as in the
individual source modules.
These commands leave the declarations and kernel checks intact.

The paper statements below have namespace `DirectedUST.Palomar`. The
[paper-to-Lean index][results] identifies the original proofs. A directed
distance is the infimum of the lengths of directed paths, with value infinity
if no such path exists. A walk encodes an oriented Mullin map, with $u_i$
the red vertex visited at time $i$. The infinite model uses a one-sided
simple random walk and removes half edges. The finite UST model uses a
uniform quadrant excursion of length $2n$.

### Boundary distances and the limiting process

Take two boundary vertices. Follow a sequence of distinct targets reachable
from both, and subtract the two directed distances to each target. The eventual
constant difference is the difference between the corresponding Busemann values.
Normalize the value at index zero to zero. Write $\Delta_k=X(k)-X(k-1)$.
Theorems 1.6–1.8 apply to every measurable $X$ with this property almost surely.

| v2 | Declaration | Claim |
| --- | --- | --- |
| 1.5 | `thm_1_5` | Almost surely there is a unique normalized Busemann function. A measurable version exists. |
| 1.6 | `thm_1_6` | The paths $k^{-2/3}X(\lfloor kt\rfloor)$ converge in distribution in the local Skorokhod $J_1$ topology. The limit joins two independent copies of a mean-zero, strictly $3/2$-stable Lévy process with only upward jumps. Its scale is unspecified. |
| 1.7(1) | `thm_1_7_1` | The full integer-indexed family of increments is mutually independent. |
| 1.7(2) | `thm_1_7_2` | The increments have one common law for $k\ge 1$ and another common law for $k\le 0$. |
| 1.7(3) | `thm_1_7_3` | For some $c\gt 0$ and every $x\ge 0$, the probability that $\Delta_1\le -x$ is at most $e^{-cx}$. |
| 1.7(4) | `thm_1_7_4` | Almost surely $\Delta_k\le 1$ simultaneously for every $k\le 0$. |
| 1.8 | `thm_1_8` | Both increment laws have finite first moment and mean zero. The upper tail of $\Delta_1$ and lower tail of $\Delta_0$ are each asymptotic to $c x^{-3/2}$ with the same positive $c$. |

### Finite maps and universality

For 6.1 and 6.2 the probability of reaching or exceeding
$C n^{1/3}(\log n)^2$ is at most $a\exp(-bC^{3/4})$ for positive constants
$a,b$, all $n\ge 2$ and all $C\gt 0$. The pairs over which the maximum is
taken differ. In 1.10 and 1.12 the maximum lies between
$n^{1/3}(\log n)^{-5}$ and $n^{1/3}(\log n)^8$ with failure probability
$O(n^{-p})$ for every $p\gt 0$.

| v2 | Declaration | Claim |
| --- | --- | --- |
| 6.1 | `thm_6_1` | The upper tail bound holds for the maximum from $u_i$ to $u_j$ with $0\le i\le j\le n$ in a uniform Mullin map of size $n$. |
| 6.2 | `thm_6_2` | The upper tail bound holds over all ordered vertex pairs in the UST map with $n$ edges. |
| 6.4(1–2) | `thm_6_4` | Given $0\lt\delta\lt 1$, some $A\gt 1$ works for all large $n$. With probability at least $1-\delta$, every lower boundary vertex reaches some upper boundary vertex within $A n^{1/3}$ steps, and some lower boundary vertex is at distance at least $n^{1/3}/A$ from $u_0$. |
| 1.10 | `thm_1_10` | The two-sided bound holds over nondecreasing point pairs in a uniform meandric system, a pair of noncrossing matchings on $2n$ points. |
| 1.12 | `thm_1_12` | The same bounds hold over nondecreasing vertex pairs in the induced $\sqrt 2$-mated-CRT map on $1,\ldots,n$, built from two-sided planar Brownian motion. The estimate bounds outer measure of failure. |

### Encoding, cutting and comparing the maps

| v2 | Declaration | Claim |
| --- | --- | --- |
| 2.7 | `prop_2_7` | Encoding recovers the original walk. Conversely, rebuilding an intrinsic Mullin map from its encoding recovers it up to isomorphism. The encoding is invariant under isomorphism and preserves size. |
| 2.10 | `lemma_2_10` | Forgetting the two marks leaves the orientation determined. Given the unmarked map, the two mark indices are jointly uniform over the allowed pairs. |
| 2.18 | `lemma_2_18_v2` | The total Boltzmann weight $C_{\ell,r}$ is finite for every pair of nonnegative integers, including zeros. Each length-$n$ walk ending at $(-\ell,-r)$ with both coordinates at their running minima contributes $4^{-n}$. |
| 2.19 | `lemma_2_19` | Each cut map determines its own orientation. On the right, every geodesic edge is oriented only along the path. Given the length of the leftmost directed geodesic, the two encoding walks are independent under the Boltzmann law. Null conditioning events give the zero measure. |
| 3.5 | `prop_3_5` | Almost surely the two coordinates of the walk attain their running minima simultaneously infinitely often. |
| 7.1 | `prop_7_1` | For increasing indices the Mullin distance is at most the corresponding discrete mated distance. The mated distance from $1$ to $n$ is at most $c\log n$ times one plus the Mullin distance from $u_0$ to $u_n$. The joint failure bound is $O(n^{-p})$ for each $p\ge 0$ with suitable $c$. |
| 7.2 | `prop_7_2` | One coupling makes distances in the open meandric system and the Brownian mated-CRT map comparable to those in the discrete mated map within a factor $c(\log n)^3$ in both directions, simultaneously for all increasing pairs. For each $p\gt 0$ a suitable $c$ gives failure $O(n^{-p})$. |
| 7.3 | `lemma_7_3` | Given the stated coupling laws and exponential moment bounds on the walk approximation errors, the approximation, Brownian oscillation and near-minimum cell counts all satisfy the bounds in `GoodEvent` except with probability $O(n^{-p})$. For $p,b_0\gt 0$ and real $b_1$, the lower threshold for $c$ is uniform over such couplings. |

### What fixes the path space in Theorem 1.6

These eleven targets have namespace `DirectedDistances.Probability`. Paths are
right-continuous with left limits. Each increasing bijection of a compact time
interval gives two errors, the maximum displacement of time and the supremum
of the discrepancy between the aligned paths. The window distance is the
infimum over these bijections of the larger error. It is truncated at one and
weighted by $2^{-(n+1)}$ for $n=0,1,\ldots$.

* `j1LocalMetricSpace` and `palomarLocalDist_eq` give the half-line metric
  and its distance formula. Window $n$ keeps the path through time $n$ and
  tapers it linearly to zero at $n+1$.
* `wholeLineLocalMetricSpace` and `palomarWholeDist_eq` give the whole-line
  metric and its formula. The cutoff is symmetric about zero and the interval
  is shifted to start at zero.
* `palomarPathStructures_eq` says that `j1LocalTopologicalSpace` and
  `wholeLineLocalTopologicalSpace` are the topologies induced by these metrics.
  It identifies `j1LocalMeasurableSpace` and `wholeLineLocalMeasurableSpace`
  with their respective Borel measurable spaces.
* `wholeLineGlue_isCadlag` proves path regularity after joining two paths
  starting at zero, reversing the second with left limits on negative times.
* `floorStep_isCadlag` proves path regularity for $t\mapsto aX(\lfloor bt\rfloor)$
  for every integer-indexed real sequence, real $a$ and positive $b$.

The first two equalities fix the distance for every pair of paths. A metric
space structure is determined by its distance (`MetricSpace.ext`), so these
comparisons also constrain the topology and Borel sets used in convergence
in distribution. The metric values and proofs are obligations of the Solution.

## Errata and deviations

**Within the stated scope, the comparison with arXiv v2 found only minor
issues and no major mathematical mistakes in the main results.** The two
local corrections leave the distance bounds, exponents and scaling limit
unchanged. The [detailed record](docs/ERRATA-AND-DEVIATIONS.md) distinguishes
these two errata from eleven grouped differences in scope, conventions and
proofs. The assessment assumes the simple boundary arc in Proposition 2.7
and concerns the walk-encoded models described above.

* Theorem 2.2(3) needs a distinguished corner to specify the root at a cut
  vertex. Theorem 6.2 uses the maximum over all ordered pairs.
* For the window in Section 2.7, a black edge with time pair $(a,b)$
  requires $c\lt a$ at the left boundary. A red edge allows $c=a$.
* Lemma 7.3 counts only full unit intervals in $[0,n]$, so $j=0$ is excluded.

* V2 replaces Lemma 2.18 with a finiteness statement. Lean bounds the mass
  using disjoint walk events. The older conditional laws are outside the comparison.
* Proposition 2.7 uses a simple boundary arc and covers intrinsic Mullin maps.
  The identification with abstract spanning-tree-decorated maps and the
  infinite local-limit identification remain outside the formalization.
* Theorem 1.6 specifies the negative-time path by left limits. Theorem 1.12
  accommodates any almost surely continuous Brownian version via outer measure.

## Building and checking

Use the toolchain in [lean-toolchain](lean-toolchain), `leanprover/lean4:v4.36.0-rc2`.
Keep [lake-manifest.json](lake-manifest.json) with [lakefile.toml](lakefile.toml).
The path dependency `..` resolves to DirectedUST at the same commit.
The [root manifest](../lake-manifest.json) fixes [Mathlib][mathlib] at
`9d581dfff2e41de989072ea63abf3daf69311520` and [DirectedDistances][dlqg]
at `5c4602bfd296e4e095fa3ea0e489c235ca1654e1`, including their transitive dependencies.
From the repository root with Elan, Git and network access, fetch the Mathlib cache
and build each module. Building Solution can compile a large proof dependency tree.

```sh
lake exe cache get
cd Palomar
lake build Challenge
lake build Solution
```

After building, inspect the axiom dependencies of **every** selected Solution
declaration. This example uses `jq` and a POSIX shell.

```sh
jq -r '"import Solution", ((.theorem_names[], .definition_names[]) | "#print axioms " + .)' comparator.json | lake env lean --stdin
```

Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The 31
deliberate `sorry` terms in Challenge identify the obligations. Any dependency
on `sorryAx` in Solution would block acceptance. The [upstream checks][results]
report only the standard axioms for the original theorem declarations and the
[revised lemma][v2]. Those reports concern the underlying project.

On a Linux host with Comparator and its `bubblewrap` sandbox available, run

```sh
lake comparator --config comparator.json
```

These commands describe how to test the draft. [Palomar's submission guide][guide]
also requires isolated compilation and proof replay at a specific commit by Lean
and an independent kernel. That verification and editorial review remain pending.

## Authorship, sources and licence

Jacopo Borga, Ewain Gwynne, and Yuanzheng Wang are the human authors and
responsible maintainers of this interface. The paper supplies the mathematical
results. The existing DirectedUST formalization supplies the statements,
definitions and proof arguments. It records AI-assisted development and
audits, including author approval of the original statement choices.
Codex prepared the comparison interface, metadata and explanatory documents
with human direction. The submitter approved the abstract, mathematical
scope and disclosures. This records the submitter’s review only.
See [formalization.yaml](formalization.yaml) for the structured provenance.

DirectedDistances, an earlier formalization for bipolar triangulations, supplies
directed path and local $J_1$ constructions and supports the underlying proofs
with probability and Tauberian results. The interface spells out the distance
formulas for comparison. Novelty relative to other formalizations is unknown. Please
cite the v2 paper and [the pinned Lean formalization][ust] when using these results.

The [MIT licence](LICENSE) applies to new interface work. [NOTICE](NOTICE) and
the [Apache 2.0 licence](third-party/Apache-2.0.txt) cover attribution for
adapted DirectedDistances material. The submitter has confirmed permission
to adapt and distribute the DirectedUST statements, definitions and comments
in this interface, including public rendering and archiving by Palomar.
The MIT licence here does not change the licence of files outside this directory.

[ust]: https://github.com/ewaingwynne/directed-distance-ust/tree/362c2700a117681b6402671a510bd7a5471d5296
[results]: https://github.com/ewaingwynne/directed-distance-ust/blob/362c2700a117681b6402671a510bd7a5471d5296/RESULTS.md
[v2]: https://github.com/ewaingwynne/directed-distance-ust/blob/362c2700a117681b6402671a510bd7a5471d5296/review/source-audit/arxiv-v2.md
[dlqg]: https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean/tree/5c4602bfd296e4e095fa3ea0e489c235ca1654e1
[mathlib]: https://github.com/leanprover-community/mathlib4/tree/9d581dfff2e41de989072ea63abf3daf69311520
[guide]: https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md
