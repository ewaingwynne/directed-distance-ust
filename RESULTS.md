# RESULTS — arXiv:2609.22514v2 → Lean

Borga–Gwynne–Wang, *Directed distances in spanning-tree-decorated planar maps: exact exponent, scaling limit and
universality*, [arXiv:2609.22514v2](https://arxiv.org/abs/2609.22514v2) (7 December 2026).
The table follows the [v2 PDF](source/arxiv-2609.22514v2.pdf). Line numbers refer to
[`paper-v2.txt`](source/paper-v2.txt). Use the [v2 TeX](source/arxiv-2609.22514v2/) for formulas.

**Status.** All 21 theorem anchors are sealed and proved using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). The original audits checked these declarations against v1
and the author rulings. Their `paper.txt` references still point to the [v1 transcript](source/paper.txt).
The [v2 comparison](review/source-audit/arxiv-v2.md) covers the one revised statement, Lemma 2.18,
and the change in equation numbering.

The project uses Lean 4 `v4.36.0-rc2`, Mathlib `9d581dff` and DLQG1
(`jacopoborga/DLQG1-bipolar-triangulations-Lean` at `5c4602b`, imported read-only).

## 1. The results

Each anchor is one declaration in [`DirectedUST/Frozen/Anchors/`](DirectedUST/Frozen/Anchors/).
The authors approved the statements under [ruling R4](review/approvals/M1-M2.md) before the freeze
at commit `473c0c8`. Each proof calls the corresponding [internal theorem](DirectedUST/Internal/Anchors/).

The table lists the declarations to use for v2. For Lemma 2.18 it gives the exact v2 statement
derived from the original anchor. The first-passage law is listed separately as a supplement.

| Paper | Lean declaration | V2 lines | Status | Original audit |
|---|---|---|---|---|
| Thm 1.5 (existence/uniqueness of the Busemann function) | `DirectedUST.thm_1_5` | [L439-446](source/paper-v2.txt#L439-L446) | PROVED | [`AU-P5-thm-1-5.md`](review/audits/AU-P5-thm-1-5.md) |
| Thm 1.6 (scaling limit: two-sided strictly 3/2-stable Lévy process) | `DirectedUST.thm_1_6` | [L456-459](source/paper-v2.txt#L456-L459) | PROVED | [`AU-P10-batch.md`](review/audits/AU-P10-batch.md) |
| Thm 1.7 (1) independence of the increments | `DirectedUST.thm_1_7_1` | [L464-465](source/paper-v2.txt#L464-L465) | PROVED | [`AU-P9-batch.md`](review/audits/AU-P9-batch.md) |
| Thm 1.7 (2) stationarity of the increments | `DirectedUST.thm_1_7_2` | [L479-480](source/paper-v2.txt#L479-L480) | PROVED | [`AU-P8-batch.md`](review/audits/AU-P8-batch.md) |
| Thm 1.7 (3) exponential lower tail | `DirectedUST.thm_1_7_3` | [L482-486](source/paper-v2.txt#L482-L486) | PROVED | [`AU-P7-batch.md`](review/audits/AU-P7-batch.md) |
| Thm 1.7 (4) `X(k) − X(k−1) ≤ 1` for `k ≤ 0` | `DirectedUST.thm_1_7_4` | [L488-490](source/paper-v2.txt#L488-L490) | PROVED | [`AU-P7-batch.md`](review/audits/AU-P7-batch.md) |
| Thm 1.8 (mean zero, `x^{-3/2}` tails with one constant) | `DirectedUST.thm_1_8` | [L495-502](source/paper-v2.txt#L495-L502) | PROVED | [`AU-P10-batch.md`](review/audits/AU-P10-batch.md) |
| Thm 1.10 (meandric systems: `n^{1/3}` up to polylogs) | `DirectedUST.thm_1_10` | [L593-597](source/paper-v2.txt#L593-L597) | PROVED | [`AU-P13-batch.md`](review/audits/AU-P13-batch.md) |
| Thm 1.12 (√2-mated-CRT map: `n^{1/3}` up to polylogs) | `DirectedUST.thm_1_12` | [L646-650](source/paper-v2.txt#L646-L650) | PROVED | [`AU-P13-batch.md`](review/audits/AU-P13-batch.md) |
| Prop 2.7 (Mullin maps ↔ walks) | `DirectedUST.prop_2_7` | [L1120-1134](source/paper-v2.txt#L1120-L1134) | PROVED | [`AU-P3-prop-2-7.md`](review/audits/AU-P3-prop-2-7.md) |
| Lemma 2.10 (intrinsic orientation) | `DirectedUST.lemma_2_10` | [L1213-1219](source/paper-v2.txt#L1213-L1219) | PROVED | [`AU-P4-lemma-2-10.md`](review/audits/AU-P4-lemma-2-10.md) |
| Lemma 2.18 (finiteness of the Boltzmann mass) | [`DirectedUST.lemma_2_18_v2`](DirectedUST/ArxivV2/Lemma_2_18.lean) | [L1604-1605](source/paper-v2.txt#L1604-L1605) | PROVED | [Underlying anchor](review/audits/AU-P6-lemma-2-18.md) · [v2 comparison](review/source-audit/arxiv-v2.md) |
| Supplement to Lemma 2.18 (first-passage law) | `DirectedUST.lemma_2_18_restricted` | — | PROVED | [`AU-P6-lemma-2-18.md`](review/audits/AU-P6-lemma-2-18.md) |
| Lemma 2.19 (cut maps: orientations, conditional independence) | `DirectedUST.lemma_2_19` | [L1650-1664](source/paper-v2.txt#L1650-L1664) | PROVED | [`AU-P9-batch.md`](review/audits/AU-P9-batch.md) |
| Prop 3.5 (infinitely many simultaneous running minima) | `DirectedUST.prop_3_5` | [L2064-2066](source/paper-v2.txt#L2064-L2066) | PROVED | [`AU-P2-prop-3-5.md`](review/audits/AU-P2-prop-3-5.md) |
| Thm 6.1 (directed diameter of the uniform Mullin map) | `DirectedUST.thm_6_1` | [L3642-3647](source/paper-v2.txt#L3642-L3647) | PROVED | [`AU-P11-batch.md`](review/audits/AU-P11-batch.md) |
| Thm 6.2 (directed diameter of the UST map) | `DirectedUST.thm_6_2` | [L3821-3826](source/paper-v2.txt#L3821-L3826) | PROVED | [`AU-P11-batch.md`](review/audits/AU-P11-batch.md) |
| Thm 6.4 (1), (2) (boundary-to-boundary distances, joint) | `DirectedUST.thm_6_4` | [L3907-3918](source/paper-v2.txt#L3907-L3918) | PROVED | [`AU-P12-batch.md`](review/audits/AU-P12-batch.md) |
| Prop 7.1 (mated map vs Mullin map distances) | `DirectedUST.prop_7_1` | [L4250-4257](source/paper-v2.txt#L4250-L4257) | PROVED | [`AU-P8-batch.md`](review/audits/AU-P8-batch.md) |
| Prop 7.2 (comparison of three directed mated maps, KMT) | `DirectedUST.prop_7_2` | [L4513-4526](source/paper-v2.txt#L4513-L4526) | PROVED | [`AU-P7-batch.md`](review/audits/AU-P7-batch.md) |
| Lemma 7.3 (= [GHS20, Lemma 2.2]) | `DirectedUST.lemma_7_3` | [L4585-4586](source/paper-v2.txt#L4585-L4586) | PROVED | [`AU-P1-lemma-7-3.md`](review/audits/AU-P1-lemma-7-3.md) |

The 171 frozen definitions of the statement surface (`DirectedUST/Frozen/**`, one per file, bound by
`frozen-anchor-manifest.json`) were audited at M1 (`review/audits/AU-M1-surface-{A,B,C}.md`); every anchor audit re-checked
that its definition closure is byte-identical to the frozen one.

### Lemma 2.18 in v2

For every pair of nonnegative integers, the unnormalized mass in Definition 2.17 is finite.
The public declaration `DirectedUST.lemma_2_18_v2` takes just those two integers as arguments.

```lean
import DirectedUST.ArxivV2.Lemma_2_18

example (ℓ r : ℕ) : DirectedUST.boltzC ℓ r < ⊤ :=
  DirectedUST.lemma_2_18_v2 ℓ r
```

The proof extracts finiteness from the first conjunct of the
[sealed theorem](DirectedUST/Frozen/Anchors/Lemma_2_18.lean#L58-L63) `DirectedUST.lemma_2_18`.
The other conjunct concerns a conditional law for `ℓ = 0` and plays no role in the v2 statement.

The paper counts quadrant walks and applies Stirling’s formula. The
[Lean proof](DirectedUST/Internal/Lemma218/Finite.lean#L66-L109) instead uses disjoint events in the
walk space to bound the mass by `4^(ℓ+1)`. Equations (2.19)–(2.22) of v2 are not needed for this proof.

## 2. Intermediate results of the paper

The following results have internal proofs. The [dependency graph](DEPGRAPH.md) (tag `depgraph-v1`, 475 nodes)
records the v1 arguments. For the new proof in §2.6, see the [v2 comparison](review/source-audit/arxiv-v2.md).

| Paper | Lean | File |
|---|---|---|
| Lemma 2.3 (stack counts) | `lemma_2_3` | `Infrastructure/Mullin/Procedure/Stacks.lean` |
| Lemma 2.11 (Jordan-type lemma, no clockwise cycle) | `no_cw_cycle`, Jordan lemma | `Infrastructure/Mullin/Orientation/{Jordan,NoCwCycle}.lean` |
| Lemma 2.12 (orientation characterised) | `orient_unique` | `Infrastructure/Mullin/Orientation/Characterize.lean` |
| Lemma 2.13 (increasing time pairs along geodesics) | `lemma_2_13` | `Internal/Mullin/Orientation/{IncreasingGeneral,IncreasingCut}.lean` |
| Lemma 2.16 (spanning trees of the cut maps) | `lemma216Concl_left`, `lemma216Concl_right` | `Internal/Lemma219/Lemma216*.lean` |
| Lemmas 2.20, 2.21 (window rule) | | `Infrastructure/Mullin/Orientation/Window.lean` |
| Lemma 3.2 (cut vertices) | `lemma_3_2` | `Internal/Thm15/Core.lean`, `Infrastructure/Mullin/Infinite/CutVertex.lean` |
| Lemma 3.4 (i.i.d. excursions between simultaneous running minima) | `iIndepFun_exc`, `identDistrib_exc`, `ae_flatten_exc` | `Internal/Section3/Lemma34.lean` |
| Prop 4.4, Lemma 4.5 (stage conditional independence, Hewitt–Savage) | `lemma_4_5_factor`, `block_pattern_indep_of_stageCondIndep`, `stageCondIndep_of_CI` | `Internal/Section4/*.lean` |
| Lemma 5.1 (one-step relations) | `lemma_5_1` | `Internal/Section5/StepRelations.lean` |
| Lemma 5.2 (recursion (5.13)) | `lemma_5_2_of_CI` | `Internal/Section5/Recursion.lean` |
| Lemma 5.3 (finite first moments) | `fpm_gpm_mean_of_CI` | `Internal/Section5/FiniteMean.lean` |
| Lemmas 5.4, 5.5 and the analytic core of Thm 1.8 | `lemma_5_4`, `gpm_deep`, `analytic_core` | `Internal/Thm18/*.lean`, `Internal/Section5/Deep.lean` |
| §6 proofs ((6.2)-(6.17), (6.18)-(6.23), Thm 6.4 (1), (2)) | `sec6_tail_prefix`, `ust_tail_poly`, `sec6_64_key`, `sec6_walk_lower_bound` | `Internal/Section6/*.lean` |
| §7.3 proofs of Thms 1.10, 1.12 | `thm_1_10_of_scales`, `thm_1_12_of_scales` | `Internal/{Thm110,Thm112}/*.lean` |

The `_of_CI` / `_of_scales` names are conditional helpers whose single hypothesis is the exact type of a then-unsealed anchor
(`Lemma219CI` = the second conjunct of `lemma_2_19`; `Thm61Stmt`, `Thm64Stmt` = the types of `thm_6_1`, `thm_6_4`); every one is
discharged by the sealed anchor in the provider (`Internal/Section4/StageCISealed.lean`, `Internal/Anchors/Thm_1_10.lean`, …).

External inputs proved in-project (ruling R2, no EXTERNAL axioms or citations in the Lean code): planar Brownian motion
(Lévy–Ciesielski construction, strong Markov property, reflection), the 1-D KMT strong coupling for the simple walk
(Chatterjee's route), the heavy-tailed two-sided functional CLT used by Thm 1.6, the [GM21a, Lemma 5.4] concentration inequality,
Lemma 7.3 (= [GHS20, Lemma 2.2]) and the degree bound [GHS20, Lemma 3.4]. From DLQG1 the project reuses the directed-path
quiver `sdp`, the Tauberian theorem above one, local-J1 Skorokhod tools and independence/Hewitt–Savage tools.

## 3. Readings, rulings and coverage gaps (`ERRATA.md`)

* **R1 (map definitions; coverage gap).** Maps are walk-built: the FUIST map of Def 1.4 is the FUI Mullin map of a one-sided
  simple random walk with its half edges deleted (§2.7), and the directed UST map with `n` edges is the Mullin construction of a
  uniform quadrant excursion of length `2n` (`ustWalkLaw`). The Benjamini–Schramm identification of the UIST map [She16, Che17]
  and the surjectivity of the Mullin bijection onto abstract spanning-tree-decorated maps are **cited, not formalized**; Prop 2.7
  is formalized as injectivity of the construction plus "the contour exploration recovers the walk" onto intrinsic Mullin maps.
* **Lemma 2.18 (E1 resolved in v2).** V2 removes the conditional-law claim and mass identity that failed
  for `ℓ ≥ 1` in v1. Finiteness follows from the first part of the approved statement.
  The same anchor also proves positivity and the `ℓ = 0` identities. The separate `lemma_2_18_restricted`
  gives the first-passage law for all parameters. These additional results are supplementary in v2.
* **AUTO-8.** Thms 1.6–1.8 are stated for every measurable almost-sure Busemann function `X`.
* **AUTO-1.** Lemma 2.19 is stated on the encoding walks of the cut maps (equivalent to the map-level statement by Prop 2.7).
* **AUTO-12.** The leftmost geodesic is the literal boundary arc of Def 2.14.
* **R4 Q1.** Thm 1.6's limit is the process-level predicate `IsStrictStableUpwardLevyLaw (3/2)`; two-sided glue convention AUTO-13.
* **AUTO-25.** Thm 1.12's event (over the induced map of an arbitrary a.s.-continuous version) need not be measurable;
  `P.real` of it is the outer measure, which is bounded (stronger than for any measurable modification).
* Source gaps repaired in proofs without changing statements: the §2.7 window rule (AUTO-4), Prop 4.4 junk value on a null set
  (AUTO-23), §6 gaps (6.30), (6.42) (maximal Hoeffding, running minimum), §7.3 gaps (7.25), (7.27), (7.32) (AUTO-25); the
  v1 dependency graph lists 98 SOURCE_GAP nodes with their repairs.

See [the original rulings](ERRATA.md) for R0–R4, AUTO-1…AUTO-26 and the v1 erratum E1.

## 4. Reproducing

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
(cd source && sha256sum -c SHA256SUMS)
lake exe cache get   # Mathlib cache
lake build           # builds every module under DirectedUST/
tools/check.sh       # gate: module headers, frozen-anchor guard, forbidden constructs, axioms of all anchors
python3 -I tools/check_results.py
```
