# RESULTS — paper → Lean

Borga–Gwynne–Wang, *Directed distances in spanning-tree-decorated planar maps: exact exponent, scaling limit and
universality*, arXiv:2609.22514v1 (source pin: `source/SHA256SUMS`; result numbers follow the compiled PDF; locators
`paper.txt:Lx-Ly`). Lean 4 `v4.36.0-rc2`, Mathlib `9d581dff`, dependency DLQG1 (`jacopoborga/DLQG1-bipolar-triangulations-Lean`
@ `5c4602b`, consumed read-only by import).

**Status: every theorem anchor is sealed and proved, with no `sorry` and the standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).** Every anchor was checked by a fresh Sonnet statement audit
(`lean-statement-audit`: pinned ABI and closure hashes, independent reconstruction from the source, five-bin table, inhabitation, seal diff, axioms).

## 1. The results

Each anchor is one declaration in `DirectedUST/Frozen/Anchors/<File>.lean`, frozen at commit `473c0c8` after the author's approval
of the statement surface (ruling R4, `review/approvals/M1-M2.md`); the only change since then is the proof body
`by exact DirectedUST.Internal.<name> …` (provider in `DirectedUST/Internal/Anchors/<File>.lean`).

| Paper | Lean anchor | Source | Status | Audit |
|---|---|---|---|---|
| Thm 1.5 (existence/uniqueness of the Busemann function) | `DirectedUST.thm_1_5` | L436-445 | PROVED | `review/audits/AU-P5-thm-1-5.md` |
| Thm 1.6 (scaling limit: two-sided strictly 3/2-stable Lévy process) | `DirectedUST.thm_1_6` | L454-462 | PROVED | `AU-P10-batch.md` |
| Thm 1.7 (1) independence of the increments | `DirectedUST.thm_1_7_1` | L464-491 | PROVED | `AU-P9-batch.md` |
| Thm 1.7 (2) stationarity of the increments | `DirectedUST.thm_1_7_2` | L464-491 | PROVED | `AU-P8-batch.md` |
| Thm 1.7 (3) exponential lower tail | `DirectedUST.thm_1_7_3` | L464-491 | PROVED | `AU-P7-batch.md` |
| Thm 1.7 (4) `X(k) − X(k−1) ≤ 1` for `k ≤ 0` | `DirectedUST.thm_1_7_4` | L464-491 | PROVED | `AU-P7-batch.md` |
| Thm 1.8 (mean zero, `x^{-3/2}` tails with one constant) | `DirectedUST.thm_1_8` | L495-505 | PROVED | `AU-P10-batch.md` |
| Thm 1.10 (meandric systems: `n^{1/3}` up to polylogs) | `DirectedUST.thm_1_10` | L571-580 | PROVED | `AU-P13-batch.md` |
| Thm 1.12 (√2-mated-CRT map: `n^{1/3}` up to polylogs) | `DirectedUST.thm_1_12` | L637-650 | PROVED | `AU-P13-batch.md` |
| Prop 2.7 (Mullin maps ↔ walks) | `DirectedUST.prop_2_7` | L1112-1134 | PROVED | `AU-P3-prop-2-7.md` |
| Lemma 2.10 (intrinsic orientation) | `DirectedUST.lemma_2_10` | L1204-1220 | PROVED | `AU-P4-lemma-2-10.md` |
| Lemma 2.18 (Boltzmann maps; corrected, E1) | `DirectedUST.lemma_2_18` | L1603-1640 | PROVED | `AU-P6-lemma-2-18.md` |
| Lemma 2.18 (restricted form, E1) | `DirectedUST.lemma_2_18_restricted` | L1603-1640 | PROVED | `AU-P6-lemma-2-18.md` |
| Lemma 2.19 (cut maps: orientations, conditional independence) | `DirectedUST.lemma_2_19` | L1643-1680 | PROVED | `AU-P9-batch.md` |
| Prop 3.5 (infinitely many simultaneous running minima) | `DirectedUST.prop_3_5` | L2053 | PROVED | `AU-P2-prop-3-5.md` |
| Thm 6.1 (directed diameter of the uniform Mullin map) | `DirectedUST.thm_6_1` | L3626-3640 | PROVED | `AU-P11-batch.md` |
| Thm 6.2 (directed diameter of the UST map) | `DirectedUST.thm_6_2` | L3809-3820 | PROVED | `AU-P11-batch.md` |
| Thm 6.4 (1), (2) (boundary-to-boundary distances, joint) | `DirectedUST.thm_6_4` | L3898-3910 | PROVED | `AU-P12-batch.md` |
| Prop 7.1 (mated map vs Mullin map distances) | `DirectedUST.prop_7_1` | L4242-4260 | PROVED | `AU-P8-batch.md` |
| Prop 7.2 (comparison of three directed mated maps, KMT) | `DirectedUST.prop_7_2` | L4506-4530 | PROVED | `AU-P7-batch.md` |
| Lemma 7.3 (= [GHS20, Lemma 2.2]) | `DirectedUST.lemma_7_3` | L4579-4660 | PROVED | `AU-P1-lemma-7-3.md` |

The 171 frozen definitions of the statement surface (`DirectedUST/Frozen/**`, one per file, bound by
`frozen-anchor-manifest.json`) were audited at M1 (`review/audits/AU-M1-surface-{A,B,C}.md`); every anchor audit re-checked
that its definition closure is byte-identical to the frozen one.

## 2. Intermediate results of the paper

They are proved as internal lemmas (no separate anchors); the dependency graph `DEPGRAPH.md` (tag `depgraph-v1`, 475 nodes)
records every step. Only code used by the 21 anchors is kept (unused declarations were removed on 2026-11-26). Main locations:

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
* **E1 (source erratum).** Lemma 2.18 is false as printed for `ℓ ≥ 1`; the frozen `lemma_2_18` is the corrected statement and
  `lemma_2_18_restricted` the restricted law. The main line does not depend on the false part.
* **AUTO-8.** Thms 1.6–1.8 are stated for every measurable almost-sure Busemann function `X`.
* **AUTO-1.** Lemma 2.19 is stated on the encoding walks of the cut maps (equivalent to the map-level statement by Prop 2.7).
* **AUTO-12.** The leftmost geodesic is the literal boundary arc of Def 2.14.
* **R4 Q1.** Thm 1.6's limit is the process-level predicate `IsStrictStableUpwardLevyLaw (3/2)`; two-sided glue convention AUTO-13.
* **AUTO-25.** Thm 1.12's event (over the induced map of an arbitrary a.s.-continuous version) need not be measurable;
  `P.real` of it is the outer measure, which is bounded (stronger than for any measurable modification).
* Source gaps repaired in proofs without changing statements: the §2.7 window rule (AUTO-4), Prop 4.4 junk value on a null set
  (AUTO-23), §6 gaps (6.30), (6.42) (maximal Hoeffding, running minimum), §7.3 gaps (7.25), (7.27), (7.32) (AUTO-25); the
  dependency graph lists 98 SOURCE_GAP nodes with their repairs.

All rulings: `ERRATA.md` (R0–R4, AUTO-1…AUTO-26, E1).

## 4. Reproducing

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
lake exe cache get   # Mathlib cache
lake build           # builds every module under DirectedUST/
tools/check.sh       # gate: module headers, frozen-anchor guard, forbidden constructs, axioms of all anchors
```
