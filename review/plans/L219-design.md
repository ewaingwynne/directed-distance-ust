# D7: design of the Lemma 2.19 / Lemma 2.16 provider (geodesic cut maps, Φ, size additivity, conditional independence)

Status: design spike, no tracked Lean written. Author: Sonnet design agent D7, 2026-11-21. Inputs: `CLAUDE.md`, `ERRATA.md`
(AUTO-1 route (b), AUTO-3, AUTO-12, AUTO-15, AUTO-17 (iv), AUTO-19, AUTO-21 (iv)), `STATUS.md`, `review/plans/carriers.md` (Q4, Q5, §4.2),
`TOPO-design.md` §5.1, `SEC45-design.md` (CM, STG), `source/paper.txt:L1440-1815`, `DEPGRAPH.md` (closures of `lem:2.19`, `lem:2.16`),
`tools/ref/geodesic.py`, the frozen files `Frozen/Anchors/Lemma_2_19.lean`, `Frozen/Geodesic/*`, `Frozen/Triangulation/*`, `Frozen/Boltzmann/*`,
and the landed generic layers `Infrastructure/Mullin/{Generic,Procedure,Orientation}`.

## 0. Summary

1. **No defect in any frozen definition.** All 3 437 walks of `A_{ℓ,r}` with `|w| ≤ 7` (every `(ℓ, r)`; the 21 845 walks of length ≤ 7 contain exactly these) and
   440 random `A`-walks of length 8-12 were run through the *literal* frozen definitions (`leftmostBoundaryArcWith`, `geodesicArrows`,
   `floodFaces`, `firstIn`, `sigOn`, `sigInvOn`, `geodesicCutMaps`, `leftRestrictedOrient`, `rightRestrictedOrient`; only the noncomputable `MullinVertex.dist`
   was replaced by a BFS over the same arrow set, see §1.4). Every claim of the paper that the anchor needs holds: `leftmostGeodesic` is a directed geodesic
   equal to the greedy leftmost path; both cut maps satisfy `MData.IsMullin` (13 conjuncts, evaluated literally); the intrinsic orientations are the restricted
   ones (conjunct 1); `|w| + s = |a| + |b|` (2.25); `Φ` is injective and its image is exactly `Proj_L × Proj_R` (rectangle, 3 437 slices, 0 missing); gluing `(a, b)` back
   reproduces a map of `A_{ℓ,r}` with leftmost geodesic length `s` whose cut maps encode `(a, b)` (2 691 pairs, 0 failures). Details and counterexample-free
   statistics in §1.3. **Nothing needs an author ruling.**
2. **Lemma chain** (§3): `adequacy of the literal arc` → `Jordan for I = ba ∪ P via lens cycles` → `generic restriction layer` → `IsMullin of both cut maps` (Euler by
   *additivity* + the DLQG1 bound `χ ≤ 2`, no surgery) → `orientation = restriction` (`orient_unique`, transfer lemma TR) → `classes M^L_{ℓ,s}, M^R_{s,r}` → `Φ injective`
   (piecewise isomorphism, **no abstract gluing needed for injectivity**) → `Φ surjective` (abstract glue; the one construction we cannot avoid) → measure assembly.
   All 37 theorem statements (and 19 definitions) elaborate (Appendix A; 36 `sorry`, only in the probe; the final assembly `lemma_2_19_from_chain` is a real proof from the chain).
3. **Exports** for CM/STG (§4): `sep_lr`, `vertex_corr_left/right`, `darts_cover/inter`, the sector structure `sig_glue`, `cut_orient`, `cut_size_add`. TR is `isCW_transfer`.
4. **Packet plan** (§5): 19 packets LG1…LG19, 2 S + 17 M (none ≥ 3000; the four packets of 650-900 lines are small M), **≈ 28k lines** (range 23–33k), two workers, critical path LG1→LG3→LG4→LG12→LG13→LG14→LG16→LG17→LG19 (≈ 13.6k lines), glue stream LG9→LG10→LG11→LG18 (≈ 7.7k) in parallel.
   This is **≈ 5–6× the "provider ≈ 5k" of SEC45-design and ≈ 3–4× carriers' 6–9k**: the earlier figures counted neither the adequacy of the literal frozen
   arc/flood/rotation definitions, nor the Jordan argument for the non-simple curve `I`, nor the Euler/orbit counting for the restricted rotations and for the glue.
5. **Biggest risks:** (1) the glue `IsMullin`/literal-arc packets LG10, LG18 (no cheaper route; the glue definition `glue` of Appendix A is numerically validated, §1.3);
   (2) LG4 Jordan for the non-simple `I`; (3) LG5/LG14 orbit counting for restricted rotations; (4) LG8 adequacy of the literal clockwise-boundary-arc definition.

## 1. Frozen-definition reconnaissance

### 1.1 What each definition computes, and the adequacy lemma it forces first

Throughout `t = MullinTriangulation.ofWalk w`, `m = t.toData` (`mullinMap w = .proper m` for `w ≠ []`), `ℓ = #∂_L`, `x¹ = tail c1`, `x² = u`.

| frozen definition | what it computes (read from the Lean text) | adequacy lemma it forces | packet |
|---|---|---|---|
| `MullinVertex.dist xs a b` | DLQG1 `sdp` of the quiver whose arrows are the darts of `orientation xs` (`instQuiverMullinVertex`), as `Option ℕ`; `none` if infinite or an id is not a vertex | **A0**: `dist = some k` iff there is a list-of-darts directed path (consecutive: head = next tail) of length `k` and none shorter (`IsGeo12`, `DirPath` of Appendix A); layer monotonicity | LG6 |
| `geodesicArrows dist xs 0 u` | the arrows `a ∈ orientation xs` with `d(0,tail a) + 1 + d(head a, u) = d(0,u)`, all finite | **A0'**: `a ∈ G` iff `a` lies on some directed geodesic `0 → u`; then `d(0, head a) = d(0, tail a) + 1`, hence `G ∩ α̂ G = ∅` (no dart is a geodesic arrow and the reverse of one) | LG6 |
| `leftmostBoundaryArcWith dist xs` | `len = d(0,u)`; `len = 0 ⇒ some []`. Else `D = G ++ G.map α̂`, `σ_U z = firstIn D (σ̂ z)`, `φ_U z = σ_U (α̂ z)`; `st = firstIn D startM`, `en = firstIn D endM`; the orbit `o = iterList φ_U (|mdarts|+2) st`; the arc is `o.take (o.takeWhile (· ≠ en)).length`. `none` iff no directed path | **A3** (hardest adequacy): for `w ∈ A_{ℓ,r}` it is `some P` with `P ⊆ G` (no reverse dart), a simple directed path `x¹ → x²` of length `d(0,u)`, equal to the greedy path "first geodesic arrow clockwise after `α̂` of the previous dart"; the first occurrence of `en` in the orbit is at index `|P|`; and the **sector property (LM)**: no `D`-dart lies strictly between `α̂ p_i` and `p_{i+1}` in the rotation at the head of `p_i` | LG8 |
| `leftmostGeodesic` | the instance with `MullinVertex.dist` | none | – |
| `floodFaces s B f0` | `fuel = |mdarts| + 2` rounds of `eraseDups` closure of `[f0]` under dual steps across full edges whose `edgeId ∉ B` | **T1**: `f ∈ floodFaces ↔ DualReach` (fuel suffices); every face of `m` appears in `faceId` form | LG7 |
| `firstIn`, `sigOn`, `sigInvOn` | first `S`-dart in the orbit of `σ̂` from `z` (bounded by `|mdarts|+2`); `σ_S z = firstIn S (σ̂ z)` (junk `z` if none); `σ_S⁻¹` by `find?` on `S` | **G0**: for `S ⊆ dom` closed under the orbit it meets (always, finite): `σ_S` is a permutation of `S` with inverse `sigInvOn`; `σ_S`-orbit of `z` = `σ`-orbit of `z` ∩ `S`. They are defeq to the generic `firstOn/sigOn/sigInvOn` of Appendix A (checked by `rfl`), so everything is proved on `MData`, not on `MullinTriangulation` | LG1 |
| `geodesicCutMaps` | nonempty `P`: `baD = lst.reverse.map inl`, `IE = edgeId (baD ++ P)`, `R = floodFaces IE (faceId endM)`, `DL = {y : edge ∈ IE ∨ face ∉ R}`, `DR = {y : edge ∈ PE ∨ (edge ∉ IE ∧ face ∈ R)}`; `m^L = (DL, σ_DL, tree = inT, c1 = b1, c2 = σ_DL (α̂ b_ℓ), vidx = ℓ, ē = none)`, `m^R = (DR, σ_DR, tree = inT ∨ edge ∈ PE, c1 = p1, c2 = σ_DR (α̂ p_s), vidx = s, ē = none)`; any empty/`none` case ⇒ `(point, mullinMap w)` | **B1** unfolding to `restrict` (Appendix A, `geodesicCutMaps_eq`); **T2** `DL ∪ DR = mdarts`, `DL ∩ DR = {darts of edges of P}`, both closed under `α̂`, half edges ∈ `DR ∖ DL`, `ba ∖ P ⊆ DL ∖ DR`; the empty-`P` arm is exactly `ℓ = 0` (`s = 0 ⇔ ℓ = 0`, numerically exact) | LG7, LG12 |
| `leftGeodesicMap`, `rightGeodesicMap` | the two components | `cut_isMullin`, `cut_orient`, `cut_mem_classes` | LG14–LG16 |
| `leftRestrictedOrient`, `rightRestrictedOrient` | `m^L.dom ∩ orientation w`; `m^R.dom ∩ (orientation w` with every edge of `P` replaced by its `P` dart`)`; `.point ↦ []` | conjunct 1 reduces to `restrict_orient_left/right` (generic, Appendix A) | LG3, LG15 |
| `boltzmannLaw ℓ r` | `C⁻¹ • Σ_w 4^{-|w|} 1[IsA ℓ r w] δ_w` on `List Step` (all subsets measurable) | conditional probabilities are `tsum`s over `w`; rectangle lemma `condIndep_of_rectangle` | LG19 |

### 1.2 Observations about the frozen statement (none is a defect)

* **O1** `lemma_2_19` has no hypothesis `s ≤ ℓ` or `1 ≤ s`. `s = 0` is the `P = []` arm (`ℓ = 0`): cut maps `(point, m)`; conditioning on `GeoLen 0` and `encL = []` always, so both sides are equal
  (`condIndep_trivial`). `s > ℓ` is a null event (a geodesic is no longer than the directed path `ba`), both sides are `0` (`μ[|S] T = (μ S)⁻¹ * μ (S ∩ T)`, `∞ * 0 = 0`).
* **O2** The conditioning set `{w | GeoLen s w}` contains walks outside every `A_{ℓ,r}`; they carry no Boltzmann mass, so no statement about junk cut maps is ever needed.
* **O3** The marks are as the paper: `v̄ = x²` (`vidx = |ba|`, resp. `|P|`), `ē = none`, `c1^R = p1` (first dart of `P`). Conjunct 2 is on `encodingWalk`s, so isomorphism invariance (`encodingWalk_iso_invariant`) is all that is used about representatives.
* **O4** Lemma 2.19's `M^L_{ℓ,s}` clause (4) "the ccw arc is the *unique* geodesic" is what makes `Φ` injective on the glue side (it pins `P` intrinsically inside `m^L`); the numerics confirm: `SDP(eL) = s` and the geodesic is unique for all 2 691 `eL`. See also OQ1.

### 1.3 Evaluation on the frozen definitions (commands and results)

Harness: Appendix B (verbatim). The frozen definitions are in `noncomputable section`s, but all except `MullinVertex.dist` compile, so the harness `#eval`s the **frozen
`leftmostBoundaryArcWith`, `geodesicArrows`, `floodFaces`, `sigOn`, `sigInvOn`, `ofWalk`, `orientation`, `MData.{contour,baSeg,encodingWalk,orient,orbCount,…}`
unchanged**, with `dist := mkDist w` (all-pairs BFS over the arrows `tailM d → headM d, d ∈ orientation w`; this is the definition of the quiver distance, so the stand-in
is faithful; the bridge `dist = sdp` is lemma A0, not numerics). `geodesicCutMaps` was copied with a `dist` parameter (`cutMapsD`, verbatim body) because it calls the
noncomputable `leftmostGeodesic`. `isMullinB` is the 13-conjunct literal `MData.IsMullin` as a `Bool` (the `Decidable` instance is not synthesized because of the dependent
`orbKey` clause, so it is split into `decide`d conjuncts: same text). Commands (cwd `P = ~/directed-distance-ust`, `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`):

```
lake env lean .lake/probes/D7/W_<chunk>.lean     # 26 chunks: n0..n5, n6_{E,N,W,S}, n7_{EE,..,SS}; each prints one line per A-walk (record)
lake env lean .lake/probes/D7/V_<chunk>.lean     # same chunks, record2 (counts, SEP-LR, cover/inter, geodesic counts)
lake env lean .lake/probes/D7/R_r<n>_<k>.lean    # 55 chunks of 8 random A-walks, n = 8..12 (160, 120, 80, 48, 32 walks; seed 20261121; quadrant-walk reversal)
lake env lean .lake/probes/D7/G_<k>.lean         # 24 chunks: glue(mullinMap a, mullinMap b) for every (a,b) of the rectangle (2 691 pairs)
```

Results (aggregated with `agg1b.py`, `agg2.py`; all numbers are exact counts):

| check (per walk `w ∈ A_{ℓ,r}`) | `n ≤ 7` (3 437 walks: 1, 2, 6, 18, 60, 200, 700, 2 450 by length) | random `n = 8…12` (440 walks) |
|---|---|---|
| `leftmostGeodesic w = some P` (never `none`), `P` a directed path of orient darts, tail `x¹`, head `x²`, `|P| = d(0,u)` | 0 failures | 0 |
| literal arc `=` greedy leftmost path | 0 failures | 0 |
| `s = 0 ⇔ ℓ = 0`; `s ≤ ℓ` | exact (746 walks with `s = 0`, 2 691 with `s ≥ 1`) | – |
| `MMap.IsMullin` of `m^L` and `m^R` (13 conjuncts) | 0 failures | 0 |
| conjunct 1: `orient (m^L) =set leftRestrictedOrient`, same for `R` | 0 failures | 0 |
| `|encL| = size L`, `|encR| = size R`, `|w| + s = size L + size R`, `size (mullinMap w) = |w|` | 0 failures | 0 |
| `DL ∪ DR = mdarts`; `DL ∩ DR = darts of edges of P`; `ba ∖ P ∉ DR`; `m^L` has no half edges | 0 failures | 0 |
| **SEP-LR**: a left-only dart and a right-only dart at one vertex ⇒ the vertex is on `P` | 0 failures | 0 |
| Euler additivity `V = V_L + V_R − (s+1)`, `E = E_L + E_R − s`, `F = F_L + F_R − 1`, half edges `H = H_L + H_R`; `χ(m^L) = χ(m^R) = 2` | 0 failures | 0 |
| `SDP(eL) = SDP(eR) = s`; `eL ∈ A_{ℓ,0}`, `eR ∈ A_{s,r}`; geodesic of `eL` unique | 0 failures | – |
| `Φ` injective on each `(ℓ, r, s)` | 0 collisions | – |
| image of `Φ` on `(ℓ,r,s)` equals `Proj_L × Proj_R` restricted to `|a| + |b| − s ≤ 7` | 3 437 pairs, 0 missing (377 pairs skipped: size > 7) | – |
| `glue (mullinMap a) (mullinMap b)` (Appendix A) for every rectangle pair: `isMullinB`, encoding walk `∈ A_{ℓ,r}`, `|·| + s = |a| + |b|`, `|leftmost| = s`, `encL = a`, `encR = b` | **2 691 / 2 691 pairs, 0 failures** | – |

Context: 169 of the 2 691 walks with `s ≥ 1` have `0 < s < ℓ` (a genuine left region), 462 have more than one geodesic, 2 522 have `P ⊆ ba` (all edges shared); in the 2 691 − 2 522 = 169 non-hugging walks `P`
leaves `ba`. The three classes of `I = ba ∪ P` (shared edges, pinches at common vertices, lens) all occur. The random walks contain 343 with `s ≥ 1`, 29 with `0 < s < ℓ`.
Independent oracle: `tools/ref/geodesic.py` (D1A: 9 109 Φ-instances, counting identity `W = A * B'` for six `(ℓ,r,s)`, `n ≤ 8`) agrees; it is the check of the exact paper
sets `M^L_{ℓ,s}` (clause (4) ccw arc = unique geodesic), which the Lean harness checks only through its consequences (`SDP = s`, unique geodesic, rectangle, glue round trip).

One intermediate finding (design-relevant, not a frozen-statement issue). Three drafts of `glue` were run: (1) rotation `σ_L` except at outgoing `P`-darts: wrong already on the smallest pair (`a = W`, `b = WNS`),
because at `x¹` only `p_1` is shared (merge order `p_1, R-block, L-block`) and at `x²` only `α̂ p_s` is shared (merge order `α̂ p_s, L-block, R-block`); (2) with the three vertex types but the corner `c2 := c2^L`: failed on ≈ 60% of the 899 pairs run before it was stopped
(the corner after the end of `ba` in the glued map is `σ_glue(α̂ b_ℓ)`, which lies in the right block); (3) the `glueSig`/`glue` of Appendix A (both fixes): **2 691/2 691**. The three vertex types are what packet LG12 (sector structure) must prove.

### 1.4 Limits of the evaluation

* `MullinVertex.dist` is not evaluated (noncomputable DLQG1 `sdp`); A0 supplies the bridge. Everything else is literal.
* The exact paper classes (clause (4)) are checked by the Python oracle; in Lean only their necessary consequences and the full round trip through `glue` are checked.
* Finite evidence only; the ranges are `|w| ≤ 7` exhaustive and `8 ≤ |w| ≤ 12` random.

## 2. The mathematical plan in five ideas

**(I1) Everything on `MData`.** The cut maps are restrictions of one rotation system. `Cut.restrict m S tr c1 c2 v` (Appendix A) is defeq to the frozen `sigOn/sigInvOn`-based data; all
topology is proved for an abstract `h : m.IsMullin` and an abstract dart list `P`. The frozen `MullinTriangulation` is touched only in LG6–LG8, LG16, LG18 (adequacy and bridge).

**(I2) Euler by additivity, not surgery.** For `m^L`, `m^R` connected rotation systems, DLQG1's `eulerChar_le_two_of_isConnected` (already used in `EulerBridge`) gives `χ ≤ 2`. Counting
orbits (vertices = `σ`-orbits met by the dart set; faces = `φ`-orbits) gives `χ(m) = χ(m^L) + χ(m^R) − 2` (`euler_add`, evaluated exactly), so `χ(m) = 2` forces `χ(m^L) = χ(m^R) = 2`.
The same count for the glue gives `χ(glue) = χ_L + χ_R − 2 = 2` with equality, so there the inequality is not needed.
The counting needs the sector structure (I4): vertices off `P` are on one side, vertices on `P` split into an `L`-block and an `R`-block.

**(I3) Jordan for `I = ba ∪ P` by lens cycles.** `I` is not a simple cycle: `P` may share edges with `ba` (2 522 of 2 691 walks hug it) and touch it at common vertices. Between consecutive common vertices `z, z'`
(both ordered identically on `ba` and `P`: otherwise `ba[z→z'] ∪ P[z'→z]` is a clockwise directed simple cycle, contradicting `no_cw_cycle`; clockwise because a dart of `ba` has the external face on its left) the closed curve
`C = ba[z,z'] ∪ P[z,z']⁻¹` is a *simple cycle*, to which the landed `jordan_disjoint` applies. Its darts of `ba` seed the external face into `LHat C`, so the face on the **right** of every `P`-dart lies in `LHat C ⊇ R̂(I)` and the face on its **left** in `RHat C`, hence not in `R̂(I)`
(`left_of_P_not_R`). The reverse inclusion `right_of_P_in_R` (needed so that the right sector of `P` lies in `DR`) uses that `δ(non-R)` is a Z2-cycle supported on `I`, hence a sum of lens cycles, hence `non-R` is a union of lens interiors (potential uniqueness on the connected dual).

**(I4) The rotation of `m` is the interleaving of the two restricted rotations (`sig_glue`).** Around a vertex `v_i` of `P`: `[α̂ p_{i-1}, left block, p_i, right block]`; at `x¹`: `[p_1, right block, left block starting at b_1]`; at `x²`:
`[α̂ p_s, left block, α̂ b_ℓ, right block starting at c2]`. All three are consequences of the literal arc (sector property LM) and of `R̂` (I3). This gives SEP-LR, the vertex correspondence, the counts of (I2), the piecewise isomorphism of (I5), and the glue.

**(I5) Injectivity of Φ needs no glue.** If `m^L ≅ m'^L` and `m^R ≅ m'^R` (isomorphisms from `iso_of_encodingWalk_eq` applied to the equal encoding walks, both sides `IsMullin` by LG14), define `f = f_L ∪ f_R`. `P` is intrinsic in `m^L`
(the unique geodesic of `(m^L, E_{m^L})`, preserved by `orient_iso_invariant`) and is `ba(m^R)` (preserved by `Transport.baSeg`), so `f_L, f_R` agree dart by dart on `P` and `α̂ P`; `alp`, `tree` agree by construction, `sig` by (I4). Then `m ≅ m'` and
`w = f₃(m) = f₃(m') = w'` (Prop 2.7). **Surjectivity does need the abstract glue** (the rectangle property is exactly "cut maps of different maps recombine"); counting alone cannot replace it (no independent count of `|{w ∈ A_{ℓ,r}: SDP = s}|`).

Other points: the distance transfer (clause (3)–(4) of the classes) is path surgery along `P` using SEP-LR only (a geodesic of `m` that uses a left-only dart makes a second geodesic of `m^L`, or a path longer than `s`; §3, `cut_mem_classes`); the glued map's literal arc is `P` because the left block at `x¹`, `v_i`, `x²` contains no geodesic arrow and `P` is a geodesic (the same sector argument); the measure assembly is bookkeeping on `Measure.sum` of Diracs.

## 3. The lemma chain (exact statements, elaborated in Appendix A)

Notation: `A = IsA ℓ r`, `GeoLen s w := (leftmostGeodesic w).map List.length = some s`, `encL w = (leftGeodesicMap w).encodingWalk`, `encR` likewise. Appendix A is `.lake/probes/D7/S1.lean`, compiles with 36 `sorry` (probe only; 37 theorems, 56 declarations).

| # | statement (Appendix A name) | proof route | graph nodes | packet |
|---|---|---|---|---|
| G0 | `sigOn_mem`, `sigOn_sigInvOn`, `sigInvOn_sigOn`, `orbit_sigOn`; `restrict` | `iterList` period of a permutation of `dom`; first hit exists since `z` itself recurs | (def:2.15 carrier) | LG1 |
| B1 | `geodesicCutMaps_eq` (+ `leftDarts`, `rightDarts`) | unfold + `simp` + `rfl` (the `sigOn`/`sigInvOn` bridge is `rfl` (checked); in the probe the first attempt `unfold; rw; simp; rfl` for the whole equation left one unclosed goal that was not diagnosed, so the probe keeps `sorry`; LG7 owns it) | def:geodesicCutMaps | LG7 |
| T1 | `floodFaces_iff` (`DualReach`) | monotone saturating iteration, fuel `|mdarts| + 2` ≥ number of faces (count of faces ≤ darts) | def:2.15#left-right-sets | LG7 |
| T2 | `darts_cover`, `darts_inter` (+ closure under `α̂`, half edges ∈ `DR`) | by definition of `DL, DR` and `T1` (`faceId` constant on an `α̂`-edge off `IE`) | def:2.15#left-right-sets | LG7 |
| A0 | `dist ⇄ IsGeo12`, `geodesicArrows` | DLQG1 `sdp`/`IsShortest` API; list ↔ `Quiver.Path` | def:2.14, def:sdpE | LG6 |
| A3 | `leftmostGeodesic_some`, `leftmostGeodesic_isGeo`, LM sector property, `= greedy` | layer function `d(0,·)`; `φ_U` stays in one face of `U`; a backward step `α̂ z'` would put the outer face of `U` inside a lens of two geodesics, contradicting that it contains the external face (Jordan for the lens, as I3) | def:2.14#boundary-arc-directed | LG8 |
| T3 | `left_of_P_not_R`, `right_of_P_in_R` (`RFaces`) | lens decomposition (I3) | def:2.15#left-right-sets | LG4 |
| TR | `isCW_transfer` (hypothesis `hext` = (H1): the external face of the restriction is dual-reachable from that of the ambient map avoiding the cycle) | each `φ_S`-step is a chain of `φ`-faces joined across deleted edges (fan lemma in "deleted edge" form); `FReach` API (`symm`, `trans`, mono) | (TOPO §5.1) | LG3 |
| SEP | `sep_lr`, `vertex_corr_left/right`, `sig_glue` | (I3)+(I4) | – (CM export) | LG12 |
| EUL | `euler_add` | (I2): orbit counting of `σ_S`, `φ_S` (`cycCount` API, `orbCount_eq_cycCount`), SEP, T2 | lem:2.16 (Euler conjunct) | LG5, LG14 |
| 216 | `lemma_2_16_left` (T^L spanning tree, α-closed without half edges, `treeReach`, `|T|/2 + 1 = V`) and the same for `T^R` | the paper's proof: `T^L` is a subforest (no cycle), no half edge, vertices = those of `DL`; connectivity: a branch from `x²` leaving `m^L` has a segment `S` outside `P` that is doubly oriented (not on `ba`), and `P[x,x'] ∪ S` is a simple cycle all of whose darts are in `E_m`, clockwise by (H1)+TR, contradicting `no_cw_cycle`; `T^R` from `T^L` | lem:2.16, #reduction, #TL-connected | LG13 |
| MUL | `cut_isMullin` | 13 conjuncts: laws (G0, T2), Euler (EUL), tree (216), `c1, c2` on one face and `ba(m^L) = ba`, `ba(m^R) = P` (sector structure: `φ_L (b_i) = b_{i+1}`, `φ_R (p_i) = p_{i+1}` by LM), simple `ba` (from `m`, resp. geodesic), `vidx ≤ |ba|`, half edges in `restSeg(m^R)` (all in `DR`), `ē` | lem:2.19#Phi-well-defined | LG14 |
| ORI | `restrict_orient_left`, `restrict_orient_right`, `cut_orient` (= conjunct 1) | `orient_unique` (Lemma 2.12) on `m^L`/`m^R` with the requirements (1)-(3) by restriction and (4) from `no_cw_cycle` on `m` + TR; for `R`, `E^R ⊆ E_m` since `P` is a directed path of `E_m` | lem:2.19#Phi-orientation-left/right | LG3, LG15 |
| CLS | `cut_mem_classes` (`IsLeftClass ℓ s (encL w)`, `IsRightClass s r (encR w)`), `isLeftClass_replicate`, `isRightClass_replicate` (non-vacuity) | counts of `∂_L`, no half edges, `restSeg(m^L) = α̂ P` reversed (ccw arc is `P`); `SDP = s`: a shorter path `x¹ → x²` in `m^L` or `m^R` is one in `m`; uniqueness of the geodesic of `m^L`: a second geodesic `Q` of `m^L` is a geodesic of `m`, contradicting that `P` is the leftmost boundary arc of `U` (the union contains `Q`); `P` geodesic in `m^R`: it is one in `m` | lem:2.19#Phi-image-in-product, def:2.19.sets | LG16 |
| SIZE | `cut_size_add`: `|w| + s = |encL w| + |encR w|` | `size = 2E + H − |ba|`, `DL ∩ DR` = the `s` edges of `P` | lem:2.19#size-identity | LG16 |
| INJ | `iso_of_cut_iso`, `phi_injective` | (I5) | lem:2.19#bijection | LG17 |
| GLUE | `glue`, `glue_isMullin`, `glue_encodingWalk`, `cut_glue`, `phi_surjective` | (I2) equality count; rotation interleaving (I4); ba/`restSeg`/`vidx` from `m^L`; `c2` of the glue `= glueSig (α̂ b_ℓ)`; boundary counts; the literal arc of the glued map is `Pd` (geodesics lie in `DR`: a segment in the left block between `v_i, v_j` is a second geodesic of `m^L` if `j > i`, is too long if `j < i`; the left block holds no geodesic arrow; so `phi_U` follows `P`); cut it back | lem:2.19#gluing, #inverse-orientation, #inverse-membership, #bijection | LG9, LG10, LG11, LG18 |
| MEAS | `condIndep_trivial`, `condIndep_of_rectangle`, `lemma_2_19_from_chain` (the anchor) | for fixed `(ℓ, r, s)`, `W = {w : A ∧ GeoLen s}`; `(encL, encR)` injective with image `A_s × B_s` (rectangle); weight `4^{-|w|} = 4^s 4^{-|a|} 4^{-|b|}`; `μ[|W]{a, b} = c·4^{-|a|}1_A(a)·4^{-|b|}1_B(b)`; `tsum` over the rectangle; `0 · ∞` conventions | lem:2.19#product-formula, #nontrivial-setup, #trivial-case, lem:2.19 | LG19 |

`lemma_2_19_from_chain` (Appendix A) assembles the anchor from CONJUNCT 1 (`cut_orient`) and CONJUNCT 2 (`condIndep_trivial` for `s = 0`, `condIndep_of_rectangle` for `s ≥ 1`); it elaborates.

Note on the paper's two bullets "by comparing the definitions" (graph SOURCE_GAPs `#Phi-image-in-product`, `#inverse-membership`, `#bijection`): they are exactly CLS, GLUE's literal-arc part and INJ/`cut_glue`; they are the content of LG16, LG17, LG18.

## 4. Exports

* **To CM (`cut_locality`)**: `sep_lr` (no edge joins a left-only and a right-only vertex off `P`: darts with tails in the left-only class have heads in `V_L`), `vertex_corr_left/right`
  (vertices of `m^L, m^R` are the `tailM`-classes, injectively), `darts_cover`, `darts_inter`, the dart sets `leftDarts`/`rightDarts`, `P` a directed geodesic of `m` contained in both, `cut_orient` (so a directed path of `m^L`
  is a directed path of `m` and conversely for paths inside `DL`). CM's own argument (first hit of `P`, shortcut along `P`) then needs no further topology. Available after LG12; CM can start before `lemma_2_19` is sealed.
* **To STG**: the sealed `lemma_2_19` only (CM + `lemma_2_19`).
* **TR** (TOPO §5.1): `isCW_transfer`, with the explicit hypothesis `hext` = (H1). Non-vacuity: both cut maps satisfy `hext` (LG4 proves (H1): the faces of the left set are dual-reachable from the external face across `ba ∖ P` edges, avoiding any cycle contained in the dart set; the right map has the same property through its merged outer face).
* **To INF/TOPO**: none; the generic `restrict` API may be reused for sub-maps `m_{0,n}`.

## 5. Packet plan

Sizes are estimates of Lean lines (S < 500, M < 3000; none above 2.6k). Owned directories: `DirectedUST/Infrastructure/Mullin/Geodesic/` (generic, no frozen geodesic definitions imported) and `DirectedUST/Internal/Lemma219/` (adequacy and assembly; the provider `Internal/Anchors/Lemma_2_19.lean` is quarantined while the anchor is draft). Imports of frozen *definition* modules are allowed (AUTO-17 (iii)).

| id | content | file(s) | lines | S/M | needs | risk |
|---|---|---|---|---|---|---|
| LG1 | `firstOn/sigOn/sigInvOn/restrict`, permutation laws, orbit = ∩, `Closed (restrict …)`, `φ_S` as chain of `φ`-faces (fan form) | `Geodesic/Restrict.lean` | 650 | M | – | low |
| LG2 | `SameVtx`, `DirPath`, `IsPath12`, `IsGeo12`, `ccwArc`, `IsLeftClass`, `IsRightClass` (+ non-vacuity) | `Geodesic/Classes.lean` | 450 | S | – | low |
| LG3 | `FReach` API, **TR** `isCW_transfer`, `restrict_orient_left/right` | `Geodesic/Transfer.lean`, `Geodesic/Orient.lean` | 1 300 | M | LG1 (generic statements; instances in LG14, LG15) | medium |
| LG4 | **Jordan for `I`**: lens decomposition, common-vertex order, `left_of_P_not_R`, `right_of_P_in_R`, (H1) | `Geodesic/Lens.lean`, `Geodesic/LensR.lean` | 2 300 | M | LG1, LG2 | **high** |
| LG5 | orbit counts of restricted rotations, `euler_add` (generic form), `isMullin_euler_of_add` (DLQG1 `χ ≤ 2`) | `Geodesic/EulerAdd.lean` | 1 600 | M | LG1; the sector structure enters as an explicit `Prop` package `CutSplit` (proved in LG12 with its non-vacuity lemma) | medium-high |
| LG6 | `MullinVertex.dist ⇄ IsGeo12`, `geodesicArrows`, layers | `Internal/Lemma219/Dist.lean` | 700 | M | LG2 | medium |
| LG7 | `floodFaces` adequacy, `DL/DR` closure/cover/inter, bridge `geodesicCutMaps_eq` | `Internal/Lemma219/Flood.lean`, `Sets.lean` | 900 | M | LG1 | medium |
| LG8 | literal arc ⇒ geodesic path = greedy; LM sector property; first occurrence of `en` | `Internal/Lemma219/Arc.lean`, `ArcSector.lean` | 2 300 | M | LG6, LG7, LG4 (lens) | **high** |
| LG9 | `glue` definition, `alp`, `sig` (`glueSig`), `sigInv` laws, nodup, closure, tree, `c1/c2`, vertex types | `Geodesic/Glue.lean` | 1 300 | M | LG1, LG2 | medium |
| LG10 | `glue_isMullin`: Euler by counting (equality), spanning tree `T^L ∪ (T^R ∖ P)`, `ba(glue) = ba(m^L)`, simple, `restSeg`, half edges | `Geodesic/GlueMullin.lean`, `GlueTree.lean` | 2 400 | M | LG9, LG5 | **high** |
| LG11 | `glue_encodingWalk` (boundary counts `IsA ℓ r`, size `|a| + |b| − s`), orientation of the glued map restricted to `L`/`R` (`restrict_orient_*` instances) | `Geodesic/GlueCounts.lean` | 1 400 | M | LG10, LG3 | medium |
| LG12 | sector structure `sig_glue`, **SEP-LR**, vertex correspondence | `Internal/Lemma219/Sector.lean`, `Sep.lean` | 1 500 | M | LG4, LG7, LG8 | medium-high |
| LG13 | **Lemma 2.16**: `T^L`, `T^R` spanning trees | `Internal/Lemma219/Lemma216.lean` | 1 600 | M | LG3, LG4, LG12 | medium |
| LG14 | `cut_isMullin`: remaining conjuncts (`φ_L b_i = b_{i+1}`, `φ_R p_i = p_{i+1}`, `c2`, `vidx`, `ē`, Euler instance) | `Internal/Lemma219/CutMullin.lean`, `CutMullin2.lean` | 2 200 | M | LG5, LG12, LG13 | medium-high |
| LG15 | `cut_orient` = conjunct 1 | `Internal/Lemma219/CutOrient.lean` | 450 | S | LG3, LG14 | low |
| LG16 | `cut_mem_classes`, `cut_size_add` (distance transfer along `P`) | `Internal/Lemma219/CutClasses.lean` | 1 600 | M | LG6, LG12, LG14 | medium |
| LG17 | `iso_of_cut_iso`, `phi_injective` | `Internal/Lemma219/PhiInj.lean` | 1 600 | M | LG12, LG14, LG16 | medium |
| LG18 | glued map: literal leftmost arc `= Pd`, `cut_glue`, `phi_surjective` | `Internal/Lemma219/PhiSurj.lean`, `PhiSurj2.lean` | 2 600 | M | LG11, LG8, LG12 | **high** |
| LG19 | `condIndep_trivial`, `condIndep_of_rectangle`, `lemma_2_19` provider | `Internal/Lemma219/Assembly.lean`, `Internal/Anchors/Lemma_2_19.lean` | 850 | M | LG15, LG17, LG18 | low-medium |

Total ≈ 27 700 lines (central), range 23–33k; carriers.md's "6-9k Glue/Phi" and SEC45's "≈ 5k provider" are superseded.
Dependency edges `LG3 ← LG14` are for the *instances*; the generic statements of LG3 (TR, `restrict_orient_*`) are proved on abstract `h, h'` and need only LG1.

### Schedule (two workers, A = generic topology/algebra, B = frozen adequacy + glue)

| wave | worker A | worker B |
|---|---|---|
| 1 | LG1 (650) | LG2 (450), LG6 (700) |
| 2 | LG3 (1 500) | LG7 (900), LG9 (1 300) |
| 3 | LG4 (2 300) | LG8 (2 300; the lens-dependent part uses LG4's statements, fixed in Appendix A) |
| 4 | LG5 (1 800) | LG12 (1 500) (after LG4) ⇒ **CM may start here** |
| 5 | LG13 (1 600) | LG10 (2 400) (after LG5) |
| 6 | LG14 (2 200) | LG16 (1 600) (starts from LG14's `cut_isMullin` statement; fallback: wave 7) |
| 7 | LG15 (450), LG17 (1 600) | LG11 (1 400), LG18 (2 600) |
| 8 | LG19 (850) | – (audit support) |

Critical path (≈ 13 600 lines): LG1 → LG3 → LG4 → LG12 → LG13 → LG14 → LG16 → LG17 → LG19; the glue stream LG9 → LG10 → LG11 → LG18 (≈ 7 700) runs on the other worker and joins at LG19. Elapsed work per worker ≈ 14k lines.
The Fable fallback (CLAUDE.md "especially hard code", normally after a failed Sonnet attempt, never two at once) is recommended for LG4 and LG10/LG18 only.
Every packet: fresh-agent audit before sealing; sealing is for `lemma_2_19` only at LG19; LG1–LG18 are Infrastructure/Internal landings with `#print axioms` clean.

### Risks, riskiest first

1. **LG10 + LG18 (glue).** An abstract construction on `D ⊕ D'` with three vertex types and 13 `IsMullin` conjuncts, then the *literal* leftmost arc of the glued map. No cheaper route exists (§2 I5; route (a) walk surgery stays rejected). Mitigations: `glue` validated on 2 691 pairs; the Euler conjunct is an *equality* count; the arc argument reuses the sector structure and the geodesic-in-`DR` argument of LG16; Fable fallback.
2. **LG4 (Jordan for non-simple `I`).** The simple-lens reduction (I3) is new; `right_of_P_in_R` needs a cut-space/potential-uniqueness lemma on the dual graph (dual connectedness over *all* edges). Fallback: strengthen the hypothesis of LG9/LG14 to the weaker "right sector ⊆ `DR`" computed directly from the literal arc (it is numerically exact) if the hard direction stalls.
3. **LG5/LG14 orbit counting** for `σ_S`, `φ_S` (`cycCount` of restricted permutations; the DLQG1 `χ ≤ 2` import via `EulerBridge`). The additivity form avoids surgery, but vertex orbits at the three vertex types and face orbits through the merged outer face must be counted exactly.
4. **LG8 (adequacy of the literal boundary arc).** The monotone-boundary-walk argument and the first-occurrence-of-`en` bookkeeping with fuel `|mdarts|+2`; evaluated exactly on all walks (so only provability is at risk).
5. **LG13 (Lemma 2.16)**: the paper's proof is short but needs TR + (H1) + `no_cw_cycle`, and a clean lemma that a segment of the tree branch outside `P` is doubly oriented (off `ba`).
6. **Elaboration cost**: the frozen `MullinTriangulation` unfolds are expensive. Mitigation: all topology on `MData` with `rfl` bridges (`sigOn`, `sigInvOn` verified defeq), `module` imports narrowed, no `simp` on `ofWalk`.
7. **Bridge to DLQG1 `sdp`** (LG6): list-of-darts paths versus `Quiver.Path`/`ENat`; mechanical but fiddly.

## 6. Open questions

* **OQ1 (internal, not frozen).** `IsLeftClass`/`IsRightClass` (Appendix A) are internal Prop packages mirroring `def:2.19.sets`; each comes with a satisfiability lemma (`isLeftClass_replicate`, `isRightClass_replicate`). The fidelity of clause (4) ("ccw arc `= ccwArc m` is the unique directed geodesic") should be checked by `lean-statement-audit`
  against `paper.txt:L1682-1704` when LG2 lands. (The classes are not reachable from the frozen anchor, so no author ruling.)
* **OQ2.** Scheduling: CM can run (as the third stream replacing the lighter worker) as soon as LG12 lands (wave 4); should the orchestrator prefer to keep two workers on the provider (wave 5-7 compress by ≈ 1 wave) or start CM then?
* **OQ3.** The total (≈ 28k) exceeds the earlier 5k estimate by a factor 5-6. Nothing in the frozen statements can be weakened (conj. 2 needs surjectivity of Φ; the glue is unavoidable). If effort must be cut, the only soft lever is to prove Lemma 2.19's conjunct 2 first for `r = 0` (no half edges: removes the half-edge parts of LG10/LG14, about 10%), which is not recommended because `r ≥ 1` is what Thm 1.7 uses.
* **OQ4.** `leftmostGeodesic` literal-vs-greedy: AUTO-12 keeps the literal arc frozen; this design proves greedy = literal inside LG8 (needed for the adequacy and later for `def:2.14#leftmost-general`, AUTO-15 (i)). No change requested.
* **No frozen-definition defect was found; nothing is submitted for an author ruling.**

---

## Appendix A. Elaborated statements (`.lake/probes/D7/S1.lean`, deleted after use; compiles, 36 `sorry`)

Check: `cd P && lake env lean .lake/probes/D7/S1.lean` prints only "declaration uses `sorry`" warnings (36). Imports as in the first lines.

```lean
import DirectedUST.Infrastructure.Mullin.Orientation.Characterize
import DirectedUST.Infrastructure.Mullin.Orientation.NoCwCycle
import DirectedUST.Infrastructure.Mullin.Generic.Reconstruct
import DirectedUST.Infrastructure.Mullin.Generic.Transport
import DirectedUST.Infrastructure.Mullin.Procedure.IsMullin
import DirectedUST.Infrastructure.Mullin.Procedure.Size
import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryDict
import DirectedUST.Frozen.Geodesic.GeodesicCutMaps
import DirectedUST.Frozen.Geodesic.LeftGeodesicMap
import DirectedUST.Frozen.Geodesic.RightGeodesicMap
import DirectedUST.Frozen.Geodesic.LeftRestrictedOrient
import DirectedUST.Frozen.Geodesic.RightRestrictedOrient
import DirectedUST.Frozen.Geodesic.LeftmostGeodesic
import DirectedUST.Frozen.Boltzmann.IsA
import DirectedUST.Frozen.Boltzmann.BoltzmannLaw
import DirectedUST.Frozen.MullinMap.MMap_IsMullin
import DirectedUST.Frozen.MullinMap.MMap_orient
import DirectedUST.Frozen.MullinMap.MMap_size
import DirectedUST.Frozen.MullinMap.MMap_encodingWalk
import DirectedUST.Frozen.Boltzmann.InstMeasurableSpaceListStep
import DirectedUST.Frozen.MullinMap.MullinMap
import DirectedUST.Frozen.MullinMap.Orientation
import Mathlib.Probability.ConditionalProbability
open DirectedUST DirectedUST.Mullin

namespace DirectedUST.Mullin.Cut

/-! ### Layer G0: the generic restriction of a rotation system to a dart set (Infrastructure/Mullin/Geodesic/Restrict) -/

section G0
variable {D : Type} [DecidableEq D]

/-- the first dart of `S` met by `z, σ z, σ² z, …` (generic form of `MullinTriangulation.firstIn`) -/
def firstOn (m : MData D) (S : List D) (z : D) : Option D :=
  (iterList m.sig (m.dom.length + 2) z).find? fun d => S.contains d

/-- the restricted rotation (generic form of `MullinTriangulation.sigOn`) -/
def sigOn (m : MData D) (S : List D) (z : D) : D := (firstOn m S (m.sig z)).getD z

/-- the restricted inverse rotation (generic form of `sigInvOn`) -/
def sigInvOn (m : MData D) (S : List D) (y : D) : D := (S.find? fun x => sigOn m S x == y).getD y

/-- the sub-map of `m` on the dart set `S`, with the marks of Definition 2.15 -/
def restrict (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (vidx : ℕ) : MData D where
  dom := S
  alp := m.alp
  sig := sigOn m S
  sigInv := sigInvOn m S
  tree := tr
  c1 := c1
  c2 := c2
  vidx := vidx
  ebar := none

/-- (G0.1) the restricted rotation is a permutation of `S` with inverse `sigInvOn` when `S` is closed
under `sig`-orbits it meets (always) -/
theorem sigOn_mem (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z : D} (hz : z ∈ S) :
    sigOn m S z ∈ S := sorry
theorem sigOn_sigInvOn (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z : D} (hz : z ∈ S) :
    sigOn m S (sigInvOn m S z) = z := sorry
theorem sigInvOn_sigOn (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z : D} (hz : z ∈ S) :
    sigInvOn m S (sigOn m S z) = z := sorry
/-- (G0.2) the `σ_S`-orbit of a dart is the `σ`-orbit intersected with `S` (vertices of the sub-map) -/
theorem orbit_sigOn (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z y : D} (hz : z ∈ S) :
    y ∈ (restrict m S m.tree z z 0).orbit (sigOn m S) z ↔ y ∈ S ∧ y ∈ m.orbit m.sig z := sorry
end G0


/-! ### Layer G1: the frozen cut maps as generic restrictions (Internal/Lemma219/Bridge) -/

section Bridge
open MullinTriangulation

/-- the left dart set `DL` of the frozen `geodesicCutMaps` -/
def leftDarts (t : MullinTriangulation) (baD P : List MDart) : List MDart :=
  t.mdarts.filter fun y => ((baD ++ P).map t.edgeId).contains (t.edgeId y) ||
    !((t.floodFaces ((baD ++ P).map t.edgeId) (t.faceId t.endM)).contains (t.faceId y))

/-- the right dart set `DR` -/
def rightDarts (t : MullinTriangulation) (baD P : List MDart) : List MDart :=
  t.mdarts.filter fun y => (P.map t.edgeId).contains (t.edgeId y) ||
    (!(((baD ++ P).map t.edgeId).contains (t.edgeId y)) &&
      (t.floodFaces ((baD ++ P).map t.edgeId) (t.faceId t.endM)).contains (t.faceId y))

/-- (B1) unfolding of the frozen definition for a nonempty geodesic -/
theorem geodesicCutMaps_eq (w : List Step) (P : List MDart) (hP : leftmostGeodesic w = some P)
    {b1 bl p1 pl : MDart} (hb1 : (((ofWalk w).lst.reverse.map Sum.inl : List MDart)).head? = some b1)
    (hbl : (((ofWalk w).lst.reverse.map Sum.inl : List MDart)).getLast? = some bl)
    (hp1 : P.head? = some p1) (hpl : P.getLast? = some pl) :
    geodesicCutMaps w =
      (.proper (restrict (ofWalk w).toData (leftDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P)
          (ofWalk w).inT b1 (sigOn (ofWalk w).toData (leftDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P)
            ((ofWalk w).alp bl)) ((ofWalk w).lst.length)),
       .proper (restrict (ofWalk w).toData (rightDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P)
          (fun y => (ofWalk w).inT y || (P.map (ofWalk w).edgeId).contains ((ofWalk w).edgeId y)) p1
          (sigOn (ofWalk w).toData (rightDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P)
            ((ofWalk w).alp pl)) P.length)) := by
  sorry

end Bridge

/-! ### Layer G2: generic directed paths, geodesics, and the classes `M^L_{ℓ,s}`, `M^R_{s,r}` (Geodesic/Classes) -/

section Classes
variable {D : Type} [DecidableEq D]

/-- same vertex: the two darts lie in one `σ`-orbit -/
def SameVtx (m : MData D) (x y : D) : Prop := y ∈ m.orbit m.sig x

/-- a directed path of darts of `E_m`: consecutive darts meet (head of one = tail of the next) -/
def DirPath (m : MData D) (Q : List D) : Prop :=
  (∀ x ∈ Q, x ∈ m.orient) ∧ ∀ i (hi : i + 1 < Q.length), SameVtx m (m.alp Q[i]) Q[i + 1]

/-- a directed path from the apex of `C¹` to the apex of `C²` -/
def IsPath12 (m : MData D) (Q : List D) : Prop :=
  DirPath m Q ∧ (∀ x ∈ Q.head?, SameVtx m m.c1 x) ∧ (∀ y ∈ Q.getLast?, SameVtx m (m.alp y) m.c2) ∧
    (Q = [] → SameVtx m m.c1 m.c2)

/-- a directed geodesic from `x¹` to `x²`: a shortest such path -/
def IsGeo12 (m : MData D) (Q : List D) : Prop :=
  IsPath12 m Q ∧ ∀ Q', IsPath12 m Q' → Q.length ≤ Q'.length

/-- the counterclockwise boundary arc from `x¹` to `x²` (reverse of `restSeg`, darts reversed) -/
def ccwArc (m : MData D) : List D := (m.restSeg.map m.alp).reverse

/-- `M^L_{ℓ,s}` (`def:2.19.sets`), on encoding walks: `#∂_L = ℓ`, no half edges and `#∂^L = 0`
(`IsA ℓ 0`), `SDP = s` and the ccw arc is the unique directed geodesic; `s ≥ 1` -/
def IsLeftClass (ℓ s : ℕ) (a : List Step) : Prop :=
  1 ≤ s ∧ IsA ℓ 0 a ∧ ∃ m, mullinMap a = .proper m ∧ IsGeo12 m (ccwArc m) ∧ (ccwArc m).length = s ∧
    ∀ Q, IsGeo12 m Q → Q = ccwArc m

/-- `M^R_{s,r}`: `#∂_L = s`, `#∂_R = r`, `SDP = s` and the clockwise arc is a directed geodesic -/
def IsRightClass (s r : ℕ) (b : List Step) : Prop :=
  1 ≤ s ∧ IsA s r b ∧ ∃ m, mullinMap b = .proper m ∧ IsGeo12 m m.baSeg

/-- non-vacuity of the classes (satisfiability lemma required by hard rule 3): the straight arcs -/
theorem isLeftClass_replicate (s : ℕ) (hs : 1 ≤ s) : IsLeftClass s s (List.replicate s Step.n1) := sorry
theorem isRightClass_replicate (s r : ℕ) (hs : 1 ≤ s) :
    IsRightClass s r (List.replicate s Step.n1 ++ List.replicate r Step.n2 ++ List.replicate r Step.e2) := sorry
end Classes

/-! ### Layer L: the statements of the Lemma 2.19 chain (Internal/Lemma219) -/

section Chain

/-- the leftmost geodesic has length `s` -/
def GeoLen (s : ℕ) (w : List Step) : Prop := (leftmostGeodesic w).map List.length = some s

-- Adequacy (A): the literal leftmost arc is a directed geodesic of the Mullin map of `w`
theorem leftmostGeodesic_some (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) : ∃ P, leftmostGeodesic w = some P := sorry
theorem leftmostGeodesic_isGeo (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) (hne : w ≠ []) {P : List MDart}
    (hP : leftmostGeodesic w = some P) :
    ∃ m, mullinMap w = .proper m ∧ IsGeo12 m P := sorry
/-- the trivial case: `P = []` iff `ℓ = 0`, and then the cut maps are `(point, m)` -/
theorem cut_trivial (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) (h0 : GeoLen 0 w) :
    leftGeodesicMap w = .point ∧ rightGeodesicMap w = mullinMap w := sorry

-- Lemma 2.16 and IsMullin of the cut maps
theorem cut_isMullin (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) :
    (leftGeodesicMap w).IsMullin ∧ (rightGeodesicMap w).IsMullin := sorry
/-- Lemma 2.16 itself, as the two spanning-tree statements on the cut data -/
theorem lemma_2_16_left (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) {m : MData MDart}
    (hL : leftGeodesicMap w = .proper m) :
    (∀ d ∈ m.dom, m.tree d = true → m.alp d ∈ m.dom ∧ m.alp d ≠ d) ∧ (∀ d ∈ m.dom, d ∈ m.treeReach) ∧
      (m.dom.filter fun d => m.tree d).length / 2 + 1 = m.orbCount m.sig := sorry

-- conjunct 1 of the anchor (orientation = restriction), via `orient_unique` on the cut maps
theorem cut_orient (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) :
    (∀ d, d ∈ (leftGeodesicMap w).orient ↔ d ∈ leftRestrictedOrient w) ∧
    (∀ d, d ∈ (rightGeodesicMap w).orient ↔ d ∈ rightRestrictedOrient w) := sorry

-- membership in the classes
theorem cut_mem_classes (ℓ r s : ℕ) (w : List Step) (hw : IsA ℓ r w) (hs : GeoLen s w) (hs1 : 1 ≤ s) :
    IsLeftClass ℓ s (leftGeodesicMap w).encodingWalk ∧ IsRightClass s r (rightGeodesicMap w).encodingWalk := sorry
-- size additivity (2.25)
theorem cut_size_add (ℓ r s : ℕ) (w : List Step) (hw : IsA ℓ r w) (hs : GeoLen s w) :
    w.length + s = (leftGeodesicMap w).encodingWalk.length + (rightGeodesicMap w).encodingWalk.length := sorry
-- injectivity of Phi
theorem phi_injective (ℓ r s : ℕ) {w w' : List Step} (hw : IsA ℓ r w) (hw' : IsA ℓ r w')
    (hs : GeoLen s w) (hs' : GeoLen s w')
    (hL : (leftGeodesicMap w).encodingWalk = (leftGeodesicMap w').encodingWalk)
    (hR : (rightGeodesicMap w).encodingWalk = (rightGeodesicMap w').encodingWalk) : w = w' := sorry
-- surjectivity of Phi (gluing)
theorem phi_surjective (ℓ r s : ℕ) {a b : List Step} (ha : IsLeftClass ℓ s a) (hb : IsRightClass s r b) :
    ∃ w, IsA ℓ r w ∧ GeoLen s w ∧ (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b := sorry

end Chain

/-! ### Layer M: the measure-theoretic assembly -/
open MeasureTheory ProbabilityTheory in
theorem condIndep_of_rectangle (ℓ r s : ℕ) (hs : 1 ≤ s) :
    (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | GeoLen s w}] {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | GeoLen s w}] {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | GeoLen s w}] {w | (rightGeodesicMap w).encodingWalk = b}) := sorry


open MeasureTheory ProbabilityTheory in
/-- the case `s = 0`: the left map is the point and the right map is `m` -/
theorem condIndep_trivial (ℓ r : ℕ) :
    (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | GeoLen 0 w}] {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | GeoLen 0 w}] {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | GeoLen 0 w}] {w | (rightGeodesicMap w).encodingWalk = b}) := sorry


/-! ### Layer T: topology of the cut (Internal/Lemma219/Flood, Sets, Sep) -/

section Topology
open MullinTriangulation

/-- the inductive meaning of the frozen `floodFaces` (dual reachability across edges not in `B`) -/
inductive DualReach (t : MullinTriangulation) (B : List ℕ) (f0 : ℕ) : ℕ → Prop
  | seed : DualReach t B f0 f0
  | step {y : MDart} {f : ℕ} : y ∈ t.mdarts → t.alp y ≠ y → t.edgeId y ∉ B → t.faceId y = f →
      DualReach t B f0 f → DualReach t B f0 (t.faceId (t.alp y))

/-- (T1) adequacy of the bounded flood: the fuel `|mdarts| + 2` suffices -/
theorem floodFaces_iff (t : MullinTriangulation) (B : List ℕ) (f0 f : ℕ) (hf0 : ∃ y ∈ t.mdarts, t.faceId y = f0) :
    f ∈ t.floodFaces B f0 ↔ DualReach t B f0 f := sorry

variable (w : List Step) (P : List MDart)

/-- (T2) the dart sets: `DL ∪ DR` is everything, `DL ∩ DR` is the darts of the edges of `P`, both are
closed under `alp`, half edges lie in `DR ∖ DL`, `ba ∖ P` lies in `DL ∖ DR` (all numerically exact, n ≤ 7) -/
theorem darts_cover (hP : leftmostGeodesic w = some P) :
    ∀ y ∈ (ofWalk w).mdarts, y ∈ leftDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P ∨
      y ∈ rightDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P := sorry
theorem darts_inter (hP : leftmostGeodesic w = some P) :
    ∀ y ∈ (ofWalk w).mdarts, (y ∈ leftDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P ∧
        y ∈ rightDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P) ↔
      (ofWalk w).edgeId y ∈ P.map (ofWalk w).edgeId := sorry

/-- (SEP-LR, export to CM) a vertex that carries a left-only and a right-only dart lies on `P`;
vertices are the `tailM`-classes -/
theorem sep_lr (ℓ r : ℕ) (hw : IsA ℓ r w) (hP : leftmostGeodesic w = some P) {x y : MDart}
    (hxL : x ∈ leftDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P)
    (hxR : x ∉ rightDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P)
    (hyR : y ∈ rightDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P)
    (hyL : y ∉ leftDarts (ofWalk w) ((ofWalk w).lst.reverse.map Sum.inl) P)
    (hv : (ofWalk w).tailM x = (ofWalk w).tailM y) :
    (ofWalk w).tailM x ∈ P.map (ofWalk w).tailM ++ (P.getLast?.map (ofWalk w).headM).toList := sorry

/-- (vertex correspondence, export to CM) two darts of the left map are at one vertex of `m^L`
iff they are at one vertex of `m`; the same for `m^R` -/
theorem vertex_corr_left (ℓ r : ℕ) (hw : IsA ℓ r w) {m : MData MDart} (hL : leftGeodesicMap w = .proper m)
    {x y : MDart} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    SameVtx m x y ↔ (ofWalk w).tailM x = (ofWalk w).tailM y := sorry
theorem vertex_corr_right (ℓ r : ℕ) (hw : IsA ℓ r w) {m : MData MDart} (hR : rightGeodesicMap w = .proper m)
    {x y : MDart} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    SameVtx m x y ↔ (ofWalk w).tailM x = (ofWalk w).tailM y := sorry

/-- (T6) Euler additivity: `V = V_L + V_R - (s+1)`, `E = E_L + E_R - s`, `F = F_L + F_R - 1`; with
`χ ≤ 2` for connected maps (DLQG1) and `χ(m) = 2` this forces `χ(m^L) = χ(m^R) = 2` -/
theorem euler_add (ℓ r s : ℕ) (hw : IsA ℓ r w) (hs : GeoLen s w) (hs1 : 1 ≤ s) {m mL mR : MData MDart}
    (hm : mullinMap w = .proper m) (hL : leftGeodesicMap w = .proper mL) (hR : rightGeodesicMap w = .proper mR) :
    m.orbCount m.sig + (s + 1) = mL.orbCount mL.sig + mR.orbCount mR.sig ∧
    ((m.dom.filter fun d => m.alp d ≠ d).length / 2 + s =
      (mL.dom.filter fun d => mL.alp d ≠ d).length / 2 + (mR.dom.filter fun d => mR.alp d ≠ d).length / 2) ∧
    m.orbCount m.phi + 1 = mL.orbCount mL.phi + mR.orbCount mR.phi := sorry

/-- (SIGMA-GLUE) the rotation of `m` is read off the two restricted rotations -/
theorem sig_glue (ℓ r : ℕ) (hw : IsA ℓ r w) (hP : leftmostGeodesic w = some P) {mL mR : MData MDart}
    (hL : leftGeodesicMap w = .proper mL) (hR : rightGeodesicMap w = .proper mR) {x : MDart}
    (hx : x ∈ (ofWalk w).mdarts) :
    (ofWalk w).sig x = if x ∈ mR.dom ∧ (x ∈ P ∨ x ∉ mL.dom) then mR.sig x else mL.sig x := sorry

/-- (TR) the transfer lemma: a simple cycle of a restricted map that is clockwise there is
clockwise in the ambient map, provided the external face of the restriction is dual-reachable from the
external face of the ambient map avoiding the cycle (`hext`; proved for both cut maps by (H1)) -/
theorem isCW_transfer {D : Type} [DecidableEq D] {m m' : MData D} (h : m.IsMullin) (h' : m'.IsMullin)
    {S : List D} {tr : D → Bool} {c1 c2 : D} {v : ℕ}
    (hm' : m' = restrict m S tr c1 c2 v) (hS : S ⊆ m.dom) {C : List D}
    (hC : IsSimpleCycle h' C)
    (hext : FReach h C {fc h m.c1} (fc h c1)) (hcw : IsCW h' C) :
    IsSimpleCycle h C ∧ IsCW h C := sorry


/-- the region `R̂(I)` of the frozen cut: faces dual-reachable from the external face off the edges of `I` -/
def RFaces {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) (I : List D) : Set (Fc h) :=
  {f | FReach h I {fc h m.c1} f}

/-- (J-I) Jordan for the non-simple curve `I = ba ∪ P`, from `jordan_disjoint` on the simple "lens" cycles
`ba[z,z'] ∪ P[z,z']⁻¹` between consecutive common vertices (`no_cw_cycle` orders the common vertices
identically on `ba` and `P`): the face on the left of a dart of `P` that is not on `ba` is not in `R̂(I)`,
and the face on its right is. -/
theorem left_of_P_not_R {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}
    (hP : IsPath12 m P) (hsimple : (P.map (vt h)).Nodup) {p : D} (hp : p ∈ P)
    (hpb : p ∉ m.baSeg ∧ m.alp p ∉ m.baSeg) : fc h p ∉ RFaces h (m.baSeg ++ P) := sorry
theorem right_of_P_in_R {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}
    (hP : IsPath12 m P) (hsimple : (P.map (vt h)).Nodup) {p : D} (hp : p ∈ P)
    (hpb : p ∉ m.baSeg ∧ m.alp p ∉ m.baSeg) : fc h (m.alp p) ∈ RFaces h (m.baSeg ++ P) := sorry

/-- (O-L) the orientation of the left cut map is the restriction: `E^L = E_m ∩ DL` (Lemma 2.12 on `m^L` +
`TR` + `no_cw_cycle` on `m`); stated for any restriction with the same `ba` and the same tree -/
theorem restrict_orient_left {D : Type} [DecidableEq D] {m m' : MData D} (h : m.IsMullin) (h' : m'.IsMullin)
    {S : List D} {c1 c2 : D} {v : ℕ} (hm' : m' = restrict m S m.tree c1 c2 v) (hS : S ⊆ m.dom)
    (hba : m'.baSeg = m.baSeg) (hext : ∀ C : List D, (∀ x ∈ C, x ∈ S) → FReach h C {fc h m.c1} (fc h c1)) :
    ∀ d ∈ S, d ∈ m'.orient ↔ d ∈ m.orient := sorry

/-- (O-R) the orientation of the right cut map: the restriction, with the edges of `P` singly oriented
along `P` (here `P = ba(m^R)` is a directed path of `E_m`) -/
theorem restrict_orient_right {D : Type} [DecidableEq D] {m m' : MData D} (h : m.IsMullin) (h' : m'.IsMullin)
    {S : List D} {c1 c2 : D} {v : ℕ} {P : List D} (hP : IsPath12 m P)
    (hm' : m' = restrict m S (fun y => m.tree y || P.contains y || P.contains (m.alp y)) c1 c2 v)
    (hS : S ⊆ m.dom) (hba : m'.baSeg = P)
    (hext : ∀ C : List D, (∀ x ∈ C, x ∈ S) → FReach h C {fc h m.c1} (fc h c1)) :
    ∀ d ∈ S, d ∈ m'.orient ↔ (if d ∈ P ∨ m.alp d ∈ P then d ∈ P else d ∈ m.orient) := sorry

end Topology


/-! ### Layer GL: the abstract glue of two intrinsic Mullin data along `P` (Infrastructure/Mullin/Geodesic/Glue) -/

section Glue
variable {D D' : Type} [DecidableEq D] [DecidableEq D']

/-- embedding of the darts of the right map into the glued dart type: the darts of `ba(m^R) = P` and their
reverses are identified with the corresponding darts of the ccw arc of `m^L` -/
def embR (mL : MData D) (mR : MData D') (d : D') : D ⊕ D' :=
  match (mR.baSeg.idxOf? d : Option ℕ), (mR.baSeg.idxOf? (mR.alp d) : Option ℕ) with
  | some i, _ => (ccwArc mL)[i]?.elim (Sum.inr d) Sum.inl
  | none, some i => (ccwArc mL)[i]?.elim (Sum.inr d) (fun x => Sum.inl (mL.alp x))
  | none, none => Sum.inr d

/-- the glued data (carrier `D ⊕ D'`).  The rotation at a vertex is the unique interleaving of the two
restricted rotations (SIGMA-GLUE); three vertex types: interior vertex of `P`, `x¹` (only `p₁` shared),
`x²` (only `α p_s` shared), and the vertices off `P` (a single side).  Tree `T = T^L ∪ (T^R ∖ P)`;
marks from `m^L` (`v̄ = x²`, `ē = ∅`). -/
def glueSig (mL : MData D) (mR : MData D') : D ⊕ D' → D ⊕ D' := fun
  | .inl x =>
    match (ccwArc mL).idxOf? x with
    | some i =>
      (match mR.baSeg[i]? with
       | some p => if i = 0 ∧ mR.sig p = p then Sum.inl (mL.sig x) else embR mL mR (mR.sig p)
       | none => Sum.inl (mL.sig x))
    | none =>
      (match (ccwArc mL).getLast?, mR.baSeg.getLast? with
       | some pl, some ql =>
         if x = mL.sigInv (mL.alp pl) then
           (if mR.sig (mR.alp ql) = mR.alp ql then Sum.inl (mL.sig x) else embR mL mR (mR.sig (mR.alp ql)))
         else Sum.inl (mL.sig x)
       | _, _ => Sum.inl (mL.sig x))
  | .inr d =>
    match (ccwArc mL).head?, mR.baSeg.head? with
    | some p0, some q0 => if mR.sig d = q0 then Sum.inl (mL.sig p0) else embR mL mR (mR.sig d)
    | _, _ => embR mL mR (mR.sig d)

def glue (mL : MData D) (mR : MData D') : MData (D ⊕ D') :=
  let dom := mL.dom.map Sum.inl ++ (mR.dom.filter fun d => embR mL mR d = Sum.inr d).map Sum.inr
  { dom := dom
    alp := fun
      | .inl x => .inl (mL.alp x)
      | .inr d => embR mL mR (mR.alp d)
    sig := glueSig mL mR
    sigInv := fun z => (dom.find? fun y => glueSig mL mR y = z).getD z
    tree := fun
      | .inl x => mL.tree x
      | .inr d => mR.tree d
    c1 := .inl mL.c1
    c2 := (mL.baSeg.getLast?).elim (.inl mL.c2) fun b => glueSig mL mR (.inl (mL.alp b))
    vidx := mL.vidx
    ebar := none }

/-- (GL1) the glue of an `M^L_{ℓ,s}` map and an `M^R_{s,r}` map is an intrinsic Mullin map
(Lemma 2.19, `#gluing`; the Euler count is `χ = χ_L + χ_R - 2 = 2` by direct orbit counting) -/
theorem glue_isMullin {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a) (hb : IsRightClass s r b)
    {mL mR : MData MDart} (hL : mullinMap a = .proper mL) (hR : mullinMap b = .proper mR) :
    (glue mL mR).IsMullin := sorry

/-- (GL2) the glued map has the boundary counts `(ℓ, r)`: its encoding walk is in `A_{ℓ,r}`, of length `|a| + |b| - s` -/
theorem glue_encodingWalk {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a) (hb : IsRightClass s r b)
    {mL mR : MData MDart} (hL : mullinMap a = .proper mL) (hR : mullinMap b = .proper mR) :
    IsA ℓ r (glue mL mR).encodingWalk ∧ (glue mL mR).encodingWalk.length + s = a.length + b.length := sorry

/-- (GL3) the glued map is cut back along its leftmost geodesic into `(m^L, m^R)` (up to isomorphism) -/
theorem cut_glue {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a) (hb : IsRightClass s r b)
    {mL mR : MData MDart} (hL : mullinMap a = .proper mL) (hR : mullinMap b = .proper mR) :
    GeoLen s (glue mL mR).encodingWalk ∧
      (leftGeodesicMap (glue mL mR).encodingWalk).encodingWalk = a ∧
      (rightGeodesicMap (glue mL mR).encodingWalk).encodingWalk = b := sorry

/-- (INJ) two Mullin maps whose cut maps are isomorphic are isomorphic: the piecewise map is an isomorphism
by `sig_glue`; `P` is intrinsic in `m^L` (unique geodesic) so the two partial isomorphisms agree on `P` -/
theorem iso_of_cut_iso {w w' : List Step} {ℓ r s : ℕ} (hw : IsA ℓ r w) (hw' : IsA ℓ r w')
    (hs : GeoLen s w) (hs' : GeoLen s w')
    (hL : MMap.Iso (leftGeodesicMap w) (leftGeodesicMap w')) (hR : MMap.Iso (rightGeodesicMap w) (rightGeodesicMap w')) :
    MMap.Iso (mullinMap w) (mullinMap w') := sorry

end Glue

end DirectedUST.Mullin.Cut

open DirectedUST DirectedUST.Mullin.Cut MeasureTheory ProbabilityTheory in
/-- the anchor from the chain (final assembly, probe) -/
theorem lemma_2_19_from_chain (ℓ r s : ℕ) :
    (∀ w : List Step, IsA ℓ r w →
      (∀ d, d ∈ (leftGeodesicMap w).orient ↔ d ∈ leftRestrictedOrient w) ∧
      (∀ d, d ∈ (rightGeodesicMap w).orient ↔ d ∈ rightRestrictedOrient w)) ∧
    (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
          {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (rightGeodesicMap w).encodingWalk = b}) := by
  refine ⟨fun w hw => cut_orient ℓ r w hw, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact condIndep_trivial ℓ r
  · exact condIndep_of_rectangle ℓ r s hs
```

## Appendix B. Evaluation harness (verbatim; `.lake/probes/D7/{G_0,R_r8_0}.lean` minus their final `#eval` line)

B1 is the shared prelude (BFS stand-in `mkDist`, literal copy `cutMapsD` of `geodesicCutMaps` with a `dist` parameter, `isMullinB`, `aPair`, `glue` test `checkPair`); B2 is `record`/`record2` (per-walk checks and counts).
The frozen `leftmostBoundaryArcWith`, `geodesicArrows`, `floodFaces`, `sigOn`, `sigInvOn`, `ofWalk`, `orientation`, `MData.*` are called unchanged.

```lean
import DirectedUST.Frozen.Geodesic.GeodesicCutMaps
import DirectedUST.Frozen.Geodesic.LeftmostBoundaryArcWith
import DirectedUST.Frozen.Geodesic.GeodesicArrows
import DirectedUST.Frozen.MullinMap.MMap_IsMullin
import DirectedUST.Frozen.MullinMap.MMap_orient
import DirectedUST.Frozen.MullinMap.MMap_size
import DirectedUST.Frozen.MullinMap.MMap_encodingWalk
import DirectedUST.Frozen.MullinMap.MullinMap
import DirectedUST.Frozen.MullinMap.Orientation
import DirectedUST.Frozen.Walk.WalkPos
open DirectedUST
instance : DecidableEq MDart := inferInstanceAs (DecidableEq (ℕ ⊕ ℕ))

def isMullinB {D : Type} [DecidableEq D] (m : MData D) : Bool :=
  decide (m.dom.Nodup) &&
  decide (∀ d ∈ m.dom, m.alp d ∈ m.dom ∧ m.sig d ∈ m.dom ∧ m.sigInv d ∈ m.dom ∧
    m.alp (m.alp d) = d ∧ m.sig (m.sigInv d) = d ∧ m.sigInv (m.sig d) = d) &&
  decide ((m.orbCount m.sig : ℤ) - ((m.dom.filter fun d => m.alp d ≠ d).length / 2 : ℕ) +
    m.orbCount m.phi = 2) &&
  decide (∀ d ∈ m.dom, m.tree d = true → m.tree (m.alp d) = true ∧ m.alp d ≠ d) &&
  decide ((m.dom.filter fun d => m.tree d).length / 2 + 1 = m.orbCount m.sig) &&
  decide (∀ d ∈ m.dom, d ∈ m.treeReach) &&
  decide (m.c1 ∈ m.dom) && decide (m.c2 ∈ m.dom) && decide (m.c2 ∈ m.orbit m.phi m.c1) &&
  decide (∀ d ∈ m.baSeg, m.tree d = true) &&
  decide ((m.baSeg.map (m.orbKey m.sig)) ++ ((m.baSeg.getLast?).map fun d => m.orbKey m.sig (m.alp d)).toList).Nodup &&
  decide (m.vidx ≤ m.baSeg.length) &&
  decide (∀ d ∈ m.dom, m.alp d = d → d ∈ m.restSeg) &&
  decide (m.ebar = none ∨ ∃ e ∈ m.dom, m.ebar = some e ∧ m.alp e = e)
def mmIsMullinB : MMap MDart → Bool
  | .point => true
  | .proper m => isMullinB m

/-- computable stand-in for `MullinVertex.dist`: all-pairs BFS table over orientation arrows -/
def mkDist (xs : List Step) : ℕ → ℕ → Option ℕ :=
  let t := MullinTriangulation.ofWalk xs
  let arrows := (orientation xs).map fun d => (t.tailM d, t.headM d)
  let V := t.vred.length + 1
  let bfs := fun (a : ℕ) =>
    let rec go : ℕ → ℕ → List ℕ → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
      | 0, _, _, _, acc => acc
      | fuel+1, k, frontier, seen, acc =>
        if frontier.isEmpty then acc else
        let acc' := acc ++ frontier.map (fun v => (v, k))
        let nxt := (arrows.filter fun p => frontier.contains p.1 && !seen.contains p.2).map (·.2) |>.eraseDups
        go fuel (k+1) nxt (seen ++ nxt) acc'
    go (V + 2) 0 [a] [a] []
  let table := (List.range V).map bfs
  fun a b => ((table[a]?).bind fun l => (l.find? fun p => p.1 == b).map (·.2))

def lmArc (dist : ℕ → ℕ → Option ℕ) (xs : List Step) : Option (List MDart) := leftmostBoundaryArcWith dist xs

def cutMapsD (dist : ℕ → ℕ → Option ℕ) (xs : List Step) : MMap MDart × MMap MDart :=
  match leftmostBoundaryArcWith dist xs with
  | none => (.point, mullinMap xs)
  | some P =>
    let t := MullinTriangulation.ofWalk xs
    let baD : List MDart := t.lst.reverse.map Sum.inl
    match baD.head?, baD.getLast?, P.head?, P.getLast? with
    | some b1, some bl, some p1, some pl =>
      let IE := (baD ++ P).map t.edgeId
      let PE := P.map t.edgeId
      let R := t.floodFaces IE (t.faceId t.endM)
      let inR := fun y => R.contains (t.faceId y)
      let DL := t.mdarts.filter fun y => IE.contains (t.edgeId y) || !(inR y)
      let DR := t.mdarts.filter fun y => PE.contains (t.edgeId y) || (!(IE.contains (t.edgeId y)) && inR y)
      (.proper
        { dom := DL, alp := t.alp, sig := t.sigOn DL, sigInv := t.sigInvOn DL, tree := t.inT,
          c1 := b1, c2 := t.sigOn DL (t.alp bl), vidx := baD.length, ebar := none },
       .proper
        { dom := DR, alp := t.alp, sig := t.sigOn DR, sigInv := t.sigInvOn DR,
          tree := fun y => t.inT y || PE.contains (t.edgeId y),
          c1 := p1, c2 := t.sigOn DR (t.alp pl), vidx := P.length, ebar := none })
    | _, _, _, _ => (.point, mullinMap xs)

def lOr (xs : List Step) (L : MMap MDart) : List MDart :=
  match L with
  | .point => []
  | .proper m => m.dom.filter fun d => d ∈ orientation xs
def rOr (xs : List Step) (R : MMap MDart) (P : List MDart) : List MDart :=
  match R with
  | .point => []
  | .proper m => m.dom.filter fun d =>
    if d ∈ P ∨ (MullinTriangulation.ofWalk xs).alp d ∈ P then d ∈ P else d ∈ orientation xs

def stepChar : Step → String | .e1 => "E" | .e2 => "N" | .n1 => "W" | .n2 => "S"
def wstr (w : List Step) : String := String.join (w.map stepChar)
def allWalks : ℕ → List (List Step)
  | 0 => [[]]
  | n+1 => (allWalks n).flatMap fun w => [Step.e1, Step.e2, Step.n1, Step.n2].map fun s => w ++ [s]

/-- Bool version of IsA, returns (ℓ, r) -/
def aPair (w : List Step) : Option (ℕ × ℕ) :=
  let ps := walkPos w
  let e := ps.getLastD (0,0)
  if e.1 ≤ 0 ∧ e.2 ≤ 0 ∧ ps.all (fun p => e.1 ≤ p.1 ∧ e.2 ≤ p.2) then some (e.1.natAbs, e.2.natAbs) else none

def sameSet (a b : List MDart) : Bool := a.all (b.contains ·) && b.all (a.contains ·)


/-- greedy leftmost path (paper's description): from corner start, first geodesic arrow clockwise -/
def greedy (dist : ℕ → ℕ → Option ℕ) (xs : List Step) : Option (List MDart) :=
  let t := MullinTriangulation.ofWalk xs
  match dist 0 t.u with
  | none => none
  | some len =>
    if len = 0 then some [] else
    let G := geodesicArrows dist xs 0 t.u
    match t.firstIn G t.startM with
    | none => none
    | some d0 =>
      let rec go : ℕ → List MDart → MDart → List MDart
        | 0, acc, _ => acc
        | k+1, acc, d =>
          if acc.length ≥ len then acc else
          match t.firstIn G (t.sig (t.alp d)) with
          | none => acc
          | some d' => go k (acc ++ [d']) d'
      some (go (len + 1) [d0] d0)


section G
variable {D D' : Type} [DecidableEq D] [DecidableEq D']
/-- the counterclockwise boundary arc from `x¹` to `x²` (reverse of `restSeg`, darts reversed) -/
def ccwArc (m : MData D) : List D := (m.restSeg.map m.alp).reverse

/-- embedding of the darts of the right map into the glued dart type: the darts of `ba(m^R) = P` and their
reverses are identified with the corresponding darts of the ccw arc of `m^L` -/
def embR (mL : MData D) (mR : MData D') (d : D') : D ⊕ D' :=
  match (mR.baSeg.idxOf? d : Option ℕ), (mR.baSeg.idxOf? (mR.alp d) : Option ℕ) with
  | some i, _ => (ccwArc mL)[i]?.elim (Sum.inr d) Sum.inl
  | none, some i => (ccwArc mL)[i]?.elim (Sum.inr d) (fun x => Sum.inl (mL.alp x))
  | none, none => Sum.inr d

/-- the glued data (carrier `D ⊕ D'`).  The rotation at a vertex is the unique interleaving of the two
restricted rotations (SIGMA-GLUE); three vertex types: interior vertex of `P`, `x¹` (only `p₁` shared),
`x²` (only `α p_s` shared), and the vertices off `P` (a single side).  Tree `T = T^L ∪ (T^R ∖ P)`;
marks from `m^L` (`v̄ = x²`, `ē = ∅`). -/
def glueSig (mL : MData D) (mR : MData D') : D ⊕ D' → D ⊕ D' := fun
  | .inl x =>
    match (ccwArc mL).idxOf? x with
    | some i =>
      (match mR.baSeg[i]? with
       | some p => if i = 0 ∧ mR.sig p = p then Sum.inl (mL.sig x) else embR mL mR (mR.sig p)
       | none => Sum.inl (mL.sig x))
    | none =>
      (match (ccwArc mL).getLast?, mR.baSeg.getLast? with
       | some pl, some ql =>
         if x = mL.sigInv (mL.alp pl) then
           (if mR.sig (mR.alp ql) = mR.alp ql then Sum.inl (mL.sig x) else embR mL mR (mR.sig (mR.alp ql)))
         else Sum.inl (mL.sig x)
       | _, _ => Sum.inl (mL.sig x))
  | .inr d =>
    match (ccwArc mL).head?, mR.baSeg.head? with
    | some p0, some q0 => if mR.sig d = q0 then Sum.inl (mL.sig p0) else embR mL mR (mR.sig d)
    | _, _ => embR mL mR (mR.sig d)

def glue (mL : MData D) (mR : MData D') : MData (D ⊕ D') :=
  let dom := mL.dom.map Sum.inl ++ (mR.dom.filter fun d => embR mL mR d = Sum.inr d).map Sum.inr
  { dom := dom
    alp := fun
      | .inl x => .inl (mL.alp x)
      | .inr d => embR mL mR (mR.alp d)
    sig := glueSig mL mR
    sigInv := fun z => (dom.find? fun y => glueSig mL mR y = z).getD z
    tree := fun
      | .inl x => mL.tree x
      | .inr d => mR.tree d
    c1 := .inl mL.c1
    c2 := (mL.baSeg.getLast?).elim (.inl mL.c2) fun b => glueSig mL mR (.inl (mL.alp b))
    vidx := mL.vidx
    ebar := none }

end G
def parseW (s : String) : List Step := s.toList.map fun | 'E' => Step.e1 | 'N' => Step.e2 | 'W' => Step.n1 | _ => Step.n2
def encL (dist : ℕ → ℕ → Option ℕ) (w : List Step) := (cutMapsD dist w).1.encodingWalk
def encR (dist : ℕ → ℕ → Option ℕ) (w : List Step) := (cutMapsD dist w).2.encodingWalk
/-- test: glue the two maps built from walks a b; report -/
def checkPair (l r s : ℕ) (a b : String) : String :=
  let wa := parseW a
  let wb := parseW b
  match mullinMap wa, mullinMap wb with
  | .proper mL, .proper mR =>
    let G := glue mL mR
    let gm := isMullinB G
    let ew := G.encodingWalk
    let ok1 := aPair ew == some (l, r)
    let ok2 := ew.length + s == wa.length + wb.length
    let dist := mkDist ew
    let P := (leftmostBoundaryArcWith dist ew).getD []
    let ok3 := P.length == s
    let ok4 := encL dist ew == wa && encR dist ew == wb
    s!"{a} {b} {l} {r} {s} {gm} {ok1} {ok2} {ok3} {ok4} {wstr ew}"
  | _, _ => s!"{a} {b} POINT"
def runPairs (ps : List (ℕ × ℕ × ℕ × String × String)) : IO Unit := do
  for (l, r, s, a, b) in ps do IO.println (checkPair l r s a b)
```

```lean
structure Rec where
  w : List Step
  l : ℕ
  r : ℕ
  s : ℕ
  eL : List Step
  eR : List Step
  sizeL : ℕ
  sizeR : ℕ
  okMullin : Bool
  okOrient : Bool
  okSize : Bool
  okPath : Bool
  okGreedy : Bool

def mmOrient (m : MMap MDart) : List MDart := m.orient

def record (w : List Step) (l r : ℕ) : Rec :=
  let t := MullinTriangulation.ofWalk w
  let dist := mkDist w
  let P := (lmArc dist w).getD []
  let (L, R) := cutMapsD dist w
  let s := P.length
  let pathOk := (P.zip (P.drop 1)).all (fun (a, b) => t.headM a == t.tailM b) &&
     (P.all fun d => (orientation w).contains d) &&
     (match P.head?, P.getLast? with
      | some a, some b => t.tailM a == 0 && t.headM b == t.u
      | _, _ => t.u == 0) &&
     (dist 0 t.u == some s)
  { w, l, r, s, eL := L.encodingWalk, eR := R.encodingWalk, sizeL := L.size, sizeR := R.size,
    okMullin := mmIsMullinB L && mmIsMullinB R,
    okOrient := sameSet (mmOrient L) (lOr w L) && sameSet (mmOrient R) (rOr w R P),
    okSize := L.encodingWalk.length == L.size && R.encodingWalk.length == R.size &&
              w.length + s == L.size + R.size && (mullinMap w).size == w.length,
    okPath := pathOk,
    okGreedy := greedy dist w == lmArc dist w }


def fullEdges (m : MData MDart) : ℕ := (m.dom.filter fun d => m.alp d ≠ d).length / 2
def halfEdges (m : MData MDart) : ℕ := (m.dom.filter fun d => m.alp d = d).length
def mmData : MMap MDart → Option (MData MDart) | .point => none | .proper m => some m
def cnts (m : Option (MData MDart)) : ℕ × ℕ × ℕ × ℕ :=
  match m with
  | none => (0, 0, 0, 0)
  | some m => (m.orbCount m.sig, fullEdges m, m.orbCount m.phi, halfEdges m)

/-- number of directed geodesics 0 -> u by DP on layers -/
def geoCount (xs : List Step) (dist : ℕ → ℕ → Option ℕ) : ℕ :=
  let t := MullinTriangulation.ofWalk xs
  let arrows := (orientation xs).map fun d => (t.tailM d, t.headM d)
  let V := t.vred.length + 1
  match dist 0 t.u with
  | none => 0
  | some L =>
    let rec go : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
      | 0, acc => acc
      | k+1, acc =>
        acc
    let cnt : ℕ → List (ℕ × ℕ) → ℕ := fun v acc => ((acc.find? (·.1 == v)).map (·.2)).getD 0
    let step : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) := fun acc k =>
      acc ++ ((List.range V).filter fun v => dist 0 v == some k).map fun v =>
        (v, (arrows.filter fun a => a.2 == v && dist 0 a.1 == some (k - 1)).foldl (fun c a => c + cnt a.1 acc) 0)
    let table := (List.range (L + 1)).foldl (fun acc k => if k = 0 then [(0, 1)] else step acc k) []
    cnt t.u table

structure Rec2 where
  w : List Step
  l : ℕ
  r : ℕ
  s : ℕ
  eL : List Step
  eR : List Step
  distU : ℕ
  geo : ℕ
  vAdd : Bool
  eAdd : Bool
  fAdd : Bool
  hAdd : Bool
  cover : Bool
  inter : Bool
  baExcl : Bool
  sep : Bool
  shared : ℕ
  touch : ℕ
  lHalf : ℕ
  eulerL : Bool
  eulerR : Bool

def record2 (w : List Step) (l r : ℕ) : Rec2 :=
  let t := MullinTriangulation.ofWalk w
  let dist := mkDist w
  let P := (lmArc dist w).getD []
  let (L, R) := cutMapsD dist w
  let s := P.length
  let M := mmData (mullinMap w)
  let (vm, em, fm, hm) := cnts M
  let (vl, el, fl, hl) := cnts (mmData L)
  let (vr, er, fr, hr) := cnts (mmData R)
  let DL := (mmData L).map (·.dom) |>.getD []
  let DR := (mmData R).map (·.dom) |>.getD []
  let all := t.mdarts
  let PE := P.map t.edgeId
  let baD : List MDart := t.lst.reverse.map Sum.inl
  let BE := baD.map t.edgeId
  let Pv := (P.map t.tailM) ++ (match P.getLast? with | some d => [t.headM d] | none => [])
  let Lonly := all.filter fun x => DL.contains x && !DR.contains x
  let Ronly := all.filter fun x => DR.contains x && !DL.contains x
  let sep := Lonly.all fun x => Ronly.all fun y => t.tailM x != t.tailM y || Pv.contains (t.tailM x)
  { w, l, r, s, eL := L.encodingWalk, eR := R.encodingWalk,
    distU := (dist 0 t.u).getD 999, geo := geoCount w dist,
    vAdd := (vm + s + 1 == vl + vr) || s == 0,
    eAdd := (em + s == el + er) || s == 0,
    fAdd := (fm + 1 == fl + fr) || s == 0,
    hAdd := (hm == hl + hr) || s == 0,
    cover := all.all fun x => DL.contains x || DR.contains x,
    inter := all.all fun x => (DL.contains x && DR.contains x) == PE.contains (t.edgeId x),
    baExcl := baD.all fun x => !PE.contains (t.edgeId x) → !DR.contains x,
    sep, shared := (P.filter fun x => BE.contains (t.edgeId x)).length,
    touch := ((P.map t.tailM).filter fun v => baD.any fun x => t.tailM x == v).length,
    lHalf := hl,
    eulerL := (vl : ℤ) - el + fl == 2 || s == 0,
    eulerR := (vr : ℤ) - er + fr == 2 || s == 0 }

def line2 (x : Rec2) : String :=
  s!"{wstr x.w} {x.l} {x.r} {x.s} {wstr x.eL} {wstr x.eR} {x.distU} {x.geo} {x.vAdd} {x.eAdd} {x.fAdd} {x.hAdd} {x.cover} {x.inter} {x.baExcl} {x.sep} {x.shared} {x.touch} {x.lHalf} {x.eulerL} {x.eulerR}"

def lineOf (x : Rec) : String :=
  s!"{wstr x.w} {x.l} {x.r} {x.s} {wstr x.eL} {wstr x.eR} {x.sizeL} {x.sizeR} {x.okMullin} {x.okOrient} {x.okSize} {x.okPath} {x.okGreedy}"
```
