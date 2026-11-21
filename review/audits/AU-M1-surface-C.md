# AU-M1-surface-C: delta audit of surface revision 2

- Revision 1: `.lake/probes/surface2/Surface.lean`, sha256 `eb674f2b7c2b9cae5065f97bfea9ec90486271695c6817f91ee022840b77ee2f` (recomputed, matches).
- Revision 2: `.lake/probes/surface3/Surface.lean`, sha256 `6a425024b2d22b719d2c2e8ae9a7ff2e535a739fb0f628a2a0a78326e13bab48` (recomputed, matches; rechecked after the probes, unchanged).
- Auditor: fresh Sonnet, did not write the code. Authority: `source/arxiv-2609.22514v1/paper.txt` (L1112-1134, L1450-1545, L1643-1680, L4506-4530), `ERRATA.md` AUTO-1, 3, 10, 12. Prior audits `AU-M1-surface-A.md`, `AU-M1-surface-B.md` are evidence only. Nothing edited except this report; probe dir `.lake/probes/AU-C/` deleted at the end.

## 0. Evidence

| probe | content | result |
|---|---|---|
| P1 | `diff` rev1 rev2 (135 changed lines, six hunks) | hunks only at 34-35, 775-817, 1102-1118, 1198-1219, 1257-1272, 1301-1325 (see item 1) |
| P2 | all 21845 walks of length <= 7 (own probe: rev2 text of the five cut-map definitions copied mechanically through the author's `gen_tdefs.py`, suffix `T`, with the BFS stand-in `distTable` for the noncomputable `sdp`): `leftmostBoundaryArcWith d xs` is `none`; `ba = t.lst.reverse.map inl` and `P` are directed paths (every dart in `orientation xs`, consecutive `head = next tail`, first tail = vertex 0, last head = `s.u`); `ba.isEmpty ↔ P.isEmpty ↔ (s.u = 0)`; for `P = []` the pair is `(.point, m)` with `m.encodingWalk = xs`, `m.size = |xs|` | walks=21845, none=0, baBad=0, pBad=0, emptyMismatch=0, degenerate (x¹=x²)=2055, degenBad=0 |
| P3 | exact-type `example`s at my reconstruction of `prop_2_7`, `lemma_2_19` (with `ProbabilityTheory.cond` spelled out), the five cut-map signatures, and `h.hLR n` of `IsCouplingSeq` | all elaborate against the candidate bytes; `#print axioms prop_2_7` = `[propext, sorryAx]`, `lemma_2_19` = `[propext, sorryAx, Classical.choice, Quot.sound]` (sorryAx expected, DRAFT) |
| P4 | iso-invariance spot check of the new conjunct: every `mullinMap xs` (5461 walks of length <= 6) relabelled to `MData ℕ` by `d ↦ 7·key d + 3`, with `dom` reversed (an isomorphic copy with a different dart type and a different list order) | `encodingWalk = xs` and `size = |xs|` for all, 0 failures |

Limits: P2 uses the BFS table in place of `sdp` (the equality `MullinVertex.dist = BFS` was audited in AU-A D7/E1), and covers length <= 7 only; the general claim is reasoned in item 3.

## Item 1. Diff touches only the allowed declarations: PASS

Hunks and owners (rev2 line numbers): 34-35 module docstring (A-7); 775-817 docstring and body of `geodesicCutMaps`, `leftGeodesicMap`, `rightGeodesicMap` (A-2); 1107-1118 docstring and field `hLR` of `IsCouplingSeq` (B-1); 1204-1219 `leftRestrictedOrient`, `rightRestrictedOrient` (A-2); 1264-1272 docstring and statement of `prop_2_7` (A-1); 1311-1325 docstring and statement of `lemma_2_19`. No other declaration changed: `prop_7_2` (L1474) and `lemma_7_3` (L1486) are byte-identical and mention `IsCouplingSeq` only by name. No other byte difference exists. Counts: 0 stray changes. No remaining use of the old `P`-argument signatures (grep over rev2 and over `DirectedUST/`: no consumers outside the probe).

## Item 2. A-1 resolved: PASS

`prop_2_7` (Surface.lean 1266-1272). Source (`paper.txt:L1112-1134`; AUTO-1, AUTO-3): f1 (walks of length n → Mullin triangulations), f2 (→ Mullin maps up to isomorphism), f3 (Mullin maps up to isomorphism → walks) are bijections; Mullin map = Def 2.5 tuple with the simple-path repair (AUTO-3).

Five-bin table (every `IsMullin` conjunct expanded once; `D'`, `m'` repeat the same bins):

| # | binder | bin | cite |
|---|---|---|---|
| 1 | `xs : List Step` (conjunct 1) | TYPING | Def 2.1 walks of increments in {±e1, ±e2} |
| 2 | `D D' : Type`, `[DecidableEq D]`, `[DecidableEq D']` | TYPING | Def 2.5 on any dart set; `DecidableEq` only for list functions |
| 3 | `m : MMap D`, `m' : MMap D'` | TYPING | Def 2.5; point map for size 0 (D1A-7) |
| 4 | `m.IsMullin`, `m'.IsMullin` (rows 5-6 of the tuple below) | bundle, expanded next | |
| 4a | dom nodup; closure under α̂, σ̂, σ̂⁻¹; α̂²=σ̂σ̂⁻¹=id | TYPING | planar map as rotation system |
| 4b | Euler characteristic 2, half edges not edges | SOURCE | Def 2.5(1) |
| 4c | `T` closed under α̂, no half edge, #T-edges+1 = #vertices, connected | SOURCE | Def 2.5(2) |
| 4d | `c1, c2` corners of one face, `ba` darts in `T` | SOURCE | Def 2.5(3) |
| 4e | `ba` has no repeated vertex | RULED | AUTO-3 |
| 4f | `vidx <= |ba|`; half edges only in the external segment `C² → C¹`; `ebar` none or a half edge | SOURCE | Def 2.5(4),(5) |
| 5 | `MMap.Iso m m'` (bijection of darts commuting with α̂, σ̂, tree, corners, `vidx`, `ebar`) | SOURCE | "up to isomorphism" of Prop 2.7 / Def 2.5 |
| 6 | conclusion conjunct 3: `m.encodingWalk = m'.encodingWalk` | conclusion | f3 well defined on isomorphism classes |

Counts: SOURCE 5 groups (4b, 4c, 4d, 4f, row 5), RULED 1 (4e, AUTO-3), TYPING 4 (rows 1, 2, 3, 4a), EXCESS 0.

Does it express "f1, f2, f3 are bijections up to isomorphism"? Yes. Conjunct 1: f3∘f2∘f1 = id on walks, with `mullinMap xs` intrinsic and of size |xs| (f1, f2 land in Mullin maps of size n; f2∘f1 injective on walks). Conjunct 2: f2∘f1∘f3 = id up to isomorphism and f3 preserves size (surjectivity of f2∘f1 onto iso classes of size n). Conjunct 3: f3 is constant on isomorphism classes, so f3 is a well-defined map on classes, and f2∘f1 is injective up to isomorphism: `mullinMap w ≅ mullinMap w'` gives `w = enc(mullinMap w) = enc(mullinMap w') = w'`. Together f2∘f1 and f3 are mutually inverse bijections between walks of length n and classes, which is exactly A-1's gap. The second `IsMullin` hypothesis is needed (`IsIso` does not mention `sigInv`; with `IsMullin`, σ̂⁻¹ is the inverse of σ̂ on `dom` and so is carried by the isomorphism). The docstring (1259-1265) now says so.

Truth for the Lean definitions: the inputs of `encodingWalk` (`contour` from `σ̂⁻¹ c1`, `baSeg`, `halves`, `vidx`, `ebar`, `tree`, `alp`, list positions `idxOf`, `take i`) are all defined from the data `(dom, α̂, σ̂, σ̂⁻¹, tree, c1, c2, vidx, ebar)` by operations that commute with a bijection on `dom` (contour bound `dom.length + 2` is preserved by bijectivity); the per-step test depends on positions in the traversal, not on dart names. Spot-check P4 supports it (0 failures on 5461 relabelled copies). The claim is not tested for isomorphic copies of non-image maps; the iso-invariance is a statement to be proved for every `IsMullin` map, which is the proof obligation of the anchor, not a statement defect.

Verdict: `DECLARATION_FIDELITY: PASS`, `DRAFT_ALLOWLIST: PASS`, `PROOF_STATUS: FROZEN_UNPROVED`. Residual: none.

## Item 3. A-2 resolved: PASS (one MINOR wording finding, C-1)

### 3.1 Definition verdict blocks

Common: Def 2.15 (`paper.txt:L1470-1545`) is stated for a finite Mullin map with a directed geodesic `P` from `x¹` to `x²`; Def 2.14 (L1450-1470) gives the leftmost one as the clockwise boundary arc of the union of directed geodesics. In rev2 `P` is not a free argument: `P := leftmostGeodesic xs`, itself a literal Def 2.14 body (AU-A D7, unchanged by rev2). The public argument is `xs : List Step`, i.e. every finite Mullin map in the image of `mullinMap`, which is the source domain (the source lemma's own premise, that `ba` is a directed path from `x¹` to `x²` and a geodesic exists, holds for every walk; see below).

`geodesicCutMaps` (786-808)
- BODY_MATCH: OK. The `some P`, four-`some` arm is the rev1 body (the dart-wise cut of Def 2.15: `IE = ba ∪ P`, right region R = faces reachable from the external face off `IE`, `DL = IE ∪ not R`, `DR = P ∪ (R ∖ IE)`, `T^R = P ∪ T|_R`, corners, marked vertex `|ba|` resp. `|P|`, no marked half edge), checked in AU-A (E1/E2, 0 mismatches vs the Python oracle); rev2 only moved it under a `match leftmostGeodesic xs`. P2 reconfirms the structure (sizes, directed paths) on length <= 7 walks.
- Degenerate x¹ = x²: handled as in Def 2.15 (parenthetical "when x¹ = x² ... left set degenerates into a single point and the right set is C": `M^L, T^L` a point, `E^L = ∅`, `M^R = M`, `T^R = T`, `E^R = E_m`). Here `P = []` has `P.head? = none`, the catch-all arm gives `(.point, mullinMap xs)`; P2: 2055 degenerate walks, in every one `ba = []`, `P = []`, `s.u = 0` and right map has `encodingWalk = xs`, `size = |xs|`. For `xs = []` the pair is `(point, point)` (`mullinMap [] = .point`), also correct (size 0).
- Arm structure: the arm `| _, _, _, _` is reached exactly when `P = []` or `ba = []`. By P2 the two conditions coincide (emptyMismatch = 0) and both coincide with `x¹ = x²`. So that arm is exactly the source's degenerate case, not a junk branch.
- The `none` arm of `match leftmostGeodesic xs` (787-788): unreachable. Evidence: (a) P2, 21845 walks of length <= 7 (BFS stand-in), 0 `none`; (b) reasoning for all walks: `ba` is the clockwise boundary arc `∂M(C¹,C²)` whose darts are all tree darts oriented along it (Def 2.5(3), Def 2.9 orientation), hence a directed path from `x¹` to `x²` (source: `paper.txt:L1643-1660`, "Since the clockwise boundary arc ... is a directed path ..., the leftmost directed geodesic ... exists"; Lemma 2.16 text). So `dist 0 u = some len` and, if `len > 0`, the union `G` of geodesic arrows is nonempty with `x¹` the tail of an arrow in `G` and `x²` the head of one (so `firstIn D startM` and `firstIn D endM` are `some`, the rotation search running over a whole vertex orbit within `mdarts.length + 2` steps); if `len = 0`, `some []`. The general claim is the source's existence assertion; in Lean it is a lemma (see C-1).
- PUBLIC_CARRIER: OK. The public argument is `List Step`; no `P` argument, no free list of darts, no out-of-range index. The rev1 finding (total on every `List MDart`, junk for non-geodesics) is gone. Junk values of the helpers `sigOn`/`sigInvOn` (`z`, `y` outside `S`) are used only on `dom`, as in rev1 (AU-A D7 BM OK).
- WELL_DEFINEDNESS: N/A_LITERAL (a literal construction, no ∃!). CHARACTERIZATION: N/A_LITERAL. CHOICE_INDEPENDENCE: N/A (no choice; `Classical` only inside `sdp`, as in rev1).
- DEFINITION_VERDICT: PASS (with C-1).

`leftGeodesicMap`, `rightGeodesicMap` (811-817): projections of `geodesicCutMaps xs`.
- BODY_MATCH: OK. PUBLIC_CARRIER: OK. WELL_DEFINEDNESS/CHARACTERIZATION: N/A_LITERAL. CHOICE_INDEPENDENCE: N/A. DEFINITION_VERDICT: PASS.

`leftRestrictedOrient` (1206-1209)
- BODY_MATCH: OK. `E^L` = restriction of `E_m` (= `orientation xs`, Def 2.9) to the darts of `m^L` (`m.dom.filter (· ∈ orientation xs)`); `.point` gives `[]` (source: `E^L = ∅` in the degenerate case). Unchanged except for losing `P`, which it never used.
- PUBLIC_CARRIER: OK. WELL_DEFINEDNESS/CHARACTERIZATION/CHOICE_INDEPENDENCE: N/A. DEFINITION_VERDICT: PASS.

`rightRestrictedOrient` (1215-1220)
- BODY_MATCH: OK. `E^R` = restriction of `E_m` to `m^R` except that every dart of `P` (or its reverse) is kept iff it is in `P` (single orientation along `P`, "no matter whether it is doubly oriented"); `.point` gives `[]`; with `P := (leftmostGeodesic xs).getD []`. The `getD []` fallback is a branch for the unreachable `none` and, for `P = []` (degenerate), gives `E^R = E_m` as required. The docstring (1213) says "which never occurs".
- PUBLIC_CARRIER: OK (no observable off-source value; same reachability argument as above). WELL_DEFINEDNESS/CHARACTERIZATION/CHOICE_INDEPENDENCE: N/A. DEFINITION_VERDICT: PASS (with C-1).

### 3.2 `lemma_2_19` (1315-1325)

Source (`paper.txt:L1643-1680`; AUTO-1: on encoding walks f3(m^L), f3(m^R); AUTO-12: literal Def 2.14): `ℓ, r ≥ 0`, `m(ℓ, r)` Boltzmann Mullin map (Def 2.17), `P` its leftmost directed geodesic, `(m^L, E^L)`, `(m^R, E^R)` the left/right geodesic maps cut by `P`. Then `m^L` determines `E^L`, `m^R` determines `E^R`, and the directed maps are conditionally independent given `|P|`.

| # | binder | bin | cite |
|---|---|---|---|
| 1 | `ℓ r : ℕ` | SOURCE | `ℓ, r ∈ ℤ≥0` |
| 2 | `s : ℕ` (value of `|P|` conditioned on) | SOURCE | "given the length `|P|`" (`s > ℓ` gives 0 = 0, harmless) |
| 3 | `w : List Step`, `IsA ℓ r w` | SOURCE | support of the Boltzmann law, Def 2.17 (`#∂_L = ℓ, #∂_R = r, #∂^L = #∂^R = 0`, AU-A E4) |
| 4 | `d` in `∀ d, d ∈ … ↔ d ∈ …` | TYPING | dart of the cut map |
| 5 | `a b : List Step` | SOURCE | values of the encoding walks of `m^L`, `m^R` (AUTO-1) |
| 6 | `boltzmannLaw ℓ r` on `List Step` (σ-algebra `⊤`) | SOURCE | Def 2.17 |
| 7 | conditioning set `{w | (leftmostGeodesic w).map List.length = some s}` | SOURCE | `|P| = s` for the leftmost directed geodesic `P` (Def 2.14, literal, AUTO-12) |

Counts: SOURCE 6, TYPING 1 (row 4), RULED 0 (AUTO-1 and AUTO-12 shape the carrier, not a premise), EXCESS 0. The quantifier `∀ P, leftmostGeodesic w = some P →` of rev1 (a TYPING row, naming `P`) is gone; no premise was added or hidden.

Content identical to rev1: (i) orientation clause: for `w` with `leftmostGeodesic w = some P`, rev1 stated the clause for that `P`; rev2's functions use the same `P` (`leftmostGeodesic w`), so the two clauses coincide there; for `none` (never, item 3.1) both sides are `[]`/point. (ii) Conditional independence clause: the conditioning set `{w | ∃ P, leftmost = some P ∧ |P| = s}` equals `{w | (leftmostGeodesic w).map length = some s}`; the events `{w | ∃ P, leftmost = some P ∧ encL = a ∧ encR = b}` of rev1 differ from rev2's `{w | encL = a ∧ encR = b}` only outside the conditioning set, and `cond μ S` is `(μ S)⁻¹ • μ.restrict S` on an all-measurable σ-algebra, so the conditional probabilities agree term by term for the three events. Same law, same factorization `P(A ∩ B | |P| = s) = P(A | …) P(B | …)`. Faithful to the source: the orientation clause is the "m^L determines E^L, m^R determines E^R" (stronger, as in AU-A 1.4), the factorization is the conditional independence given `|P|`; `s = 0` is the source's degenerate case `P` a point (left = point, right = `m`), covered by the degenerate arm. Axioms: sorry only (P3).

Verdict: `DECLARATION_FIDELITY: PASS` (A-2 closure repaired), `DRAFT_ALLOWLIST: PASS`, `PROOF_STATUS: FROZEN_UNPROVED`.

## Item 4. B-1 resolved: PASS

`IsCouplingSeq` (1109-1118). New `hLR : ∀ n : ℕ, IndepFun (fun ω (t : Set.Icc 0 n) => L n t ω) (fun ω (t : Set.Icc 0 n) => R n t ω) (P n)`; P3 confirms the type (including that `t` ranges over `Set.Icc (0:ℝ≥0) (n:ℝ≥0)` and the target carries the product σ-algebra, so independence is of the paths on `[0,n]`).

Binder table for `IsCouplingSeq`:

| # | field | bin | cite |
|---|---|---|---|
| 1 | `Ω n`, `MeasurableSpace`, `P n`, `Z n`, `S n`, `L n`, `R n` | TYPING | the `n`-th coupling space and variables |
| 2 | `prob : IsProbabilityMeasure (P n)` | TYPING | "coupling" |
| 3 | `hZ : HasLaw (Z n) (uniformWalk n)` | SOURCE | `Z|[0,n]` simple walk on ℤ² |
| 4 | `hS : HasLaw (S n) (pi uniformSignPair)` | SOURCE | `Z̃|[0,n]` pair of independent simple walks on ℤ |
| 5 | `hL, hR : IsBrownianRealOn n` (finite-dimensional laws at times <= n, a.s. continuous on `[0,n]`) | SOURCE | `B|[0,n]` |
| 6 | `hLR`, independence on `[0,n]` only | SOURCE | `B|[0,n]` is planar Brownian motion `(L,R)`, i.e. independent coordinates on `[0,n]` (Def 1.11 convention, `paper.txt:L598-604`; AU-B 1.10 row 5) |

Counts: SOURCE 4, TYPING 2, EXCESS 0. The rev1 EXCESS (independence after time `n`, row 6 of AU-B 1.10) is gone: every field now constrains only `[0,n]` (`hL`, `hR` are `IsBrownianRealOn n`, `hLR` is on `Icc 0 n`, `KMTMoment` reads `L n j`, `R n j` at integers `j <= n`).

`prop_7_2` (1474-1481), five-bin: rows `∃ Ω, MeasurableSpace, P, Z, S, L, R` TYPING; `IsCouplingSeq` fields as above (SOURCE 4, TYPING 2, no EXCESS); `p`, `0 < p` SOURCE; `∃ c, 0 < c` SOURCE (`c_du(p)`); conclusion `P_n[CompEvent] = 1 - O(n^{-p})` (CompEvent audited in AU-B 1.10: two-sided comparisons for `IMS_{0,n}` and `G_{0,n}` against `DM_{0,n}`). Quantifier order `∃ coupling seq, ∀ p, ∃ c` matches "there is a sequence of couplings ... for each p there is c_du(p)". EXCESS 0. Statement unchanged byte for byte.

`lemma_7_3` (1486-1494), five-bin: `b₀`, `hb₀ : 0 < b₀` SOURCE; `b₁` any real SOURCE (generalised, weaker-than-source premise; AU-B B-9); `p`, `hp` SOURCE; `∃ c₀ > 0` after `(b₀, b₁, p)` SOURCE (AU-B reading); `Ω P Z S L R` and instances TYPING; `IsCouplingSeq P Z S L R` SOURCE/TYPING as above; `KMTMoment b₀ b₁` SOURCE (7.8); `c ≥ c₀` SOURCE; conclusion `P_n[GoodEvent] = 1 - O(n^{-p})` SOURCE. EXCESS 0. Statement unchanged byte for byte; the lemma is no longer weaker than the source on account of the `hLR` range.

Non-vacuity of `IsCouplingSeq`: not just satisfiable, the extension is easy. Given any coupling with independent full-path Brownian motions `B^1, B^2 : ℝ≥0 → Ω → ℝ` on `Ω n` (fields `hL`, `hR` from `IsBrownianReal`, which implies `IsBrownianRealOn n` for every `n`), set `L n := B^1`, `R n := B^2`; `hLR` follows from `IndepFun.comp` with the restriction map `(ℝ≥0 → ℝ) → (Set.Icc 0 n → ℝ)`, measurable (`measurable_pi_lambda`). Product couplings with the walks (`Z`, `S` independent) satisfy `prob, hZ, hS`; hence `IsCouplingSeq` holds for independent-product couplings; the `KMTMoment` half is the planned `exists_kmt_coupling` (AU-B B-8). `IsCouplingSeq` itself is satisfiable by the real objects, so `lemma_7_3` is not vacuous for this reason (it remains conditional on the KMT companion, as before). Hard rule 3 asks for a satisfiability lemma: it should be landed as the `exists_kmt_coupling` companion (or a separate `exists_isCouplingSeq`) before sealing; recorded as C-2.

Verdicts: `prop_7_2` `DECLARATION_FIDELITY: PASS`; `lemma_7_3` `DECLARATION_FIDELITY: PASS`; `IsCouplingSeq` DEFINITION_VERDICT: PASS (BODY_MATCH OK, PUBLIC_CARRIER OK, others N/A_LITERAL/N/A). `PROOF_STATUS: FROZEN_UNPROVED`.

## Item 5. Exact-type probes: PASS

P3 above (reconstructed types, independently typed from the source and the AU-A/B reconstructions, elaborate by `exact`-style `:= prop_2_7`, `:= lemma_2_19 ℓ r s`, `h.hLR n`, and signature `example`s). Probe directory `.lake/probes/AU-C/` deleted; `.lake/probes` now holds only `gate K9 surface surface2 surface3` (K9 untouched).

## Findings

| id | severity | where | finding | correction |
|---|---|---|---|---|
| C-1 | MINOR | Surface.lean 783-785 (docstring of `geodesicCutMaps`), 1213 | The docstring says "the existence of a geodesic is a lemma to be proved later". The skill treats "a later theorem will make the definition faithful" as a failure pattern when the branch is observable; here the `none` arm is empty (P2: 0 of 21845 walks; reasoning: `ba` is a directed path, source L1643-1660), so no junk is observable and I do not fail the definition. But the wording invites the failure reading and the lemma `leftmostGeodesic xs ≠ none` is a real proof obligation of the project. | Reword to cite the source: "unreachable by the source's own observation that `∂M(C¹,C²)` is a directed path (Lemma 2.19, L1643-1660), formalized as `leftmostGeodesic_isSome`", and add that lemma as a named dependency-graph node (needed by any proof of `lemma_2_19`, orientation clause for `none`). Docstring-only (no statement change), may be done at freeze time. |
| C-2 | MINOR (process) | `IsCouplingSeq` (1109), `prop_7_2`, `lemma_7_3` | Hard rule 3: a `Prop` package needs a satisfiability lemma for the real objects. Satisfiable (sketch in item 4) but no Lean lemma exists yet. | Land `exists_isCouplingSeq` (independent product with two independent Brownian motions), or fold it into `exists_kmt_coupling`, before sealing `lemma_7_3`. |
| C-3 | NOTE | `prop_2_7` conjunct 3 | The truth of the iso-invariance conjunct for all `IsMullin` maps (not only image maps) is argued, spot-checked on relabelled image maps (P4), not exhaustively tested on non-image maps. Proof obligation of the anchor; no statement defect. | None. |
| C-4 | NOTE | `rightRestrictedOrient` 1219 | `(leftmostGeodesic xs).getD []` is a fallback for the unreachable `none`; harmless, documented. | Optional: after `leftmostGeodesic_isSome` is proved, no change needed. |

No BLOCKER, no MAJOR finding. A-1, A-2, A-7, B-1 are resolved; no new EXCESS, no new off-source branch.

## Verdicts

- Item 1 (diff scope): PASS. Item 2 (A-1): PASS. Item 3 (A-2, five definition blocks, `lemma_2_19`): PASS. Item 4 (B-1, `IsCouplingSeq`, `prop_7_2`, `lemma_7_3`): PASS. Item 5 (exact-type probes): PASS.
- Anchors: `prop_2_7` PASS; `lemma_2_19` PASS; `prop_7_2` PASS; `lemma_7_3` PASS. All `PROOF_STATUS: FROZEN_UNPROVED` (sorry only).
- Definitions: `geodesicCutMaps`, `leftGeodesicMap`, `rightGeodesicMap`, `leftRestrictedOrient`, `rightRestrictedOrient`, `IsCouplingSeq`: DEFINITION_VERDICT PASS.

REVISION_2_VERDICT: PASS
