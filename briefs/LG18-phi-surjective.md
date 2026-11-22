# Brief LG18: Lemma 2.19 packet LG18 — the glued map is cut back into its pieces (`cut_glue`, `phi_surjective`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the source `P/source/paper.txt` §2.6 (Lemma 2.19, bullets `#gluing`, `#inverse-orientation`,
`#inverse-membership`, `#bijection`), and the design `P/review/plans/L219-design.md` §2 (ideas I4, I5), §3 row GLUE (the literal-arc argument: geodesics of the glue lie in `DR`; a segment of a geodesic in the left block between
`v_i, v_j` would be a second geodesic of `m^L` if `j > i` and too long if `j < i`; the left block holds no geodesic arrow; so the leftmost geodesic of the glue follows `P`), §5 row LG18, Appendix A (`cut_glue`,
`phi_surjective`, verbatim). Read the STATUS.md handoffs of LG10, LG14, LG16b, LG17.

Landed (read-only; import):
- `P/DirectedUST/Infrastructure/Mullin/Geodesic/{Glue,GlueArcs,GlueMullin*,GlueTree,Orient,Transfer,EulerAdd,Classes,Lens*}.lean`: `glue`, `glueSig`, `GlueGood`, `glue_isMullin`, `glue_isMullin_of_good`, `GM.glue_counts`,
  `GM.glue_baSeg` (`(glue mL mR).baSeg = mL.baSeg.map Sum.inl`), `GM.glue_restSeg`, `GM.glue_ntree`, `GM.claim_A/B`, `GM.phi_emb`, `GM.phi_emb_nb`, `GM.glue_phi_*`, `noHalf_of_leftClass`, the class predicates `IsLeftClass`,
  `IsRightClass` (clause (3): `ccwArc` is the unique geodesic of `m^L`, of length `s`; `baSeg` is a geodesic of `m^R` of length `s`).
- `P/DirectedUST/Infrastructure/Mullin/Generic/*.lean`: `Reconstruct.iso_of_encodingWalk_eq`, `Transport` (`encodingWalk_iso_invariant`, `orient_iso_invariant`, `Transport.baSeg`), `TransportGeo` (`isGeo12_map_iff`,
  `ccwArc_map`, `leftGeo_iff`, `rightGeo_iff`), `EncodingCounts.isA_encodingWalk`.
- `P/DirectedUST/Internal/Lemma219/*.lean`: the generic cut `IsCut h P SL SR` (`CutMullinCut.lean`), `injCutL`, `injCutR`, `cut_isMullin`, `real_cut_isMullin`, `real_cut_pack`, `real_cut_all`, `geodesicCutMaps_eq`
  (frozen `leftGeodesicMap`/`rightGeodesicMap` = the generic cut maps of `ofWalk w` along `leftmostGeodesic w`), `leftmostGeodesic_*` (`ArcSector.lean`: `leftmostGeodesic_en`, …), `lens_cycle`, `sep_lr`, `sig_glue`,
  `GlueSigEq`, `CutIsoData` and the piecewise isomorphism `pwMap` (`PhiInjGen.lean`), `iso_of_real_cut_iso`, `iso_of_cut_iso`, `phi_injective`, `cut_left_geom`, `cut_mem_classes`, `cut_size_add`, `cut_orient`.
- The sealed `prop_2_7`.

## Goal (bounded, ≈2.6k lines; land in this order, each step sorry-free before the next)

New files `P/DirectedUST/Internal/Lemma219/PhiSurj*.lean` (namespace `DirectedUST.Internal`; generic lemmas on `D ⊕ D'` may go in `P/DirectedUST/Infrastructure/Mullin/Geodesic/GlueCut*.lean`):

1. **Generic cut of the glue.** For `IsLeftClass ℓ s a`, `IsRightClass s r b`, `mullinMap a = .proper mL`, `mullinMap b = .proper mR`, with `g := glue mL mR` (Mullin by `glue_isMullin`) and `Pg := (ccwArc mL).map Sum.inl`
   (equivalently the image of `mR.baSeg` under the identification of `phi_emb`): `IsCut hg Pg SL SR` with `SL`, `SR` the images of `mL.dom`, `mR.dom` (as `IsCut` defines them through `leftDartSet`/`rightDartSet`), and
   isomorphisms `injCutL g SL ≅ mL`, `injCutR g Pg SR trR ≅ mR` (for the `trR` the generic cut uses). This is the "cut it back" half of row GLUE; the two partial isomorphisms are `Sum.inl`/`Sum.inr` up to the `P`-identification.
2. **Literal leftmost arc.** `Pg` is the leftmost geodesic of `g` in the sense that the frozen `leftmostGeodesic` of `w := g.encodingWalk` is `some` of its image under the isomorphism `mullinMap w ≅ g` (from
   `iso_of_encodingWalk_eq` / `prop_2_7`), with length `s`; hence `GeoLen s w`. Route: the design's argument (geodesics of `g` stay in `DR`; uniqueness of the geodesic in `m^L` from `IsLeftClass` clause (3); leftmost-ness
   via the sector/`leftmostGeodesic_*` characterization already used in LG16/LG17). If the frozen `leftmostGeodesic` is characterized by a lemma in `ArcSector.lean`/`Sets.lean`, use it rather than unfolding the search.
3. **`cut_glue`** (Appendix A, verbatim): `GeoLen s (glue mL mR).encodingWalk ∧ (leftGeodesicMap _).encodingWalk = a ∧ (rightGeodesicMap _).encodingWalk = b`, from 1 + 2 via `geodesicCutMaps_eq`, transport of the cut along
   the isomorphism, `encodingWalk_iso_invariant`, and `prop_2_7` (`(mullinMap a).encodingWalk = a`).
4. **`phi_surjective`** (Appendix A, verbatim): `∃ w, IsA ℓ r w ∧ GeoLen s w ∧ (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b`, with `w := (glue mL mR).encodingWalk` (`mL`, `mR` exist since
   class members are nonempty walks — check how `mullinMap` treats `[]`; handle `s = 0`/degenerate cases or state the exact extra hypothesis the paper's setting implies and prove it is implied by the class predicates).
   `IsA ℓ r w` is `glue_encodingWalk` (first conjunct), which another worker (LG11) is landing right now in `P/DirectedUST/Infrastructure/Mullin/Geodesic/GlueCounts.lean`. If that file is present and builds when you get here,
   import it. If not, land `phi_surjective_of_isA` (same statement, with `IsA ℓ r (glue mL mR).encodingWalk` for all such `a, b, mL, mR` as an explicit hypothesis, distinct name) and report; the orchestrator will close it.

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — evaluated on real walks with the harness of design Appendix B — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only (`Internal/Lemma219/PhiSurj*.lean`, `Infrastructure/Mullin/Geodesic/GlueCut*.lean`; ≤ 1500 lines each). Another worker (LG11) is concurrently writing `Internal/Lemma219/RightHalves*.lean`,
`Internal/Section4/CutLocalityAll.lean`, `Infrastructure/Mullin/Geodesic/GlueCounts*.lean`; do not touch them (importing `GlueCounts.lean` once it builds is fine). Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing
frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG18/`; copy a file into `DirectedUST/` only once it compiles with no
`sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free (steps 1–2 alone are a useful
landing) and report the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG19 can now consume.
