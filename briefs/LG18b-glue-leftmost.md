# Brief LG18b: Lemma 2.19 packet LG18 step 2 — the literal leftmost geodesic of the glued walk is the image of `Pg`

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-12: the leftmost geodesic is the literal boundary arc; AUTO-22), the source `P/source/paper.txt`
§2.5–2.6 (Def 2.14, Lemma 2.19 `#gluing`, `#inverse-membership`), the design `P/review/plans/L219-design.md` §3 row GLUE (the literal-arc argument), Appendix B (the `#eval` harness on the frozen definitions — use it to
check every intermediate claim on real glued pairs before proving it), and the STATUS.md handoffs of LG16b, LG17, LG11 and **LG18 (step 1)**.

Frozen (read-only): `P/DirectedUST/Frozen/Geodesic/{LeftmostGeodesic,LeftmostBoundaryArcWith,GeodesicArrows}.lean` — `leftmostGeodesic xs = leftmostBoundaryArcWith (MullinVertex.dist xs) xs`: with `s := ofWalk xs`,
`len := dist 0 s.u`, `G := geodesicArrows dist xs 0 s.u` (the orientation arrows `a` with `dist 0 (tail a) + 1 + dist (head a) u = len`), `D := G ++ G.map s.alp`, `sigU z := (s.firstIn D (s.sig z)).getD z`,
`phiU z := sigU (s.alp z)`, `st := s.firstIn D s.startM`, `en := s.firstIn D s.endM`, result `o.take (o.takeWhile (· ≠ en)).length` with `o := iterList phiU (|mdarts| + 2) st` (and `some []` if `len = 0`).

Landed (read-only; import): LG18 step 1 — `P/DirectedUST/Infrastructure/Mullin/Geodesic/{GlueCutFace,GlueCutSig,GlueCutMullin}.lean`, `P/DirectedUST/Internal/Lemma219/PhiSurjCut.lean` (`glueP mL mR = (ccwArc mL).map
Sum.inl`, `glueSL`, `glueSR`, `embR`, `glue_isCut`, `glue_cut_left/right`, `GlueGood.of_classes`, `glue_P_orient`, `glue_isPath12`, `glue_pSimple`, the vertex tools `rT_*`, `lT_*`, `LF_of_vertex`, `ne_e0_of_vertex`, the
first-return computations of `glueSig` on `SL`/`SR`); `Geodesic/{Glue,GlueArcs,GlueMullin*,GlueTree,GlueCounts}.lean` (`glue`, `glueSig`, `glue_isMullin`, `glue_encodingWalk`, `GM.glue_baSeg`, `GM.phi_emb`, …);
`Generic/{Reconstruct,Transport,TransportGeo}.lean` (`iso_of_encodingWalk_eq : MData.Iso m m'` (marks included), `Transport.of_isUnmarkedIso`, `isGeo12_map_iff`, `ccwArc_map`, `dirPath_map_iff`); `Internal/Lemma219/*`
(`isGeo12_iff_dist'`, `real_isGeo12`, `leftmostGeodesic_sector`, `leftmostGeodesic_en`, `leftmostGeodesic_nil_eq`, `leftmostGeodesic_some`, the sector lemmas of `ArcSector.lean`, `Dist.lean`), the class predicates
`IsLeftClass`/`IsRightClass` (clause (3): `ccwArc mL` is the unique geodesic of `mL`, length `s`; `mR.baSeg` is a geodesic of `mR`, length `s`); the sealed `prop_2_7`. Do not spawn subagents.

## Goal (bounded, ≈1.5k lines)

New file(s) `P/DirectedUST/Internal/Lemma219/PhiSurjGeo*.lean` (generic parts may go in `P/DirectedUST/Infrastructure/Mullin/Geodesic/GlueGeo*.lean`). With `ha : IsLeftClass ℓ s a`, `hb : IsRightClass s r b`,
`hL : mullinMap a = .proper mL`, `hR : mullinMap b = .proper mR`, `g := glue mL mR`, `w := g.encodingWalk`:

1. **Geodesics of the glue** (generic, on `g`): `dist_g(x¹, x²) = s`, `Pg` is a geodesic, and every geodesic `Q` of `g` from `x¹` to `x²` lies in `Pg ∪ SR` (no dart of the left block off `Pg`). Argument: split a directed
   path `Q` at its visits to the vertices `v_0 … v_s` of `Pg`; a maximal segment in the left block from `v_i` to `v_j` has length `≥ j − i` (if `j > i`: otherwise `x¹ → v_i → v_j → x²` in `mL` is shorter than `s`;
   if `j ≤ i`: trivially `≥ 0 ≥ j − i`); a segment in the right block has length `≥ j − i` (`mR.baSeg` is a geodesic of `mR`); summing gives `|Q| ≥ s`; for `|Q| = s` every left segment has `j > i` and length `j − i`,
   hence is a geodesic of `mL` between `v_i, v_j`, hence (uniqueness in `IsLeftClass` (3)) the `Pg` segment. Use the vertex correspondence of step 1 (`LF_of_vertex`, …) for "segment in the left/right block".
2. **The literal leftmost arc** (`glue_leftmostGeodesic`): `∃ F, MData.IsIso F g (ofWalk w).toData ∧ leftmostGeodesic w = some ((glueP mL mR).map F)` (take `F` from `iso_of_encodingWalk_eq` with
   `glue_isMullin` and `prop_2_7`; `w ≠ []`). Transport item 1 along `F` (TransportGeo) to get `len = s` and `G ⊆ F(Pg) ∪ F(SR)`; then compute `st`, `phiU` along `F(Pg)`, `en`: at each vertex of `Pg` the darts of
   `D` met by `firstIn` from `sig (alp a)` — determine on the harness first which side (left block or right block) the rotation meets first; the left-block darts off `Pg` are not in `D` by item 1; and finish by
   unfolding `iterList`/`takeWhile` (`phiU^[i] st ≠ en` for `i < s`, `phiU^[s] st = en`). State a reusable converse of `leftmostGeodesic_en` (`leftmostGeodesic_of_arc`: if `len ≠ 0`, `st = head P`, `phiU` follows
   `P`, `phiU^[|P|] st = en` and `phiU^[i] st ≠ en` for `i < |P|`, then `leftmostGeodesic w = some P`).

Strengthen if needed, never weaken; if a claim is false, give a counterexample (glued pair from the harness) and the corrected form.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only (`Internal/Lemma219/PhiSurjGeo*.lean`, `Infrastructure/Mullin/Geodesic/GlueGeo*.lean`; ≤ 1500 lines each). Another worker (LG18c) is concurrently writing `Infrastructure/Mullin/Geodesic/CutTransport*.lean` and
`Internal/Lemma219/PhiSurj{Cut2,Assembly}*.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor or its provider). **Draft exclusively in `P/.lake/probes/LG18b/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free (item 1 alone is a useful landing) and report the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs.
