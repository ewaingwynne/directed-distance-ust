# Brief LG18c: Lemma 2.19 packet LG18 step 3 — cuts along isomorphisms, `cut_glue_of_leftmost`, `phi_surjective_of_leftmost`

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the design `P/review/plans/L219-design.md` §3 row GLUE, Appendix A (`cut_glue`,
`phi_surjective`, verbatim), and the STATUS.md handoffs of LG14, LG16b, LG17, LG11 and **LG18 (step 1)**.

Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Geodesic/{Lens,LensR}.lean` (`RFaces`, `leftDartSet`, `rightDartSet` — defined from `baSeg`, `alp`, the face map `fc h` and the flood `RFaces`),
`P/DirectedUST/Internal/Lemma219/{CutMullinCut,PhiInjGen,PhiInj,CutOrient,Sets}.lean` (`IsCut h P SL SR`, `injCutL m SL`, `injCutR m P SR trR`, `cut_isMullin`, `real_cut_pack`, `real_cut_all` (frozen
`leftGeodesicMap w`/`rightGeodesicMap w` = `.proper (injCutL …)`/`.proper (injCutR …)` along `P = leftmostGeodesic w`, with `realSL`, `realSR`, `realTrR`), `toData_vidx_of_isA`, `toData_ebar_of_isA`, `iso_of_real_cut_iso`),
`P/DirectedUST/Infrastructure/Mullin/Generic/{Transport,TransportGeo,Reconstruct}.lean` (`Transport`, `Transport.of_isUnmarkedIso`, `encodingWalk_iso_invariant`, `Transport.baSeg`), LG18 step 1
(`Geodesic/{GlueCutFace,GlueCutSig,GlueCutMullin}.lean`, `Internal/Lemma219/PhiSurjCut.lean`: `glueP`, `glueSL`, `glueSR`, `glue_isCut`, `glue_cut_left/right` (unmarked isos `unl`, `unemb` of the glue's cut maps with
`mL`, `mR`), `exists_trR`, `GlueGood.of_classes`), `Geodesic/GlueCounts.lean` (`glue_encodingWalk`), the sealed `prop_2_7`. Do not spawn subagents.

## Goal (bounded, ≈1.2k lines; land in order)

1. **Generic transport of cuts** (`P/DirectedUST/Infrastructure/Mullin/Geodesic/CutTransport*.lean` or `Internal/Lemma219/PhiSurjCut2*.lean` if it needs `IsCut`): for `T : Transport f m m'` between Mullin data,
   `fc`/`RFaces`/`leftDartSet`/`rightDartSet` are transported (`leftDartSet h' (P.map f) (f x) ↔ leftDartSet h P x` for `x ∈ m.dom`, same for `rightDartSet`); `IsCut h P SL SR → IsCut h' (P.map f) (SL.map f) (SR.map f)`;
   the cut maps are isomorphic: `injCutL m SL ≅ injCutL m' SL'` whenever `SL'` is any dart list with the `IsCut` membership of `P.map f` (lists differing by a permutation give isomorphic `injCutL` — prove the
   unmarked isomorphism for the `SL'` you get from `real_cut_all`, e.g. `realSL w P'`), and `injCutR m P SR trR ≅ injCutR m' (P.map f) SR' trR'` for any `trR`, `trR'` satisfying the generic tree requirement
   (`trR d = true ↔ tree d ∨ d ∈ P ∨ alp d ∈ P` on `SR`).
2. **`cut_glue_of_leftmost`** (`Internal/Lemma219/PhiSurjAssembly.lean`): the Appendix A conclusion of `cut_glue` (`GeoLen s w ∧ (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b`,
   `w := (glue mL mR).encodingWalk`) under the class hypotheses plus the one explicit hypothesis
   `hlm : ∃ F, MData.IsIso F (glue mL mR) (MullinTriangulation.ofWalk (glue mL mR).encodingWalk).toData ∧ leftmostGeodesic (glue mL mR).encodingWalk = some ((glueP mL mR).map F)`
   (this is exactly what another worker, LG18b, is proving as `glue_leftmostGeodesic`; do not prove it yourself). Route: `real_cut_all` along `P' = (glueP).map F`, item 1 along `F` from `glue_isCut`, the step-1 isos
   with `mL`, `mR`, `encodingWalk_iso_invariant` (mind the marks: `vidx`, `ebar` of the cut maps vs `mL`, `mR` — `toData_vidx_of_isA`, `toData_ebar_of_isA`, and the class predicates; the iso of
   `iso_of_encodingWalk_eq`/`encodingWalk_iso_invariant` may need marks), `prop_2_7` (`(mullinMap a).encodingWalk = a`), `GeoLen s` from `|ccwArc mL| = s`.
3. **`phi_surjective_of_leftmost`**: the Appendix A statement of `phi_surjective` with the hypothesis `∀ a b mL mR, IsLeftClass ℓ s a → IsRightClass s r b → mullinMap a = .proper mL → mullinMap b = .proper mR →
   (the hlm statement)` (distinct name), from item 2 and `glue_encodingWalk` (`IsA ℓ r w`); handle the existence of `mL`, `mR` (class members are nonempty walks, `mullinMap` of a nonempty walk is `.proper`).

The orchestrator closes `cut_glue`/`phi_surjective` by plugging in LG18b's theorem. Strengthen if needed, never weaken; if a claim is false, give a counterexample and the corrected form.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only (`Infrastructure/Mullin/Geodesic/CutTransport*.lean`, `Internal/Lemma219/PhiSurjCut2*.lean`, `Internal/Lemma219/PhiSurjAssembly*.lean`; ≤ 1500 lines each). Another worker (LG18b) is concurrently writing
`Internal/Lemma219/PhiSurjGeo*.lean`, `Infrastructure/Mullin/Geodesic/GlueGeo*.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed;
never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG18c/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end.
Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; the exact lines that close `cut_glue` and `phi_surjective` from `glue_leftmostGeodesic`.
