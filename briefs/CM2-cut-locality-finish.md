# Brief CM2: finish the §4 packet CM — `cut_locality` (stage distances in w equal those in the cut-map encoding walks)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-21, AUTO-22), the design `P/review/plans/SEC45-design.md` §4 row CM and Appendix B (`cut_locality`,
verbatim — the first CM worker confirmed it holds exactly as stated on all `A`-walks of length ≤ 8), and the CM handoff in `P/STATUS.md` (the three obstructions, now all resolved: (1) `cut_isMullin` landed (LG14), (2)
`cut_orient` landed (LG15), (3) the boundary-vertex dictionary landed (BV); remaining step: apply `cutLocality_left_reach` / `cutLocality_right_reach` through the isomorphism `mullinMap (encodingWalk m^L) ≅ m^L` and
the vertex correspondence). Landed (read-only; import): `P/DirectedUST/Internal/Section4/{CutLocalityCore,CutLocality,StageBoundary,CondExp,IncrStage}.lean` (`cutLocality_left_reach`, `cutLocality_right_reach`,
`leftArrows`, `rightArrows`, `cutL`, `cutR`; `xStage_neg_eq_leftBdryVert`, `xStage_neg_eq_headM`, `xStage_pos_eq_tailM`, `stageBoundary_left_of_isA`, `stageBoundary_right_of_isA`, `lowerRight_length`; `xStage`, `dStage`,
`lHit`, `rHit`, `StageCondIndep`, `stageBlockL/R`), `P/DirectedUST/Internal/Lemma219/*.lean` (`cut_isMullin`, `real_cut_isMullin`, `real_cut_pack`, `cut_orient`, `IsCut.left_baSeg`, `IsCut.right_baSeg`,
`vertex_corr_left/right`, `sep_lr`, `geodesicCutMaps_eq`, `isGeo12_iff_dist'`, `dist_eq_some_iff`), `P/DirectedUST/Infrastructure/Mullin/Generic/{Transport,Reconstruct}.lean` (`Transport`, `iso_of_encodingWalk_eq`), the sealed
`prop_2_7` (conj 2: `MMap.Iso m (mullinMap m.encodingWalk)`), and — if it has landed by the time you need it — `P/DirectedUST/Infrastructure/Mullin/Generic/TransportGeo.lean` (transport of geodesics along isomorphisms,
being written by another worker; if absent, prove the distance transport you need yourself under a distinct name). Do not spawn subagents.

## Goal (bounded, ≈1.2k lines)

New file(s) `P/DirectedUST/Internal/Section4/CutLocalityFinal*.lean` (namespace `DirectedUST.Internal`): `cut_locality` (Appendix B statement verbatim: for `IsA ℓ r w`, `i ≤ ℓ`:
`dStage w (xStage w (−i)) = dStage (leftGeodesicMap w).encodingWalk (xStage (leftGeodesicMap w).encodingWalk (−i))`, and for `j ≤ r` the same on the right), including the degenerate `P = []` case. Then state precisely
what remains for `StageCondIndep` (the conditional independence of the stage blocks under `boltzmannLaw ℓ r` given `fdist = d`) from the sealed `lemma_2_19` conjunct 2 plus `cut_locality`: in particular the bridge
`fdist w = |leftmostGeodesic w|` on `A_{ℓ,r}` (`isGeo12_iff_dist'`), and that `stageBlockL s w` / `stageBlockR s w` are functions of `encL w` / `encR w`. Prove those two bridges too if they fit.

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight: 13 GB).

## Ownership and rules

New files only under `P/DirectedUST/Internal/Section4/` (`CutLocalityFinal*.lean`, `StageBridge*.lean`; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Generic/{EncodingCounts,
TransportGeo}.lean` and `P/DirectedUST/Internal/Lemma219/CutClasses2*.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a
DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/CM2/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing
files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; the exact remaining statement STG must prove from the sealed `lemma_2_19`.
