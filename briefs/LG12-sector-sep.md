# Brief LG12b: Lemma 2.19 packet LG12 — the sector structure `sig_glue`, the separation SEP-LR, and the vertex correspondence for the cut maps

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22: the §4 packet CM starts as soon as this lands), and the design
`P/review/plans/L219-design.md` §2 ideas (I3), **(I4)** (the rotation of `m` is the interleaving of the two restricted rotations: around `v_i` of `P`: `[α̂ p_{i−1}, left block, p_i, right block]`; at
`x¹`: `[p_1, right block, left block starting at b_1]`; at `x²`: `[α̂ p_s, left block, α̂ b_ℓ, right block starting at c2]`; consequences of the literal arc (sector property LM) and of `R̂`), §3 row SEP,
§4 (exports to CM: `sep_lr` — no edge joins a left-only and a right-only vertex off `P` —, `vertex_corr_left/right` — vertices of `m^L`, `m^R` are the `tailM`-classes, injectively), §5 row LG12, and
Appendix A (verbatim: `sep_lr` ~line 475, `vertex_corr_left/right` ~485, `sig_glue` ~502). Landed (read-only; import): `P/DirectedUST/Internal/Lemma219/{Dist,Flood,Sets,Vertex,Arc,ArcLens,ArcSector}.lean`
(`geodesicCutMaps_eq`, `leftDarts`, `rightDarts`, `darts_cover`, `darts_inter`, `*_alp_closed`, `mem_leftDarts_iff_leftDartSet`, `mem_rightDarts_iff_rightDartSet`, `half_mem_rightDarts_ofWalk`,
`rightDarts_ba_subset_ofWalk`, `sameVtx_iff_tailM`, `leftmostGeodesic_isGeo`, `leftmostGeodesic_mem`, `leftmostGeodesic_sector`, `leftmostGeodesic_en`, `lens_cycle`, `sector_hyp`),
`P/DirectedUST/Infrastructure/Mullin/Geodesic/*.lean` (`restrict`, `sigOn`, `orbit_sigOn`, `left_of_P_not_R`, `right_of_P_in_R_all`, `PSimple`, `pSimple_of_isGeo12`, `hext_left/right`, `freach_P_all`),
the Orientation and Generic layers. Frozen (read-only): `P/DirectedUST/Frozen/{Geodesic,Triangulation,MullinMap,Boltzmann}/*.lean`. Do not spawn subagents.

## Goal (bounded, ≈1.5k lines)

New files `P/DirectedUST/Internal/Lemma219/{Sector,Sep}.lean` (namespace `DirectedUST.Internal`): `sig_glue` (the rotation at every vertex as the interleaving of `σ_L` and `σ_R`, design (I4)), `sep_lr`,
`vertex_corr_left`, `vertex_corr_right` — the Appendix A statements verbatim (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). Check each on all
`A`-walks of length ≤ 7 first (BFS in place of the noncomputable `MullinVertex.dist`, as the LG8 worker did).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Internal/Lemma219/` (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Section4/{Stationary,CutZero,CutAll}.lean` and
`P/DirectedUST/Internal/Anchors/Thm_1_7_2.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a
DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG12b/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end.
Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Evaluation results; files; main statements (verbatim); deviations; build/axiom/gate outputs; what CM (§4 cut locality), LG13, LG14 can now consume.
