# Brief LG8: Lemma 2.19 packet LG8 — adequacy of the literal leftmost arc (A3): it is the greedy directed geodesic, with the sector property (LM)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-12 leftmost geodesic literal, AUTO-15, AUTO-22), the source
`P/source/paper.txt` §2.5 (Def 2.14, the leftmost geodesic and the union `U` of directed geodesics, ~L1440-1500), and the design `P/review/plans/L219-design.md` §1.1 row
`leftmostBoundaryArcWith` (**A3**, the hardest adequacy: for `w ∈ A_{ℓ,r}` the frozen arc is `some P` with `P ⊆ G` (geodesic arrows, no reverse dart), a simple directed path `x¹ → x²` of length
`d(0,u)`, equal to the greedy path "first geodesic arrow clockwise after `α̂` of the previous dart"; the first occurrence of `en` in the orbit is at index `|P|`; and the **sector property (LM)**: no
`D`-dart lies strictly between `α̂ p_i` and `p_{i+1}` in the rotation at the head of `p_i`), §3 row A3 (route: layer function `d(0,·)`; `φ_U` stays in one face of `U`; a backward step `α̂ z'`
would put the outer face of `U` inside a lens of two geodesics — Jordan for the lens), §5 row LG8, §5 risks (#4), and Appendix A (verbatim: `leftmostGeodesic_some`,
`leftmostGeodesic_isGeo`, the LM sector property, `= greedy`, the first occurrence of `en`). Frozen (read-only; import): `P/DirectedUST/Frozen/Geodesic/*.lean` (`leftmostBoundaryArcWith`,
`leftmostGeodesic`, `GeodesicArrows`), `P/DirectedUST/Frozen/{Triangulation,MullinMap,Boltzmann}/*.lean` (`IsA`). Landed (read-only; import): `P/DirectedUST/Internal/Lemma219/{Dist,Flood,Sets,
Vertex}.lean` (`dist_eq_some_iff`, layers `layer_head_le`, `exists_pred`, `geodesicArrows` lemmas incl. `geodesicArrows_alp_not_mem`, `isGeo12_iff_dist'`, `sameVtx_iff_tailM`,
`geodesicCutMaps_eq`), `P/DirectedUST/Infrastructure/Mullin/Geodesic/*.lean` (`restrict`, `sigOn`, `IsGeo12`, `PSimple`, `pSimple_of_isGeo12`, the lens machinery `Lens.exists_seg`,
`Lens.seg_order`, `Lens.lens_isSimpleCycle`), `P/DirectedUST/Infrastructure/Mullin/Orientation/*.lean` (Jordan, `no_cw_cycle`, `isCW_of_left_face_ext`), the procedure/generic layers. The D7
evaluation harness is in the design's Appendix B. Do not spawn subagents.

## Goal (bounded, ≈2.3k lines)

New files `P/DirectedUST/Internal/Lemma219/{Arc,ArcSector}.lean` (namespace `DirectedUST.Internal`): for `w ∈ A_{ℓ,r}` (`IsA ℓ r w`, `w ≠ []`): `leftmostGeodesic_some` (the frozen arc is `some P`),
`P ⊆ G`, `P` has no half edges and lies in `mdarts` (LG7's `half_mem_rightDarts_ofWalk` needs this), `leftmostGeodesic_isGeo` (`IsGeo12`), `= greedy`, the first occurrence of `en` at index
`|P|`, and the sector property (LM). Evaluate each claim on all walks of `A` with length ≤ 7 first (D7 harness or your own `#eval` with BFS in place of the noncomputable `MullinVertex.dist`).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). If the sector property stalls, land the rest
sorry-free and report the exact obstruction (Fable fallback is allowed for this packet after a failed Sonnet attempt).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Internal/Lemma219/` (`Arc*.lean`; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Section4/`; do not touch it. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in
`P/.lake/probes/LG8/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`,
`P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Evaluation results; files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG12 can now consume.
