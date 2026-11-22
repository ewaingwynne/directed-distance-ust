# Brief LG14: Lemma 2.19 packet LG14 — the geodesic cut maps are intrinsic Mullin maps (`cut_isMullin`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-3, AUTO-22), the frozen `P/DirectedUST/Frozen/MullinMap/MData_IsMullin.lean` (the 14
conjuncts — the target, for `m^L` and for `m^R`), and the design `P/review/plans/L219-design.md` §3 row MUL (`cut_isMullin`: laws (G0, T2), Euler (EUL), tree (216), `c1, c2` on one face and `ba(m^L) = ba`,
`ba(m^R) = P` (sector structure: `φ_L (b_i) = b_{i+1}`, `φ_R (p_i) = p_{i+1}` by LM), simple `ba` (from `m`, resp. geodesic), `vidx ≤ |ba|`, half edges in `restSeg(m^R)` (all in `DR`), `ē`), §5 row LG14, Appendix A
(`cut_isMullin`, verbatim). Landed (read-only; import): `P/DirectedUST/Internal/Lemma219/*.lean` — `Lemma216*` (`lemma_2_16_left/right`, `lemma216Concl_*`, `rConn_leftGeodesicMap/rightGeodesicMap`,
`vertex_add_gen`, `fan_left`, `isCW_of_P_mem`), `Sep`/`Sector` (`sig_glue` with its two corner cases, `sep_lr`, `vertex_corr_left/right`, the corner lemmas `firstOn_alp_last`, `firstOn_bd_zero`,
`sigInv_bd_zero_right`), `Sets` (`geodesicCutMaps_eq`, `darts_*`, `*_alp_closed`, `half_mem_rightDarts_ofWalk`, `rightDarts_ba_subset_ofWalk`), `Arc*` (`leftmostGeodesic_isGeo/_mem/_sector/_en`), `Vertex`, `Flood`;
`P/DirectedUST/Infrastructure/Mullin/Geodesic/*.lean` — `Restrict` (`restrict_closed`, `restrict_rotLaws`, `orbit_sigOn`, `phi_restrict_fan`), `EulerAdd` (`euler_add`, `isMullin_euler_of_add` under `CutSplit`
— the vertex/edge fields of `CutSplit` should follow from `sig_glue`, `sep_lr`, `vertex_corr_*`, `darts_*`; **the face fields `fdich`, `remL`, `remR` are the real work**: every face other than the external one lies on one
side of `P` (the `R̂(I)` argument: `left_of_P_not_R`, `right_of_P_in_R_all` in `Lens*`), and the leftover darts of each side form one `φ_L` / `φ_R` orbit (chasing `α̂ p_s, …, α̂ p_1` along `P` then along `ba`
through the sector structure)), `Lens*`, `Classes`; the Generic and Orientation layers. Do not spawn subagents.

## Goal (bounded, ≈2.2k lines; land in order)

New file(s) `P/DirectedUST/Internal/Lemma219/CutMullin*.lean` (namespace `DirectedUST.Internal`):
1. `CutSplit` for the real cut maps of `w ∈ A_{ℓ,r}` with `P ≠ []` (all fields; the LG5 handoff in `P/STATUS.md` says they were all checked on 8 746 walks with `e0 = m.c1`).
2. `cut_isMullin_left`, `cut_isMullin_right` (Appendix A `cut_isMullin`): all 14 conjuncts of `MData.IsMullin` for `m^L` and `m^R` — rotation laws (`restrict_rotLaws`), Euler (`isMullin_euler_of_add` with `CutSplit` +
   `rConn_*`), tree conjuncts (`lemma_2_16_*`), `c1`, `c2` and the boundary/arc conjuncts (sector structure), simple `ba` (AUTO-3), `vidx ≤ |ba|`, half edges in `restSeg`, `ē = none`.

Check each conjunct on all `A`-walks of length ≤ 7 first (BFS for the noncomputable distance). Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample
and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight: 13 GB).

## Ownership and rules

New files only under `P/DirectedUST/Internal/Lemma219/` (`CutMullin*.lean`; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Geodesic/Glue.lean`; do not touch it. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG14/`; copy a file into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is
sorry-free and report the exact obstruction.

## Handoff

Evaluation results; files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG15, LG16, LG17 and CM can now consume.
