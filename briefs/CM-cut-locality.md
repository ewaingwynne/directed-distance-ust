# Brief CM: §4 packet CM — cut locality (stage distances to x_{−i}, x_j are read off the left / right geodesic cut maps)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-21, AUTO-22 (ii): CM starts once LG12 lands — it has), the design
`P/review/plans/SEC45-design.md` §1 item 5 (CM: stage distances to `x_{−i}`, `x_j` equal those in the cut maps), §2.4 step 4, the table note on `geodesicCutMaps` marks (`m^R` has `c1 = p1`, `vidx = |P|`, so `m^R` is an
`A_{s,r}`-type walk; CM is stated with this reading and verified by the oracle: `f3(m^R)`, `x(j)`, `0 ≤ j ≤ r`), §4 row CM, risks item 1 (first spike inside CM: `#eval`-check CM on all walks ≤ 7 on the frozen
definitions before proving; fallback: prove only the weaker "function of" statement that `stage_condIndep` actually needs, which holds on 1.1M walks), Appendix B (verbatim `cut_locality`), and the Lemma 2.19
design `P/review/plans/L219-design.md` §4 (exports to CM: `sep_lr`, `vertex_corr_left/right`, `darts_cover/inter`, `P` a directed geodesic contained in both, `cut_orient` (not yet landed — the restricted
orientation of LG3 `restrict_orient_left/right` is landed; LG15 will give `cut_orient` for the frozen maps); "CM's own argument (first hit of `P`, shortcut along `P`) then needs no further topology").
Landed (read-only; import): `P/DirectedUST/Internal/Lemma219/*.lean` (`Sep`: `sep_lr`, `vertex_corr_left/right`, `sig_glue`; `Sets`: `geodesicCutMaps_eq`, `leftDarts`, `rightDarts`, `darts_*`; `Vertex`:
`sameVtx_iff_tailM`; `Dist`: `dist_eq_some_iff`, `OWalk`; `ArcSector`: `leftmostGeodesic_isGeo`, `_mem`, `_sector`), `P/DirectedUST/Infrastructure/Mullin/Geodesic/*.lean` (`restrict_orient_left/right`,
`IsGeo12`, `DirPath`), `P/DirectedUST/Internal/Section4/{CondExp,IncrStage}.lean` (`xStage`, `dStage`, `lHit`, `rHit`, `stageInc`, `stageBlockL/R`, `StageCondIndep` — read exactly how they are defined),
the Procedure/Orientation layers. Frozen (read-only): `P/DirectedUST/Frozen/{Geodesic,Boltzmann,MullinMap}/*.lean` (`leftGeodesicMap`, `rightGeodesicMap`, `IsA`). Do not spawn subagents.

## Goal (bounded, ≈2.5k lines)

New file(s) `P/DirectedUST/Internal/Section4/CutLocality*.lean` (namespace `DirectedUST.Internal`):
0. **Spike first**: `#eval`-check `cut_locality` (Appendix B) on all `A`-walks of length ≤ 7 against the frozen definitions (BFS in place of the noncomputable `MullinVertex.dist`). If it fails, find the
   correct form (e.g. index shifts between `x_j` of `w` and of `f3(m^R)`).
1. `cut_locality` (verbatim, or corrected with a counterexample): the left part via `sep_lr` + `vertex_corr_left` (a geodesic of `m` from `x_{−i}` to the apex never leaves the left set: first hit of `P`, then
   shortcut along `P`), the right part via `vertex_corr_right` and `restrict_orient_right`.
2. Also the weaker "function of" form `stage_condIndep` needs (read how `StageCondIndep` conditions and what the blocks are) if `cut_locality` as stated is not exactly what STG needs; state precisely what STG must
   still derive from the sealed `lemma_2_19`.

Statements of the designs are binding where given (strengthen if needed, never weaken). If the full statement stalls, land the spike results and every sorry-free intermediate, and report the exact obstruction.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`.
Check `df -h ~` before building (disk is tight: 13 GB).

## Ownership and rules

New files only under `P/DirectedUST/Internal/Section4/` (`CutLocality*.lean`; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Geodesic/EulerAdd.lean` and
`P/DirectedUST/Internal/Lemma219/CutSplit.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor or its provider). **Draft exclusively in `P/.lake/probes/CM/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Spike results; files; main statements (verbatim); deviations; build/axiom/gate outputs; what STG still needs.
