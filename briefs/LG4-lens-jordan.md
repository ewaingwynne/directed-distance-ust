# Brief LG4: Lemma 2.19 packet LG4 — Jordan for the non-simple curve `I = ba ∪ P` by lens cycles (`left_of_P_not_R`, `right_of_P_in_R`, (H1))

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the source `P/source/paper.txt` §2.5 (Def 2.15 left/right sets,
Lemma 2.16 and its proof, ~L1500-1600; formulas in `P/source/arxiv-2609.22514v1/*.tex`), the M1 carrier design `P/review/plans/carriers.md` Q4 (the corrected left/right sets, D1A-2; (H1)), and
the design `P/review/plans/L219-design.md` §2 idea **(I3)** (lens cycles: between consecutive common vertices `z, z'` of `ba` and `P` — ordered identically, else a clockwise directed simple
cycle contradicts `no_cw_cycle` — the closed curve `C = ba[z,z'] ∪ P[z,z']⁻¹` is a simple cycle; `jordan_disjoint` applies; the face right of every `P`-dart lies in `LHat C ⊇ R̂(I)` and the face on
its left in `RHat C`; the reverse inclusion via "`δ(non-R)` is a Z2-cycle supported on `I`, hence a sum of lens cycles"), §3 rows T3, §5 row LG4, §5 risks (LG4 is #2), and Appendix A
(verbatim elaborated statements: lens decomposition, common-vertex order, `RFaces`, `left_of_P_not_R`, `right_of_P_in_R`, (H1)). All statements are generic over `m : MData D` with
`h : m.IsMullin` and an abstract directed geodesic dart list `P` from `x¹` to `x²` (I1). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Orientation/*.lean` (`IsSimpleCycle`,
`FReach` (+ API in `Geodesic/Transfer.lean`), `LHat`, `RHat`, `IsCW`, `jordan_disjoint`, `jordan_cover`, `pot_*`, `edge_mem_union`, `freach_pot`, `pot_fan`, `no_cw_cycle`,
`isCW_of_left_face_ext`, `fc_ba`), `P/DirectedUST/Infrastructure/Mullin/Geodesic/{Restrict,Classes,Transfer,Orient}.lean` (`DirPath`, `IsGeo12`, `SameVtx`), `P/DirectedUST/Infrastructure/Mullin/
Generic/*.lean` (faces, dual tree, `baSeg` facts). The D7 evaluation harness is in the design's Appendix B. Do not spawn subagents.

## Goal (bounded, ≈2.3k lines)

New files `P/DirectedUST/Infrastructure/Mullin/Geodesic/{Lens,LensR}.lean` (namespace `DirectedUST.Mullin`): the common-vertex order of `ba` and `P`, the lens cycles and their simplicity,
`RFaces` (faces reachable from the external face across edges not in `I`), `left_of_P_not_R`, `right_of_P_in_R`, and (H1) (faces of the left set are dual-connected to the external face by a
path avoiding `P`). Before proving, evaluate each intermediate claim (common-vertex order; lens simplicity; the two inclusions; (H1)) on all walks of length ≤ 7 with the D7 harness (or your
own `#eval`).

Statements of Appendix A are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). If `right_of_P_in_R` (the Z2-cycle
decomposition) stalls, land the rest sorry-free and report the exact obstruction — this packet has an approved Fable fallback.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Geodesic.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only (`Geodesic/Lens.lean`, `Geodesic/LensR.lean`, + splits; ≤ 1500 lines each). Another worker is concurrently writing `Orientation/IncreasingGeneral.lean` and
`P/DirectedUST/Internal/Section4/{ShiftRight,PrefixRight}.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is
allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG4/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete
the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact
obstruction.

## Handoff

Evaluation results; files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG8 and LG12 can now consume.
