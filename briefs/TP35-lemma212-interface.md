# Brief TP35: Tier B packets TP3 (Lemma 2.12: orientation characterized by (1)–(4)) and TP5 (the interface lemma (S))

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-19), the source `P/source/paper.txt` §2.4 (Lemma 2.12
and its proof, ~L1249-1290; formulas in `P/source/arxiv-2609.22514v1/*.tex`), and the design `P/review/plans/TOPO-design.md` §2.3 (`IsOrientationL212`, `orient_isOrientationL212`,
`orient_unique`; `ccwArc_directed` optional), §3.3 (interface lemma (S): `interface_tail` (S3), `interface_tail_upper`, the red-path invariant), §1.5 (the false carriers.md claim
"new darts at u_a only when the red arc is empty" — the true statements are (S2), (S3)), §6 rows TP3, TP5, and Appendices A–B (verbatim statements). Landed (read-only; import):
`P/DirectedUST/Infrastructure/Mullin/Orientation/{Cycle,TreeCut,Potential,Fan,Jordan,NoCwCycle}.lean` (`IsSimpleCycle`, `LHat`, `RHat`, `IsCW`, `jordan_disjoint`, `jordan_cover`,
`no_cw_cycle`, `pot_edge`, `pot_left`, `pot_right`, `isCW_of_left_face_ext`, `edge_mem_union`), `.../Orientation/{Step,TimePairs,Endpoints,Window,DualArrow}.lean`,
`P/DirectedUST/Infrastructure/Mullin/{Generic,Procedure,Infinite}/*.lean` (`treeReach`, `rch_ba_path`, `alp_ba_ne_ba`, `tree_alp`, `AppendOnly`, `step_facts`, `ofWalk_lst_inv`,
`orientation_snoc_stable`). Frozen (read-only): `P/DirectedUST/Frozen/MullinMap/*.lean` (`MData.orient`), `P/DirectedUST/Frozen/Geodesic/*.lean` (`lowerVertices`,
`upperVertices`). Do not spawn subagents.

## Goal (bounded, ≈1.7k lines; land in order)

New files under `P/DirectedUST/Infrastructure/Mullin/Orientation/` (namespace `DirectedUST.Mullin`):
1. **TP3** (`Characterize.lean`): `IsOrientationL212` (Appendix A), `orient_isOrientationL212` (non-vacuity: (1)–(3) are the definition of `MData.orient`, (4) is `no_cw_cycle`),
   `orient_unique` (for a non-tree edge, the fundamental cycle `I_e = B_e ∪ e`; exactly one direction is clockwise by `jordan_cover`/`jordan_disjoint`; (4) forces `e`'s dart).
   `ccwArc_directed` only if cheap.
2. **TP5** (`Interface.lean`): `interface_tail` (S3) and `interface_tail_upper` (Appendix B), by induction on the appended steps with the red-path invariant; check each by `#eval`
   on all walks of length ≤ 6 first.

Statements of Appendices A–B are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Orientation.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only (`Characterize.lean`, `Interface.lean`, + splits; ≤ 1500 lines each). Another agent is concurrently designing §4–§5 (no code). Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft
exclusively in `P/.lake/probes/TP35/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files;
do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what TP6a (Lemma 2.13, apex form) can now consume.
