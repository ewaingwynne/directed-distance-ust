# Brief TP12: Tier B packets TP1 (combinatorial Jordan lemma via a parity potential on the dual tree) and TP2 (Lemma 2.11: no clockwise directed cycle)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-19 (iv): Jordan by a parity potential on
the dual tree; no Euler/genus argument), the source `P/source/paper.txt` §2.4 (Lemma 2.11 and its proof, ~L1219-1250; formulas in `P/source/arxiv-2609.22514v1/*.tex`),
and the design `P/review/plans/TOPO-design.md` §1 (what "clockwise" means on the frozen data: left face `fc x`, right face `fc (alp x)`, a cycle is clockwise when the
external face `fc c1` is in `LHat`; validated by evaluation), §2 intro, §2.1 (steps 1–6: potential, (P1), (P2) tree cut lemma — the only planar input —, (P3) even cuts,
(P4) fan lemma, assembly; ≈2.0k lines), §2.2 (Lemma 2.11 ≈ 700 lines; also export `isCW_of_left_face_ext`), §6 rows TP1, TP2, risk (2), and Appendix A (probe `T1.lean`:
`IsSimpleCycle`, `LHat`, `RHat`, `IsCW`, `jordan_disjoint`, `jordan_cover`, `no_cw_cycle`, verbatim). All statements are generic over `m : MData D` with `h : m.IsMullin` (so
they apply verbatim to the cut maps of Lemma 2.19). Landed (read-only; import), all under `P/DirectedUST/Infrastructure/Mullin/Generic/`: `Faces`, `DualTree`
(`dualGraph`, `dual_facts`), `TreeContour` (`two_cross`, `one_cross`, `tpair_data`, `tpair_other`), `WalkBridge` (`Rch`, `wv`, `wf`, `wf_succ_tree`, `wf_succ_nt`), `OuterFace`,
`ContourCycle`, `Tree`, `Transport`, `ReconstructPairs` (`NTPair`, `TPair`, `ntpair_data`). Frozen definitions (read-only): `P/DirectedUST/Frozen/MullinMap/*.lean`
(`MData.orient`, `phi`, `orbit`, …). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): Tier B planar topology (consumed by Lemma 2.12, 2.13, 2.16, 2.19, 4.2, Prop 7.1 (b)), below draft anchors.

## Goal (bounded, ≈2.7k lines; land in order)

New files under `P/DirectedUST/Infrastructure/Mullin/Orientation/` (`Cycle.lean`, `TreeCut.lean`, `Potential.lean`, `Fan.lean`, `Jordan.lean`, `NoCwCycle.lean`; namespace
`DirectedUST.Mullin`; the directory already holds `Step`, `TimePairs`, `Endpoints`, `Window` — do not edit them):
1. **TP1**: `IsSimpleCycle` API, `LHat`, `RHat`, `IsCW` (Appendix A), the potential `π_C`, (P1), (P2) `TreeCut` with the new `walk_parity_tree`, (P3), (P4) `Fan`, and
   `jordan_disjoint`, `jordan_cover`. Before proving (P2), test it with an `#eval`-checkable Bool version of `π` on small maps (design risk (2)).
2. **TP2**: `no_cw_cycle` (Lemma 2.11) and `isCW_of_left_face_ext`.

Statements of Appendix A are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). If (P2) stalls, land
everything else sorry-free and report the exact obstruction — this is a designated Fable fallback packet.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Orientation.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only (the six above, ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Prop71/`; do not touch it. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft
exclusively in `P/.lake/probes/TP12/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing
files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what TP3 (Lemma 2.12) and TP6 (Lemma 2.13) can now consume.
