# Brief CM5: combinatorial core, packet C1-B (transport along isomorphisms: Prop 2.7 conjunct 3, orientation invariance, arc/half counts)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-17: shape the
transport API for reuse by the Lemma 2.19 cut maps), the source `P/source/paper.txt` §2.2–2.3 (Def 2.5, Prop 2.7, Def 2.9, Lemma 2.10), and
the design `P/review/plans/COMB-design.md` §3 D, §4 (Lemma 2.10 chain: part (1) `orient_iso_invariant`, part (2) needs
`arcLen_halfCount_unmarkedIso`), §5 row C1-B, and Appendix A sections D (`encodingWalk_iso_invariant`) and the Lemma 2.10 block
(`orient_iso_invariant`, `arcLen_halfCount_unmarkedIso`, verbatim). Frozen definitions (read-only; import):
`P/DirectedUST/Frozen/MullinMap/{MData,MData_Iso,MData_IsIso,MData_IsUnmarkedIso,MData_orient,MData_encodingWalk,MData_contour,…}.lean` and
the `MMap_*` wrappers. Landed infrastructure (read-only; import), under `P/DirectedUST/Infrastructure/Mullin/Generic/`: `Orbit`, `OrbCount`,
`Tree`, `ContourCycle` (`IsMullin.contour_nodup`, `mem_contour_iff`, `contour_length`, `IsMullin.permOn_sig`, `permOn_cstep`; call as
`IsMullin.foo h`), `Reconstruct` (`iso_of_encodingWalk_eq`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): generic layer of the combinatorial core (design Layer B), below the draft anchors `prop_2_7`,
`lemma_2_10`.

## Goal (bounded, ≈1.8k lines)

New files `P/DirectedUST/Infrastructure/Mullin/Generic/{Laws,Transport}.lean` (namespace `DirectedUST.Mullin`):
1. **Transport API** along an (unmarked) isomorphism `f` (`MData.IsIso` / `IsUnmarkedIso`): `f` maps `dom` bijectively, commutes with `sig`,
   `sigInv` (via the rotation laws of `IsMullin`), `alp`, `phi`, `cstep`, `tree`; transports `orbit`, `baSeg`, `restSeg`, `halves` (in order),
   `contour` (elementwise, `List.map f`), `idxOf` positions, `treeReach`. State these generically (any `MData` pair with the laws), so the
   Lemma 2.19 cut maps can reuse them.
2. `encodingWalk_iso_invariant` (Prop 2.7 conjunct 3, node `prop:2.7#iso-invariance`), `orient_iso_invariant` (Lemma 2.10 (1)), and
   `arcLen_halfCount_unmarkedIso` — the design's statements verbatim (strengthen if needed, never weaken; say so). Also the `MMap`-level
   versions (`MMap.Iso`, `MMap.UnmarkedIso`, `MMap.encodingWalk`, `MMap.orient`) that the providers will consume — read the frozen
   anchors `P/DirectedUST/Frozen/Anchors/{Prop_2_7,Lemma_2_10}.lean` for the exact shapes needed.

Check each statement on small examples first if anything is unclear. If a design statement is false (CM4 found two), find the correct form,
give a counterexample, and say so.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Generic.Transport`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before
building (~13 GB free).

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Generic/` (≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Procedure/`; do not touch it. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION
files is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/CM5/`; copy into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; the transport API for later packets.
