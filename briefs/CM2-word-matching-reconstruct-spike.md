# Brief CM2: combinatorial core, packet C3-A (word matching) and the abstract spike of C3-B (reconstruction)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-1, AUTO-3,
AUTO-17), the source `P/source/paper.txt` §2.2 (Defs 2.4–2.6, Prop 2.7, Lemma 2.8; formulas in `P/source/arxiv-2609.22514v1/*.tex`),
and the design `P/review/plans/COMB-design.md` §2.3 (non-crossing and reconstruction), §3 C–D, §5 (rows C3-A, C3-B; order of attack
item 1: the C3-B spike), §7 R1, and Appendix A (sections C, D: `NTPair`, `TPair`, `Unmatched`, `ntpair_nested`, `ntpair_no_unmatched`,
`tpair_nested`, `tpair_no_unmatched`, `iso_of_encodingWalk_eq`). Frozen definitions (read-only; import): `P/DirectedUST/Frozen/Walk/Step.lean`,
`P/DirectedUST/Frozen/MullinMap/{MData,MData_encodingWalk,MData_contour,MData_Iso,MData_IsMullin,…}.lean` as needed. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): the riskiest piece of the combinatorial core (design R1), attacked first as a spike.

## Goal (bounded)

1. **C3-A `WordMatching`** (≈1.5k lines, `P/DirectedUST/Infrastructure/Mullin/Generic/WordMatching.lean`, pure `List Step`, no `MData`):
   the greedy stack matching of a word in each coordinate (an `e1` / `n1` pair matched like parentheses in the first coordinate, `e2` /
   `n2` in the second — read the source and the frozen `encodingWalk` labels to get the exact convention), uniqueness of a nested matching
   with no unmatched opener inside a pair, and the Lemma 2.8 counts read from the word (number of unmatched symbols ↔ boundary-arc lengths
   / half-edge counts). Prove that the greedy matching is the unique matching with the nesting and no-unmatched-inside properties.
2. **C3-B spike** (`.../Generic/ReconstructAbstract.lean`): state and prove `iso_of_encodingWalk_eq` in the **abstract** setting of design
   §5 item 1: for two intrinsic Mullin maps `m, m'` with equal encoding walks, assuming the four properties (`ntpair_nested`,
   `ntpair_no_unmatched`, `tpair_nested`, `tpair_no_unmatched`) **as hypotheses of a conditional helper** with a distinct name (hard rule 3:
   conditional helpers get distinct names and are not source-facing; the hypotheses will be discharged by packet C2-C), plus whatever
   coverage facts of the contour you need (also as hypotheses: `contour.Nodup`, `d ∈ contour ↔ d ∈ dom ∧ d ∉ baSeg.map alp`, and the
   permutation laws), construct the isomorphism `m ≅ m'` (`MData.Iso` / `IsIso`, frozen). The purpose is to confirm that the reconstruction
   closes and to fix the exact list of facts C2-A/C2-B/C2-C must supply. If it closes, keep it as `iso_of_encodingWalk_eq_of_props` (or
   similar) for C3-B to finish by discharging the hypotheses. Record every hypothesis you needed, and for each, whether the design already
   plans to prove it (and in which packet).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Generic.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (~13 GB free).

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/Mullin/Generic/{WordMatching,ReconstructAbstract}.lean` (+ splits, ≤ 1500 lines each),
namespace `DirectedUST.Mullin`. Another worker is concurrently writing `.../Generic/{Orbit,OrbCount}.lean`; do not touch them (if you need
`PermOn`-style facts, state what you need as hypotheses and report). Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen
DEFINITION files is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/CM2/`; copy
into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); the exact hypothesis list of the reconstruction and which packet discharges each; deviations; build/axiom/
gate outputs; revised size estimate for C3-B.
