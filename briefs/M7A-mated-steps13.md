# Brief M7A: §7 packets MT1 (stretch/window lemmas), MT2 (level-set lemmas), P72a (Prop 7.2 steps 1–3)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-10, AUTO-11, AUTO-20), the
source `P/source/paper.txt` §7 (Prop 7.2 and its proof, steps (1)–(3), (7.10)–(7.20); formulas in `P/source/arxiv-2609.22514v1/Universality.tex`),
`P/review/source-audit/S5.md` (Prop 7.2 items), and the design `P/review/plans/SEC7-design.md` §1 (frozen objects), §2.2 (generic comparison lemmas: no Mullin,
no probability), §2.3 (the four steps from `GoodEvent`, statements elaborated), §5 rows MT1, MT2, P72a, and its elaborated statements (verbatim where given).
Frozen definitions (read-only; import): `P/DirectedUST/Frozen/MatedMeandric/*.lean` (open meandric system vertices `OpenMeandricVertex`, `coordL`, `coordR`,
`signWalk`, `matedCond`, `MatedCRTVertex`, …), `P/DirectedUST/Frozen/Probability/{GoodEvent,CompEvent}.lean`, `sdpE`, `eucl`. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): §7 infrastructure below the draft anchor `prop_7_2` (topology-free).

## Goal (bounded, ≈2.1k lines; land in order)

1. **MT1** (`P/DirectedUST/Infrastructure/Mated/{Stretch,Window}.lean`, namespace `DirectedUST.Mated`): `sdpE_eq_of_adj_iff`, `sdpE_le_mul_of_adj`,
   `sdpE_le_of_adj`, `two_sided_of_stretch`, `openEquiv`, `crtEquiv`, and the window lemmas (all arrows increase `val`), per design §2.2.
2. **MT2** (`.../Mated/LevelSet.lean`): the integer level-set lemma and its Brownian twin (design §2.2; it must hold for lazy steps), the `hstep` lemmas for
   `coordL`, `signWalk`.
3. **P72a** (`P/DirectedUST/Internal/Prop72/Steps13.lean`, namespace `DirectedUST.Internal`): steps (1), (2), (3) of the proof of Prop 7.2 from `GoodEvent`, on
   `OpenMeandricVertex (coordL z) (coordR z)` (design §2.3; condition (2) of `GoodEvent` makes every `sInf` genuine, design finding 4).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). Check
each statement on small examples by `#eval` first.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every
public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/Mated/` and `P/DirectedUST/Internal/Prop72/` (≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Internal/Thm17/` and `P/DirectedUST/Internal/Anchors/Thm_1_7_4.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim
(importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in
`P/.lake/probes/M7A/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing
files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what P72b (step 4 and the assembly) can now consume.
