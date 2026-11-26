# Brief T10: Thms 1.10/1.12 packet T10

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-25, AUTO-26 and the rulings they cite), the design `P/review/plans/T110-design.md`
(all of it; your packet is row T10 of §4 and the matching items of §2–§3, statements there are elaborated and binding), the §7 design `P/review/plans/SEC7-design.md` §4, the source `P/source/paper.txt:L4693-4825`
(§7.3; TeX source `P/source/arxiv-2609.22514v1/*.tex` authoritative), and `P/STATUS.md` (sealed: `prop_7_1`, `prop_7_2`, `lemma_7_3`, `thm_1_5`…`thm_1_8`, `lemma_2_19`, …; landed `Infrastructure/Mated/*`,
`Internal/Prop71/*`, `Internal/Prop72/*`). `thm_6_1`/`thm_6_4` are NOT sealed: consume them only through the hypotheses `Thm61Stmt`/`Thm64Stmt` (AUTO-26). Do not spawn subagents.

## Goal

Packet **T10** (§2.4): `SignPair`, `signMeasure`, `signMeasure_apply`, `DyckPair`, `dyckPair_prob_lower`, `meandricOfSigns`, `uniformMeandricSystem_eq`, `openOfPoint`, `sdpE_meandric_eq_open`, the `Measure.pi` block marginal `(signMeasure (2n)).map (block i j) = signMeasure (j−i)` and the independence of disjoint coordinate blocks, the IMS window shift (`Internal/Thm110/{Sign,Window}.lean`).

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Internal/Thm110/{Sign,Window}*.lean` (≤ 1500 lines each). Other workers are concurrently writing `P/DirectedUST/Internal/Section6/*` and other T-packets' files; touch only yours. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its
provider). Before defining a new global name, grep that it is unused (design §4 lists the reserved names). **Draft exclusively in `P/.lake/probes/T10/`; copy a file into `DirectedUST/` only once it compiles with no
`sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the consumer packets can now use.
