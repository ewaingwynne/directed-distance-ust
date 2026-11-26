# Brief T45: Thms 1.10/1.12 packet T45

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-25, AUTO-26 and the rulings they cite), the design `P/review/plans/T110-design.md`
(all of it; your packet is row T45 of §4 and the matching items of §2–§3, statements there are elaborated and binding), the §7 design `P/review/plans/SEC7-design.md` §4, the source `P/source/paper.txt:L4693-4825`
(§7.3; TeX source `P/source/arxiv-2609.22514v1/*.tex` authoritative), and `P/STATUS.md` (sealed: `prop_7_1`, `prop_7_2`, `lemma_7_3`, `thm_1_5`…`thm_1_8`, `lemma_2_19`, …; landed `Infrastructure/Mated/*`,
`Internal/Prop71/*`, `Internal/Prop72/*`). `thm_6_1`/`thm_6_4` are NOT sealed: consume them only through the hypotheses `Thm61Stmt`/`Thm64Stmt` (AUTO-26). Do not spawn subagents.

## Goal

Packets **T4** and **T5** of the design (§2.3 first two blocks and §3): countable-time events `TIdx`, `TPath`, `infT`, `matedCondT`, `CRTVQ`, `crtUp`, `crtLow`, `restrictT`, `measurableSet_crtUp`/`crtLow`, `sdpE_crt_eq_crtQ` (`Internal/Thm112/Countable.lean`); `FwdPair`, `BMPairOn`, `fwdPair_of_twoSided`, `FwdPair.on`, `FwdPair.shift`, `map_pair_eq`, `measure_pair_eq` (`Internal/Thm112/Transfer.lean`). This is the riskiest packet (law transfer, risk 1): if the rational index arithmetic gets out of hand, use the design's fallback (dyadic rationals). Land T4 before starting T5.

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Internal/Thm112/{Countable,Transfer}*.lean` (≤ 1500 lines each). Other workers are concurrently writing `P/DirectedUST/Internal/Section6/*` and other T-packets' files; touch only yours. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its
provider). Before defining a new global name, grep that it is unused (design §4 lists the reserved names). **Draft exclusively in `P/.lake/probes/T45/`; copy a file into `DirectedUST/` only once it compiles with no
`sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the consumer packets can now use.
