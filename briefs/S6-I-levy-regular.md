# Brief S6-I: §6 packet S6-I

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-24 and the rulings it cites), the design `P/review/plans/SEC6-design.md` (all of it; your packet
is row S6-I of §3 and the matching items of §2), the source `P/source/paper.txt:L3588-4186` (§6; formulas from the TeX source `P/source/arxiv-2609.22514v1/*.tex`, authoritative), and `P/STATUS.md` (landed/sealed
inventory). **Update to the design:** `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED (as are `thm_1_5`, `thm_1_7_2/3/4`, `lemma_2_10`, `prop_2_7`, `prop_3_5`, …): consume the sealed anchors directly
(`import DirectedUST.Frozen.Anchors.Thm_1_7_1` etc.; refer to them as `DirectedUST.thm_1_7_1`), so no `_of_CI` statements are needed in §6. Do not spawn subagents.

## Goal

Design §2.3, packet **S6-I** (analytic risk): for the limit law `μ` of the sealed `thm_1_6` (`IsStrictStableUpwardLevyLaw (3/2) μ` on `CadlagLocalZero`), (i) **no fixed-time jumps** (entry point: `Infrastructure/LimitTheory/HeavyTail/LocalContinuity.ae_continuousAt_of_increments`), so `sup_{[−a,a]} |path|` is a.s. a continuity functional and the rescaled `sup` is tight; (ii) **0 is regular for `(−∞, 0)`**: `P[min_{[0,t]} Y < 0] = 1` for every `t > 0` (self-similarity from independent stationary increments, `q := P[Y_1 < 0] > 0` from mean zero and non-degeneracy, the 0–1 law on the dyadic blocks), and hence `P[min_{[0,1]} Y < −c] → 1` as `c ↓ 0`; (iii) the portmanteau lower bound on the open set `{min_{[0,1]} < −c}` for the rescaled negative half-line process. If the limit-process route proves too costly, the design's fallback is a discrete argument on the i.i.d. increments `D_i` (Sparre-Andersen style); report which route you take before investing heavily.

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — check numerically with `P/tools/ref/*.py` or `#eval` on the frozen definitions — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/LimitTheory/LevyRegular*.lean` (and `Internal/Section6/Lower*.lean` for the Busemann-specific consumption) (≤ 1500 lines each). Other §6 workers may be writing other files; touch only yours. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its provider). Before defining a new global name, grep that it is unused. **Draft exclusively in `P/.lake/probes/S6-I/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the next packets (S6-I's consumers in §3) can now consume.
