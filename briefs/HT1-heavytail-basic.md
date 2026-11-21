# Brief HT1: heavy-tailed FCLT, packets F1 (basic definitions, càdlàg, telescoping, origin decomposition) and F7a (metric Slutsky)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-13, AUTO-14), and the design `P/review/plans/FCLT-design.md` §§0, 2.1, 3.2 (F1), 3.3 (the Slutsky lemma), 3.4 (origin
mismatch), 3.5, 4.1. Frozen definitions you build on (read-only; import them, never edit):
`P/DirectedUST/Frozen/Probability/{ScalingPath,EvalAt,IsStrictStableUpwardLevyLaw}.lean` and the definitions they import (e.g.
`twoSidedWalk`; check the exact names under `P/DirectedUST/Frozen/`). DLQG1 (read-only, import only): the modules of design §4.1
that F1/F7a need (`WholeLineCadlag`, `CadlagLocal`, `CadlagLocalZero`, `wholeLineGlueZero`, `wholeLineGlue_negative`,
`floorStep_isCadlag`, `partialSumZ`, `j1WindowDist_le_sup_dist`, …; find them under `P/.lake/packages/DirectedDistances/`). Do not
spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent limit-theory infrastructure for Thm 1.6 (AUTO-14); no draft
anchor is involved.

## Goal (bounded)

1. **F1** (design §3.2 F1, §2.1, §3.4), new module(s) under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/` (e.g.
   `Basic.lean`, `Decomposition.lean`):
   - the definitions `scalingPathR`, `halfPath`, `halfPathZero`, `tailKappa`, `psiKappa`, `StablePartitionChar` exactly as in
     the design (fill in the càdlàg / zero-at-zero proofs left as `sorry` there), and `scalingPath_eq` (`rfl`);
   - `twoSidedWalk_telescope` (re-prove it here; the H0 probe was deleted);
   - the origin decomposition `dist_scalingPathR_glue_le` of §3.4 (the scaling path equals the glue of the two half paths
     minus `k^{-2/3} ξ 0` on `t < 0`, hence sup-distance `≤ k^{-2/3} |ξ 0|`, via the identity time change and the DLQG1 metric's
     sup bound). Check the index identity carefully against the frozen `twoSidedWalk` and DLQG1's `wholeLineGlue_negative`
     (left-limit convention, AUTO-13); if the identity in the design is off by one, follow the definitions and say so.
   - `measurable_scalingPathR` (design §3.3) if it closes within this packet; otherwise report it as left for F7b.
2. **F7a** (design §3.3), e.g. `Slutsky.lean`: `tendstoInDistribution_of_dist_le`, Slutsky for metric targets with the
   hypotheses in the design (bounded Lipschitz test functions; follow the pattern of Mathlib's
   `tendstoInDistribution_of_tendstoInMeasure_sub`). Adjust binders if the elaborated statement needs it, keeping it at
   least as strong; say so.

Every definition gets a docstring; generic names must not clash with DLQG1 or Mathlib (hard rule 12) — prefix or namespace
them (`DirectedUST.Infrastructure.HeavyTail`).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module> <FullDeclName>` for every public
theorem; `tools/check.sh --quick`. Check `df -h ~` before building (disk is tight: ~13 GB free).

## Ownership and rules

New files only, under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/` (≤ 1500 lines each). Namespace
`DirectedUST.Infrastructure.HeavyTail`. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files is
allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/HT1/`; copy into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact
obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations from the design; build/axiom/gate outputs.
