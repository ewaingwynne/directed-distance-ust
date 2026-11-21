# Brief HT7: heavy-tailed FCLT, packets F6c (mean zero), F7b (independent halves and gluing), F7c (the generic theorem G1)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-13, AUTO-14), and the design `P/review/plans/FCLT-design.md` §2.1 (G1 `heavyTail_twoSided_fclt`, verbatim target), §3.2 (F6c
`integrable_meanZero_of_tendsto_unifInt`), §3.3 (`tendstoInDistribution_glue`, measurability), §3.4 (origin mismatch), §3.5.
Build on the landed modules (read-only), all under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/`: `PartitionJumps.lean`
(`halfLine_fclt_pair_levy`: one `μ : ProbabilityMeasure CadlagLocalZero` that both `halfPathZero ζ₁ k` and `halfPathZero ζ₂ k`
converge to, with `LevyFieldsNoMean μ`; `LevyFieldsNoMean.toLaw` adds `meanZero` and returns the frozen
`IsStrictStableUpwardLevyLaw (3/2) μ`), `Decomposition.lean` (`dist_scalingPathR_glue_le`, `measurable_scalingPathR`,
`glue_apply_sub_scalingPathR`), `Slutsky.lean` (`tendstoInDistribution_of_dist_le`), `TailBounds.lean` (`powerTailBound_of_tails`),
`LocalContinuity.lean`, `HalfPathFdd.lean`, `LocalEval.lean`, `Basic.lean`. DLQG1 (read-only, import only, design §4.1 modules):
`heavyTail_maximal` (`Probability.HeavyTailMaximal`), `wholeLineGlueZero`, `continuous_wholeLineGlueZero`, `tendsto_prod_of_tendsto`,
`probabilityProduct`, `twoSidedWalk`. Frozen definitions (read-only): `P/DirectedUST/Frozen/Probability/{IsStrictStableUpwardLevyLaw,
ScalingPath,EvalAt}.lean`. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent limit-theory infrastructure for Thm 1.6 (AUTO-14); this packet
finishes the generic theorem G1.

## Goal (bounded)

1. **F6c mean zero** (e.g. `HeavyTail/MeanZero.lean`): if `halfPathZero ζ k →d μ` for an i.i.d. mean-zero sequence with the tail
   hypotheses, then `Integrable (evalAt 1) μ ∧ ∫ evalAt 1 ∂μ = 0`. Route (design §3.2): `evalAt 1` is `μ`-a.s. continuous (fixed-time
   continuity is available from the pair theorem's `ν`), so the laws of `(k+1)^{-2/3} S_{⌊k+1⌋}` converge to `μ.map (evalAt 1)`; they
   are uniformly integrable by `heavyTail_maximal` (`α = 3/2`, `P[|S_k| > A k^{2/3}] ≤ C' A^{-3/2}`, with the tail bound from
   `powerTailBound_of_tails`); prove `integrable_meanZero_of_tendsto_unifInt` (weak limits of uniformly integrable mean-zero laws
   on ℝ are integrable with mean zero) and apply it. Then strengthen `halfLine_fclt_pair_levy` to a theorem `halfLine_fclt_pair`
   concluding the full `IsStrictStableUpwardLevyLaw (3/2) μ` (design's pair theorem).
2. **F7b** (e.g. `HeavyTail/Glue.lean`): `tendstoInDistribution_glue` (design §3.3: independent halves converge jointly to the
   product, `continuous_wholeLineGlueZero`); independence of `ζ⁺ = ξ(· + 1)` and `ζ⁻ = −ξ(−(· + 1))` from `iIndepFun ξ`; the i.i.d.
   and tail hypotheses of each half from those of G1 (for the negative half: `P[ζ⁻ ≥ x] = P[ξ 0 ≤ −x]`, `ζ⁻ ≥ −1` a.s. gives the
   exponential lower tail trivially, mean zero from `hmeanNeg`).
3. **F7c G1** (e.g. `HeavyTail/TwoSided.lean`): `heavyTail_twoSided_fclt` with the design's statement **verbatim** (§2.1), via the
   origin decomposition `dist_scalingPathR_glue_le` and the metric Slutsky lemma with `δ_k = (k+1)^{-2/3} |ξ 0|`
   (`E min(1, δ_k) → 0` by dominated convergence). Also state the corollary for ℤ-valued walks in the frozen `scalingPath` form
   (`scalingPath_eq`), which is what the Thm 1.6 provider will consume.

Keep statements at least as strong as the design's; if a hypothesis of G1 has to change, stop and report exactly why (G1's
hypotheses are what the sealed Thms 1.7, 1.8 will supply). If the packet runs long, land in order 1, 2, 3 and report what is left.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module> <FullDeclName>` for every public
theorem; `tools/check.sh --quick`. Check `df -h ~` before building (~13 GB free).

## Ownership and rules

New files only, under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/` (≤ 1500 lines each). Namespace
`DirectedUST.Infrastructure.HeavyTail`. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files is
allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/HT7/`; copy into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, `P/DirectedUST/Internal/`. Stop condition: land what is sorry-free
and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim, in particular G1 and its `scalingPath` corollary); deviations from the design; build/axiom/gate
outputs.
