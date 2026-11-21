# Brief HT6: heavy-tailed FCLT, packets F6a (partition characteristic function of the limit law) and F6d (no negative jumps)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-14: generic DLQG1 content in huge import closures is re-proved in-project — own proofs, never copied code), and the design
`P/review/plans/FCLT-design.md` §3.2 (F6a, F6d `isClosed_jumpLowerBound`, the pair theorem), §4.2. The frozen predicate (read-only):
`P/DirectedUST/Frozen/Probability/IsStrictStableUpwardLevyLaw.lean` (fields `isProb`, `indepIncr`, `stationaryIncr`,
`strictlyStable`, `nondegenerate`, `meanZero`, `upwardJumps : ∀ᵐ x ∂μ, ∀ t : Set.Ici 0, Function.leftLim x.1.1 t ≤ x.1.1 t`) and
`EvalAt.lean`. Build on the landed modules (read-only), all under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/`:
`HalfLinePair.lean` (`halfLine_local_pair(_of_tails)`: one `ν` on `CadlagLocal` for both halves, `ν{x 0 = 0} = 1`, a.s. continuity
at every fixed time, the partition characteristic function at all monotone times), `LocalZero.lean`
(`tendstoInDistribution_zero_of_local`), `HalfPathFdd.lean` (`evalLocal`, `evalAt_eq_evalLocal`), `LevyFields.lean`
(`levy_of_stablePartitionChar`: four fields from `StablePartitionChar`), `Basic.lean` (`StablePartitionChar`, `halfPath`), `TailBounds.lean`,
`Cutoff.lean`, `HalfPathWindow.lean`. DLQG1 (read-only, import only, design §4.1 modules; you may read, not import or copy,
`Probability.StableProcessPathSupport` for `isClosed_j1Window_jump_lower_bound`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent limit-theory infrastructure for Thm 1.6 (AUTO-14).

## Goal (bounded)

1. **F6a**: from `halfLine_local_pair_of_tails` and `tendstoInDistribution_zero_of_local`, the law `μ` on `CadlagLocalZero` with
   `μ.map Subtype.val = ν` satisfies `StablePartitionChar (tailKappa c) μ`; then `levy_of_stablePartitionChar` (with
   `tailKappa_im_pos`) gives `indepIncr`, `stationaryIncr`, `strictlyStable`, `nondegenerate` for `α = 3/2`.
2. **F6d upward jumps**: (a) `isClosed_jumpLowerBound` (design: the set of local paths whose jumps on `[0, T]` are all `≥ −ε` is
   closed in the local J1 topology; own proof); (b) the prelimit mass of the complement tends to 0 for the half paths
   (`P[∃ j ≤ (k+1)T, ζ_j ≤ −ε (k+1)^{2/3}] ≤ ((k+1)T + 1) · C e^{−c₁ ε (k+1)^{2/3}} → 0` from the exponential lower tail; for the
   negative half `ζ' ≥ −1` a.s. — both are covered by the tail hypothesis `hlow` of the pair theorem); (c) portmanteau for closed
   sets (`limsup_measure_closed_le_of_tendsto` or Mathlib's `ProbabilityMeasure` portmanteau) gives `ν(set) = 1`; (d) intersect over
   `ε = 1/m`, `T = m` to get `∀ᵐ x ∂μ, ∀ t, leftLim x t ≤ x t` (mind the convention of `Function.leftLim` at `t = 0` on `Set.Ici 0`:
   check it holds there trivially or by right-continuity).
3. **Assembly lemma**: a theorem `halfLine_fclt_pair_levy` with the hypotheses of `halfLine_local_pair_of_tails` concluding
   `∃ μ : ProbabilityMeasure CadlagLocalZero`, both `halfPathZero ζ₁ k`, `halfPathZero ζ₂ k` converge in distribution to `μ`, and
   `μ` satisfies every field of `IsStrictStableUpwardLevyLaw (3/2)` **except `meanZero`** (state these six fields as a conjunction
   or a local structure; `meanZero` is packet F6c, running separately).

Keep statements at least as strong as the design's; if a hypothesis has to change, say exactly why. If item 2 needs more than
≈1200 lines, land items 1 and 3 without `upwardJumps` plus the sorry-free part of item 2, and report the exact obstruction.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module> <FullDeclName>` for every public
theorem; `tools/check.sh --quick`. Check `df -h ~` before building (~13 GB free).

## Ownership and rules

New files only, under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/` (≤ 1500 lines each). Namespace
`DirectedUST.Infrastructure.HeavyTail`. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files is
allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/HT6/`; copy into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, `P/DirectedUST/Internal/` or `P/DirectedUST/Infrastructure/Walk/`
(another worker is writing there). Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations from the design; build/axiom/gate outputs; what F6c and F7 can now consume.
