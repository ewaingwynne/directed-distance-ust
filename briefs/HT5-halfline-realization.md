# Brief HT5: heavy-tailed FCLT, packet F5 (half-line realization on the local carrier) and F6e (transfer to the zero-at-zero carrier)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-14: generic DLQG1 content trapped in huge import closures is re-proved in-project — own proofs, never copied code), and
the design `P/review/plans/FCLT-design.md` §3.1, §3.2 (F5 `halfLine_local_fclt`, F6e `tendstoInDistribution_zero_of_local`, the
pair theorem), §3.5, §4. Build on the landed modules (read-only):
`P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/{Basic,Decomposition,WindowTight,WindowLimit,LocalEval,WindowRestrict,Cutoff}.lean`
— in particular `halfPath`/`halfPathZero`, `halfWindow_limit`, `halfWindow_tendsto_pair(_of_tails)` (one window limit `ν_T` for
both sequences, stochastically continuous at every `t < T`, with its partition characteristic function), `WindowFdd`,
`WindowFdd.eq_of_windowFdd` (fdd at all times determine the window law), `cutoffFactor`, `measurable_cutoffFactor`,
`continuousAt_cutoffFactor`, `cutoffFactor_localWindow`, `restrictWindow`, `measurable_restrictWindow`,
`measurable_of_measurable_finiteCutoffWindows`. DLQG1 (read-only, import only, design §4.1 modules):
`projectiveProbabilityOnInverseLimit`, `tendsto_of_tendsto_finiteCutoffWindows`, `finiteCutoffWindows`, `LocalCutoffTuple`,
`CadlagLocal`, `CadlagLocalZero`, `tendsto_map_of_ae_continuousAt`. You may read (not import, not copy) DLQG1's
`Recursive.BusemannPositiveHalfLaw` to see how its trajectory gluing is organized. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent limit-theory infrastructure for Thm 1.6 (AUTO-14).

## Goal (bounded)

1. **Relating the two carriers.** For each `T`, the window path of `halfPath ζ k ω` restricted to `[0, T]` versus DLQG1's
   `scaledPartialSumWindow ζ (3/2) n hT ω` (the sequence HT3's theorems are about): check the scaling conventions (`(k+1)^{-2/3}`
   with `⌊(k+1) t⌋` in `halfPath` vs DLQG1's normalization) and prove the identity or the needed reindexing, so that HT3's window
   convergence becomes convergence of the cutoff tuples `finiteCutoffWindows N (halfPath ζ k ·)` (via `cutoffFactor`,
   `continuousAt_cutoffFactor` at the a.s. continuity points, `tendsto_map_of_ae_continuousAt`).
2. **F5 `halfLine_local_fclt`** as in the design (cutoff marginals `L N` pinned, existence of `ν` on `CadlagLocal` with
   `ν.map (finiteCutoffWindows N) = L N` for all `N`, and `TendstoInDistribution` of `halfPath ζ k` to `ν`): projectivity of the
   `L N` (uniqueness of weak limits), `projectiveProbabilityOnInverseLimit`, gluing a window trajectory into a càdlàg path,
   measurability of `halfPath ζ k` into `CadlagLocal` (`measurable_of_measurable_finiteCutoffWindows`), convergence via
   `tendsto_of_tendsto_finiteCutoffWindows`.
3. **The pair form**: for two i.i.d. sequences with the same constant `c` (the tails hypotheses of `halfWindow_tendsto_pair_of_tails`),
   one `ν` on `CadlagLocal` that both `halfPath ζ₁ k` and `halfPath ζ₂ k` converge to, and whose window restrictions have the
   `WindowFdd` partition characteristic function at all times (so that F6a can conclude `StablePartitionChar (tailKappa c)` for
   the pushed-forward law on `CadlagLocalZero`).
4. **F6e `tendstoInDistribution_zero_of_local`** as in the design (`{x | x 0 = 0}` closed, the law lives there).

Keep statements at least as strong as the design's; if a hypothesis has to change, say exactly why. If item 2 needs more than
≈1500 lines, land item 1, item 4 and the sorry-free part of item 2, and report the exact obstruction.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module> <FullDeclName>` for every public
theorem; `tools/check.sh --quick`. Check `df -h ~` before building (disk is tight: ~13 GB free).

## Ownership and rules

New files only, under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/` (≤ 1500 lines each). Namespace
`DirectedUST.Infrastructure.HeavyTail`. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files is
allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/HT5/`; copy into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, or `P/DirectedUST/Internal/` (another worker is writing there).
Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations from the design; build/axiom/gate outputs; what F6a/F6c/F6d/F7 can now consume.
