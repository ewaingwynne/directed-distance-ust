# Brief HT4: heavy-tailed FCLT, packets F4 (cutoff calculus, in-project re-proof) and F6b (Lévy fields from the partition characteristic function)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-14: generic DLQG1 content trapped in huge import closures is **re-proved in-project — own proofs, never copied code**),
and the design `P/review/plans/FCLT-design.md` §3.2 (F4, F5, F6a-b), §3.5, §4.1, §4.2. Build on the landed modules (read-only):
`P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/{Basic,WindowTight,WindowLimit}.lean` (`psiKappa`, `tailKappa`,
`StablePartitionChar`, `WindowFdd`, `halfWindow_tendsto_pair`). The frozen predicate the limit must satisfy (read-only):
`P/DirectedUST/Frozen/Probability/IsStrictStableUpwardLevyLaw.lean` and `EvalAt.lean`. DLQG1 (read-only, import only, §4.1
modules: `J1WindowD`, `restrictJ1Window`, `finiteCutoffWindows`, `LocalCutoffTuple`, `CadlagLocal`, `CadlagLocalZero`, the local
metric). You may *read* the DLQG1 modules of §4.2 (`Recursive.BusemannPositiveHalfLaw`, `Recursive.BusemannWindowLimitContinuity`)
to see which statements are needed, but you must **not import them** and must not copy their code: write your own proofs. Do not
spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent limit-theory infrastructure for Thm 1.6 (AUTO-14).

## Goal (bounded)

1. **F4 cutoff calculus** (e.g. `HeavyTail/Cutoff.lean`, ≈700 lines): the Billingsley cutoff of a window path
   (`cutoffJ1Window`-type map `J1WindowD (N+2) → J1WindowD N`-style, or whatever exact form F5's projective argument needs —
   check how DLQG1's `finiteCutoffWindows`/`LocalCutoffTuple` are defined and match them) and its continuity; continuity of
   `restrictJ1Window` at paths continuous at the right endpoint (Billingsley Thm 16.2); the positive-half cutoff factor and its
   measurability; `measurable_of_measurable_finiteCutoffWindows` (measurability into `CadlagLocal` from measurability of every
   cutoff tuple). State each lemma generally (no heavy-tail hypotheses).
2. **F6b Lévy fields** (e.g. `HeavyTail/LevyFields.lean`, ≈700 lines): `levy_of_stablePartitionChar` exactly as in design §3.2
   (independent increments over every monotone partition via Mathlib's `iIndepFun_iff_charFunDual_pi` or the `charFun`
   characterization of independence; stationarity and strict stability `X_t =d t^{2/3} X_1` by `Measure.ext_of_charFun` and
   `ψ_κ(λu) = λ^{3/2} ψ_κ(u)`; nondegeneracy from `0 < κ.im`). Then map these onto the fields of the frozen
   `IsStrictStableUpwardLevyLaw (3/2)` that they cover (read its definition: which fields are increments/stationarity/stability/
   nondegeneracy, and which — integrability, mean zero, upward jumps — are left for F6c/F6d), as a lemma whose conclusion is the
   conjunction of exactly those fields.

Keep statements at least as strong as the design's; if a hypothesis has to change, say exactly why. If item 1 turns out larger
than ≈1000 lines, land item 2 and the sorry-free part of item 1, and report.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module> <FullDeclName>` for every public
theorem; `tools/check.sh --quick`. Check `df -h ~` before building (disk is tight: ~13 GB free).

## Ownership and rules

New files only, under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/` (≤ 1500 lines each). Namespace
`DirectedUST.Infrastructure.HeavyTail`. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files is
allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/HT4/`; copy into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Another worker is concurrently writing `P/DirectedUST/Internal/`
files; do not touch them. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations from the design; build/axiom/gate outputs; what F5/F6c/F6d can now consume.
