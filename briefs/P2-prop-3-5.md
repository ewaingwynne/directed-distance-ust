# Brief P2: provider of the frozen anchor `prop_3_5` (infinitely many simultaneous running minima), with the i.i.d.-sequence strong Markov infrastructure

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-5: Prop 3.5 is proved by the ballot bound, not [DW15]; R2), `P/review/source-audit/S3.md` (Prop 3.5, Lemma 3.4 items),
and the source `P/source/paper.txt` §3 (Def 3.3, Lemma 3.4, Prop 3.5 and its proof (3.4)–(3.5); formulas in
`P/source/arxiv-2609.22514v1/*.tex`). The published dependency graph `P/DEPGRAPH.md` (read-only) has the plan: the closure of
`prop:3.5` — `prop:3.5#route-ballot` (AUTO-5) = `#reversal`, `#horizontal-decoupling`, `#ballot-formula`, `#ballot-bound`,
`#amgm-bound`, `#expectation-diverges`, `#renewal`, and `lem:3.4`, `lem:3.4#stopping-time`, `#strong-markov-excursions`,
`#shift-invariance`, `def:3.3#T-k`, `ext:strong-markov-walk` (R2: prove it, no external). Read those records' STATEMENT/NOTE
fields. Do not spawn subagents.

## Target

Frozen anchor (read-only) `P/DirectedUST/Frozen/Anchors/Prop_3_5.lean`:
`theorem DirectedUST.prop_3_5 : ∀ᵐ ω ∂walkLaw, (simultaneousRunningMinTimes ω).Infinite`, with its frozen definitions
(`walkLaw`, `uniformStep`, `Step`, `walkAt`, `simultaneousRunningMinTimes`, `IsSimultaneousRunningMin` under
`P/DirectedUST/Frozen/`). The manifest entry `thm.prop_3_5.v1` registers the implementation `DirectedUST.Internal.prop_3_5` in
module `DirectedUST.Internal.Anchors.Prop_3_5` (a stub now). Prove `DirectedUST.Internal.prop_3_5` with the anchor's statement
verbatim, so the sealed body `by exact DirectedUST.Internal.prop_3_5` typechecks.

## Plan (bounded)

1. **Infrastructure (source-independent), `P/DirectedUST/Infrastructure/Walk/StrongMarkov.lean` (+ split files if needed):** for an
   i.i.d. sequence law `Measure.infinitePi (fun _ => μ)` on `ℕ → α` (α countable/discrete, or general measurable), the shift
   `θ_k`, the strong Markov property at an `ℕ∞`-valued stopping time `τ` of the natural filtration:
   `P(A ∩ {τ < ⊤} ∩ {θ_τ ω ∈ B}) = P(A ∩ {τ < ⊤}) · P(B)` for `A` in the stopped σ-algebra (or the `Fin`-prefix form if
   simpler), and its consequence `P(τ₁ < ⊤, …, τ_k < ⊤) = P(τ < ⊤)^k` for the iterated stopping time. DLQG1 proves the same for
   its `Fin 3` code walk in `DirectedDistances.RandomWalk.IIDCodeStrongMarkov` — read it for the pattern, but it is hard-wired to
   `Fin 3`, so write your own generic proof (do not copy code). Check Mathlib first (`Measure.infinitePi`,
   `ProbabilityTheory.iIndepFun`, `MeasureTheory.IsStoppingTime`) for anything reusable.
2. **Lemma 3.4 pieces** for the walk (`P/DirectedUST/Internal/Prop35/`): `T_k` (Def 3.3 / `def:3.3#T-k`) is a stopping time,
   shift invariance of `simultaneousRunningMinTimes` at a finite `T_k` (`lem:3.4#shift-invariance`), hence
   `P[#S ≥ k+1] = P[T_1 < ∞]^k`-type renewal.
3. **AUTO-5 route:** `P[n ∈ S] ≥ 1/(n+2)` (reversal: `P[n ∈ S] = P[min L = min R = 0 on [0,n]]`; given the horizontal-step times,
   `L` and `R` are independent simple walks; ballot count `P[k-step SRW stays ≥ 0] = C(k, ⌊k/2⌋) 2^{-k} ≥ 1/√(2(k+1))`; AM-GM),
   hence `E[#S] = ∞`, hence `P[T_1 = ∞] = 0` and `#S = ∞` a.s. If a step of the graph's route is harder than it looks, a direct
   alternative with the same conclusion is acceptable (say which).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Anchors.Prop_3_5`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Internal.Anchors.Prop_3_5 DirectedUST.Internal.prop_3_5` (and for each new
public infrastructure theorem); a seal probe in `P/.lake/probes/P2/Seal.lean` (a `module` importing the anchor's frozen imports
plus your provider, restating the anchor's statement under a fresh name, proved by `exact DirectedUST.Internal.prop_3_5`);
`tools/check.sh --quick`. Check `df -h ~` before building (~13 GB free).

## Ownership and rules

You own `P/DirectedUST/Internal/Anchors/Prop_3_5.lean` (stub: keep its module docstring, add the proof), new files under
`P/DirectedUST/Internal/Prop35/` (namespace `DirectedUST.Internal`) and under `P/DirectedUST/Infrastructure/Walk/` (namespace
`DirectedUST.Infrastructure.Walk`), ≤ 1500 lines each. The provider must not import any `DRAFT_SORRY` anchor or another provider.
Another worker is concurrently writing under `P/DirectedUST/Infrastructure/LimitTheory/`; do not touch it. Hard rules:
`P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in `P/.lake/probes/P2/`; copy into `DirectedUST/` only once it compiles
with no `sorry`.** Delete the probe directory at the end. Do not edit any other existing file; do not touch `P/graph/`,
`P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, the manifest. If the frozen statement looks wrong, stop and report. Stop condition:
land what is sorry-free (infrastructure and helpers) and report the exact obstruction for the rest.

## Handoff

Files; the provider's statement (verbatim) and the seal probe output; for each graph node of the closure, the Lean declaration
that proves it; deviations; build/axiom/gate outputs.
