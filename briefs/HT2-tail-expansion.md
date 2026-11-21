# Brief HT2: heavy-tailed FCLT, packet F2 (the Abelian tail-to-characteristic-function lemma)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-14), and the design `P/review/plans/FCLT-design.md` §1 (tails vs expansions; the phase of κ), §3.2 (packet F2: the three
statements `charFun_expansion_of_tails`, `tailKappa_im_pos`, `powerTailBound_of_tails`, elaborated), §5 risk 1. Build on the
landed module (read-only): `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/Basic.lean` (`tailKappa`, `psiKappa`). DLQG1
(read-only, import only): `exists_powerTailBound` and whatever tail/characteristic-function API it has
(`P/.lake/packages/DirectedDistances/`, API map `P/review/M0-dlqg1-api.md` §D). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent limit-theory infrastructure for Thm 1.6 (AUTO-14); it is the
designated risk packet of the FCLT route (DLQG1 has only the converse, Tauberian, direction).

## Goal (bounded)

New module(s) under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/` (e.g. `ImproperIntegral.lean`, `TailExpansion.lean`):

1. **Spike first** (design §5 risk 1): the improper integral `∫₀^∞ (e^{iu} − 1) u^{-3/2} du` — integrability on `Ioi 0`
   (`|e^{iu} − 1| ≤ min(u, 2)`), and the elementary `0 < (tailKappa c).im` for `c > 0`
   (`Im = c ∫ (1 − cos u) u^{-3/2} du`). Land `tailKappa_im_pos`.
2. **`powerTailBound_of_tails`** exactly as in the design (thin wrapper: the `o(x^{-3/2})` upper tail plus the exponential
   lower tail give `P[x < |Y|] ≤ C x^{-3/2}` for `x ≥ 1`; sandwich `x < ·` vs `x ≤ ·`, AUTO-14 (iv)).
3. **`charFun_expansion_of_tails`** exactly as in the design: with `E Y = 0`, `P[Y ≥ x] = c x^{-3/2} + o(x^{-3/2})` and an
   exponential lower tail, `charFun (P.map Y) t = 1 − κ_± |t|^{3/2} + o(|t|^{3/2})` as `t → 0`, `κ_+ = tailKappa c`,
   `κ_- = star κ_+`. Route (design §3.2): `E e^{itY} − 1 = E[e^{itY} − 1 − itY]`; the negative part is `O(t²)` (exponential
   tail); the positive part is `it ∫₀^∞ (e^{itx} − 1) P[Y > x] dx` (Fubini / layer cake), split at `M` and rescale `u = tx`;
   the `o(x^{-3/2})` remainder gives `o(|t|^{3/2})`. Reduce `t < 0` to `t > 0` by conjugation. If a cleaner split (e.g. via
   Mathlib's `integral_comp_mul_left`, `lintegral` layer cake `MeasureTheory.lintegral_eq_lintegral_meas_lt`, or
   `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`) closes faster, use it.

Keep the statements at least as strong as the design's; if a hypothesis has to change, say exactly why. If item 3 does not
close, land items 1–2 and every sorry-free intermediate (integrability, the negative-part `O(t²)` bound, the layer-cake
identity), and report the exact obstruction with a size estimate — this packet is the designated Fable fallback.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module> <FullDeclName>` for every public
theorem; `tools/check.sh --quick`. Check `df -h ~` before building (disk is tight: ~13 GB free).

## Ownership and rules

New files only, under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/` (≤ 1500 lines each). Namespace
`DirectedUST.Infrastructure.HeavyTail`. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files is
allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/HT2/`; copy into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact
obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations from the design; build/axiom/gate outputs; for Q3 of the design, your estimate of
the cost of the closed form `tailKappa c = c √(2π) (1 + i)` given what you built.
