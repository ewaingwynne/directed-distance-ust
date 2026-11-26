# Brief S6-I1: §6 packet S6-I1

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-24 and the rulings it cites), the design `P/review/plans/SEC6-design.md` (all of it; your packet
is row S6-I1 of §3 and the matching items of §2), the source `P/source/paper.txt:L3588-4186` (§6; formulas from the TeX source `P/source/arxiv-2609.22514v1/*.tex`, authoritative), and `P/STATUS.md` (landed/sealed
inventory). **Update to the design:** `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED (as are `thm_1_5`, `thm_1_7_2/3/4`, `lemma_2_10`, `prop_2_7`, `prop_3_5`, …): consume the sealed anchors directly
(`import DirectedUST.Frozen.Anchors.Thm_1_7_1` etc.; refer to them as `DirectedUST.thm_1_7_1`), so no `_of_CI` statements are needed in §6. Do not spawn subagents.

## Goal

Replaces the tightness half of S6-I (design §2.3, last two paragraphs) by an elementary discrete argument (no FCLT, no continuity functional):

1. **Generic heavy-tail maximal inequality** (`Infrastructure/LimitTheory/HeavyMax.lean`): for i.i.d. real `D_i` (or `iIndepFun` + `IdentDistrib`) with `E D = 0` (integrable) and `P[|D| > x] ≤ K x^{−3/2}` for `x ≥ 1`,
   `P[max_{j ≤ m} |Σ_{i<j} D_i| > λ m^{2/3}] ≤ C(K) (λ^{−3/2} + λ^{−1/2} …)` → 0 as `λ → ∞`, uniformly in `m ≥ 1`. Route: truncate at `y = λ m^{2/3}` (`P[∃ i < m, |D_i| > y] ≤ K λ^{−3/2}`), the truncated mean is `≤ 3K y^{−1/2}`
   so the drift `m·|E D'| ≤ y/2` for `λ` large, the truncated variance is `≤ 1 + 4K y^{1/2}`, and Kolmogorov's / Doob's L² maximal inequality (Mathlib `MeasureTheory.maximal_ineq` for the submartingale `|S'_j − j E D'|²`, or the
   landed `Infrastructure/LimitTheory/Concentration.lean`) gives `≤ 16K λ^{−3/2} + 4λ^{−2}`. State it in the form `∀ η > 0, ∃ λ₀, ∀ m ≥ 1, P[…λ₀ m^{2/3}…] ≤ η`.
2. **Application to the Busemann function** (`Internal/Section6/Tight.lean`): with `X = busemannFn`, for every `η > 0` there is `M` with `walkLaw.real {ω | ∃ j : ℤ, |j| ≤ m ∧ M m^{2/3} < |X ω j|} ≤ η` for every `m ≥ 1`
   (left increments `D_i = X(−i) − X(−i−1)`: S6-C's `busD`, `iIndepFun_busD`, `identDistrib_busD`, `integral_busD_zero`, `exists_tail_busD`, `ae_neg_busemann_eq_sum`; right increments `X(k) − X(k−1)`, `k ≥ 1`: sealed
   `thm_1_7_1`, `thm_1_7_2`, `thm_1_8` (mean zero, upper tail) and `thm_1_7_3` (lower tail); `X 0 = 0` a.s.), and the same for `busemannFn (shiftN n ω)` (`measurePreserving_shiftN`: same law).
   This is what S6-J consumes with `m = ⌈a√n⌉ + 1`.

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — check numerically with `P/tools/ref/*.py` or `#eval` on the frozen definitions — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/LimitTheory/HeavyMax*.lean`, `P/DirectedUST/Internal/Section6/Tight*.lean` (≤ 1500 lines each). Other workers are writing `Internal/Thm110/*` and other files; touch only yours. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its provider). Before defining a new global name, grep that it is unused. **Draft exclusively in `P/.lake/probes/S6-I1/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the next packets (S6-I1's consumers in §3) can now consume.
