# Brief S6-I2: §6 packet S6-I2

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-24 and the rulings it cites), the design `P/review/plans/SEC6-design.md` (all of it; your packet
is row S6-I2 of §3 and the matching items of §2), the source `P/source/paper.txt:L3588-4186` (§6; formulas from the TeX source `P/source/arxiv-2609.22514v1/*.tex`, authoritative), and `P/STATUS.md` (landed/sealed
inventory). **Update to the design:** `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED (as are `thm_1_5`, `thm_1_7_2/3/4`, `lemma_2_10`, `prop_2_7`, `prop_3_5`, …): consume the sealed anchors directly
(`import DirectedUST.Frozen.Anchors.Thm_1_7_1` etc.; refer to them as `DirectedUST.thm_1_7_1`), so no `_of_CI` statements are needed in §6. Do not spawn subagents.

## Goal

The lower-bound half of S6-I (design §2.3, (2) items (ii)–(iii)). **Target** (`Internal/Section6/Lower.lean`): with `X = busemannFn`,
`∀ η > 0, ∃ ε > 0, ∃ m₀, ∀ m ≥ m₀, walkLaw.real {ω | ∀ j : ℕ, j ≤ m → -(X ω (-(j : ℤ)) : ℝ) < ε * m^(2/3)} ≤ η`
(the walk `S_j = −X(−j)` must reach `ε m^{2/3}` within `m` steps w.h.p.; S6-J applies it with `m = σ_0 ≥ a√n`).

**Route (design):** (a) for the limit law `μ` of the sealed `thm_1_6` (`IsStrictStableUpwardLevyLaw (3/2) μ`, fields `indepIncr`, `stationaryIncr`, `strictlyStable`, `nondegenerate`, `meanZero`, `upwardJumps`; frozen file
`P/DirectedUST/Frozen/Probability/IsStrictStableUpwardLevyLaw.lean`): `μ[inf_{s ∈ (0,1] ∩ ℚ} x(s) < 0] = 1` — `q(t) := μ[inf_{(0,t]∩ℚ} x < 0]` is constant in `t` (process-level self-similarity: the finite-dimensional
laws of `x(c·)` and `c^{2/3} x(·)` agree, by independent stationary increments + `strictlyStable`; countable-coordinate events are determined by the fdd), `q ≥ μ[x(1) < 0] > 0` (mean zero + nondegenerate),
and the germ event `⋂_t {inf_{(0,t]} x < 0}` has probability 0 or 1 (it is independent of the increments over `[t₀, 1]` for every `t₀ > 0`, which generate it since `x(0) = 0` and paths are right-continuous) — so `q = 1`;
hence `μ[inf_{(0,1)} x < −ε] → 1` as `ε ↓ 0`; (b) portmanteau (`liminf ≥` on an open set) for the convergence of `thm_1_6` restricted to the half-line carrying `X(−·)` (check in
`.lake/packages/DirectedDistances` how `wholeLineGlueZero` and the topology of `CadlagLocalZero` are defined, which half carries `X(−·)` and with which sign, and that `{f : inf_{[0,1)} f < −ε}` is open there, or use a
slightly different open set that works); (c) translate the scaling of `scalingPath` (`k + 1` time scale, AUTO-13) to the target. **Check first** (before investing): which projection/half and sign convention, and
openness of the set in the frozen topology — report early if (b) is blocked. **Alternative discrete route** if (b) is blocked: `S_j` is integer-valued and upward skip-free (`D_i ≤ 1`, sealed `thm_1_7_4`), so the
hitting time of `h` is a sum of `h` i.i.d. copies of `τ_1` (strong Markov, `Infrastructure/Walk/StrongMarkov.lean`), and `P[τ_1 > t] ≤ C t^{−2/3}` would give the target by a truncated-sum estimate; the tail of `τ_1` is the
hard part there. This is the riskiest remaining analytic step; a Fable fallback is planned if a Sonnet attempt fails, so land sub-results (e.g. (a) alone) as they compile and report precisely.

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — check numerically with `P/tools/ref/*.py` or `#eval` on the frozen definitions — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/LimitTheory/LevyRegular*.lean`, `P/DirectedUST/Internal/Section6/Lower*.lean` (≤ 1500 lines each). Other workers are writing `Internal/Thm110/*` and other files; touch only yours. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its provider). Before defining a new global name, grep that it is unused. **Draft exclusively in `P/.lake/probes/S6-I2/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the next packets (S6-I2's consumers in §3) can now consume.
