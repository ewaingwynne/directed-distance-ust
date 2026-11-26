# Brief S6-J: §6 packet S6-J

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-24 and the rulings it cites), the design `P/review/plans/SEC6-design.md` (all of it; your packet
is row S6-J of §3 and the matching items of §2), the source `P/source/paper.txt:L3588-4186` (§6; formulas from the TeX source `P/source/arxiv-2609.22514v1/*.tex`, authoritative), and `P/STATUS.md` (landed/sealed
inventory). **Update to the design:** `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED (as are `thm_1_5`, `thm_1_7_2/3/4`, `lemma_2_10`, `prop_2_7`, `prop_3_5`, …): consume the sealed anchors directly
(`import DirectedUST.Frozen.Anchors.Thm_1_7_1` etc.; refer to them as `DirectedUST.thm_1_7_1`), so no `_of_CI` statements are needed in §6. Do not spawn subagents.

## Goal

Design §2.3, packet **S6-J**: the assembly of Thm 6.4 and its provider `P/DirectedUST/Internal/Anchors/Thm_6_4.lean` (frozen `thm_6_4` verbatim; the orchestrator seals it via `tools/seal.py`; follow the
pattern of `Internal/Anchors/Thm_6_1.lean`). All ingredients are landed (read-only):
* **deterministic core** (S6-F, `Internal/Section6/Core.lean`): `sec6_64_key_lower` — for every `v ∈ lowerVertices (prefixList ω n)` (a.s.-good `ω`, `n ≥ 1`) there are `a b`, `κ ∈ [−σ_n, σ^R_n]`, `d` with
  `b ∈ upperVertices`, `sdp a b = d` and `d ≤ X(k) − X^n(κ) + X^n(−σ_n − 1) − X(−σ_0 − 1)` (`X = busemannFn ω`, `X^n = busemannFn (shiftN n ω)`, `σ_0 = −walkMinL`, `σ_n = Lpos n − walkMinL`, …);
* **arc lengths** (S6-H, `Infrastructure/Walk/RunningMinWalk.lean`): `exists_arcs_le` (∀ δ ∃ a, ∀ n ≥ 1, all four arcs ≤ a√n w.p. ≥ 1 − δ), `exists_neg_walkMinL_ge` (∀ ε ∃ a ∈ (0,1], ∀ n with 1 ≤ a⁴n, P[σ_0 < a√n] ≤ ε);
* **tightness** (S6-I1, `Internal/Section6/Tight*.lean` — landing in parallel; check its exact statement): ∀ η ∃ M, P[∃ j, |j| ≤ m, M m^{2/3} < |X j|] ≤ η for all m ≥ 1, and the same for `busemannFn (shiftN n ω)`;
* **lower bound** (S6-I2, `Internal/Section6/Lower.lean`): `sec6_walk_lower_bound` (∀ η ∃ ε m₀, ∀ m ≥ m₀, P[∀ j ≤ m, −X(−j) < ε m^{2/3}] ≤ η);
* **range** (S6-G, `Internal/Section6/Range.lean`): `xStage_mem_lowerVertices`, `mem_lowerVertices_iff_exists_xStage`; distance comparison `sdp_stageEmb_le`, `StageBoundary` (`xStage w (−i) = headM ba[i−1]`),
  `busemannFn_eq_cut`, `sdp_stage_eq` for (2) (`sdp(x_0, x_{−j}) ≥ −X(−j)` for `j ≤ σ_0`, by the triangle inequality through `u_T`).
Assembly: (1) with `A = 4M` from the core + arcs ≤ a√n + tightness at `m = ⌈a√n⌉ + 1` for `X` and `X^n`; (2) with `m = ⌈a√n⌉` deterministic: on `{σ_0 ≥ m}` some `j ≤ m ≤ σ_0` has `−X(−j) ≥ ε m^{2/3} ≥ ε a^{2/3} n^{1/3}`; the joint
event with `δ/2` each (or `δ/4` per ingredient), `A = max`, `N = max` (including `N ≥ a⁻⁴` and `m₀`). Mind the frozen statement's exact form (`sdpE`, `ENNReal.ofReal (A * n^{1/3})`, `MullinVertex (prefixList ω n)`,
`v.val ∈ lowerVertices`, `u_0` in (2)).

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — check numerically with `P/tools/ref/*.py` or `#eval` on the frozen definitions — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Internal/Section6/Thm64*.lean` and the provider stub `Internal/Anchors/Thm_6_4.lean` (≤ 1500 lines each). Other §6 workers may be writing other files; touch only yours. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its provider). Before defining a new global name, grep that it is unused. **Draft exclusively in `P/.lake/probes/S6-J/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the next packets (S6-J's consumers in §3) can now consume.
