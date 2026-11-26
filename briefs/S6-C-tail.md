# Brief S6-C: §6 packet S6-C

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-24 and the rulings it cites), the design `P/review/plans/SEC6-design.md` (all of it; your packet
is row S6-C of §3 and the matching items of §2), the source `P/source/paper.txt:L3588-4186` (§6; formulas from the TeX source `P/source/arxiv-2609.22514v1/*.tex`, authoritative), and `P/STATUS.md` (landed/sealed
inventory). **Update to the design:** `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED (as are `thm_1_5`, `thm_1_7_2/3/4`, `lemma_2_10`, `prop_2_7`, `prop_3_5`, …): consume the sealed anchors directly
(`import DirectedUST.Frozen.Anchors.Thm_1_7_1` etc.; refer to them as `DirectedUST.thm_1_7_1`), so no `_of_CI` statements are needed in §6. Do not spawn subagents.

## Goal

Design §2.1 items **B3**, **B4**, **B5 (union)**: Hoeffding for `L(k) ≤ −C̃^{3/8}√k` (Mathlib sub-Gaussian / `measure_sum_ge_le_of_iIndepFun`; the steps of `L` are i.i.d. in `[−1, 1]`), the bound `−X(L k) ≤ max_{0≤j≤m} S_j` with `S_j = Σ_{i<j} D_i`, `D_i = X(−i) − X(−i−1)`, and the consumption of `concentration_max_partialSum_exists` (`Infrastructure/LimitTheory/Concentration.lean`) with independence (sealed `DirectedUST.thm_1_7_1`), identical law (sealed `thm_1_7_2`, pushed along `i ↦ −i`), mean 0 and the tail `≤ K x^{−3/2}` (sealed `thm_1_8`), `D ≤ 1` (sealed `thm_1_7_4`); then `sec6_fixed_k` (`P[E_k] ≤ c k³ exp(−c' C̃^{3/4})`, with S6-A's `E_k_le` and S6-B's `sec6_eq69`), the union over `≤ (n+1)²` pairs with S6-B's submap monotonicity and stationarity giving **`sec6_tail_prefix`** (AUTO-24: `P[max_{i≤j≤n} sdp(u_i,u_j) ≥ C̃ n^{1/3}] ≤ c n⁵ exp(−c' C̃^{3/4})`, constants independent of `n`, `C̃`), and the generic **`absorb_poly`** (`Infrastructure/LimitTheory/Absorb.lean`: from `P ≤ c n^p exp(−c' C^{3/4} (log n)^{3/2})` for all `n ≥ 2`, `C > 0` get `P ≤ c₃ exp(−c₄ C^{3/4})`).

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — check numerically with `P/tools/ref/*.py` or `#eval` on the frozen definitions — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Internal/Section6/Tail*.lean`, `P/DirectedUST/Infrastructure/LimitTheory/Absorb*.lean` (≤ 1500 lines each). Other §6 workers may be writing other `Internal/Section6/*` files; touch only yours. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its provider). Before defining a new global name, grep that it is unused. **Draft exclusively in `P/.lake/probes/S6-C/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the next packets (S6-C's consumers in §3) can now consume.
