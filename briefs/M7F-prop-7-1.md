# Brief M7F: §7 packet P71c (the chain bound) and the `prop_7_1` provider

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-9, AUTO-20), the source `P/source/paper.txt` §7.1 (Prop 7.1,
Results A/B, (7.2)–(7.3) and the chain argument; formulas in `P/source/arxiv-2609.22514v1/Universality.tex`), and the design `P/review/plans/SEC7-design.md` §3.1 (statement shape and
reduction; the assembly sketch in probe `S3.lean`), §3.3 (`geodesic_time_chain`, `sdpE_first_last_le`), §3.4 (constants), §5 rows P71c, P71d. Target (read-only): the frozen anchor
`P/DirectedUST/Frozen/Anchors/Prop_7_1.lean` (`prop_7_1`); the manifest entry `thm.prop_7_1.v1` registers `DirectedUST.Internal.prop_7_1` in `DirectedUST.Internal.Anchors.Prop_7_1`
(a stub). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Orientation/{IncreasingCut,IncreasingPath,Increasing,DualArrow,TimePairs,Endpoints}.lean`
(`geodesic_tpair_chain` — the chain with darts as time pairs —, `tpair_iff_dualArrow`, `uAt_eq_uIdx`), `P/DirectedUST/Internal/Prop71/*.lean` (`uOf`, `uOf_adj`, `sdpE_u_le` = Prop
7.1 (a); `triVerts`, `triDeg`, `maxTriDeg`, `result_A_path`, `triVerts_red_iff`; `visits_tail`, `maxTriDeg_tail`, `tail_constants`), `P/DirectedUST/Infrastructure/Mated/*.lean`
(`matedVertex_nonempty_hom_iff`, window lemmas). Do not spawn subagents.

## Goal (bounded, ≈1k lines)

1. **`geodesic_time_chain`** (SEC7 §3.3 statement) from `geodesic_tpair_chain` + the two mated-arrow clauses via `tpair_iff_dualArrow` (for `a j ≥ 1` the dart with
   `tpair = (a j, b j)` gives the mated arrow; `a j = 0` forces a red dart `(0,1)` and `j = 1` — see the TP6a-F handoff summary in `P/STATUS.md`).
2. **`sdpE_first_last_le`** (SEC7 §3.3): `maxTriDeg xs ≤ D` ⇒ `sdpE a b ≤ D * (sdpE (u 0) (u last) + 1)` for `a.val = 1`, `b.val = n` (Result A along the chain: consecutive
   time-pair blocks share a red vertex; `result_A_path` bounds each block by `triDeg`).
3. **Provider** `DirectedUST.Internal.prop_7_1` with the anchor's statement **verbatim** (stub `P/DirectedUST/Internal/Anchors/Prop_7_1.lean`; keep its docstring): `c := C` from
   `tail_constants`; the bad event is contained in `{2k < maxTriDeg}` for `n ≥ 2` (first conjunct holds deterministically by `sdpE_u_le`); `maxTriDeg_tail` + `IsBigO.of_bound`.
   Mind the frozen statement's exact quantifiers (`p ≥ 0`, the `=O[atTop]` form, `MatedVertex (prefixList ω n) 0 n`, `ENNReal.ofReal (c * log n)`). Seal probe in
   `P/.lake/probes/M7F/Seal.lean` (fresh name, `exact DirectedUST.Internal.prop_7_1 p hp`).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Anchors.Prop_7_1`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Internal.Anchors.Prop_7_1 DirectedUST.Internal.prop_7_1` (and every new public theorem); `tools/check.sh --quick`.

## Ownership and rules

You own the stub `P/DirectedUST/Internal/Anchors/Prop_7_1.lean` and new files under `P/DirectedUST/Internal/Prop71/` (≤ 1500 lines each). The provider must not import any
`DRAFT_SORRY` anchor or another provider. Another agent is concurrently designing Lemma 2.19 (no code). Hard rules: `P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in
`P/.lake/probes/M7F/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit any other existing file; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, the manifest. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; the provider's statement (verbatim) and seal probe output; for each graph node of the closure of `prop:7.1`, the Lean declaration (one line each); deviations;
build/axiom/gate outputs.
