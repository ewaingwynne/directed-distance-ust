# Brief S4A: §4 packets TM (time model and dart classification) and SL (left shift identities SI-L, PM-L; Lemma 5.1 cases n1, n2)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-8, AUTO-19, AUTO-21), the source `P/source/paper.txt` §4
(L2274-2760: the decompositions at `τ_k`, `η_k`; Lemmas 4.2, 4.3) and §5 (Lemma 5.1 and its proof; formulas in `P/source/arxiv-2609.22514v1/*.tex`), and the design
`P/review/plans/SEC45-design.md` §2.1 (reduction to the canonical `busemannFn`), §2.2 (the walk model: arrows ↔ `tpairSet`; the class criterion; consequences at `c = τ_k`, `η_k`, cut
times), §2.3 (SI-L `busemannFn_shift_left`, PM-L `busemannFn_prefix_left`; negative findings), §4 rows TM, SL, and Appendices (B: probe S2 statements; F: oracle evidence), verbatim
where given. Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Orientation/*.lean` (`tpairSet_eq`, `tpair_tail/head`, `window_tpairSet`, `lemma_2_21`, `Increasing*`),
`P/DirectedUST/Infrastructure/Mullin/Infinite/*.lean` (`arr_prefix_mono`, `arr_restrict_critical`, `nonempty_hom_iff`, `uVert`, `xVertex_*_eq`, `exists_admissible`),
`P/DirectedUST/Internal/Prop71/{Vertex,Level}.lean` (`uIdx`, `u_eq_level`, `level_eq_u` — importing these non-provider helpers is allowed, AUTO-21 (iii)),
`P/DirectedUST/Internal/Thm15/*.lean` (`busemannFn`, `isBusemann_busemannFn`, `sdp_stage_eq`, `busemannFn_eq_stage`, `sdp_diff_at_cut`, `arrow_leave`, `arrow_enter`),
`P/DirectedUST/Infrastructure/Walk/{IIDShift,StrongMarkov,StoppedMeasurable}.lean`, the **SEALED** anchors `thm_1_5`, `prop_3_5`. Python oracle `P/tools/ref/busemann.py`. Do not spawn
subagents.

Off-frontier reason (recorded in STATUS.md): §4 infrastructure below the draft anchors `thm_1_7_1`, `thm_1_7_2`, `thm_1_8` (topology-free left side, AUTO-21 (i)).

## Goal (bounded, ≈3.6k lines; land in order)

1. **TM** (`P/DirectedUST/Infrastructure/Mullin/Infinite/{TimeModel,DartSplit}.lean`, namespace `DirectedUST.Mullin`): the quiver of `FutureVertex ω` read through `tpairSet`; the class
   criterion; the dart classification at a time `c ∈ {τ_k, η_k, cut times}` (design §2.2 bullets); sub-quiver lemmas; `sdp` transfer for forward-closed sub-quivers.
2. **SL** (`P/DirectedUST/Internal/Section4/{ShiftLeft,PrefixLeft}.lean`, namespace `DirectedUST.Internal`): `ae_eq_busemannFn` (design §2.1, proved in probe S1), SI-L
   `busemannFn_shift_left`, PM-L `busemannFn_prefix_left` (with `Ψ` measurable), and Lemma 5.1 cases `n1`, `n2` if they follow (design §4 row SL); the strong-Markov plumbing at
   `hitTimeL`.

Check each new claim against `tools/ref/busemann.py` or by `#eval` before proving. Statements of the design are binding where given (strengthen if needed, never weaken; if one is false,
give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/Mullin/Infinite/{TimeModel,DartSplit}.lean` and `P/DirectedUST/Internal/Section4/` (≤ 1500 lines each). Another agent is concurrently
designing Lemma 2.19 (no code). Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor
or its provider). **Draft exclusively in `P/.lake/probes/S4A/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit
existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free (TM first) and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what CUT and SR can now consume.
