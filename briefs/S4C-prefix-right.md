# Brief S4C: §4 packet SR part 2 — the right prefix identity PM-R (`busemannFn_prefix_right`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-21), the source `P/source/paper.txt` §4 (the decomposition at
`η_k`, Lemma 4.3 and its use in the proof of Thm 1.7 (1)), and the design `P/review/plans/SEC45-design.md` §2.2 (consequences at `c = η_k`: no crossing black darts; old and new quivers share
exactly the red arc), §2.3 **PM-R** (`busemannFn_prefix_right k`: for `j ≤ k` the increment is `Ψ (prefix_{η_k}) (D'_{-i})_{i≥0} j`; route via the chain lemma: every simple path from a lower
vertex of `m_{0,T}` to `u_T` is "old darts then new darts", the hand-over vertex is a merged red-arc vertex `z`, `d_new(z, u_T) − d_new(x'_0, u_T) = B'(−q)`, so
`d_ω(v,u_T) = min_z [d_old(v,z) + d'(z,u_T)]`; **negative findings**: the right shift does not preserve distances from the left red-arc vertices, and a boundary-dart model is false — go
through the chain lemma), Appendix B (verbatim statement of `busemannFn_prefix_right`), and the plan from the previous worker (below). Landed (read-only; import):
`P/DirectedUST/Internal/Section4/{ShiftLeft,PrefixLeft,ShiftRight}.lean` (**follow `PrefixLeft.lean`'s structure**: `prefix_left_det`, `exit_formula`, `prefixValue`, `exists_stage`,
`old_value_eq`, `Ψ` by choice; and `ShiftRight.lean`'s `path_down_win`, `sdp_uVtx_drop_apex`, `sdp_shift_right`, `busemannFn_shift_right_det`), `P/DirectedUST/Infrastructure/Mullin/
Orientation/{IncreasingGeneral,IncreasingDict,IncreasingPath,Increasing,TimePairs,Window}.lean` (`lemma_2_13`, `lemma_2_13_start_le`, `lemma_2_13_cut`, `TimePath`, `IsStartTime`,
`RecordLowR`, `FutMin`), `P/DirectedUST/Infrastructure/Mullin/Infinite/{TimeModel,DartSplit}.lean` (`NewClosed`, `sdp_uVtx_drop`, `sdp_take_le`), `P/DirectedUST/Internal/Thm15/*.lean`.
Python oracle `P/tools/ref/busemann.py` (the design's evidence: PM-R 3 239 + 2 949 samples, 269 repeated keys, 0 conflicts). Do not spawn subagents.

## Plan from the previous worker (S4B handoff)

1. **Min formula.** For an old start `u_t` with `t ≤ n` (`n = η_k`), `d(u_t, u_{n+T'}) = min over FutMin times s' ≤ n of [d_{xs.take n}(u_t, u_{s'}) + d'(x'_{-q}, u'_{T'})]`, `q = L(n) − L(s')`.
2. **≤** from `sdp_take_le`, `sdp_triangle` and the first half of `sdp_uVtx_drop`; **≥** from the `TimePath` data `(A, B)` of a shortest path: take `m` = the last index with `B m ≤ n`; no dart
   crosses `n` because `R(n)` is a strict running minimum; bound old and new parts dart by dart via `sdp_triangle` (no path surgery).
3. **Determinism** lemma (`old_value_eq`-style) and `Ψ` by choice with `prefixValue`/`exists_stage`-type bookkeeping; new left-hit-time stage bookkeeping; case split for `x_j`, `j ≤ k`
   (old right vertex / old left vertex / new left vertex); window transfer from cut-time starts (`sdp_uVtx_drop_apex` handles `RecordLowR` starts; generalize to `IsStartTime`).

## Goal (bounded, ≈1k lines)

`P/DirectedUST/Internal/Section4/PrefixRight.lean` (+ split): `busemannFn_prefix_right` with the Appendix B statement verbatim (strengthen if needed, never weaken; if false, give a
counterexample and the corrected form). Check the min formula against `tools/ref/busemann.py` before proving it.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Section4.PrefixRight`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every
public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Internal/Section4/` (`PrefixRight*.lean`; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Geodesic/Lens*.lean`;
do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider).
**Draft exclusively in `P/.lake/probes/S4C/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs.
