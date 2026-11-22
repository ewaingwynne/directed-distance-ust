# Brief S4B: TP6b (Lemma 2.13 for purple starts and general ends: dictionaries only) and SR (right shift identities SI-R, PM-R)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-4, AUTO-19, AUTO-21), the source `P/source/paper.txt` §2.5 (Lemma 2.13,
cases (2.16)/(2.17)) and §4 (the decomposition at `η_k`; Lemmas 4.2, 4.3), the TP6a-F handoff in `P/STATUS.md` (what TP6b now needs: (i) `x ∈ toData.lowerRight` ⇒ `tailM x = uAt xs c` for
some `c` with `RecordLowR xs c` — numerically all purple-not-yellow lower vertices are `u_c` for an unmatched `n2` step `c` —, then `lemma_2_13_of_startTime` with `Or.inr h.isPurpleTime`;
(ii) `b.val ∈ upperVertices → TimeTarget xs b.val`: red-arc vertices give the first disjunct, `upperRight` tails give `IsOpenAt` — not yet evaluated), and the design
`P/review/plans/SEC45-design.md` §2.2 (consequences at `c = η_k`), §2.3 (SI-R `busemannFn_shift_right`, PM-R `busemannFn_prefix_right`, the negative findings — PM-R must go through the
chain lemma, not a boundary-dart model), §4 row SR, Appendix B (verbatim statements). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Orientation/{Increasing,IncreasingPath,
IncreasingCut}.lean` (`lemma_2_13_of_startTime`, `lemma_2_13_open_of_startTime`, `lemma_2_13_cut_of_startTime`, `IsStartTime`, `RecordLowR`, `TimeTarget`, `IsOpenAt`, `uAt`) and the rest
of `Orientation/` (`no_cw_cycle`, `isCW_of_left_face_ext`, `window_tpairSet`), `P/DirectedUST/Infrastructure/Mullin/Infinite/{TimeModel,DartSplit,…}.lean` (`NewClosed`, `sdp_uVtx_drop`,
`sdp_uVtx_of_eq_drop`, `sdp_shift_prefix`), `P/DirectedUST/Internal/Section4/{ShiftLeft,PrefixLeft}.lean` (the left counterparts: follow their pattern; `incr`, `GoodWalk`,
`ae_good_shift`, `busemannFn_eq_cut`, `cutBase`), `P/DirectedUST/Internal/Thm15/*.lean`, frozen `P/DirectedUST/Frozen/Geodesic/*` (`lowerVertices`, `upperVertices`). Python oracle
`P/tools/ref/busemann.py`. Do not spawn subagents.

## Goal (bounded; land in order)

1. **TP6b** (`P/DirectedUST/Infrastructure/Mullin/Orientation/IncreasingGeneral.lean`): the two dictionaries (i), (ii) above (evaluate (ii) on all walks of length ≤ 7 first), and
   `lemma_2_13` in the general form of TOPO-design Appendix B (any start in the frozen `lowerVertices`, any end in `upperVertices`) and its cut-time form for purple starts (what Lemma 3.11
   and SR need for `k > 0`; for `x_k`, `k > 0`, the start time is the `hitTimeR` time — a discrete intermediate-value step turns "first hit" into a strict record low of `R`).
2. **SR** (`P/DirectedUST/Internal/Section4/{ShiftRight,PrefixRight}.lean`): `NewClosed`-type window transfer at `c = η_k`, SI-R `busemannFn_shift_right` and PM-R
   `busemannFn_prefix_right` (Appendix B statements), via `no_cw_cycle` + Lemma 2.13 as in design §2.3. Check each new claim against `tools/ref/busemann.py` before proving it.

Statements of the designs are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). If SR stalls, land TP6b and the
sorry-free intermediates and report the exact obstruction.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only (`Orientation/IncreasingGeneral.lean`, `Internal/Section4/{ShiftRight,PrefixRight}.lean`, + splits; ≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Geodesic/` and `P/DirectedUST/Internal/Lemma219/`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files
and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/S4B/`; copy a file into `DirectedUST/` only once it compiles
with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is
sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what CUT, L51 and T17 can now consume.
