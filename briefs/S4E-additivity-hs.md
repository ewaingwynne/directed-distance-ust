# Brief S4E: §4 packet CUT part 2 — critical-time window transfer, excursion additivity, `Fsig_antitone` (after the AUTO-23 junk fix), `Fsig_trivial` (Hewitt–Savage)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-16, AUTO-21, **AUTO-23**), the source `P/source/paper.txt` §4 (proof of
Prop 4.4, (4.17)–(4.27), the permutation argument), `P/review/source-audit/S3.md` (S3-P5), the design `P/review/plans/SEC45-design.md` §2.4 steps 1–2, and the S4D handoff in `P/STATUS.md`
(the `Fsig_antitone` counterexample; the excursion-additivity obstruction: `sdp_uVtx_drop`/`sdp_shift_prefix` need `NewClosed xs a`, which fails at weak simultaneous running minimum times,
e.g. `xs = e1 n1 …`, `a = 2`, `u_2 = u_0`; `sdp_uVtx_drop_apex` needs `RecordLowR`; what is needed is a critical-time transfer: a geodesic from `u_a` cannot use old darts without revisiting
`u_a`, via `arrow_leave`, `arrow_enter`, `lemma_2_13_start_le` from the record-low time `p ≤ a` with `u_p = u_a`; estimate 400–600 lines). Landed (read-only unless stated; import):
`P/DirectedUST/Internal/Section4/Stages.lean` (**you own it for the AUTO-23 fix**: redefine `kIdx` and/or `Fsig` on `{τ_{m+1} = ⊤}` so the junk case is consistent; keep every proved lemma
there proved), `.../Section4/{ShiftLeft,PrefixLeft,ShiftRight,PrefixRight*}.lean`, `P/DirectedUST/Internal/Section3/Lemma34.lean` (`exc`, `iIndepFun_exc`, `identDistrib_exc`,
`ae_flatten_exc`, `measurable_exc`), `P/DirectedUST/Internal/Thm15/*.lean` (`sdp_diff_at_cut`, `arrow_leave`, `arrow_enter`, `lemma_3_2`), `P/DirectedUST/Infrastructure/Mullin/{Infinite,
Orientation}/*.lean` (`NewClosed`, `sdp_uVtx_drop`, `lemma_2_13_start_le`, `lemma_2_13_cut`), DLQG1 `DirectedDistances.Probability.iid_sequence_hs_zero_one`
(`DirectedDistances/Probability/IIDHewittSavage.lean`). Python check script for additivity: the S4D worker's (re-create it; `tools/ref/busemann.py`). Do not spawn subagents.

## Goal (bounded, ≈2k lines; land in order)

1. **AUTO-23 fix** in `Stages.lean` (re-check `Fsig_le`, `Em_meas`, `Em_tendsto` still build).
2. **Critical-time window transfer** (`P/DirectedUST/Internal/Section4/CutTransfer.lean`): for a (weak) simultaneous running minimum time `a`, `d_∞(u_a, u_{a+b'})` = the finite distance in the map of
   `prefixList (shiftN a ω) b'`.
3. **Excursion additivity (4.26)** (`.../Section4/Additivity.lean`): `SDP(u_0, u_{T_j}) = Σ_{i ≤ j} SDP(u_{T_{i−1}}, u_{T_i})` with the `i`-th term a measurable function of `exc i`.
4. **`Fsig_antitone`** (`.../Section4/Tail.lean`) and **`Fsig_trivial`** (permutation invariance of `k_m`, `τ_m`, the shifted walk, the position and `stageDist` under permutations of the first
   `k ≤ k_m` excursions; the invariant `A*`; `ae_flatten_exc`; then `iid_sequence_hs_zero_one`).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

You own `P/DirectedUST/Internal/Section4/Stages.lean` (edit allowed for the AUTO-23 fix only) and new files `.../Section4/{CutTransfer,Additivity,Tail}.lean` (+ splits; ≤ 1500 lines each). Another
worker is concurrently writing `P/DirectedUST/Internal/Lemma219/{Flood,Sets}.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED
anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/S4E/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.**
Delete the probe directory at the end. Do not edit other existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the
exact obstruction.

## Handoff

Files; the AUTO-23 redefinition; main statements (verbatim); deviations; build/axiom/gate outputs; what L45 and P44 can now consume.
