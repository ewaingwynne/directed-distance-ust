# Brief S4D: §4 packet CUT — stage times, stage distances, the σ-algebras `Fsig`, excursion additivity, the Hewitt–Savage triviality, and `Em`

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-6, AUTO-16, AUTO-21), the source `P/source/paper.txt` §4 (the proof
of Prop 4.4: (4.12) `H_ℓ`, (4.17)–(4.27), the permutation argument; formulas in `P/source/arxiv-2609.22514v1/*.tex`), `P/review/source-audit/S3.md` (S3-P5: the Lean-friendly permutation
argument), and the design `P/review/plans/SEC45-design.md` §2.4 steps 1, 2, 7 (`tauE`, `kIdx`, `stageTime`, `stageDist`, `Fsig`, `Hset`; `Fsig_le`, `Fsig_antitone`, `Fsig_trivial`,
`Em_meas`, `Em_tendsto`, `k_m ↑ ∞`; the excursion additivity (4.26), checked on 1 224 walks), §4 row CUT, Appendix B (probe S2 statements, verbatim). Landed (read-only; import):
`P/DirectedUST/Internal/Section3/Lemma34.lean` (`srmTime`, `exc`, `iIndepFun_exc`, `identDistrib_exc`, `ae_flatten_exc`, `ae_srmTime_ne_top`), `P/DirectedUST/Infrastructure/Walk/{IIDShift,
StrongMarkov,StoppedMeasurable}.lean`, `P/DirectedUST/Internal/Thm15/*.lean` (`busemannFn`, `sdp_diff_at_cut`, `lemma_3_2`, `busemannFn_eq_stage`, `sdp_stage_eq`),
`P/DirectedUST/Internal/Section4/*.lean` (`incr`, `GoodWalk`, `ae_good_shift`, `busemannFn_eq_cut`, `cutBase`, shift identities), `P/DirectedUST/Infrastructure/Mullin/Infinite/*.lean`,
DLQG1 `IIDHewittSavage` (`iid_sequence_hs_zero_one`; check its module and closure size against `P/review/M0-dlqg1-api.md` §H; it is in the built UNION-B set per the survey). Do not spawn
subagents.

Off-frontier reason (recorded in STATUS.md): §4 infrastructure below the draft anchors `thm_1_7_1`, `thm_1_7_2`.

## Goal (bounded, ≈2.2k lines)

New files `P/DirectedUST/Internal/Section4/{Stages,Additivity,Tail}.lean` (namespace `DirectedUST.Internal`): the definitions of design §2.4 (Appendix B shapes); `Fsig_le`;
**`Fsig_antitone`** (step 1: `Z|[T_{k_{m+1}},∞)` is a function of `Z|[T_{k_m},∞)`, and the excursion additivity (4.26) `SDP(u_0,u_{T_j}) = Σ_{i≤j} SDP(u_{T_{i−1}},u_{T_i})` with the `i`-th term a
function of `exc i`); **`Fsig_trivial`** (step 2: Hewitt–Savage for the i.i.d. excursions via the permutation-invariant `A*` and `ae_flatten_exc`); `Em_meas`, `Em_tendsto` (`k_m ↑ ∞`,
`L(T_{k_m}), R(T_{k_m}) → −∞` a.s.). Check the additivity and the antitonicity claim by `#eval` / `tools/ref/busemann.py` first.

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Internal/Section4/` (`Stages`, `Additivity`, `Tail` + splits; ≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Geodesic/Lens*.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed;
never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/S4D/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe
directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what L45 and P44 can now consume.
