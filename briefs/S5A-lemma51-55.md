# Brief S5A: §5 packets L51 (Lemma 5.1, cases e1 and e2, and the combined `lemma_5_1`) and L55 (`gpm_deep`, the probabilistic input of Lemma 5.5)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-21), `P/review/source-audit/S4.md` (S4-P3: use distances, not geodesics — loops when
`x¹_0 = x¹_1`), the source `P/source/paper.txt` §5 (Lemma 5.1 (5.3)–(5.6) and its proof, Lemma 5.5; formulas in `P/source/arxiv-2609.22514v1/Exponent.tex`), and the design `P/review/plans/SEC45-design.md` §2.7
items 1 and 4 (`lemma_5_1`: the four pathwise relations of `busemannFn ω` and `busemannFn (shiftN 1 ω)`; `n1` is SI-L/PM-L at `τ_1 = 1` and `n2` is `Q(ω) = Q(θ₁ω)` — both landed as `busemannFn_step_n1/n2`; `e1`/`e2`
are `Q(ω) = Q(θ₁ω) + e` with the extra dart `e = (0,1)` resp. `(1,b)`, and "geodesics from `x_{±1}` avoid `e`" is the chain lemma (`e` has the smallest `a`, so it can only be a first dart, and its tail is `x_0`);
`gpm_deep`: `∃ y ≤ −2, 0 < gpm y`, from `lemma_5_1` case `n1` iterated `k` times and `P[first k steps = n1] = 4^{−k}` via `prob_inter_shiftN`), §4 rows L51, L55, Appendix D (probe S4 statements of `lemma_5_1`,
`fpm`, `gpm`, `gpm_deep`, verbatim; re-checked on 2 637 random walks). Landed (read-only; import): `P/DirectedUST/Internal/Section4/*.lean` (`busemannFn_step_n1`, `busemannFn_step_n2`, `incr`, the shift
identities, `ae_eq_busemannFn`), `P/DirectedUST/Infrastructure/Mullin/Orientation/{IncreasingGeneral,IncreasingDict,IncreasingPath,Increasing,TimePairs}.lean` (`lemma_2_13`, `lemma_2_13_apex`,
`lemma_2_13_start_le`, `lemma_2_13_cut*`, the dictionary), `P/DirectedUST/Infrastructure/Mullin/Infinite/*.lean` (`sdp_uVtx_drop`, `NewClosed`), `P/DirectedUST/Internal/Section4/ShiftRight.lean`
(`sdp_uVtx_drop_apex`), `P/DirectedUST/Internal/Thm15/*.lean`, `P/DirectedUST/Infrastructure/Walk/*.lean`. Python oracle `P/tools/ref/busemann.py`. Do not spawn subagents.

## Goal (bounded, ≈2k lines)

New files `P/DirectedUST/Internal/Section5/{StepRelations,Deep}.lean` (namespace `DirectedUST.Internal`): Lemma 5.1 cases `e1`, `e2` (the extra dart; the chain-lemma argument that geodesics from `x_{±1}`
avoid it), the combined `lemma_5_1` (Appendix D statement, all four cases), the pmfs `fpm`, `gpm` of the two increments (as in Appendix D), and `gpm_deep`. Check each case against `tools/ref/busemann.py` first.

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`.
Check `df -h ~` before building (disk is tight: 13 GB).

## Ownership and rules

New files only under `P/DirectedUST/Internal/Section5/` (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Lemma219/{Sector,Sep}.lean`; do not touch them. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/S5A/`; copy a
file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition:
land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what L52, FM and T18 can now consume.
