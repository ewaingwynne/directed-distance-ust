# Brief M7B: §7 packet MT3 — adequacy of the frozen discrete mated map ((7.4)–(7.6): it is the open meandric system of the walk)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-20), the source
`P/source/paper.txt` §7.1 ((7.4)–(7.6), the FUI discrete mated map; formulas in `P/source/arxiv-2609.22514v1/Universality.tex`), the carrier design
`P/review/plans/carriers.md` Q8, and the design `P/review/plans/SEC7-design.md` §1 (frozen objects and evaluations: `dualEdge` pairs of `ofWalk xs` = the literal
(7.6) multiset for all walks n ≤ 7), §2.1 (**the adequacy lemma**: `matedVertex_nonempty_hom_iff`, `matedEquivOpen`, `sdpE_matedVertex_eq_open`, verbatim, and the
proof route: induction on `xs`, append-only, pushes add the green pair `(n, n+1)`, a pop adds it and the pair `(i, n+1)` with `i` the birth of the triangle owning
the reverse of the popped dart; the new stack/time invariant on `lst`/`rst`), §5 row MT3, §6 risk 3. Frozen (read-only; import):
`P/DirectedUST/Frozen/MatedMeandric/*.lean` (`MatedVertex`, its quiver, `IsMeandricArc`, `OpenMeandricVertex`), `P/DirectedUST/Frozen/Triangulation/*.lean`
(`dualEdge`, `triOf`, `dartRev`, …). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Procedure/*.lean` (`WF`, `ofWalk_wf`, `step_cases`, surgery
lemmas, `ofWalk_lst_inv`, `ofWalk_rst_inv`, `lemma_2_3`, `ofWalk_baSeg`, `ofWalk_halves`), `P/DirectedUST/Infrastructure/Mated/{Stretch,Window,LevelSet}.lean`
(`coordL`, `coordR`, `openEquiv`, window lemmas, `isMeandricArc_of_levelSet`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): §7 critical-path infrastructure below the draft anchors `prop_7_1`, `prop_7_2`.

## Goal (bounded, ≈1.5–2.5k lines)

New file(s) `P/DirectedUST/Infrastructure/Mated/Adequacy*.lean` (namespace `DirectedUST.Mated`, or `DirectedUST.Mullin` for the procedure-side invariant):
1. The stack/time invariant: `lst = reds ++ yellows` and `reds.map (fun d => birth of triOf (dartRev d))` is exactly the stack of unmatched `+1` steps of `L`
   (times `i` with `L(i−1) < L(k)` for all later `k ≤ n`); the same for `rst`/`R` (design §2.1). Check it by `#eval` on all walks of length ≤ 6 before proving.
2. The `dualEdge` step lemma (pushes: green pair `(n, n+1)`; pops: green pair plus `(i, n+1)`), hence (7.4), (7.5), (7.6) for `ofWalk xs`.
3. `matedVertex_nonempty_hom_iff`, `matedEquivOpen` (mind the `0 < val` subtlety the design notes), `sdpE_matedVertex_eq_open` — verbatim statements of §2.1.

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every
public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mated/` (≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Orientation/` and `P/DirectedUST/Internal/Thm17/`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim
(importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in
`P/.lake/probes/M7B/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files;
do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction — this is the
designated Fable fallback packet of §7.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what P72b and P71a/b can now consume.
