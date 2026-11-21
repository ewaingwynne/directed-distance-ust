# Brief PR2: combinatorial core, procedure packet P2 of the design (the one-step surgery lemma for `toData`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (R1, AUTO-2, AUTO-17),
the source `P/source/paper.txt` §2.1–2.2 (Def 2.1, Def 2.4 the Mullin map of a triangulation; formulas in `P/source/arxiv-2609.22514v1/*.tex`),
and the design `P/review/plans/COMB-design.md` §1.1 (rows `nextFrom`, `toData` fields), §1.2 (**dictionary**, **locality of one step**,
**contour prefix**: the targets of this packet), §2.4 (the literal step lemma: per step type the new darts, the unique changed `sig`/`alp`
entry, the change of `c2`, `vidx`, `ebar`, and the orbit-count deltas `Δ(V,E,F)`), §5 rows P2–P4 and "order of attack" item 3 (spike the `e1`
and `n2`-pop cases first), §7 R3. Frozen definitions (read-only; import): `P/DirectedUST/Frozen/Triangulation/*.lean` (`toData`, `sig`,
`sigInv`, `alp`, `inT`, `startM`, `endM`, `ebar`, `mdarts`, `nextFrom`, …) and `P/DirectedUST/Frozen/MullinMap/MData*.lean`. Landed
infrastructure (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Procedure/{WF,PushWF,PopWF,Lookup,Stacks}.lean` (`WF`, `ofWalk_wf`,
`step_wf`, `nextFrom_of_stop1/2/3`, `WF.nextFrom_stop`, `WF.nextFrom_cases`, `WF.blue_tri_spec`, the `phi_*` lemmas,
`WF.pushL_maps`/`pushR_maps`/`popL_maps`/`popR_maps`, `lemma_2_3`) and `P/DirectedUST/Infrastructure/Mullin/Generic/{Orbit,OrbCount}.lean`
(the orbit-count delta lemmas `orbCount_fresh_fixed`, `orbCount_insert_after`, `orbCount_fresh_pair`, `orbCount_swap_*`, `orbCount_pair_fixed`,
and the engine `orbCount_of_equiv`). Python oracle `P/tools/ref/mullin.py`. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): procedure layer of the combinatorial core (design Layer C), below the draft anchor `prop_2_7`.

## Goal (bounded, ≈2.8k lines; spike first)

New files under `P/DirectedUST/Infrastructure/Mullin/Procedure/` (e.g. `Surgery*.lean`; namespace `DirectedUST.Mullin`). For
`m_j := (ofWalk (xs.take j)).toData` and the step `x = xs[j]`:
1. **Spike** the two extreme cases first — `e1` (new vertex) and `n2`-pop (pairing two half edges into a black edge) — to fix the exact form
   of the step lemma; then do the other four (`e2`; `n1` push yellow / pop red; `n2` push purple).
2. **Step lemma** (literal, no isomorphism): `dom_{j+1} = dom_j ++ new` with the new darts named explicitly; `sig_{j+1} = sig_j` except at the
   explicitly given old dart(s) (at most one, design §1.2); `alp_{j+1} = alp_j` except at most one old dart; `tree` unchanged on old darts;
   the new `c1`, `c2`, `vidx`, `ebar`. Use `WF` and the lookup specs to compute `nextFrom` at the affected corners.
3. **Dictionary** (left over from PR1): `toData.baSeg = lst.reverse.map Sum.inl`, `toData.halves = rst.map (fun q => inr (triOf (dartRev q)).birth)`
   (check the exact form against the frozen definitions and the oracle first).
4. If time permits: the orbit-count deltas per step (`Δ(V,E,F)` of §2.4) via the Generic delta lemmas — otherwise leave them to PR3 and say so.

Check each statement on small walks (`#eval` in a probe, or the oracle) before proving. If a frozen definition behaves differently from the
design's description, stop and report.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Procedure.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before
building (~13 GB free).

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Procedure/` (≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Generic/`; do not touch it. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION
files is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/PR2/`; copy into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free (at least the spiked cases) and report the exact
obstruction for the rest, with a size estimate — this is a designated Fable fallback packet.

## Handoff

Files; main statements (verbatim), in particular the exact form of the step lemma; deviations; build/axiom/gate outputs; what PR3 (IsMullin of
`ofWalk xs`, size) and PR4 (contour prefix, `encodingWalk = xs`) can now consume.
