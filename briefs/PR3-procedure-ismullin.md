# Brief PR3: combinatorial core, procedure packet P3 of the design (`ofWalk xs` is an intrinsic Mullin map; size)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (R1, AUTO-3, AUTO-17),
the source `P/source/paper.txt` §2.1–2.2 (Def 2.1, Def 2.4, Def 2.5; formulas in `P/source/arxiv-2609.22514v1/*.tex`), the design
`P/review/plans/COMB-design.md` §1.2 (dictionary, locality), §2.4 (orbit-count deltas `Δ(V,E,F)` per step: `(+1,+1,0)`, `(0,0,0)`,
`(+1,+1,0)/(0,0,0)`, `(0,0,0)/(0,+1,+1)` — verify these against the actual surgery lemmas), §3 E, §5 row P3, and the frozen
`P/DirectedUST/Frozen/MullinMap/MData_IsMullin.lean` (the 14 conjuncts of `MData.IsMullin`; the target). Landed infrastructure (read-only;
import): `P/DirectedUST/Infrastructure/Mullin/Procedure/*.lean` — `WF`, `ofWalk_wf`, lookup specs, `lemma_2_3`, and the PR2 surgery lemmas
`pushL_toData`, `pushR_toData`, `popL_toData`, `popR_toData`, `step_cases`, `ofWalk_step_hyps`, `ofWalk_single_*`, `ofWalk_baSeg`, `AppendOnly`
(read the PR2 handoff summary in `P/STATUS.md` and the file headers: the `sig` change is stated by its effect, "the old preimage of `c2` is
redirected to the new dart"; at-most-one-changed follows from injectivity) — and `P/DirectedUST/Infrastructure/Mullin/Generic/*.lean`
(`Orbit`, `OrbCount` with the delta lemmas `orbCount_fresh_fixed`, `orbCount_insert_after`, `orbCount_fresh_pair`, `orbCount_swap_split/merge`,
`orbCount_pair_fixed`, engine `orbCount_of_equiv`; `Tree`/`TreeGraph` (`treeReach_iff`), `Laws` (`Closed`), `ContourCycle`). Python oracle
`P/tools/ref/mullin.py`. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): procedure layer of the combinatorial core, below the draft anchor `prop_2_7` (graph nodes
`prop:2.7#image-is-mullin`, `claim:mullin-map-wellposed`, `claim:mullin-prop-1..3`, `claim:mullin-no-loops`).

## Goal (bounded; land in order)

New files under `P/DirectedUST/Infrastructure/Mullin/Procedure/` (e.g. `Euler.lean`, `Faces.lean`, `IsMullin*.lean`; namespace `DirectedUST.Mullin`):
1. **Rotation laws by induction** over the steps: `dom` nodup, closed under `alp`, `sig`, `sigInv`, `alp` an involution, `sig`/`sigInv` inverse
   (conjuncts 1–2).
2. **Counts** (conjuncts 3, 5): `orbCount sig` (vertices), full-edge count, `orbCount phi` (faces) per step via the delta lemmas; `χ = 2`;
   `#tree edges + 1 = V`. Tree conjuncts 4, 6 (`treeReach` via `treeReach_iff`).
3. **Boundary conjuncts** (7–12): `c1, c2 ∈ dom`, `c2 ∈ orbit phi c1`, `ba` darts are tree darts (`ofWalk_baSeg`), `ba` is a simple path
   (AUTO-3; vertices distinct, from `bdry_vert_nodup` of `WF`), `vidx ≤ |ba|` (`ofWalk_vidx`, `lemma_2_3`).
4. **Half edges** (conjuncts 13–14): every half edge lies in `restSeg` (the external face from `c2` to `c1`), `ebar` is none or a half edge. This
   needs the face-path invariant sketched in the PR2 handoff (`restSeg` interleaves half edges with reverse darts of the left stack; popR
   closes an inner face). Prove the `halves` dictionary `toData.halves = rst.map (fun q => inr (triOf (dartRev q)).birth)` here if it is the
   natural by-product (PR4 needs it for the encoding-walk labels); otherwise state the invariant you prove and say what PR4 still needs.
5. Assemble `ofWalk_isMullin (xs) (hxs : xs ≠ []) : (MullinTriangulation.ofWalk xs).toData.IsMullin` and `ofWalk_size :
   (ofWalk xs).toData.size = xs.length` (design Appendix A E, verbatim), and the `mullinMap`-level forms the anchor needs (read
   `P/DirectedUST/Frozen/Anchors/Prop_2_7.lean` and `P/DirectedUST/Frozen/MullinMap/MullinMap.lean` for how `mullinMap xs` wraps `ofWalk`,
   including the empty walk).

Check every invariant on small walks (`#eval` in a probe, or the oracle) before proving it.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Procedure.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building
(~13 GB free).

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Procedure/` (≤ 1500 lines each). Hard rules: `P/briefs/_hard_rules.md`, verbatim
(importing frozen DEFINITION files is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in
`P/.lake/probes/PR3/` and copy a file into `DirectedUST/` only once it compiles with no `sorry`** (keep unfinished files in the probe directory).
Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`,
`P/DirectedUST/Infrastructure/Mullin/Generic/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest — this is
a designated Fable fallback packet.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what PR4 (contour prefix, `ofWalk_encodingWalk`) can now consume.
