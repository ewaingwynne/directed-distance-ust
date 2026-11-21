# Brief LM1: provider of the frozen anchor `lemma_2_10` (orientation invariance; uniform law of the marks) — packets L1 + L2 of the design

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-1, AUTO-2, AUTO-17), the
source `P/source/paper.txt` §2.3 (Def 2.9, Lemma 2.10 and its proof; formulas in `P/source/arxiv-2609.22514v1/*.tex`), and the design
`P/review/plans/COMB-design.md` §4 (the Lemma 2.10 chain), §5 rows L1, L2, and Appendix A (from `def remark` ~line 406 to `lemma210_part2` ~line 460:
`remark`, `remark_isMullin`, `exists_unique_walk_with_marks`, `marks_in_range`, `lemma210_part1`, `uniformWalk_cond`, `class_ncard`, `lemma210_part2`,
verbatim, with the assembly proofs the probe already closed). Target: the frozen anchor (read-only) `P/DirectedUST/Frozen/Anchors/Lemma_2_10.lean`
(`theorem DirectedUST.lemma_2_10 (n : ℕ) : …`); the manifest entry `thm.lemma_2_10.v1` registers the implementation `DirectedUST.Internal.lemma_2_10`
in `DirectedUST.Internal.Anchors.Lemma_2_10` (a stub now). Build on (read-only; import): the **SEALED** anchor `DirectedUST.prop_2_7`
(`P/DirectedUST/Frozen/Anchors/Prop_2_7.lean`; importing a sealed anchor is allowed), `P/DirectedUST/Infrastructure/Mullin/Generic/Transport.lean`
(`orient_iso_invariant`, `arcLen_halfCount_unmarkedIso`, `eIdx_iso`, `mmap_vIdx_eIdx_iso`, `mmap_orient_unmarkedIso`, the `Transport` API), and the
rest of `P/DirectedUST/Infrastructure/Mullin/{Generic,Procedure}/*.lean` (e.g. `mullinMap_isMullin`). Frozen definitions: `uniformWalk`,
`MMap.UnmarkedIso`, `MMap.vIdx`, `MMap.eIdx`, `MMap.arcLen`, `MMap.halfCount`, `MData.orient`. Do not spawn subagents.

## Goal (bounded, ≈1.6k lines)

1. **L1** (`P/DirectedUST/Internal/Lemma210/Marks.lean`): `remark` (change the marks `vidx`, `ebar` of `m`), `remark_isMullin`, `marks_in_range`,
   `exists_unique_walk_with_marks` (existence via `remark` + Prop 2.7 conjunct 2; uniqueness via unmarked iso preserving `vidx`, the rank of
   `ebar` among `halves` ⇒ full `Iso` ⇒ equal encoding walks (conjunct 3) ⇒ equal walks (conjunct 1)).
2. **L2** (`.../Lemma210/Measure.lean`): `uniformWalk_cond` (`uniformWalk n` is uniform on a finite type: `μ[|A] B = |A ∩ B| / |A|`), `class_ncard`
   (the unmarked-iso class of `mullinMap w₀` is in bijection with the `(arcLen+1)(halfCount+1)` mark cells), `lemma210_part1`, `lemma210_part2`.
3. **Provider**: `DirectedUST.Internal.lemma_2_10` with the anchor's statement **verbatim** (same binder names and order), in the stub
   `P/DirectedUST/Internal/Anchors/Lemma_2_10.lean` (keep its module docstring). Seal probe in `P/.lake/probes/LM1/Seal.lean`: restate the anchor's
   statement under a fresh name, prove it by `exact DirectedUST.Internal.lemma_2_10 n`.

Statements of Appendix A are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Anchors.Lemma_2_10`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Internal.Anchors.Lemma_2_10 DirectedUST.Internal.lemma_2_10` (and every new public theorem);
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

You own `P/DirectedUST/Internal/Anchors/Lemma_2_10.lean` and new files under `P/DirectedUST/Internal/Lemma210/` (≤ 1500 lines each, namespace
`DirectedUST.Internal`). The provider must not import any `DRAFT_SORRY` anchor or another provider (the sealed `prop_2_7` anchor is fine). Another
worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Infinite/`; do not touch it. Hard rules: `P/briefs/_hard_rules.md`, verbatim.
**Draft exclusively in `P/.lake/probes/LM1/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at
the end. Do not edit any other existing file; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, the manifest. If the frozen statement
looks wrong, stop and report. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; the provider's statement (verbatim) and the seal probe output; for each graph node of the closure of `lem:2.10`, the Lean declaration;
deviations; build/axiom/gate outputs.
