# Brief C0: design spike for the combinatorial core — proof plan for `prop_2_7` (Prop 2.7) and `lemma_2_10` on the frozen carriers

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(R1, AUTO-1, AUTO-2, AUTO-3, AUTO-4), the M1 carrier design `P/review/plans/carriers.md` (§1, Q1–Q4, Q9, §5, §6 and Appendix A as
needed; it predates the freeze, so the frozen files are authoritative where they differ), the statement design
`P/review/plans/surface-statements.md` / `surface-rev2.md` for Prop 2.7 and Lemma 2.10, and the source `P/source/paper.txt` §2.1–2.3
(Def 2.1 procedure, properties (1)–(3), Lemma 2.3, Defs 2.4–2.6, Prop 2.7, Lemma 2.8, Def 2.9, Lemma 2.10; formulas in
`P/source/arxiv-2609.22514v1/*.tex`). Frozen anchors (read-only): `P/DirectedUST/Frozen/Anchors/{Prop_2_7,Lemma_2_10}.lean` and the
frozen definitions under `P/DirectedUST/Frozen/{Triangulation,MullinMap,Walk}/` (≈100 files: `MullinTriangulation.ofWalk`, its
`fuel`/`phi`/`faceId`/`floodFaces`/… helpers, `MData`, `MData.contour`, `MData.orbit`, `MData.IsMullin`, `MData.Iso`,
`MData.encodingWalk`, `MMap`, `mullinMap`, `MMap.IsMullin`, `MMap.Iso`, `MMap.encodingWalk`, `MMap.size`, `MData.orient`, …). The
published dependency graph `P/DEPGRAPH.md` (read-only) has the source plan: the closure of `prop:2.7` (24 nodes: `#image-is-mullin`,
`#f3f2f1`, `#surjectivity`, `#iso-invariance`, `#bijections`, `claim:mullin-prop-1..3`, `claim:mullin-no-loops`,
`claim:mullin-map-wellposed`, `claim:contour-visit-counts`, …) and of `lem:2.10`. Python oracles: `P/tools/ref/mullin.py`. Do not
spawn subagents.

Why now: `prop_2_7` is on the ready frontier and upstream of `lemma_2_10`, `lemma_2_18(_restricted)`, `lemma_2_19`, `prop_7_1` and
`thm_1_5`; the carrier design estimated ≈29k lines for M4 and 12–17k for M5 (intrinsic surjectivity, conjunct 2 of Prop 2.7). Before
any code, the plan must be pinned to the frozen definitions as they actually are.

## Goal

A design document `P/review/plans/COMB-design.md` fixing, before any code:

1. **Frozen-definition reconnaissance.** For each frozen definition in the closure: what it computes, its recursion/fuel structure
   (e.g. orbits or floods computed with a `fuel` bound), and the *adequacy lemma* each proof will need first (fuel is large enough,
   the orbit closes, the flood reaches everything). **Check by elaborated probes and by evaluation (`#eval`/`decide` on small walks
   in a probe, or the Python oracle) that every fuel bound is adequate for all inputs** — if a frozen definition is wrong on some
   input (fuel too small, an off-by-one, an unintended junk value), stop and report it precisely with a counterexample: that needs
   an author ruling and must be found now.
2. **Lemma chain for `prop_2_7`**, conjunct by conjunct: (1) `mullinMap xs` is intrinsic Mullin, size = length, `encodingWalk = xs`
   (the literal side: procedure invariants, `toM`, contour = the walk, `f3 ∘ f2 ∘ f1 = id`); (2) every intrinsic Mullin `m` is
   isomorphic to `mullinMap m.encodingWalk` and has the right size (surjectivity / peeling, AUTO-1 — the biggest piece); (3)
   isomorphism invariance of `encodingWalk`. For each: exact Lean statements of the key intermediate lemmas, elaborated in probes
   (`sorry` allowed in probes only), and which graph nodes they realize.
3. **Lemma chain for `lemma_2_10`** (orientation invariance under unmarked isomorphism; the uniform conditional law of the marks
   given the unmarked map), reusing (2)/(3).
4. **Packet plan**: packets of S (< 500), M (< 3000) lines, with dependencies, owned files (`P/DirectedUST/Infrastructure/Mullin/…`
   for source-independent facts about the procedure, `P/DirectedUST/Internal/Prop27/…` for the provider), what can run in parallel
   with two workers, risks, and the order to attack them (riskiest first: is conjunct (2) feasible on these carriers, and how large?).
   Compare with `carriers.md` Q9 and say what changed.

## Method

Elaborate every proposed statement in transient module probes under `P/.lake/probes/C0/`
(`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/C0/X.lean`; `sorry` only in these
untracked probes; delete the directory at the end). Check `df -h ~` before building anything.

## Ownership and rules

Create only `P/review/plans/COMB-design.md` and transient files in `P/.lake/probes/C0/`. Hard rules: `P/briefs/_hard_rules.md`,
verbatim. Do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/` (other workers are writing under
`P/DirectedUST/Infrastructure/LimitTheory/`).

## Handoff

Path; 15-line summary (frozen-definition findings — especially any defect —, lemma chain, packet plan with sizes, biggest risks);
open questions.
