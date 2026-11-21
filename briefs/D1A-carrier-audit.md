# Brief D1-A: refute-first audit of the carrier design

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did
not write the design. Read `P/CLAUDE.md`, `P/PLAN.md` §§5–6, `P/ERRATA.md` (R1, AUTO-1),
`P/review/source-audit/S1.md` (conventions and findings), then the design under audit:
`P/review/plans/carriers.md` (including Appendix A, the elaborated Lean code). Do not spawn subagents.

## Goal

Try to refute the design before anything is frozen. A definition must mean the source object on its
whole carrier; any departure from the literal text must be justified and must not change what the
paper's statements say. Compilation is not fidelity.

## What to check

1. **Fidelity of each proposed definition** (carriers.md §5 table) against the source
   (`P/source/paper.txt` locators, TeX `P/source/arxiv-2609.22514v1/prelim.tex`, `Cut_vertex.tex`,
   `Increments.tex`, `Universality.tex`; PDF figures via Read with `pages`). In particular: the
   one-step recursion of Def 2.1 (all six cases (2.3)-(2.6)(i)/(ii), including j = 1 where the
   preceding/following edge is λ₀); colors and recoloring; the boundary stacks and the clockwise order of
   the six arcs; the face permutation and the claim that rotation = φ∘α; Def 2.4 (half edges, pairing,
   the marked vertex v̄ and half edge ē — compare with Def 2.4's text "the last blue triangle incident to
   ∂t when started from the active edge going clockwise"); the corner notion; the contour exploration
   (counterclockwise, T on the left, from C¹ to C², visits/crossings counts) and the fuel-based stop
   (departure 5); Def 2.9 read off contour positions; the time-pair definition; "clockwise" and "left
   set" via dual reachability (departure 6); the infinite union (departure 7) and the eventual rotation;
   the discrete mated map.
2. **Re-run the evidence.** Recreate Appendix A as a transient module probe in `P/.lake/probes/D1A/`
   (`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; cd P; lake env lean .lake/probes/D1A/X.lean`),
   confirm it elaborates, and re-run at least: f3∘f2∘f1 = id for all walks of length ≤ 7, Lemma 2.3, the
   Figure 6 / Figure 9 walks. Then **cross-check against the independent Python oracle**
   `P/tools/ref/mullin.py` (written by a different agent from the same source; read its docstring API;
   do not edit it): for all walks of length ≤ 7, compare vertex/edge/half-edge counts, the four boundary
   pieces, u_j, the orientation (as a set of (tail, head, time-pair) triples up to the natural
   relabeling), and V(m), V̄(m). Any disagreement is a finding; find out which side matches the paper.
3. **Proof routes** (carriers.md §3 Q4, §4): for Lemmas 2.11, 2.12, 2.13, 2.16, 3.2, 3.11, 4.2 and the
   route-(b) plan for Prop 2.7 surjectivity and Lemma 2.19 (peeling, cut, glue), say whether the route is
   sound, what is missing, and whether the size estimates are credible. Look for a hidden need for planar
   facts that the carrier cannot express.
4. **Statement-relevant choices**: is stating Lemma 2.19 on encoding walks faithful to "(M^L, E^L) and
   (M^R, E^R) are conditionally independent given |P|" (i.e., does each directed geodesic map determine,
   and is it determined by, the encoding walk of the corresponding Mullin map)? Are the a.s. hypotheses
   (2.27) placed correctly (definitions total, theorems carry the a.s.)?
5. **Anything the downstream sections need that the design does not provide** (skim §§3–4 and §7.1 of
   the paper for uses of the carriers: boundary cut vertices, m_{a,b} inside m_{0,∞}, E^cross_{τ_k},
   Def 4.1 infinite geodesic maps, Lemma 5.1's one-step relation between m_{0,∞} and m_{1,∞}).

## Output

`P/review/audits/D1A.md`: verdict (SOUND / SOUND-WITH-GAPS / UNSOUND) per design component; numbered
findings D1A-1, D1A-2, … each with severity (BLOCKER / MAJOR / MINOR), source locators, evidence, and a
concrete correction; the oracle cross-check table; a short list of corrections the orchestrator must
apply before freezing.

## Ownership and rules

Create only `P/review/audits/D1A.md` and transient files in `P/.lake/probes/D1A/` (delete them at the
end). Hard rules: `P/briefs/_hard_rules.md`, verbatim.

## Handoff

Path; verdicts; findings by severity (one line each); oracle cross-check summary; what you could not
check.
