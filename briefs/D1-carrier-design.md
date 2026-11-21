# Brief D1: carrier design spike for the Mullin procedure, Mullin maps and their orientations

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read
`P/CLAUDE.md`, `P/PLAN.md` (all), `P/ERRATA.md` (rulings R0–R3, especially **R1**) and
`P/review/M0-dlqg1-api.md` §A first. Do not spawn subagents.

## Goal

Decide, with evidence, how the paper's combinatorial objects are represented in Lean, before any
declaration is frozen. Deliver a design document `P/review/plans/carriers.md` that an independent
auditor and the orchestrator can check against the source, with Lean sketches that you have
**elaborated** in transient probes (Lean v4.36.0-rc2, Mathlib 9d581dff, module system).

## Source

`P/source/paper.txt` (locators `paper.txt:Lx-Ly`), TeX `P/source/arxiv-2609.22514v1/prelim.tex`,
`Cut_vertex.tex`, `Increments.tex`, `Universality.tex` (authoritative for formulas), and the PDF
figures (Read with `pages`: Figures 5–15 on pp. 16–39 are very helpful). Read §2 completely
(L720-1975), §3 (L1962-2273), and the parts of §4 (L2374-2640, Def 4.1, Lemmas 4.2–4.3), §5 (Lemma 5.1,
L3155-3258) and §7.1–7.2 (L4187-4440, the discrete mated map and (7.4)-(7.6)) that use the carriers.

## Constraints (fixed; do not relitigate)

- **R1:** the FUIST map is the FUI Mullin map of a one-sided simple random walk with its half edges
  deleted (§2.7); the directed UST map with n edges is the Mullin construction of a uniform quadrant
  excursion of length 2n (Thm 2.2). Mullin triangulations (Def 2.1) and Mullin maps (Def 2.4) are
  built **literally** from the walk as planar combinatorial objects. Prop 2.7 becomes: the
  construction is injective and its contour exploration recovers the walk (f3 ∘ f2 ∘ f1 = id).
  Abstract ST maps and surjectivity onto them are not formalized.
- A definition must mean the source object on its whole carrier: no fallback/default branches with
  invented behavior, no "reconstruction formula" whose equivalence to the source is left for later.
  The time-pair description of directed edges (L1305-1349), the walk-minimum descriptions
  (Lemmas 2.3, 2.8, 2.20; (3.1); (7.4)-(7.6)) and the contour-exploration order must be **lemmas**
  about the literal construction, not definitions.
- Directed distances must reuse DLQG1's `DirectedDistances.sdp : {V} → [Quiver V] → V → V → ℕ∞`
  (`DirectedPath/Distance.lean`) by giving the directed map a `Quiver` structure (arrows = directed
  edges of the orientation; doubly oriented edges give two arrows; half edges give none).

## Questions the design must answer

1. **Finite Mullin triangulation t_n (Def 2.1).** A concrete data structure produced by a recursive
   function of the walk's step list: vertices (colors, creation times), edges (colors, endpoints,
   creation time), triangles Δ_j (j = 1..n), the six boundary arcs, the active edge λ_j, and u_j, v_j.
   How is the planar structure carried (face list / rotation system / combinatorial map (σ, α, φ)),
   so that "triangulation", "external face", "corner", "boundary arc", "lies to the left/right",
   "the triangle incident to and on the right of e" are definable? Show how Properties (1)–(3)
   (L895-940) and Lemma 2.3 would be proved (induction on the procedure).
2. **Mullin map m_n (Def 2.4, Def 2.5 data).** Red vertices, red(+yellow) edges, black edges, black
   half edges, T, corners C¹, C², marked vertex v, marked half edge e, size s(m) (Def 2.5), the four
   boundary pieces ∂_L, ∂^L, ∂_R, ∂^R (L1066-1077), V(m), V̄(m) (L1278-1300).
3. **Contour exploration and orientation (L1053-1065, Def 2.9).** Give a literal combinatorial
   definition of the contour exploration η_n on the Mullin map (tour of T from C¹ to C², keeping T on
   the left; visits/crossings), then the orientation E_m by Def 2.9. Sketch the proofs that (a) the
   j-th visit/crossing of η_n corresponds to step j of the walk (Def 2.6, Prop 2.7), (b) every directed
   edge has a time pair (a, b) and points from u_a to u_b (L1305-1349), (c) Lemma 2.10.
4. **Planar topology without the Jordan curve theorem.** The paper proves Lemmas 2.11, 2.12, 2.13,
   2.16, 3.2, 3.11, 4.2 with Jordan-curve arguments in ℂ. For each, propose a proof route on your
   carrier (e.g. induction over the procedure, the boundary stacks, the time-pair inequalities
   (2.14), the walk conditions (3.1)), and say which other results it needs. Flag any lemma whose
   statement itself refers to planar notions (clockwise simple cycle, "left set", "bounded connected
   components of ℂ \ I") and propose a faithful combinatorial definition.
5. **Geodesics (Defs 2.14, 2.15, 3.7).** Faithful definitions of "leftmost directed geodesic" (the
   clockwise boundary arc of the union of all geodesics) and of the directed left/right geodesic maps
   cut by P, on your carrier. Propose an equivalent "greedy leftmost" characterization as a lemma if
   that is how proofs will use it.
6. **Lemma 2.19 under R1 (most important).** The paper's proof needs that the left and right geodesic
   maps are again Mullin maps (Lemma 2.16, using the *intrinsic* Def 2.5) and then uses the Mullin
   bijection (Prop 2.7) to convert maps into walks with weight 4^{-size}, and a gluing inverse Φ⁻¹.
   Without surjectivity onto intrinsic Mullin maps, how does the formalization obtain Φ and its
   inverse? Analyze concretely: (a) a walk-level description of the cut (which steps of the encoding
   walk of m(ℓ, r) build m^L and m^R, and in which order), with Φ and Φ⁻¹ as operations on walks; or
   (b) an intrinsic Mullin-map theory (Def 2.5 on combinatorial maps) with f2 ∘ f1 ∘ f3 = id proved for
   all intrinsic Mullin maps; or (c) another route. Estimate sizes and risks; recommend one. If the
   recommendation needs surjectivity onto intrinsic Mullin maps, say so explicitly (that is a
   question for the orchestrator, because R1 excluded it only for abstract ST maps).
7. **Infinite maps (§2.7).** t_{0,∞}, m_{0,∞} as increasing unions for a walk `ℕ → ℤ × ℤ`, with the
   recoloring; t_{a,b}, m_{a,b}, m_{a,∞} for shifted walks and how they sit inside m_{0,∞}; vertices
   x_k (k ∈ ℤ), y_k, the left/right boundary arcs, the FUIST map = m_{0,∞} minus half edges; time pairs
   on m_{0,∞}; Lemma 2.21. How is "infinite planar map with boundary" carried? Which statements need
   the a.s. condition (2.27) (liminf L = liminf R = −∞), and how is that handled in definitions
   (definitions must be total, statements carry the a.s.)?
8. **Discrete mated map t*_{0,n} (§7.1)** and its walk description (7.6) — as a definition or a lemma?
9. **Size and file plan.** Module layout under `DirectedUST/Infrastructure/Mullin/…`, rough line counts
   per component, and which pieces can be written in parallel by separate workers.

## Method

- Elaborate every Lean sketch you put in the document in a transient module probe under
  `P/.lake/probes/D1/` (`lake env lean P/.lake/probes/D1/X.lean`); show the elaborated signatures. Use
  `#eval` on small walks (e.g. the walk of Figure 6, increments listed in paper.txt around L1083-1110,
  and the three walks of Figure 9) to check that your construction reproduces the paper's figures
  (vertex/edge counts, boundary arc lengths per Lemma 2.3/2.8, orientation of a few edges). Delete the
  probe directory at the end; the document keeps the code.
- Prefer computable definitions (lists/finsets over ℕ indices) where possible, so `#eval` and
  `decide` work on small cases; but correctness and provability beat computability.
- Be explicit about every place where your design departs from the literal text, and why.

## Output

`P/review/plans/carriers.md`: (1) summary and recommendation; (2) per question above, the design with
Lean sketches (elaborated), source locators, and proof-route notes; (3) the Lemma 2.19 analysis with a
recommendation; (4) the list of definitions that would become frozen anchors, with proposed names;
(5) risks, open questions for the orchestrator, size estimates.

## Ownership and rules

Create only `P/review/plans/carriers.md` and transient files in `P/.lake/probes/D1/`. Hard rules:
`P/briefs/_hard_rules.md` (verbatim; in particular nothing under `P/DirectedUST/`, no `sorry` in any
tracked file — probes are untracked and deleted).

## Handoff

Path of the document; a 15-line summary (recommended carrier, Lemma 2.19 route, biggest risks, size);
the probe commands you ran and their results; open questions.
