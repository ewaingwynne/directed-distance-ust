# D1: carrier design for the Mullin procedure, Mullin maps and their orientations

Status: design spike (brief `briefs/D1-carrier-design.md`), nothing frozen. Written against R0-R3 of
`ERRATA.md` (R1 especially) and `review/M0-dlqg1-api.md` §A. Every Lean fragment quoted here is a
verbatim excerpt of **Appendix A**, which elaborates as one module (`lake env lean`, Lean v4.36.0-rc2,
Mathlib 9d581dff, module system, imports DLQG1 `DirectedDistances.DirectedPath.Distance`). The probes
that produced the evidence in §2 are deleted; the code that mattered is in Appendix A and the commands
and results are in Appendix B. All evidence is exhaustive **for walks of length at most 7 or 8** (up to
65 536 walks per length), plus the three figure walks that the paper prints. Nothing here is a proof.

Source locators are `paper.txt:Lx-Ly`; formulas were read from `prelim.tex`, `Cut_vertex.tex`,
`Increments.tex`, `Universality.tex`. Numbering below is the PDF numbering (TeX labels in brackets).

---------------------------------------------------------------------------------------------------

## 1. Summary and recommendation

**Recommended carrier.** Walks are `ℕ → Step` / `List Step` with `Step := {e1,e2,n1,n2}` for
`(1,0),(0,1),(-1,0),(0,-1)` (departure 1 below). The Mullin triangulation `t_n` is the output of a
recursive function `build : List Step → TS` over an **append-only dart structure**: vertices (colour,
creation time), edges (colour, tail, head, creation time; edge `k` owns darts `2k` and `2k+1`), the
triangles `Δ_j` as ordered dart triples (face permutation `φ` restricted to triangles), and the
boundary as two **stacks of darts** (left: yellow then red; right: blue then purple) plus the active
dart. The face permutation `φ` (triangle cycles plus the boundary cycle `λ_0, left stack, λ_j, right
stack`) is the planar structure; vertex rotation is `rotCW = φ ∘ α`. No embedding in ℂ.

The Mullin map `m_n` is built **literally from Def 2.4**: darts are the red/yellow darts of `t_n` plus
one half-edge dart `h_j` per blue/purple triangle (black half edge from its red vertex to the midpoint
of its blue/purple edge); two half-edge darts sharing the midpoint are paired by `α`. Its rotation `σ̂`
is computed from the rotation of `t_n` by skipping green darts and inserting `h_j` at the blue-triangle
corner. A **corner of the external face is a dart whose left face is the external face** (apex = tail);
`C¹`, `C²` are named by such darts. The **contour exploration** is the orbit of
`x ↦ (if x ∈ T then σ̂⁻¹(α̂ x) else σ̂⁻¹ x)` from `σ̂⁻¹ C¹` until the next state is `σ̂⁻¹ C²`; the
orientation `E_m` (Def 2.9) is read off positions in this list. `ba` is the `φ̂`-segment from `C¹` to
`C²`. Everything the brief lists as a *lemma* is a lemma here: time pairs, Lemmas 2.3/2.8/2.20,
(3.1), (7.4)-(7.6) (all are checked by `#eval`, Appendix B), and `f3 ∘ f2 ∘ f1 = id`.

**Evidence that the literal construction is the paper's object** (§2): `f3∘f2∘f1 = id` for all
4^n walks, n ≤ 8; Lemma 2.3 for n ≤ 8; Euler characteristic 2 for `t_n` (n ≤ 6) and `m_n` (n ≤ 7); the
Figure 6 and Figure 9-middle walks reproduce the printed sizes, arcs and `C¹ = C²`; quadrant
excursions of length 2n give exactly `C_n C_{n+1}` maps with `n` edges, no half edges, `ba` trivial
(Thm 2.2 shape); the time-pair description (L1305-1349), Lemma 2.13 (61 558 simple LV-to-UV paths for
n = 7, no violation), Lemma 2.11 (no clockwise cycle among 8 688 simple directed cycles for n = 7),
(7.6), and the embedding `m_{a,n} ⊂ m_{0,n}` through time labels all hold.

**Lemma 2.19 (recommendation, details §4).** Route **(b)**: an intrinsic theory of Mullin maps on
dart structures (Def 2.5), the cut and glue operations of Defs 2.15/Lemma 2.19 on it, and the
**surjectivity half of Prop 2.7 for intrinsic Mullin maps** (`f2∘f1∘f3 = id` on maps satisfying Def 2.5).
This is **not** covered by R1 as literally worded (R1 excludes surjectivity onto *abstract ST maps*)
and it is needed already to *state* Lemma 2.16 for literal maps. It is a question for the orchestrator
(Open question OQ1). Route (a), a walk-level surgery, is not recommended; the evidence that a
walk-level bijection exists is strong (the generating-function identity of §4 holds exactly), but
constructing and verifying it is at least as hard as (b) and has no safety net.

**Biggest risks.** (1) The combinatorial Jordan lemma (J) in genus 0 (needed for "clockwise",
"left set", Lemmas 2.11, 2.12, 2.16, 4.2): a planar-map toolkit of about 3 500 lines, medium risk.
(2) Lemma 2.13: the topological proof must be replaced by an interface/stack argument, high risk.
(3) Intrinsic surjectivity and gluing (route (b)): 10-15 k lines, highest risk, needs OQ1.
(4) Infinite maps: planar notions need a stage-wise eventual rotation, defined as a relation.

**Size.** About 25-30 k lines for M4 (Mullin procedure to Lemma 2.21, mated map) and 12-18 k lines for
M5 (intrinsic theory and Lemma 2.19). A parallel plan is in §3 Q9.

---------------------------------------------------------------------------------------------------

## 2. Evidence table (probes; commands in Appendix B)

| Claim checked by `#eval` | Range | Result |
|---|---|---|
| Lemma 2.3 `#∂_L = -min L`, `#∂_R = -min R`, `#∂^L = L(n) - min L`, `#∂^R = R(n) - min R` (counts of yellow, purple, red, blue stack darts) | all walks n ≤ 8 | true |
| `rotCW = φ∘α` has exactly `V` orbits (vertex tags consistent with rotation) | n ≤ 6 | true |
| Euler char `V - E + F = 2` of `m_n` (half edges as pendant darts, `F` = `φ̂`-orbits) | n ≤ 7 | true |
| **Prop 2.7** `f3 ∘ f2 ∘ f1 = id` (contour read by Def 2.6) | all walks n ≤ 8 | true |
| contour of `m_{n-1}` is a prefix of the contour of `m_n`, length `n` | n ≤ 8 | true |
| time pairs: `a < b`, edge points from `u_a` to `u_b`; pair determines the edge | n ≤ 7 | true |
| `E_n ⊆ E_{n+1}` as dart sets (dart ids stable) | n ≤ 7 | true |
| `ba` (stack `lst`) = `φ̂`-segment from `C¹` to `C²` | n ≤ 7 | true |
| Lemma 2.11: no clockwise simple directed cycle (loops included) | n ≤ 7: 8 688 cycles (6 736 loops) | 0 clockwise |
| sanity of `isCW`: reversed ccw cycles are all clockwise | n ≤ 7: 1 952 cycles | all |
| Lemma 2.13: time pairs strictly chain on every simple directed LV-UV path | n ≤ 7: 61 558 paths | 0 violations |
| dual tree: faces of `m_n` = {ext} + one per black edge, entered at the first crossing | n = 1..7 | true |
| (7.6): triangle adjacency of `t_n` (dual cubic map minus external face) = formula | n ≤ 8 | true |
| `m_{a,n}` embeds in `m_{0,n}` via time labels (vertex map well defined, injective, arrows + time pairs match) | n ≤ 7, all a | true |
| Def 2.14 vs greedy leftmost geodesic (clockwise boundary arc of the union of all geodesics = greedy) | n ≤ 7: 19 k nontrivial cases | 0 disagreements |
| **Lemma 2.19 counting**: `Σ_n W[n] z^n = z^{-s} A(z) B(z)` for six `(ℓ,r,s)`, `W,A,B` the three classes of literal maps | n ≤ 8 | exact equality |
| Fig. 6 walk (printed, 16 steps) | | size 16, 6 red vertices, `|ba| = 2` (the two red edges at `v̄`), arcs (1,1,1,1) |
| Fig. 9 middle (20 steps, listed in `prelim.tex` below Def 2.6) | | size 20, `C¹ = C²`, `ba` trivial |
| Thm 2.2 shape: quadrant excursions of length 2n | n ≤ 5 | counts 1, 2, 10, 70, 588, 5544 `= C_n C_{n+1}`; `n` edges, no half edges, `ba` trivial, `C¹ = C²`, size `2n` |

Not tested: Figure 9 right (its 22-step walk is not legible in the transcript), cut maps themselves
(Def 2.15) and any statement on infinite maps beyond prefix stability.

---------------------------------------------------------------------------------------------------

## 3. Design by question

### Q1. Finite Mullin triangulation `t_n` (Def 2.1, L792-940)

**Data structure** (Appendix A, `TS`):
```
structure Edge where  col : EC  tail : ℕ  head : ℕ  birth : ℕ      -- dart 2k : tail→head, dart 2k+1 : head→tail
structure Tri  where  d1 d2 d3 : ℕ  birth : ℕ                     -- Δ_j, darts in φ-order, interior on the left
structure TS   where  vred : List Bool  edges : List Edge  tris : List Tri
                      act : ℕ  lst : List ℕ  rst : List ℕ          -- active dart u_j→v_j; left/right boundary stacks
```
`vred[i]` says whether vertex `i` is red (vertex 0 is `u_0`, vertex 1 is `v_0`); edge colours are
`red, yellow, blue, purple, green`. Vertices, edges and triangles are **append-only**: `build` only
appends, so ids never change (this is what makes §Q7 an increasing union). `lst` lists the left
boundary darts top first (nearest the active dart), `rst` the right ones; the six arcs of Property (2)
are `λ_0 = dart 1 (v_0→u_0)`, `reverse lst` (yellow part then red part), `act`, `rst` (blue part then
purple part). Boundary darts have the **external face on their left**, so the boundary cycle is the
clockwise traversal; `bdry s = [1] ++ lst.reverse ++ [act] ++ rst`.

**Procedure.** `TS.step` (Appendix A) is Def 2.1 line by line: `(1,0)` and the "not red" case of `(-1,0)`
call `pushL` with colour red / yellow (a new red vertex, a new edge `u→w` pushed on `lst`, a new green
active edge `w→v`, triangle `[act, rev green, rev new]`); the red case of `(-1,0)` is `popL` (new green
edge `x→v`, triangle `[p, act, rev green]`, pop `lst`); `(0,1)`, `(0,-1)` are symmetric with `rst`.
The colour test on the stack top implements "the edge preceding `λ_{j-1}`" including the `j = 1` and
empty-stack conventions (the predecessor is then `λ_0`, which is green, hence "not red"). Observation
worth recording: as an *uncoloured* map, `(1,0)` and the yellow case of `(-1,0)` coincide; only the
decision "pop or push" depends on the colour of the stack top.

**Planar structure.** The pair (triangle cycles, boundary cycle) is the face permutation `φ`
(`TS.phi`), `α d = d xor 1` (`al`), vertex rotation `rotCW e = φ (α e)` (the next dart clockwise at
the tail of `e`). A genuine combinatorial map `(σ, α, φ)` with `φσα = 1` is thus *built into* the data;
"triangulation" is `all faces but the boundary cycle are 3-cycles` (true by construction),
"external face" is the `φ`-orbit of dart 1, "corner of the external face" is a boundary dart (its
`φ`-successor is the next corner side), "boundary arc" is a stack, "lies to the left/right of `e`" is
`face(e)` / `face(α e)`, and "the triangle incident to and on the right of `e`" is `triOf (al e)`
(used by the time-pair definition). Colours of vertices/edges: Property (1) is a WF invariant.

**Proofs (induction on the procedure).** Define a WF invariant `TS.WF` (all by `List.foldl` induction,
each step touching only the stack tops):
(i) darts `0..2E-1` are partitioned by the triangle triples and `bdry` (each dart in exactly one face);
(ii) `lst` is a chain (`head` of the `i`-th dart is the tail of the `(i+1)`-th towards `act`), yellow
darts below red darts, bottom tail `= u_0`; `rst` likewise (purple below blue), bottom head `= v_0`;
(iii) edge colour determined by endpoint colours as in Property (1); no loops;
(iv) `V - E + F = 2` with `F = |tris| + 1`, and the `rotCW`-orbits are exactly the vertex tags
(the *insertion lemma*: `pushL`/`popL` change `rotCW` only at the two corner positions at `u` and `v`).
Property (2) = (ii). Property (3) (red+yellow edges form a tree spanning the red vertices; blue+purple
likewise) is preserved because a push adds one leaf and a pop adds only a green edge. **Lemma 2.3**
is the step lemma `(yellow, red) ↦` of `(L(j) - min, ...)`: a `(1,0)` adds one red; a `(-1,0)` removes a
red if there is one and otherwise adds a yellow; this is the reflected-walk recursion
`-min L(j+1) = max(-min L(j), -L(j+1))`. About 200 lines for Lemma 2.3, 300 for Property (3), 900 for
the insertion lemma and Euler. `build_wf` is the lemma every later file uses.

Definitions that mean the source object on the whole carrier: the *anchor-level* objects are the
functions of a walk (`build xs`, `mullinMap xs`, ...). The helper record `TS` contains junk states that
are never reachable; the probe uses `[i]!` for lookups, production code replaces every such lookup by a
`WF`-guarded total function (e.g. `Fin` lookups through the invariant), so no default branch carries
invented behaviour for a walk.

### Q2. Mullin map `m_n` (Def 2.4, Def 2.5 data, L962-1100)

*Darts of `M̄`* (`MD := ℕ ⊕ ℕ`): `inl d` for every dart `d` of a red or yellow edge of `t_n`; `inr j`
for every blue or purple triangle `Δ_j` (its black half edge, based at the unique red vertex of `Δ_j`).
`TS.alp`: `α̂ (inl d) = inl (d xor 1)`; `α̂ (inr j) = inr j'` if the blue/purple edge of `Δ_j` is also an
edge of another triangle `Δ_{j'}` (the black edge crossing it), otherwise `inr j` (a half edge: fixed
point). `TS.sig` is the clockwise rotation: `nextFrom e` looks at the corner `(e, rotCW e)` of `t_n`;
if it lies in a blue/purple triangle it yields `inr j`, otherwise it yields `rotCW e` if red/yellow and
skips it if green. `TS.tailM`: tail of `inl d` / red vertex of `Δ_j`. `T` is `TS.inT` (the red and
yellow darts; yellow becomes red in `M̄` as in Def 2.4 but we keep the colour until the marked data
are read).

*Marked data and the six-tuple.* `C¹ = startM`, `C² = endM` (darts following the corners in
rotation order, §Q1), `ba = baSeg` (the `φ̂`-segment from `C¹` to `C²`; equal to the left stack, checked),
`v̄` = the junction yellow/red in `lst` (the vertex `u_0` if no yellow, `x²` if no red), `ē` = the half
edge of the last blue triangle incident to `∂t` clockwise from the active edge (bottom blue dart of
`rst`; `∅` if none). `∂_L, ∂^L` are the yellow/red parts of `ba` (before/after `v̄`), `∂_R, ∂^R` the
purple/blue boundary half edges (after/before `ē`). **Size** `s(m) = 2·|full edges| + |half edges| - |ba|`
(Def 2.5); `sizeOf` (Appendix A) equals `n` on all tested walks (figure walks and quadrant excursions), and
`s(m_n) = n` is a lemma (by induction, or from the contour length). `V(m)`, `V̄(m)` (L1278-1300): `LV`,
`UV` in Appendix A are the paper's definitions read off `m` (`x¹` plus vertices of `∂_L` edges and of
`∂_R` half edges, resp. `x²` plus `∂^L`, `∂^R`).

*Generic carrier shared with the intrinsic theory (needed for §4):* `PMap` / `MData` (Appendix A) is
the abstract version of the same six-tuple: darts of any type, `α` involution (fixed points = half
edges), clockwise rotation `σ` with inverse, `T` as an `α`-invariant set of non-half-edge darts, `C¹,C²`
as darts, `v̄` as a dart based at the marked vertex, `ē : Option D`. **Recommendation:** the contour,
orientation, size and `f3` are defined once on `MData` and the literal map is `toMData (mullinMap xs)`
with `D` a subtype of `ℕ ⊕ ℕ` (finite). One definition then serves Prop 2.7 (literal maps) and the
intrinsic Def 2.5 (cut maps, §4).

### Q3. Contour exploration and orientation (L1053-1065, Def 2.9, L1157-1204)

*Contour* (`TS.contour`, `MData.contour`): state `x` is the next dart met going counterclockwise
(equivalently the dart clockwise-before the current sector); `cnext x = σ̂⁻¹(α̂ x)` if `x ∈ T` (visit the
tree edge to its head, arrive next to `α x`) and `σ̂⁻¹ x` otherwise (cross the non-tree dart or half
edge); start `σ̂⁻¹ C¹`, stop when the next state is `σ̂⁻¹ C²`, at least one step. The stopping rule is
total by fuel; the lemma is "it stops, with length `s(m)`". The three cases of the paper
(`C¹ = C²` with a non-empty map, `C¹ ≠ C²` same apex, `ba` of positive length) are all covered by the
single rule (tested: Fig. 6 and Fig. 9 middle). Direction: `σ̂` is clockwise, hence `σ̂⁻¹` ccw, which
reproduces "winds around `T` counterclockwise keeping `T` on its left"; the mirrored convention fails
Prop 2.7 already for `[e1, e2]`, so the probe pins the convention.

*Reading the walk* (`TS.f3`, Def 2.6): step `j` is determined by the `j`-th contour dart: first visit
of a tree edge outside `ba` or visit of `∂^L`: `(1,0)`; second visit or `∂_L`: `(-1,0)`; first crossing
or `∂^R`: `(0,1)`; second crossing or `∂_R`: `(0,-1)`. The probe classifies `ba` darts by yellow/red
and half edges by blue/purple; production classifies by position relative to the marked data `v̄`, `ē`
(literal Def 2.6) and proves the two agree (stack invariant).

*Orientation* (`TS.Edirs`, Def 2.9): a dart of `ba` is in `E` iff it is a boundary dart (clockwise);
a tree dart outside `ba` is always in `E`; a black dart `x` is in `E` iff its contour position is before
that of `α̂ x`. `E` does not mention `v̄`, `ē` (Lemma 2.10, second claim, is immediate). The directed map is
the quiver `Vtx xs` with `Hom a b = {x ∈ E | tailM x = a ∧ tailM (α̂ x) = b}` (Appendix A): half edges give
no arrows, doubly oriented edges two arrows, so `DirectedDistances.sdp` applies unchanged (it elaborates;
`sdp_triangle` etc. are available). Production: vertices are `σ`-orbits (generic over `MData`) rather
than tags; `tailM x = tailM y ↔ SameCycle σ x y` is a lemma.

*Proof sketches.*
(a) **j-th visit = step j** (Prop 2.7 part `f3 ∘ f2 ∘ f1 = id`): induction on `n` through the invariants
`contour (m_n) = contour (m_{n-1}) ++ [x_n]` (verified, n ≤ 8) and "the type of `x_n` is read from the
step": the last dart is the visit of a red `ba` edge (`(1,0)`), the second visit of the popped red edge
(`(-1,0)` pop), the visit of a yellow `ba` edge (`(-1,0)` push), the crossing of an unpaired blue half
edge (`(0,1)`), the second crossing of a black edge (`(0,-1)` pop) or the crossing of an unpaired purple
half edge (`(0,-1)` push); these six cases were enumerated by `#eval` over all n = 5 walks. The inductive
step needs the *local-surgery lemma*: `σ̂`, `α̂` of `m_n` and `m_{n-1}` differ only at the corner `C²_{n-1}`
(one new dart inserted, or one half edge paired), so the iteration of `cnext` from `σ̂⁻¹ C¹` agrees up to
the old end state. ~3 000 lines including the insertion lemma of Q1. Injectivity of `f2∘f1` follows from
`f3∘f2∘f1 = id`.
(b) **Time pairs** (L1305-1349) *as a lemma about the literal construction*: define `tpair x` by the
paper (`triOf (al d)` for red/yellow darts, the two triangles of the blue edge for black ones; Appendix A
`TS.tpair`), then prove: `a < b`, `x` points from `u_a` to `u_b` (checked `tpairOK`), a red dart has
`(b-1,b)`, a black one has step `b = (0,-1)`, `tpair` is injective on `E`, `x ∈ E_c,d ↔ c ≤ a < b ≤ d`
(shift lemma: `m_{a,n}` embeds in `m_{0,n}` through time labels, checked `shiftOK`). Proof by the
contour correspondence of (a): the time at which `x` (resp. `α̂ x`) is processed is `b` (resp. `a`).
(c) **Lemma 2.10** (L1204): second claim immediate; the *first* claim (conditional uniformity of `v̄`, `ē`) is
a counting statement about the fibre of `(M̄, T, C¹, C²)`, hence needs that the marker-changed
tuples are again literal maps: this is another consumer of the intrinsic surjectivity (OQ1).

### Q4. Planar topology without the Jordan curve theorem

**Combinatorial notions (definitions).**
* *Face of `M̄`*: `φ̂`-orbit, `φ̂ x = σ̂ (α̂ x)`; half edges are pendant darts (`α̂ h = h`), so `φ̂`
  passes through them once. `faceId` in Appendix A.
* *Left/right of a dart*: `face x`, `face (α̂ x)`. The external face is `face C²` (= `face C¹`).
* *Simple directed cycle*: list of `E`-darts, consecutive (head = next tail), distinct vertices, distinct
  edges; length 1 (a black loop) and 2 (two parallel edges) are allowed; a tree edge and its reverse
  are *not* a simple cycle.
* *Clockwise*: the external face lies in `L̂(C)` = faces reachable from the left faces of `C`'s darts
  by dual steps across edges not in `C` (`isCW`). In genus 0 this is "the unbounded component of
  `ℂ∖C` lies to the left". Faithfulness is by (J) below; the definition is sanity checked: reversed
  non-clockwise cycles are all clockwise (1 952 cycles for n = 7).
* *Left set* of `I = ba ∪ P` (Def 2.15): `R̂(I)` = faces reachable from the external face across edges
  not in `I`; the *left set* is `P` together with the faces not in `R̂(I)`. Vertices/edges/half edges of
  `m^L`/`m^R` are the incident objects. "Bounded connected components of `ℂ∖I`" never appears.

**(J) Combinatorial Jordan lemma** (infrastructure `PlanarMap/Jordan.lean`): for a connected genus-0
map and a simple cycle `C`, the faces split into two classes `L̂(C)`, `R̂(C)` with `L̂ ∩ R̂ = ∅`, and
adjacent faces across a non-`C` edge lie in the same class. Two routes: (R-a) through Euler's formula
(restrict to the submap `C`, which has exactly two faces; each face of `M̄` lies in one of them) or
(R-b) by induction along the procedure using the dual-tree property (faces of `m_n` = {ext} ∪ black
edges; checked n ≤ 7). Size 1 500-2 500 lines, medium risk; used by 2.11, 2.12, 2.16, 4.2, the leftmost
geodesic and the cut maps.

**Per lemma** (statement numbers as in the PDF; TeX labels in brackets):

| Lemma | planar notion in the statement | proof route on this carrier | needs |
|---|---|---|---|
| 2.11 [no clockwise directed cycle], L1223 | "clockwise simple cycle" | The paper's argument with faces. Crossing dart `z` moves the contour from `face (α̂ z)` to `face z`; the first crossing of a black edge (its `E`-dart) goes right to left; classes `L̂,R̂` of `C` are closed under non-`C` crossings; the contour starts in the external face; if the external face is in `L̂`, the first time the contour enters `R̂` is the second crossing of some `C`-edge, whose first crossing happened earlier in `R̂`: contradiction. A non-tree edge exists in every simple cycle (`T` acyclic) and the contour crosses it. | (J); contour = the list of Q3; first-crossing lemma |
| 2.12 [no cycle determines orientation], L1249 | fundamental cycle `I_e = e ∪ B_e`, "clockwise order of `I_e`", ccw boundary arc | `B_e` = tree path (unique in `T`); orient `I_e` clockwise (external face on the left); local dart fact: a `ba` dart has the external face on its left, so `B_e` traversed clockwise is a directed path in both orientations (uses (J)); requirement (4) then forces `e` against it. Second claim: the ccw arc of `∂` from `x¹` to `x²` is `E`-directed (cases cut edge in `ba`, tree edge outside `ba`, non-tree edge via `I_e`). | (J), 2.11 |
| 2.13 [aj bj increasing], L1350 | "closure of bounded component of `ℂ∖I`", "point set `I`", "topological reasons" | Replace the point-set argument by the **interface lemma (S)**: in `m_n`, an edge between `V(m_b)` and its complement has its `V(m_b)`-endpoint in `UV(m_b)`, and an arrow with `a' ≤ b < b'` leaves a half edge of `∂^R m_b` (stack discipline: future steps touch only stack tops). With (S), the two cases `a_{j+1} < b_{j+1} ≤ b_j` and `a_{j+1} < b_j < b_{j+1}` are handled by: the first produces a clockwise simple directed cycle in `m_{b_j}` (first hitting vertex of the remaining path on `∂m_{b_j}`) and contradicts 2.11 *applied to `m_{b_j}`*, available because `E_{b} ⊆ E_n` (checked); the second needs non-crossing of black edges (parenthesis structure of the stack) to exclude. | (S), 2.11, `E_b ⊆ E_n`, non-crossing lemma |
| 2.16 [ST in left and right], L1537 | left/right sets, "segment `S` of the branch" | `T^L` has no cycle, no half edge, spans `V(m^L)`; connectivity: if the branch from `x²` leaves `m^L` then a segment `S` outside `ig` with doubly oriented edges closes a clockwise cycle with a piece of `ig`; contradict 2.11 (here the cycle is shown clockwise from (J) and the definition of the right set). | (J), 2.11, Q5 definitions |
| 3.2 [boundary cut vertex], L2005 | none ("path in `m_{0,∞}`") | **Purely graph-theoretic invariant, no topology**: at a critical time `n` (`L(n) = min L`, `R(n) = min R` up to `n`; (3.1)) both arcs `∂^L`, `∂^R` are empty, so every `M̄`-edge created later has both ends in `{u_n} ∪ {vertices born after n}` (new red edges attach to `u_n` or to later vertices; later pops only touch later red edges; black edges pair half edges of later triangles). Hence every path from old to new passes `u_n`. ~300 lines. | WF invariant + (3.1) = Def 3.3 |
| 3.11 [every geodesic into two parts], L2227 | none | already time-pair based: from 2.13, split at the first `T` with `b_T > n`. | 2.13, 3.2, shift lemma |
| 4.2 [geodesic in submap], L2504 | "clockwise directed simple cycle in `m_{0,η_k}`" | as in the paper, with 2.11 on the finite map `m_{0,η_k}` and the first-edge facts of the stack; `x_{-k}` is born at `τ_k`. | 2.11, 3.11, `E_{0,n}` monotone |
| 2.20, 2.21 [infinite boundary / disjoint orientation] | none | 2.20 = Lemma 2.3 plus stability of stack bottoms; 2.21 = time pairs with `b ≤ a` versus `a' ≥ a`, injectivity of `tpair`. | Q3(b), Q7 |
| 3.1, 3.3 (definitions) | `u_n ∈ ∂_L t_{0,∞}` | `∂_L t_{0,∞} := ⋃_n` yellow arcs (vertex ids stable); critical iff `u_n` yellow-arc vertex and `v_n` purple-arc vertex; lemma `critical n ↔ L(n)=min L ∧ R(n)=min R` (eq. (3.1)). | Q1, Q7 |

Planar notions that appear *in statements*: "clockwise simple cycle" (2.11), "left set"/`m^L`/`m^R`
(Def 2.15, 2.16, 2.19), "leftmost" geodesic (Defs 2.14, 3.7), the infinite geodesic maps of Def 4.x.
All have faithful combinatorial definitions above (and below).

**Why not Jordan in ℂ.** Only (J) is needed, once. For Lemma 2.11 a second route avoids even (J) for the
cycle sides by a winding function built from the contour (the face walk of the contour is an Euler tour of
the dual tree, the net crossing of a closed walk through any cut is 0), but it needs the dual-tree
lemma and gives the same size; recommended only if (R-a) of (J) turns out heavier than expected.

### Q5. Geodesics (Defs 2.14, 2.15, 3.7)

* `IsDirectedGeodesic P x y` is `P : Quiver.Path x y` with `P.length = sdp x y` (reuse DLQG1 `IsShortest`).
* *Arrows on some geodesic from `x` to `y`*: `sdp x (tail a) + 1 + sdp (head a) y = sdp x y`
  (`geoArrows`, with `bfsDist` standing in for `sdp` in the probe). The union `U` is the submap with these
  edges (and their reverses), with the rotation inherited from `σ̂` (`firstIn`: the first `U`-dart in
  rotation order).
* **Leftmost directed geodesic (Def 2.14, literal)**: the clockwise boundary arc of `U` from `x¹` to
  `x²`, i.e. the `φ_U`-segment from the first `U`-dart clockwise after the sector `C¹` to the first
  `U`-dart clockwise after `C²` (`leftmostArc`). Faithful because "clockwise boundary arc of the union"
  is exactly a segment of the outer-face walk with the external face on the left.
* **Greedy lemma (used by proofs)**: starting with `C¹`, at each step take the first geodesic *arrow*
  in clockwise order after `α̂` of the previous dart (`greedyArc`). Verified equal to the literal
  definition on all walks n ≤ 7 (0 disagreements, 19 k non-trivial instances). Proof route: induction
  along the arc using that every dart of the outer boundary of `U` is a geodesic arrow (the only
  non-arrow darts of `U` are reverses), i.e. a local statement about `σ_U`.
* **Left/right geodesic maps (Def 2.15)**: `I = ba ∪ P` as undirected edges; left set and right set as
  in Q4; `M̄^L`, `M̄^R` are the restrictions of `(σ̂, α̂)` (restriction of a rotation to a dart subset
  closed under `α` and under "first dart in rotation order"), `T^L = T ∩`, `T^R = (T ∩) ∪ P`, orientations
  as in the paper (`P` singly oriented in `E^R`); corners `C^{1,L}`, `C^{2,L}` etc. are the boundary
  darts at `x¹`, `x²` incident to `ba` (resp. `P`). The degenerate case `x¹ = x²` is the case
  `I = {x¹}`: left set `{x¹}`, right set everything, as in L1514.
  *Not elaborated here; to be tested in the first M4 probe on intrinsic `MData`* (§6, OQ3).
* **Infinite (Def 3.7)**: predicate, not choice. `IsInfGeodesic P x` = every finite prefix is a geodesic
  in `m_{0,∞}`; `IsLeftmostInfGeodesic P x` = infinite geodesic from `x` that, at every vertex, takes the
  leftmost outgoing dart (in the eventual rotation, Q7) among those starting an infinite geodesic. Cor 3.8
  is then `∃! P, IsLeftmostInfGeodesic P x_k`, proved via boundary cut vertices (Cut_vertex.tex, proof of
  Cor. 3.8: leftmost geodesics to `u_{T_m}` are consistent in `m`).

### Q6. Lemma 2.19 under R1: see §4.

### Q7. Infinite maps (§2.7, L1817-1950)

* Walk: `Z : ℕ → Step` (so no hypothesis `Z(j)-Z(j-1) ∈ {...}` is needed; the paper's `ℕ → ℤ²` walks are
  `walkPos`). `t_{0,n} = build (take n Z)`. Because `build` is append-only, `t_{0,n}` is an initial
  segment of `t_{0,n+1}` in `vred`, `edges`, `tris` (checked) and dart ids of `M̄` are stable; the maps
  are an **increasing union** in the literal sense. The recolouring is a view: `colInf e := if yellow then
  red, if purple then blue`.
* `t_{0,∞}`, `m_{0,∞}` are not new structures but the `ℕ`-indexed families. Orientation: `E_{0,∞} := ⋃_n E_{0,n}`
  (total; checked monotone). This equals the FUIST orientation of Def 1.4 by R1 (FUIST map := `m_{0,∞}` minus
  half edges, i.e. the quiver whose arrows are the `E_{0,∞}` darts of red/yellow and black edges). The
  vertex set is `ℕ` (red vertex ids); `Quiver` instance as in Q3 with `E_{0,∞}`.
* `x_{-k}` = the vertex at position `k` from the bottom of the yellow arc of any `t_{0,n}` with
  `-min_{j ≤ n} L(j) ≥ k` (bottom entries never change); `y_k` likewise with `R`; `τ_k`, `η_k` hitting
  times of `-k` by `L`, `R` (as `Option ℕ`, `some` iff finite); `x_k` (k ≥ 1) = red vertex of the
  triangle `Δ_{η_k}` (L1953 and Increments.tex: "the `η_k`-th step adds the blue triangle with red vertex
  `x_k`"). So `x_k` is a function `ℕ → Option ℕ`; theorems quantify over the a.s. event `(2.27)`.
* Shifted maps `t_{a,b} = build (drop a (take b Z))` have fresh vertex ids. **Embedding lemma** (checked
  for all `a`, n ≤ 7): the time-label map `u^{(a)}_t ↦ u^{(0)}_{a+t}` is a well-defined injection `V(m_{a,n}) →
  V(m_{0,n})` carrying every arrow with time pair `(p,q)` to an arrow with pair `(a+p, a+q)`; `m_{a,n}` is
  *not* a subcomplex of `m_{0,n}` (a `(-1,0)` that pushes yellow in the shifted construction pops an old red
  edge in the full one), and edges singly oriented in `E_{a,n}` may be doubly oriented in `E_{0,∞}`, as the
  paper remarks (`Cut_vertex.tex`, remark after Lemma 3.11). This lemma gives Lemma 2.21 and the identities
  (5.7)-(5.10) of Lemma 5.1.
* **Infinite planar notions.** `σ̂_n` changes only at the active corner, so for a fixed dart `e` the
  value `σ̂_n e` may change infinitely often only if the vertex of `e` is active infinitely often. Define
  the eventual rotation as a **relation** `IsRotInf e e' := ∃ N, ∀ n ≥ N, σ̂_n e = e'` (no default value);
  it is a function when each vertex is active finitely often, which is a consequence of `(2.27)`
  (`liminf L = liminf R = -∞`). Faces, left/right of a dart, leftmost infinite geodesic and the infinite
  geodesic maps of Def 4.x are stated for darts where `IsRotInf` is functional; the a.s. event enters
  the theorem hypotheses, not the definitions. Boundary cut vertices (Def 3.1) and Lemma 3.2 need no
  planar notion (Q4 table).
* Which statements need `(2.27)`: Cor 3.8 (existence/uniqueness of `P_k`), Thm 1.5 (Busemann function),
  the identification `x_{-k}, y_k` existing, Lemma 2.20 (a "for all k" statement), Lemma 3.2 does not.

### Q8. Discrete mated map `t*_{0,n}` (§7.1, L4200-4240; (7.4)-(7.6), L4390-4425)

**Definition (literal)**: vertices `{1..n}` (triangles `Δ_j`), with an edge `{i,j}` for every edge of
`t_n` that has both darts in triangles `Δ_i`, `Δ_j` (the dual cubic map minus the external face and its
incident edges), `matedEdges` in Appendix A; `E*` = the edges `i* → j*` with `i < j` (`Fin n` quiver).
**(7.4)-(7.6) are lemmas**: `i* ~ j*` iff `L(i-1) = L(j) < min_{i≤k≤j-1} L(k)` or the `R`
analogue or `j = i + 1` (`matedFormula`, checked equal for n ≤ 8). Proof: the red edge created at step
`i` has stack distance from the left boundary computed by Lemma 2.3 and is popped at the first
`j > i` with `L(j) = L(i-1)`; the green case is `λ_i` shared by `Δ_i, Δ_{i+1}`. ~600 lines. The induced
maps `t*_{i,j}` are the induced subgraphs on `{i+1..j}` (hence determined by `Z|[i,j]`, as claimed).
Prop 7.1 uses the time pairs (Q3(b)), Lemma 2.13 (7.3), and the degree event `E_n`.

### Q9. File plan, sizes, parallelism

`DirectedUST/Infrastructure/Mullin/` (every file ≤ 1500 lines; counts = Lean lines including proofs):

| File(s) | Content | Lines | Depends on |
|---|---|---|---|
| `Basic.lean` | `Step`, `EC`, `walkPos`, running-min helpers | 250 | Mathlib |
| `Procedure.lean` | `TS`, `step`, `build`, `bdry`, `phi`, `rotCW`, WF invariant statement | 700 | Basic |
| `Triangulation/{Arcs,Properties,Euler}.lean` | Lemma 2.3, Property (1)-(3), loopless, Euler, insertion lemma | 2 500 | Procedure |
| `MapOfTri.lean` | `M̄` darts, `α̂`, `σ̂`, `T`, `C¹, C²`, `v̄, ē`, size | 1 400 | Procedure |
| `Contour.lean` (+ `Generic.lean`) | `MData`, contour, `f3`, local surgery lemma | 1 500 | MapOfTri |
| `Bijection.lean` | `f3∘f2∘f1 = id`, injectivity, size `= n`, Lemma 2.8, Lemma 2.18 | 2 500 | Contour |
| `Orientation.lean` | Def 2.9, `Quiver`, time pairs, `E_b ⊆ E_n`, Lemma 2.10 (2nd claim) | 1 800 | Bijection |
| `Planar/{Faces,DualTree,Jordan}.lean` | faces, dual tree, (J) | 3 500 | Generic (independent of the Mullin procedure) |
| `Topology/{Cycles,Unique,Increasing}.lean` | Lemmas 2.11, 2.12, 2.13, interface lemma (S) | 5 000 | Orientation, Planar |
| `Geodesic/{Def,Greedy,Cut}.lean` | Defs 2.14, 2.15, 3.7, greedy lemma, Lemma 2.16 | 3 500 | Topology |
| `Infinite/{Maps,Embedding,Boundary}.lean` | `m_{0,∞}`, `m_{a,b}`, Lemmas 2.20, 2.21, 3.2, 3.11, `x_k, y_k` | 3 000 | Orientation |
| `Mated.lean` | `t*`, (7.4)-(7.6) | 1 000 | Triangulation |
| **M4 total** | | **≈ 27 000** | |
| `Intrinsic/{Def,Peel,Surj}.lean` | Def 2.5 on `MData`, peeling, `f2∘f1∘f3 = id` (needs OQ1) | 6 000-8 000 | Bijection, Planar |
| `Glue.lean`, `Phi.lean` | cut/glue, `Φ`, `Φ⁻¹`, size additivity (2.25), Lemma 2.19 | 6 000-9 000 | Intrinsic, Geodesic |
| **M5 total** | | **≈ 12 000-17 000** | |

Parallel plan (two workers at a time): after `Basic/Procedure` land, worker A does
`Triangulation/*` then `MapOfTri`; worker B does `Planar/*` (independent) and `Mated.lean`. Then A:
`Contour`, `Bijection`, `Orientation`; B: `Topology`. Then `Geodesic` (A or B) and `Infinite` (the
other). M5 after `Geodesic`; `Intrinsic/Peel` can start as soon as `MData` and `Bijection` exist.

---------------------------------------------------------------------------------------------------

## 4. Lemma 2.19 under R1

**What the proof needs** (prelim.tex, proof of Lemma `conditional independence of Boltzmann Mullin map`):
(i) `m^L`, `m^R` are Mullin maps in the sense of the *intrinsic* Def 2.5, with orientations `E^L, E^R`
equal to the intrinsic Def 2.9 orientations (Lemma 2.12 uniqueness + Lemma 2.11); (ii) `Φ: S_W → S_L × S_R`
is a **bijection**, where the target sets consist of Mullin maps; its inverse glues two maps along the
geodesic and the glued map is again a Mullin map; (iii) the Mullin bijection (Prop 2.7) turns maps
into walks, with weight `4^{-s}`, and `s(m) = s(m^L) + s(m^R) - s` (2.25). Under R1 the Boltzmann law
(Def 2.17 via Lemma 2.18, which under R1 needs only injectivity of `f2∘f1`) is the law of `m_{τ-1}`
conditioned on `E_{ℓ,r}`, supported on **literal** maps. Then (i) "cut maps are literal" and (ii)
"glued maps are literal" are statements of the form `f2∘f1∘f3 = id` for these specific maps.

**Evidence that the literal sets factor** (probe `convCheck`): with `B(ℓ,r)` the walks of length `n` whose
coordinates both end at their running minima `-ℓ`, `-r`, put
`W(ℓ,r,s) = {w ∈ B(ℓ,r) | sdp(x¹,x²) = s}` (the class `S_W`), `A(ℓ,s) = {w ∈ B(ℓ,0) | sdp = s, ccw boundary arc
is the unique directed geodesic of length s}` (`S_L`), `B'(s,r) = {w ∈ B(s,r) | sdp = s}` (`S_R`). Then
`#W[n] = Σ_{a + b - s = n} #A[a] · #B'[b]` exactly for `(ℓ,r,s) ∈ {(1,0,1),(1,1,1),(2,0,1),(2,1,2),(2,0,2),(3,1,2)}`,
n ≤ 8 (e.g. `W = [0,1,0,5,0,35,0,294,0]` for `(1,0,1)`, `[0,0,2,0,16,0,140,0,1344]` for `(1,1,1)`). This confirms the
definitions of `S_L`, `S_R`, the size additivity, and that `Φ` is a bijection *between literal sets* in
that range.

**Routes.**

(a) *Walk-level surgery.* Use time pairs: the leftmost geodesic `P` has time pairs
`0 ≤ a_1 < b_1 ≤ a_2 < ... ≤ b_s ≤ n` (Lemma 2.13), so the walk is cut at `a_j, b_j` into `2s + 1`
segments, and `m^L`, `m^R` are encoded by walks assembled from these segments in some order, with `Φ⁻¹`
the reverse assembly. One must still prove (1) that the assembled walks encode the cut maps (a statement about
`f2∘f1` of surgered walks, i.e. the local-surgery lemma generalised from one step to arbitrary sub-walks),
(2) that gluing literal maps is `f2∘f1` of the assembled walk, and (3) that the assembled walk has
geodesic length exactly `s` and `P` is leftmost, which requires the understanding of `sdp` in the glued
map that the paper obtains for free from the planar picture. No simple description of the assembly is
known to me; the counting identity shows that one exists, but nothing more. Size: 10 000+ lines, risk very
high. **Not recommended.**

(b) *Intrinsic Mullin-map theory* (recommended). Define `IsMullin (m : MData D)` = Def 2.5 conditions on
dart data (connected, genus 0 via Euler, `T` a spanning tree without half edges, `C¹, C²` corners of the
external face, `ba` = `φ̂`-segment from `C¹` to `C²` with no half edge and all in `T`, `v̄` on `ba`, `ē` a
half edge or empty), with `size`, contour and `E` from the generic `MData` code. Then:
 1. **Surjectivity** `IsMullin m → m ≅ toMData (mullinMap (f3 m))` by induction on `size` using a *peeling*
    operation: the last contour dart determines which of the six local surgeries of Q3(a) to undo; each
    undo preserves `IsMullin` (planarity by Euler count, connectivity, `ba` condition) and
    `step ∘ peel = id` up to isomorphism. This is Bernardi's proof of the Mullin bijection for maps with
    boundary; the six cases are exactly those enumerated in Q3(a).
 2. **Cut**: left/right sets by dual reachability (Q4), restrictions of `σ, α`, new corners; prove
    `IsMullin m^L`, `IsMullin m^R` (Lemma 2.16: the paper's argument via 2.11) and the orientation identities
    via Lemma 2.12 (`E_{m^L} = E|_{M̄^L}`, `E_{m^R}` = restriction with `P` single).
 3. **Glue**: union of dart sets with identification of the two arcs; `IsMullin` of the glued map; `cut ∘ glue = id`
    and `glue ∘ cut = id`; size additivity (counting darts).
 4. **Φ on walks**: `Φ(w) = (f3 m^L, f3 m^R)`, bijection by 1-3 and Prop 2.7 for intrinsic maps, weights by
    additivity, giving the factorisation `P[m^L = a, m^R = b | |P| = s] ∝ 4^{-s(a)} 4^{-s(b)}`.
 Size: intrinsic theory and surjectivity 6 000-8 000 lines; cut/glue/`Φ` 6 000-9 000. Risk highest, but each step
 is local dart combinatorics with a unit test in the probe style (`convCheck` is the integration test).

(c) *Weaken the statement.* Not acceptable (the anchor must be Lemma 2.19 as printed).

**Requires explicit orchestrator decision** (OQ1): route (b) needs the surjectivity half of Prop 2.7 for
**intrinsic Mullin maps** (Def 2.5), which is not an ST-map statement and is not excluded by the letter of
R1, but R1 says "surjectivity ... not formalized". Without it, Lemma 2.16 can only be stated as "the cut
maps satisfy Def 2.5", Lemma 2.19 cannot be proved, and Lemma 2.10 (first claim) has the same gap. With
it, Prop 2.7 holds in full for Def 2.5 maps (a stronger anchor than R1 asks for), and the Mullin bijection with
abstract ST maps (the `Q1` option) remains the only thing not done.

---------------------------------------------------------------------------------------------------

## 5. Definitions that would become frozen anchors (proposed names, namespace `DirectedUST.Mullin`)

| Name | Source | Notes |
|---|---|---|
| `Step`, `Step.vec`, `walkPos` | (2.2), (2.7) increments | carrier of walks (departure 1) |
| `triangulation : List Step → MullinTriangulation` (`build`) | Def 2.1 | with `TS.step` as the one-step recursion; the structure fields are the data of Q1 |
| `MullinTriangulation.leftLower/leftUpper/rightLower/rightUpper` | Properties (1)-(3), L895-940 | the four boundary arcs `∂_L t, ∂^L t, ∂_R t, ∂^R t` |
| `mullinMap : List Step → MullinMap` (`f2 ∘ f1`) | Def 2.4, L962-1010 | `MData` over the dart subtype |
| `MullinMap.size`, `IsMullinMap` | Def 2.5, L1014 | intrinsic, over `MData` |
| `MullinMap.contour` | L1053-1065 | contour exploration |
| `encodingWalk` (`f3`) | Def 2.6, L1083 | |
| `MullinMap.boundaryPieces` (`∂_L, ∂^L, ∂_R, ∂^R`) and `LV`, `UV` | L1066-1077, L1278-1300 | `V(m), V̄(m)` of the paper |
| `MullinMap.orientation`, `directedMap` (quiver) | Def 2.9, L1157 | `Quiver` instance, uses DLQG1 `sdp` |
| `MullinMap.timePair` | L1305-1349 | the paper's definition via right triangle / blue edge; description as lemma |
| `IsDirectedGeodesic`, `leftmostGeodesic` | Def 2.14, L1450 | predicate form |
| `leftGeodesicMap`, `rightGeodesicMap` | Def 2.15, L1470 | on `MData` |
| `boltzmannMullin ℓ r` (law on literal maps) | Def 2.17, L1579 | via Lemma 2.18 under R1 |
| `futureMullinTriangulation`, `futureMullinMap`, `shiftedMap a b`, `x k`, `y k` | §2.7, L1817-1950 | |
| `IsCritical`, `IsBoundaryCutVertex`, `simultaneousRunningMinTimes` | Defs 3.1, 3.3 | |
| `IsLeftmostInfiniteGeodesic` | Def 3.7, L2142 | predicate |
| `infiniteGeodesicMap` | Def 4.x (Increments.tex) | |
| `matedMap`, `matedOrientation` | §7.1, L4200-4240 | with (7.4)-(7.6) as lemmas |

Theorem anchors that this design determines the *form* of (not frozen here): Prop 2.7 (R1 form plus, if
OQ1 is granted, surjectivity), Lemmas 2.3/2.8, 2.10, 2.18, 2.19, 2.20, 2.21.

---------------------------------------------------------------------------------------------------

## 6. Departures from the literal text, risks, open questions

**Departures (each with reason).**
1. Walks are `ℕ → Step` (steps), not `ℕ → ℤ²` with a hypothesis; `walkPos` recovers the walk. Reason: the
   increment condition becomes the type; the law is the product of uniform measures on `Step`. A bijection
   lemma to nearest-neighbour walks started at 0 is provided.
2. Dart ids are `ℕ` with `d xor 1` in the probe; production uses subtypes with the `WF` invariant. Reason:
   `#eval`/`decide` on small walks and append-only ids.
3. Black half edges are darts; the midpoint of the blue edge is not a vertex. Reason: pairing becomes `α̂`.
4. A corner of the external face is a dart whose left face is the external face (apex = its tail).
   Equivalent to "prime end of the face".
5. The contour stops by fuel at the first arrival at `C²` (at least one step). The paper says "ends at
   the corner `C²`"; the lemma "the stop occurs, after `s(m)` steps" is provable and was tested.
6. "Clockwise" is `ext ∈ L̂(C)`, "left set" is the complement of the dual-reachability class of the external
   face; faithful by (J) in genus 0.
7. `E_{0,∞} := ⋃ E_{0,n}` and the eventual rotation as a relation; the a.s. event `(2.27)` is a hypothesis of
   theorems. Reason: definitions must be total.
8. `v̄`, `ē` are computed from the stacks (junction yellow/red, last blue dart) and the marked data are part of
   the intrinsic `MData`; the probe reads Def 2.6 by colour (equivalent; the lemma is `f3`-agreement).

**Risks.** (1) (J) and everything planar: 5 000 lines, medium. (2) Lemma 2.13 via interface lemma (S): the
topological proof is replaced, not transcribed; computational evidence is strong (61 558 paths) but the
formal argument is new, high. (3) Surjectivity/peeling and gluing (route (b)): very high, needs OQ1.
(4) Isomorphism of maps: the intrinsic theory works up to relabelling of darts; the random variables
`m^L, m^R` must be valued in iso-classes or canonical forms (contour labelling), otherwise conditional
independence of labelled objects is stated for the wrong objects; plan: the anchor of Lemma 2.19 is stated on
the encoding walks `f3 m^L`, `f3 m^R` (canonical, provably equal to the maps' iso classes under OQ1).
(5) Infinite planar notions: only needed for Def 3.7, Def 4.x and Cor 3.8-3.10; if `IsRotInf` proves heavy, the
fallback is the stage-wise characterisation via boundary cut vertices (proof of Cor 3.8), which is faithful
but not literal.

**Open questions for the orchestrator.**
- **OQ1** Grant the surjectivity half of Prop 2.7 for intrinsic Mullin maps (Def 2.5), route (b) of §4?
  (Without it, Lemmas 2.10 (first claim), 2.16 as a statement about Mullin maps, and 2.19 are not provable.)
- **OQ2** Anchor form of Lemma 2.19: on encoding walks (canonical, recommended) or on iso-classes of
  `MData`.
- **OQ3** Authorise one further probe before freezing: compute the cut maps `m^L`, `m^R` on `MData`, apply the
  generic contour and `f3`, and check `f3(m^L) ∈ S_L`, `f3(m^R) ∈ S_R`, `f2∘f1∘f3 = id` on them and size
  additivity for all walks n ≤ 8 (about 150 lines on top of Appendix A; the counting identity of §4 is already
  consistent).
- **OQ4** Is the loopless-ness / "no self loops" statement of Def 2.1 expected as an anchor? (It is a WF lemma.)

---------------------------------------------------------------------------------------------------


## Appendix A. Elaborated code (verbatim; the file `Final.lean` of the deleted probe directory)

Compiles with `lake env lean` (0 errors; only an unused-variable linter warning) as a `module` named by its
path, namespace `D1`. All `#eval` batteries were run on a copy of this file (Appendix B). Departures
from production style are listed in §6 (junk-state lookups with `[i]!`, `List`-based, `ℕ` ids, no docstrings).

```lean
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Sort
public import Mathlib.Combinatorics.Quiver.Basic
public import DirectedDistances.DirectedPath.Distance

namespace D1

inductive Step | e1 | e2 | n1 | n2
  deriving DecidableEq, Repr, Inhabited

def Step.vec : Step → ℤ × ℤ
  | .e1 => (1,0) | .e2 => (0,1) | .n1 => (-1,0) | .n2 => (0,-1)

inductive EC | red | yellow | blue | purple | green
  deriving DecidableEq, Repr, Inhabited

structure Edge where
  col : EC
  tail : ℕ
  head : ℕ
  birth : ℕ
  deriving Repr, Inhabited

structure Tri where
  d1 : ℕ
  d2 : ℕ
  d3 : ℕ
  birth : ℕ
  deriving Repr, Inhabited

structure TS where
  vred : List Bool
  edges : List Edge
  tris : List Tri
  act : ℕ
  lst : List ℕ
  rst : List ℕ
  deriving Repr, Inhabited

def al (d : ℕ) : ℕ := if d % 2 = 0 then d + 1 else d - 1

def TS.init : TS :=
  { vred := [true, false], edges := [⟨.green, 0, 1, 0⟩], tris := [], act := 0, lst := [], rst := [] }

def TS.dtail (s : TS) (d : ℕ) : ℕ :=
  if d % 2 = 0 then (s.edges[d / 2]!).tail else (s.edges[d / 2]!).head
def TS.dhead (s : TS) (d : ℕ) : ℕ := s.dtail (al d)
def TS.dcol (s : TS) (d : ℕ) : EC := (s.edges[d / 2]!).col

def TS.pushL (s : TS) (j : ℕ) (c : EC) : TS :=
  let a := s.act
  let u := s.dtail a
  let v := s.dhead a
  let w := s.vred.length
  let k1 := s.edges.length
  { s with
    vred := s.vred ++ [true]
    edges := s.edges ++ [⟨c, u, w, j⟩, ⟨.green, w, v, j⟩]
    tris := s.tris ++ [⟨a, 2 * (k1 + 1) + 1, 2 * k1 + 1, j⟩]
    act := 2 * (k1 + 1)
    lst := (2 * k1) :: s.lst }

def TS.popL (s : TS) (j : ℕ) (p : ℕ) (rest : List ℕ) : TS :=
  let a := s.act
  let x := s.dtail p
  let v := s.dhead a
  let k := s.edges.length
  { s with
    edges := s.edges ++ [⟨.green, x, v, j⟩]
    tris := s.tris ++ [⟨p, a, 2 * k + 1, j⟩]
    act := 2 * k
    lst := rest }

def TS.pushR (s : TS) (j : ℕ) (c : EC) : TS :=
  let a := s.act
  let u := s.dtail a
  let v := s.dhead a
  let w := s.vred.length
  let k1 := s.edges.length
  { s with
    vred := s.vred ++ [false]
    edges := s.edges ++ [⟨c, w, v, j⟩, ⟨.green, u, w, j⟩]
    tris := s.tris ++ [⟨a, 2 * k1 + 1, 2 * (k1 + 1) + 1, j⟩]
    act := 2 * (k1 + 1)
    rst := (2 * k1) :: s.rst }

def TS.popR (s : TS) (j : ℕ) (q : ℕ) (rest : List ℕ) : TS :=
  let a := s.act
  let u := s.dtail a
  let y := s.dhead q
  let k := s.edges.length
  { s with
    edges := s.edges ++ [⟨.green, u, y, j⟩]
    tris := s.tris ++ [⟨a, q, 2 * k + 1, j⟩]
    act := 2 * k
    rst := rest }

def TS.step (s : TS) (j : ℕ) : Step → TS
  | .e1 => s.pushL j .red
  | .e2 => s.pushR j .blue
  | .n1 => match s.lst with
      | p :: rest => if s.dcol p = .red then s.popL j p rest else s.pushL j .yellow
      | [] => s.pushL j .yellow
  | .n2 => match s.rst with
      | q :: rest => if s.dcol q = .blue then s.popR j q rest else s.pushR j .purple
      | [] => s.pushR j .purple

def build (xs : List Step) : TS :=
  (xs.foldl (fun (p : TS × ℕ) x => (p.1.step (p.2 + 1) x, p.2 + 1)) (TS.init, 0)).1

def walkPos (xs : List Step) : List (ℤ × ℤ) :=
  (xs.foldl (fun (acc : List (ℤ × ℤ)) x =>
    let p := acc.getLast!
    acc ++ [(p.1 + x.vec.1, p.2 + x.vec.2)]) [(0,0)])

def allWalks : ℕ → List (List Step)
  | 0 => [[]]
  | n + 1 => (allWalks n).flatMap fun w => [Step.e1, .e2, .n1, .n2].map fun x => w ++ [x]

def bdry (s : TS) : List ℕ := [1] ++ s.lst.reverse ++ [s.act] ++ s.rst

def cycNext (l : List ℕ) (d : ℕ) : ℕ :=
  let i := l.findIdx (· == d)
  l[(i + 1) % l.length]!

def TS.triOf (s : TS) (d : ℕ) : Option Tri :=
  s.tris.find? (fun t => d == t.d1 || d == t.d2 || d == t.d3)

def TS.phi (s : TS) (d : ℕ) : ℕ :=
  match s.triOf d with
  | some t => if d == t.d1 then t.d2 else if d == t.d2 then t.d3 else t.d1
  | none => cycNext (bdry s) d

def TS.rotCW (s : TS) (e : ℕ) : ℕ := s.phi (al e)

/-! ## Mullin map darts -/
abbrev MD := ℕ ⊕ ℕ

def TS.isRY (s : TS) (d : ℕ) : Bool := s.dcol d == .red || s.dcol d == .yellow
def Tri.darts (t : Tri) : List ℕ := [t.d1, t.d2, t.d3]
-- the non-green dart of a triangle
def TS.ng (s : TS) (t : Tri) : ℕ := (t.darts.find? (fun d => s.dcol d != .green)).getD 0
def TS.isBlueTri (s : TS) (t : Tri) : Bool := !(s.isRY (s.ng t))
def TS.tri (s : TS) (j : ℕ) : Tri := s.tris[j - 1]!
def TS.redV (s : TS) (t : Tri) : ℕ :=
  ((t.darts.map s.dtail).find? (fun v => s.vred[v]!)).getD 0
def TS.outD (s : TS) (t : Tri) : ℕ := (t.darts.find? (fun d => s.dtail d == s.redV t)).getD 0

def TS.nextFrom (s : TS) : ℕ → ℕ → MD
  | 0, _ => Sum.inl 0
  | fuel + 1, e =>
    let e1 := s.rotCW e
    match s.triOf e1 with
    | some t => if s.isBlueTri t then Sum.inr t.birth
                else if s.isRY e1 then Sum.inl e1 else s.nextFrom fuel e1
    | none => if s.isRY e1 then Sum.inl e1 else s.nextFrom fuel e1

def TS.sig (s : TS) : MD → MD
  | .inl d => s.nextFrom (2 * s.edges.length + 3) d
  | .inr j => s.nextFrom (2 * s.edges.length + 3) (s.outD (s.tri j))

def TS.alp (s : TS) : MD → MD
  | .inl d => .inl (al d)
  | .inr j =>
    let t := s.tri j
    match s.triOf (al (s.ng t)) with
    | some t' => .inr t'.birth
    | none => .inr j

def TS.tailM (s : TS) : MD → ℕ
  | .inl d => s.dtail d
  | .inr j => s.redV (s.tri j)

def TS.inT (s : TS) : MD → Bool
  | .inl d => s.isRY d
  | .inr _ => false

def TS.startM (s : TS) : MD :=
  let e1 := s.phi 1
  if s.isRY e1 then .inl e1 else s.nextFrom (2 * s.edges.length + 3) e1

def TS.endM (s : TS) : MD := s.nextFrom (2 * s.edges.length + 3) s.act


def TS.mdarts (s : TS) : List MD :=
  ((List.range (2 * s.edges.length)).filter (fun d => s.isRY d)).map Sum.inl ++
  (s.tris.filter (fun t => s.isBlueTri t)).map (fun t => Sum.inr t.birth)

def TS.sigInv (s : TS) (y : MD) : MD := ((s.mdarts).find? (fun x => s.sig x == y)).getD y

def TS.cnext (s : TS) (y : MD) : MD := if s.inT y then s.sigInv (s.alp y) else s.sigInv y

/-- contour exploration as the list of processed darts (state = next dart met going counterclockwise) -/
def TS.contour (s : TS) (fuel : ℕ) : List MD :=
  let endS := s.sigInv s.endM
  let rec go : ℕ → MD → List MD → List MD
    | 0, _, acc => acc.reverse
    | k + 1, x, acc =>
      let y := s.cnext x
      if y == endS then (x :: acc).reverse else go k y (x :: acc)
  if s.edges.length ≤ 1 then [] else go fuel (s.sigInv s.startM) []

def ba (s : TS) : List ℕ := s.lst.map (· / 2)

/-- f3 from the contour -/
def TS.f3 (s : TS) (c : List MD) : List Step :=
  let rec go : List MD → List MD → List Step
    | [], _ => []
    | x :: rest, seen =>
      let st : Step :=
        match x with
        | .inl d =>
          if (ba s).contains (d / 2) then (if s.dcol d = .yellow then .n1 else .e1)
          else if seen.contains (Sum.inl (al d)) then .n1 else .e1
        | .inr j =>
          let y := s.alp (.inr j)
          if y == .inr j then (if s.dcol (s.ng (s.tri j)) = .blue then .e2 else .n2)
          else if seen.contains y then .n2 else .e2
      st :: go rest (x :: seen)
  go c []


def keyM : MD → ℕ | .inl d => 2 * d | .inr j => 2 * j + 1

def TS.phiM (s : TS) (x : MD) : MD := s.sig (s.alp x)

def TS.faceOrb (s : TS) (x : MD) : List MD :=
  (List.range (s.mdarts.length + 1)).foldl (fun (acc : List MD) _ =>
    let l := acc.getLast?.getD x
    if acc.contains (s.phiM l) then acc else acc ++ [s.phiM l]) [x]

def TS.faceId (s : TS) (x : MD) : ℕ := ((s.faceOrb x).map keyM).foldl min (keyM x)

def TS.isHalf (s : TS) (x : MD) : Bool := s.alp x == x

def TS.Edirs (s : TS) (c : List MD) : List MD :=
  s.mdarts.filter fun x => match x with
    | .inl d => if (ba s).contains (d / 2) then s.lst.contains d else true
    | .inr _ => let y := s.alp x; y != x && (List.idxOf x c) < (List.idxOf y c)

def TS.hd (s : TS) (x : MD) : ℕ := s.tailM (s.alp x)

-- active vertex u_t
def uAt (xs : List Step) (t : ℕ) : ℕ := let s := build (xs.take t); s.dtail s.act

def TS.tpair (s : TS) (x : MD) : ℕ × ℕ :=
  match x with
  | .inl d => let b := (s.triOf (al d)).getD default |>.birth; (b - 1, b)
  | .inr j => match s.alp x with | .inr j' => (j, j') | _ => (0, 0)

def tpairOK (xs : List Step) : Bool :=
  let s := build xs
  let c := s.contour (xs.length + 2)
  (s.Edirs c).all fun x =>
    let (a, b) := s.tpair x
    decide (a < b) && s.tailM x == uAt xs a && s.hd x == uAt xs b


-- cycles
def dfsPaths (arrows : List (ℕ × ℕ × MD)) (fuel : ℕ) (visited : List ℕ) (cur : ℕ) (path : List MD) :
    List (List MD) :=
  match fuel with
  | 0 => []
  | f + 1 =>
    (arrows.filter (fun a => a.1 == cur)).flatMap fun a =>
      if visited.contains a.2.1 then [] else
        let p := path ++ [a.2.2]
        [p] ++ dfsPaths arrows f (visited ++ [a.2.1]) a.2.1 p

def TS.arrows (s : TS) (c : List MD) : List (ℕ × ℕ × MD) :=
  (s.Edirs c).map fun x => (s.tailM x, s.hd x, x)

/-- simple directed cycles: darts x1..xk, distinct vertices, distinct edges, closing -/
def TS.cycles (s : TS) (c : List MD) : List (List MD) :=
  let arr := s.arrows c
  let nv := s.vred.length
  (s.Edirs c).flatMap fun x0 =>
    let v0 := s.tailM x0
    -- paths starting with x0 returning to v0
    let rec go : ℕ → List ℕ → ℕ → List MD → List (List MD)
      | 0, _, _, _ => []
      | f + 1, visited, cur, path =>
        (arr.filter (fun a => a.1 == cur)).flatMap fun a =>
          let p := path ++ [a.2.2]
          if a.2.1 == v0 then
            (if (p.map (fun y => min (keyM y) (keyM (s.alp y)))).Nodup && p.length ≥ 2 then [p] else [])
          else if visited.contains a.2.1 then [] else go f (visited ++ [a.2.1]) a.2.1 p
    go nv [v0] v0 []
    |>.filter (fun p => p.head? == some x0)

def TS.isCW (s : TS) (cyc : List MD) : Bool :=
  let eid := fun y => min (keyM y) (keyM (s.alp y))
  let cycE := cyc.map eid
  let left := cyc.map s.faceId
  let ext := s.faceId s.endM
  let full := s.mdarts.filter (fun y => !(s.isHalf y) && !(cycE.contains (eid y)))
  let adj := full.map fun y => (s.faceId y, s.faceId (s.alp y))
  let rec bfs : ℕ → List ℕ → List ℕ
    | 0, seen => seen
    | f + 1, seen =>
      let nxt := adj.flatMap fun (a, b) => (if seen.contains a then [b] else []) ++ (if seen.contains b then [a] else [])
      let seen' := (seen ++ nxt).eraseDups
      if seen'.length == seen.length then seen else bfs f seen'
  (bfs (full.length + 2) left.eraseDups).contains ext

def cycStats (xs : List Step) : ℕ × ℕ :=
  let s := build xs
  let c := s.contour (xs.length + 2)
  let cs := s.cycles c
  ((cs.filter (fun p => s.isCW p)).length, cs.length)


/-- reverse cycles must be clockwise (sanity of `isCW`) -/
def revStats (xs : List Step) : ℕ × ℕ :=
  let s := build xs
  let c := s.contour (xs.length + 2)
  let cs := s.cycles c
  let rev := cs.map (fun p => (p.reverse.map s.alp))
  ((rev.filter (fun p => s.isCW p)).length, rev.length)


-- Euler characteristic of the Mullin map with half edges as pendant darts
def faceCount (s : TS) : ℕ := ((s.mdarts.map s.faceId).eraseDups).length
def eulerM (xs : List Step) : ℤ :=
  let s := build xs
  let V := (s.mdarts.map s.tailM).eraseDups.length
  let fullE := ((s.mdarts.filter (fun x => !(s.isHalf x))).length) / 2
  (V : ℤ) - fullE + faceCount s

def fig6 : List Step := [.e1,.e2,.e1,.n2,.e2,.n2,.n2,.e2,.n1,.e1,.n2,.e2,.n1,.n1,.n1,.e1]
def fig9mid : List Step :=
  [.n2,.n2,.e1,.e1,.e1,.e2,.n1,.e1,.n2,.e2,.e2,.n1,.n1,.n2,.e2,.e1,.n1,.n1,.e2,.e2]

def sizeOf (s : TS) : ℕ :=
  let fullE := ((s.mdarts.filter (fun x => !(s.isHalf x))).length) / 2
  let H := (s.mdarts.filter (fun x => s.isHalf x)).length
  2 * fullE + H - s.lst.length

def stats (xs : List Step) : String :=
  let s := build xs
  let c := s.contour (xs.length + 2)
  let T := (List.range s.edges.length).filter (fun k => s.isRY (2*k))
  let blackE := ((s.mdarts.filter (fun x => (match x with | .inr _ => !(s.isHalf x) | _ => false))).length) / 2
  let H := (s.mdarts.filter (fun x => s.isHalf x)).length
  let redV := (s.vred.filter id).length
  let (y, r, b, p) := lens' s
  s!"n={xs.length} redV={redV} |T|={T.length} black={blackE} half={H} |ba|={s.lst.length} size={sizeOf s} contourLen={c.length} arcs(yellow,red,blue,purple)=({y},{r},{b},{p}) C1==C2:{decide (s.startM = s.endM)}"
where lens' (s : TS) : ℕ × ℕ × ℕ × ℕ :=
  ((s.lst.filter (s.dcol · = .yellow)).length, (s.lst.filter (s.dcol · = .red)).length,
   (s.rst.filter (s.dcol · = .blue)).length, (s.rst.filter (s.dcol · = .purple)).length)


def TS.LV (s : TS) : List ℕ :=
  [0] ++ (s.lst.filter (fun d => s.dcol d = .yellow)).flatMap (fun d => [s.dtail d, s.dhead d]) ++
  (s.mdarts.filter (fun x => s.isHalf x && (match x with | .inr j => s.dcol (s.ng (s.tri j)) = .purple | _ => false))).map s.tailM

def TS.UV (s : TS) : List ℕ :=
  [s.dtail s.act] ++ (s.lst.filter (fun d => s.dcol d = .red)).flatMap (fun d => [s.dtail d, s.dhead d]) ++
  (s.mdarts.filter (fun x => s.isHalf x && (match x with | .inr j => s.dcol (s.ng (s.tri j)) = .blue | _ => false))).map s.tailM

def chainOK : List (ℕ × ℕ) → Bool
  | (a, b) :: (a', b') :: rest => decide (a < b ∧ b ≤ a') && chainOK ((a', b') :: rest)
  | [(a, b)] => decide (a < b)
  | [] => true

def TS.pathsFrom (s : TS) (arr : List (ℕ × ℕ × MD)) : ℕ → List ℕ → ℕ → List MD → List (ℕ × List MD)
  | 0, _, _, _ => []
  | f + 1, visited, cur, path =>
    (arr.filter (fun a => a.1 == cur)).flatMap fun a =>
      if visited.contains a.2.1 then [] else
        let p := path ++ [a.2.2]
        [(a.2.1, p)] ++ s.pathsFrom arr f (visited ++ [a.2.1]) a.2.1 p

def lem213 (xs : List Step) : ℕ × ℕ :=   -- (violations, paths tested)
  let s := build xs
  let c := s.contour (xs.length + 2)
  let arr := s.arrows c
  let lv := s.LV.eraseDups
  let uv := s.UV.eraseDups
  let all := lv.flatMap fun a => (s.pathsFrom arr s.vred.length [a] a []).filter (fun q => uv.contains q.1)
  (all.filter (fun q => !(chainOK (q.2.map s.tpair)))).length |> fun v => (v, all.length)


def bfsDist (nv : ℕ) (arr : List (ℕ × ℕ × MD)) (a : ℕ) : List (Option ℕ) :=
  let init : List (Option ℕ) := (List.range nv).map fun v => if v == a then some 0 else none
  (List.range (nv + 1)).foldl (fun (d : List (Option ℕ)) _ =>
    (List.range nv).map fun v =>
      let cands := arr.filterMap fun e => if e.2.1 == v then (match d[e.1]! with | some k => some (k + 1) | none => none) else none
      match d[v]!, cands.foldl min (nv + 5) with
      | some k, _ => some k
      | none, m => if m < nv + 5 then some m else none) init

def countPaths (nv : ℕ) (arr : List (ℕ × ℕ × MD)) (a b len : ℕ) : ℕ :=
  let init : List ℕ := (List.range nv).map fun v => if v == a then 1 else 0
  let fin := (List.range len).foldl (fun (c : List ℕ) _ =>
    (List.range nv).map fun v => (arr.filter (fun e => e.2.1 == v)).foldl (fun acc e => acc + c[e.1]!) 0) init
  fin[b]!


def revDist (nv : ℕ) (arr : List (ℕ × ℕ × MD)) (b : ℕ) : List (Option ℕ) :=
  bfsDist nv (arr.map fun e => (e.2.1, e.1, e.2.2)) b

def TS.geoArrows (s : TS) (arr : List (ℕ × ℕ × MD)) (d1 d2 : List (Option ℕ)) (len : ℕ) : List MD :=
  (arr.filter fun e => match d1[e.1]!, d2[e.2.1]! with
    | some a, some b => a + 1 + b == len
    | _, _ => false).map (·.2.2)

def firstIn (s : TS) (S : List MD) (fuel : ℕ) (z : MD) : Option MD :=
  match fuel with
  | 0 => none
  | f + 1 => if S.contains z then some z else firstIn s S f (s.sig z)

/-- leftmost geodesic as clockwise boundary arc of the union of all geodesics -/
def leftmostArc (xs : List Step) : Option (List MD) :=
  let s := build xs
  let c := s.contour (xs.length + 2)
  let arr := s.arrows c
  let nv := s.vred.length
  let x2 := s.dtail s.act
  let d1 := bfsDist nv arr 0
  let d2 := revDist nv arr x2
  match d1[x2]! with
  | none => none
  | some len =>
    if len == 0 then some [] else
    let G := s.geoArrows arr d1 d2 len
    let D := G ++ G.map s.alp
    let N := s.mdarts.length + 2
    let sigU := fun z => (firstIn s D N (s.sig z)).getD z
    let phiU := fun z => sigU (s.alp z)
    match firstIn s D N s.startM, firstIn s D N s.endM with
    | some st, some en =>
      let rec go : ℕ → MD → List MD → List MD
        | 0, _, acc => acc.reverse
        | k + 1, d, acc => let nx := phiU d
            if nx == en then (d :: acc).reverse else go k nx (d :: acc)
      some (go N st [])
    | _, _ => none

/-- greedy leftmost -/
def greedyArc (xs : List Step) : Option (List MD) :=
  let s := build xs
  let c := s.contour (xs.length + 2)
  let arr := s.arrows c
  let nv := s.vred.length
  let x2 := s.dtail s.act
  let d1 := bfsDist nv arr 0
  let d2 := revDist nv arr x2
  match d1[x2]! with
  | none => none
  | some len =>
    if len == 0 then some [] else
    let G := s.geoArrows arr d1 d2 len
    let N := s.mdarts.length + 2
    let rec go : ℕ → Option MD → List MD → List MD
      | 0, _, acc => acc.reverse
      | k + 1, start, acc =>
        let st := match start with | some z => firstIn s G N z | none => none
        match st with
        | none => acc.reverse
        | some d => go k (some (s.sig (s.alp d))) (d :: acc)
    some (go len (some s.startM) [])

def cmpLeftmost (xs : List Step) : ℕ × ℕ × ℕ :=   -- (agree, disagree, trivial)
  match leftmostArc xs, greedyArc xs with
  | some a, some g => if a == [] then (0,0,1) else if a == g then (1,0,0) else (0,1,0)
  | none, none => (0,0,1)
  | _, _ => (0,1,0)


def testF3 (xs : List Step) : Bool :=
  let s := build xs
  s.f3 (s.contour (xs.length + 2)) == xs

/-! ### Quiver on the red vertices, DLQG1 `sdp` -/
structure Vtx (xs : List Step) where
  v : ℕ
  isRed : (build xs).vred[v]? = some true

instance (xs : List Step) : Quiver (Vtx xs) where
  Hom a b := {x : MD // x ∈ (build xs).Edirs ((build xs).contour (xs.length + 2)) ∧
    (build xs).tailM x = a.v ∧ (build xs).hd x = b.v}

noncomputable example (xs : List Step) (a b : Vtx xs) : ℕ∞ := DirectedDistances.sdp a b

/-! ### Mated map (7.6) -/
def matedEdges (xs : List Step) : List (ℕ × ℕ) :=
  let s := build xs
  ((List.range s.edges.length).filterMap fun k =>
    match s.triOf (2 * k), s.triOf (2 * k + 1) with
    | some t1, some t2 => some (min t1.birth t2.birth, max t1.birth t2.birth)
    | _, _ => none).eraseDups

def matedFormula (xs : List Step) : List (ℕ × ℕ) :=
  let n := xs.length
  let ps := walkPos xs
  let L := fun k => (ps[k]!).1
  let R := fun k => (ps[k]!).2
  let ks := fun i j => List.range' i (j - i)
  ((List.range' 1 n).flatMap fun i => (List.range' (i + 1) (n - i)).filterMap fun j =>
    if (L (i-1) == L j && (ks i j).all (fun k => L j < L k)) ||
       (R (i-1) == R j && (ks i j).all (fun k => R j < R k)) || j == i + 1 then some (i, j) else none)

def matedOK (xs : List Step) : Bool :=
  let a := (matedEdges xs).mergeSort (fun p q => p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2))
  let b := (matedFormula xs).mergeSort (fun p q => p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2))
  a == b

/-! ### Orientation monotone in n (stable dart ids) -/
def EdirsMono (xs : List Step) : Bool :=
  xs.isEmpty ||
  let a := build xs.dropLast
  let b := build xs
  (a.Edirs (a.contour (xs.length + 1))).all fun x => (b.Edirs (b.contour (xs.length + 2))).contains x

/-! ### Generic intrinsic carrier (Def 2.4/2.5 data) and its contour -/
structure PMap (D : Type) where
  alp : D → D
  sig : D → D
  sigInv : D → D
  alp_invol : ∀ d, alp (alp d) = d
  sig_sigInv : ∀ d, sig (sigInv d) = d
  sigInv_sig : ∀ d, sigInv (sig d) = d

/-- Def 2.4 data: tree darts, corners `C¹, C²` (named by the dart following the corner clockwise),
marked vertex (a dart based at it) and marked half edge. -/
structure MData (D : Type) extends PMap D where
  tree : D → Bool
  tree_alp : ∀ d, tree (alp d) = tree d
  tree_full : ∀ d, tree d = true → alp d ≠ d
  c1 : D
  c2 : D
  vbar : D
  ebar : Option D

def MData.phi {D : Type} (m : MData D) (d : D) : D := m.sig (m.alp d)
def MData.cstep {D : Type} (m : MData D) (x : D) : D :=
  if m.tree x then m.sigInv (m.alp x) else m.sigInv x

/-- contour exploration: list of processed darts, from the state `σ⁻¹ c1` until the next state is `σ⁻¹ c2` -/
def MData.contour {D : Type} [DecidableEq D] (m : MData D) (fuel : ℕ) : List D :=
  let rec go : ℕ → D → List D → List D
    | 0, _, acc => acc.reverse
    | k + 1, x, acc =>
      let y := m.cstep x
      if y = m.sigInv m.c2 then (x :: acc).reverse else go k y (x :: acc)
  go fuel (m.sigInv m.c1) []


/-- quadrant excursions of length 2n -/
def quadExc : ℕ → List (List Step)
  | n => 
    let rec go : ℕ → Int → Int → List Step → List (List Step)
      | 0, l, r, acc => if l == 0 && r == 0 then [acc.reverse] else []
      | k + 1, l, r, acc =>
        [Step.e1, .e2, .n1, .n2].flatMap fun x =>
          let l' := l + x.vec.1
          let r' := r + x.vec.2
          if l' < 0 || r' < 0 || l' + r' > (k : Int) then [] else go k l' r' (x :: acc)
    go (2 * n) 0 0 []

def thm22 (xs : List Step) : Bool :=
  let s := build xs
  let c := s.contour (xs.length + 2)
  let n := xs.length / 2
  let fullE := ((s.mdarts.filter (fun x => !(s.isHalf x))).length) / 2
  fullE == n && (s.mdarts.filter (fun x => s.isHalf x)).length == 0 && s.lst.isEmpty && s.rst.isEmpty &&
    s.startM == s.endM && c.length == xs.length && sizeOf s == xs.length



/-- `ba` as the clockwise boundary segment from corner C¹ to corner C² -/
def TS.baSeg (s : TS) : List MD :=
  let rec go : ℕ → MD → List MD → List MD
    | 0, _, acc => acc.reverse
    | k + 1, x, acc => if x == s.endM then acc.reverse else go k (s.phiM x) (x :: acc)
  go (s.mdarts.length + 2) s.startM []

def baOK (xs : List Step) : Bool :=
  xs.isEmpty || (let s := build xs; s.baSeg == s.lst.reverse.map Sum.inl)


end D1
```

---------------------------------------------------------------------------------------------------

## Appendix B. Probe commands and results

All commands from `P = ~/directed-distance-ust`, after `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`:
`lake env lean .lake/probes/D1/<File>.lean` (harmless `getpwuid_r`/canonicalize warnings filtered). Probe
files were edits of the appendix file plus one battery each; `allWalks n` enumerates all `4^n` walks.

| Probe | Battery (as `#eval`) | Output |
|---|---|---|
| `A1` | `(List.range 9).map fun n => (allWalks n).all lemma23` | `[true ×9]` (n = 0..8) |
| `A1` | `(List.range 7).map fun n => (allWalks n).all eulerOK` (orbits of `rotCW` = `V`) | `[true ×7]` |
| `A2` | `testF3` with clockwise contour state | `[true,true,false,...]` (fails from n = 2: wrong direction; fixed in `A3`) |
| `A3` | `(List.range 9).map fun n => (allWalks n).all testF3` (`f3∘f2∘f1 = id`) | `[true ×9]`, 40 s |
| `A4` | `tpairOK`, n ≤ 7; `cycStats` (cycles of length ≥ 2): totals `(clockwise, cycles)` | `[true ×8]`; `[(0,0),(0,0),(0,0),(0,0),(0,4),(0,40),(0,307),(0,1952)]` |
| `A4` | `revStats` (reversed cycles, count clockwise) | `(0,0)...(4,4),(40,40),(307,307),(1952,1952)` |
| `A4` | `eulerM` for `m_n` (`n ≥ 1`) | `[true ×8]` (n ≤ 7) |
| `A5` | `stats fig6`, `stats fig9mid` | Fig. 6: `redV=6 |T|=5 black=3 half=2 |ba|=2 size=16 contourLen=16 arcs=(1,1,1,1) C1==C2:false`; Fig. 9 mid: `redV=6 |T|=5 black=2 half=6 |ba|=0 size=20 contourLen=20 arcs=(0,0,4,2) C1==C2:true` |
| `A6` | `lem213` (violations, paths tested) summed per length | `(0,0),(0,2),(0,15),(0,92),(0,502),(0,2586),(0,12788),(0,61558)` for n = 0..7 |
| `A7` | `convCheck ℓ r s 8` | six lines, all `ok=true`, e.g. `(1,0,1) W=[0,1,0,5,0,35,0,294,0] conv=same`, `(1,1,1) W=[0,0,2,0,16,0,140,0,1344]`, `(3,1,2) W=[0,0,0,0,0,0,6,0,120]`; 61 s |
| `A8` | `cmpLeftmost` summed `(agree, disagree, trivial)` per length | `(0,0,1),(2,0,2),(11,0,5),(50,0,14),(214,0,42),(892,0,132),(3667,0,429),(14954,0,1430)` |
| `B1` | `import DirectedDistances.DirectedPath.Distance`, `Quiver (Vtx xs)`, `sdp` | elaborates; `sdp : {V} → [Quiver V] → V → V → ℕ∞` |
| `B2` | `matedOK` (n ≤ 8), `prefStable` (n ≤ 7) | `[true ×9]`, `[true ×8]` |
| `B3` | `shiftOK w a` for all `a ≤ n`; `tpInj` | `[true ×8]`, `[true ×8]` (n ≤ 7), 107 s |
| `B4` | `contourPrefix` (n ≤ 8); `lastKind` over n = 5 | `[true ×9]`; six kinds: e1 red-ba visit, e2 half edge, n1 red non-ba (pop), n2 half edge, n2 paired (black 2nd crossing), n1 yellow ba (push) |
| `B5` | `dualTree` | `[false,true,true,true,true,true,true,true]` (false only for the empty walk) |
| `C1` | cycles including loops: `(clockwise, cycles, loops)` totals | `(0,0,0),(0,0,0),(0,1,1),(0,8,8),(0,54,50),(0,312,272),(0,1693,1386),(0,8688,6736)` |
| `C2` | `quadExc n` and `thm22` | `[(1,true),(2,true),(10,true),(70,true),(588,true),(5544,true)]` |
| `C3` | `baOK` (`baSeg = lst`) | `[true ×8]` |
| `Final2` | `EdirsMono` (n ≤ 7), `matedOK`, `tpairOK` (n ≤ 6), `stats fig6/fig9mid` | all `true`; same figure lines as `A5` |

Probe directory `.lake/probes/D1/` is deleted after this document is written (the only file created
outside it is this one). No `lake build` was run; no file under `DirectedUST/`, `.lake/packages/` or
`tools/ref/` was touched or read for dependence (S1's `tools/ref/mullin.py` was not used).
