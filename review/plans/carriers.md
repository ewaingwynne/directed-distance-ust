# D1: carrier design for the Mullin procedure, Mullin maps and their orientations (Revision 2)

Status: design spike (brief `briefs/D1-carrier-design.md`), nothing frozen. Revision 2 answers the audit
`review/audits/D1A.md` (verdict SOUND-WITH-GAPS), the source audits `S1.md`, `S2.md` and the orchestrator
decision AUTO-1 (route (b) granted; Lemma 2.19 on encoding walks; loop-freeness a lemma). Written against R0-R3
of `ERRATA.md` and `review/M0-dlqg1-api.md` §A. Every Lean fragment quoted here is a verbatim excerpt of
**Appendix A**, which elaborates as one module (`lake env lean`, Lean v4.36.0-rc2, Mathlib 9d581dff, module
system, imports DLQG1 `DirectedDistances.DirectedPath.Distance`). Appendix A now contains every evidence
battery of §2 (as definitions; the `#eval` lines are listed, with results, in Appendix B). All evidence is exhaustive
**for walks of length at most 7 or 8** (up to 65 536 walks per length) unless a different range is stated, plus the
figure walks the paper prints. Nothing here is a proof. The probe directory is deleted at the end.

Source locators are `paper.txt:Lx-Ly`; formulas were read from `prelim.tex`, `Cut_vertex.tex`, `Increments.tex`,
`Universality.tex`. Numbering below is the PDF numbering (TeX labels in brackets).

## Revision 2 changelog (what changed, per finding)

| Finding | Resolution in this revision | Where |
|---|---|---|
| **D1A-1 / S2-F1** Lemma 2.18 is false for ℓ ≥ 1 | The Boltzmann law is defined directly by (2.18): weight `4^{-|w|}` on `A_{ℓ,r}` = walks ending at their simultaneous running minimum `(-ℓ,-r)` (equivalently on intrinsic Mullin maps with the four boundary counts); never through `τ`. Candidate replacement statements (finiteness/positivity with the explicit bound `C ≤ 4^{ℓ+1}`, the true ℓ = 0 identity, the bijection `A_{ℓ,r} ↔ maps`) are elaborated (`IsA`, `boltzWeight`, `boltzC`, `boltzC_bounds`, `lem218_ell0`) and the printed claim has a decided counterexample. Counts `|A|` versus `F` (walks with `τ = n+1`) are re-run. | §4.1; App. A; App. B |
| **D1A-2** right map must exclude `ba ∖ P`; marks and corners | Cut rule made exact (left: `I` and non-`R̂` faces; right: `P` and `R̂` faces), marks `v̄ = x²`, `ē = ∅`, corners of `m^L`, `m^R` specified and **implemented** (`cutMaps`); 9 109 cut maps checked: size additivity, `f3`, `f2∘f1∘f3 = id` up to isomorphism (`isoCheck`), `IsMullin` of both cut maps, right object set excludes `ba ∖ P`, `S_L`/`S_R` membership, `Φ` injective. | Q5; §4.2; App. A `cutMaps`, `cutCheck`, `cutBattery` |
| **D1A-3** Def 4.1 (infinite geodesic maps) for k > 0 | Faithful definition on the **common refinement** `R` of `t` and `M̄` (blue/purple edges subdivided at midpoints, black half edges as edges) with `I_k` an explicit edge set of `R`; equivalent time rule for half edges at `x_k` (`h_j` left iff `j ≤ η_k`) stated as the lemma to prove; fan-contiguity of the old triangles at `x_k` checked (n ≤ 8). | Q7 |
| **D1A-4** dart-level decomposition at a time `a`, `E^cross`, Lemma 4.3 (4.5), Lemma 5.1 | Decomposition lemma stated and probed: `E_{0,a} = {q ≤ a}`; cross arrows are black `(p,q)` with `p ≤ a < q`, from a blue half edge of `m_{0,a}` to a purple half edge of `m_{a,n}`; interface lemma (S) on all darts; with empty red arc new darts at old vertices sit at `u_a` only and darts of `m_{a,n}` biject with new darts; empty blue arc ⇒ no cross arrow; contiguity at `u_a`. | Q7; App. A `decompOK`, `decompDarts` |
| **D1A-6 / S2-F2** shift lemma / window rule off by one for black edges | Corrected window rule: red `(b-1,b)`: `c ≤ a`; black `(a,b)`: `c < a`, `b ≤ d`. Checked on all `c ≤ d ≤ n ≤ 6`: 0 failures corrected, 2 672 with the printed rule. Erratum for `prelim.tex` L575 to be logged by the orchestrator. | Q3(b), Q7; App. A `windowOK` |
| **D1A-5** Def 3.7 predicate | Reworded: relative to the incoming dart, candidates are the arrows of `U_∞(x)`, start corner specified, stated with the eventual rotation functional along the path. | Q5 |
| **D1A-7** size-0 maps and canonical `v̄` | `MMap = point ∣ proper (MData)`; `MData` stores `v̄` as `vidx : ℕ` (index along `ba`), `ē` as `Option` of a half-edge dart; `f3` generic on `MData` agrees with the literal `f3` (all walks n ≤ 8, `f3rt`). The product count `(|ba|+1)(H+1)` of Lemma 2.10 is now right. | Q2; App. A `MData`, `MMap`, `f3rt` |
| **D1A-8** `ba` simple path in `IsMullin` | `MData.IsMullinB` has the clause; holds on all literal maps (n ≤ 7) and all cut maps. | §4.2; App. A |
| **D1A-9** Appendix A not self-contained | Batteries added to Appendix A and re-run: `eulerOK`, `convCheck`, `windowOK`, `tpInj`, `contourPrefix`, `lastKind`, `dualTree`, `prefStable`, plus the new ones. | App. A, App. B |
| **D1A-10** mated map is a multigraph | `matedKinds` keeps multiplicities with the kind (red/blue/green); formula `matedFormulaK` equals it as multisets, n ≤ 8; double edges occur (2 walks at n = 2). | Q8 |
| **D1A-11** missing planar helper lemmas | Added to Q4: "every face is dual-connected to the external face avoiding `P`" (checked, `cutStruct`) and interface lemma (S) (checked on all darts, `decompOK`). | Q4 |
| **D1A-12** statement choice | Lemma 2.19 candidate statement `lem219` (cross-multiplied conditional independence on encoding walks) elaborated. | §4.2 |
| S2-Q1, S2-Q2, S2-Q5, S2-Q7 | Leftmost := greedy (literal definition kept as lemma, 0 disagreements); left/right sets by flood fill over faces of `I`; Lemma 2.12(b) for `C¹ = C²` read as "every dart of the reversed boundary tour (half edges excluded) is oriented" (not probed); simple directed path = distinct vertices, k ≥ 1. | Q4, Q5 |

Loops (length-1 cycles) are now inside every cycle battery (`cycles` accepts `p.length ≥ 1`). Not resolved: nothing is
left open by D1A §5; the new design items (Def 4.1 for k > 0 on the refinement, `IsRotInf`) are definitions plus
obligations, not yet tested beyond what is listed in §2.

---------------------------------------------------------------------------------------------------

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
`C²`. The marked vertex is the index `vidx` along `ba`; `ē` is `Option` of a half-edge dart; the size-0 map is
a separate constructor. One generic type `MData` (intrinsic Def 2.4/2.5 data) carries contour, `f3`,
size; the literal map is `toM (build xs)`. Everything the brief lists as a *lemma* is a lemma: time pairs,
Lemmas 2.3/2.8/2.20, (3.1), (7.4)-(7.6) and `f3 ∘ f2 ∘ f1 = id`.

**Decisions taken by the orchestrator (AUTO-1) and used here.** Route (b) for Lemma 2.19: full Prop 2.7 for
intrinsic Mullin maps (Def 2.5 plus "`ba` is a simple path"), Lemma 2.19 stated on the encoding walks
`f3(m^L)`, `f3(m^R)`, loop-freeness a lemma.

**Corrections from the audits that change the design:** (i) Lemma 2.18 is false for ℓ ≥ 1, the Boltzmann law is
(2.18) on `A_{ℓ,r}` directly (§4.1); (ii) the right geodesic map does not contain `ba ∖ P` and the cut maps carry
the marks `v̄ = x²`, `ē = ∅` (Q5); (iii) the window rule for `E_{c,d}` inside `E_{0,n}` is `c ≤ a` for red and
`c < a` for black darts (Q3(b)); (iv) Def 4.1 for k > 0 needs the refined planar map (Q7).

**Evidence that the literal construction is the paper's object** (§2): `f3∘f2∘f1 = id` for all 4^n walks,
n ≤ 8 (also through the generic canonical-`v̄` `f3`); Lemma 2.3 for n ≤ 8; the Figure 6 and Figure 9-middle
walks reproduce the printed sizes, arcs and `C¹ = C²`; quadrant excursions of length 2n give exactly
`C_n C_{n+1}` maps (Thm 2.2 shape); time pairs, Lemma 2.13 (61 558 simple LV-to-UV paths for n = 7, no
violation), Lemma 2.11 (no clockwise cycle among 8 688 simple directed cycles for n = 7, loops included),
(7.6) with multiplicities, the corrected window rule and the decomposition at a time `a`; and, for the cut
maps, 9 109 checked `Φ`-instances with 0 failures. The independent Python oracle of D1A agrees with the
Lean definitions on all 21 845 walks of length ≤ 7 (D1A §2).

**Biggest risks.** (1) The combinatorial Jordan lemma (J) in genus 0 (needed for "clockwise", "left set",
Lemmas 2.11, 2.12, 2.16, 4.2): about 3 500 lines, medium. (2) Lemma 2.13: the topological proof must be
replaced by an interface/stack argument, high. (3) Intrinsic surjectivity and gluing (route (b)): 12-17 k lines,
highest. (4) Infinite maps and Def 4.1 (k > 0): the refined map and the eventual rotation, medium-high.

**Size.** About 27-30 k lines for M4 (Mullin procedure to Lemma 2.21, mated map, Def 4.1 and decomposition) and
12-17 k lines for M5 (intrinsic theory and Lemma 2.19). A parallel plan is in §3 Q9.

---------------------------------------------------------------------------------------------------

## 2. Evidence table (definitions in Appendix A, commands and outputs in Appendix B)

| Claim checked by `#eval` | Range | Result |
|---|---|---|
| Lemma 2.3 (counts of yellow, red, blue, purple stack darts = `-min L`, `L - min L`, ...) | all walks n ≤ 8 | true |
| `rotCW = φ∘α` has exactly `V` orbits (`eulerOK`) | n ≤ 6 | true |
| Euler char `V - E + F = 2` of `m_n` (half edges as pendant darts, `F` = `φ̂`-orbits) | n ≤ 7 | true |
| `build` prefix-stable in `vred`, `edges`, `tris` (`prefStable`) | n ≤ 7 | true |
| **Prop 2.7** `f3 ∘ f2 ∘ f1 = id`: literal `TS.f3` and generic canonical-`v̄` `MData.f3` (`testF3`, `f3rt`) | all walks n ≤ 8 | true, true |
| contour of `m_{n-1}` is a prefix of the contour of `m_n`, length `n` (`contourPrefix`); last dart is one of six kinds (`lastKind`) | n ≤ 8; n = 5 | true; six kinds |
| time pairs: `a < b`, edge from `u_a` to `u_b` (`tpairOK`); pair determines the arrow (`tpInj`, n ≤ 8); `E_n ⊆ E_{n+1}` (`EdirsMono`) | n ≤ 7 | true |
| `ba` = `φ̂`-segment `C¹ → C²` (`baOK`); `ba` is a simple path (`baSimple`) | n ≤ 7; n ≤ 8 | true |
| `IsMullinB` (Def 2.5 + simple `ba`) of the literal maps / of both cut maps | n ≤ 7 / 9 821 `A`-walks (ℓ,r ≤ 3, n ≤ 8; ℓ = 0 trivially) | true / true |
| Lemma 2.11: no clockwise simple directed cycle (`cycStats`, loops included) | n ≤ 7: 8 688 cycles (6 736 loops) | 0 clockwise |
| sanity of `isCW`: reversed cycles are all clockwise (`revStats`) | n ≤ 7: 8 688 | all |
| Lemma 2.13: time pairs chain on every simple directed LV-to-UV path (`lem213`) | n ≤ 7: 61 558 paths | 0 violations |
| dual tree: faces of `m_n` = {ext} + one per black edge (`dualTree`) | n = 1..7 | true |
| **corrected window rule** `E_{c,d}` (time labels) = `{E_{0,d}: red c ≤ a; black c < a}` (`windowOK`) | all `c ≤ d ≤ n ≤ 6` | 0 failures; **printed rule: 2 672 failures** |
| decomposition at a time `a`: `E_{0,a}`, cross arrows blue→purple, interface (S) on all darts, `u_a` rule, contiguity at `u_a` (`decompOK`) | n ≤ 7, all `a` | true |
| dart-level decomposition: empty red arc ⇒ new darts biject with `m_{a,n}`; empty blue arc ⇒ no cross arrow (`decompDarts`) | n ≤ 7, all `a` | true |
| Def 4.1 (k > 0): triangles at `x_k` of birth ≤ η_k are one rotation interval (`fanContig`) | n ≤ 8, all `k` | true |
| (7.6) with multiplicities and kinds (`matedMulti`); set version `matedOK`; multi-edges occur (`hasMulti`) | n ≤ 8 | true; true; counts 0,0,2,16,92,... |
| leftmost (clockwise boundary arc of the union of geodesics) = greedy (`cmpLeftmost`) | n ≤ 7: 19 790 nontrivial | 0 disagreements |
| `A_{ℓ,r}[n]` = quadrant walks `0 → (ℓ,r)`; `F_{ℓ,r}[m]` = walks with `τ = m+1` | (ℓ,r) ∈ {0,1,2}², m ≤ 8 | `F = A` iff ℓ = 0; `F ≠ A` for ℓ ≥ 1 |
| `Σ_{n≤N} A[n]4^{-n} < 4^{ℓ+1}` (`Cnum`) | five (ℓ,r), N ≤ 8 | true |
| cut maps (`cutBattery`): size additivity, `f3` length = size, `f2∘f1∘f3 = id` up to iso, `S_L`/`S_R` membership, right set excludes `ba ∖ P`, face reach avoiding `P`, `Φ` injective | `A`-walks, 1 ≤ ℓ ≤ 4, 0 ≤ r ≤ 4, n ≤ 8: 9 109 | 0 failures in each |
| Lemma 2.19 counting `W = conv(A,B')` (`convCheck`) | six (ℓ,r,s), n ≤ 8 | exact equality |
| Fig. 6 walk | | size 16, 6 red vertices, `|ba| = 2`, arcs (1,1,1,1), `C¹ ≠ C²` |
| Fig. 9 middle (20 steps, `prelim.tex` below Def 2.6) | | size 20, `C¹ = C²`, `ba` trivial |
| Thm 2.2 shape: quadrant excursions of length 2n | n ≤ 5 | counts 1, 2, 10, 70, 588, 5544; `n` edges, no half edges, `ba` trivial, `C¹ = C²` |

Not tested: Figure 9 right (22-step walk not legible), Def 4.1 itself on the refined map, `IsRotInf`/infinite
geodesics beyond finite prefixes, Lemma 2.12(b) in the `C¹ = C²` reading (S2-Q5), (J) and (S) are only tested.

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

*Generic carrier shared with the intrinsic theory (needed for §4), revised (D1A-7):* `PMap` / `MData` /
`MMap` (Appendix A). `PMap` is `α` (involution, fixed points = half edges), the clockwise rotation `σ` and
its inverse; the laws are a predicate `PMap.Laws` (so the literal instance needs no proofs in a probe; in
production they are fields or part of `IsMullin`). `MData` adds `tree : D → Bool` (an `α`-invariant set of
non-half-edge darts), the corners `c1, c2` (the dart following the corner clockwise), **`vidx : ℕ` = the
number of `ba` edges before `v̄`** (so `v̄` is canonical: the vertex at index `vidx` along `ba`, with
`0 ≤ vidx ≤ |ba|`), and `ebar : Option D` (a half-edge dart or `none`; canonical because a half edge is one
dart). `MMap D = point ∣ proper (m : MData D)` where `point` is the size-0 map (a Boltzmann sample for
ℓ = r = 0, the left cut map when `x¹ = x²`; encoding walk `[]`). Contour, `baSeg`, `restSeg`, `f3` and `sizeG`
are defined once on `MData` (`f3` classifies by position along `ba` relative to `vidx`, by position among the
boundary half edges from `C²` relative to `ebar`, and by first/second visit otherwise: literal Def 2.6).
The literal map is `TS.toM (build xs)` with `D` a subtype of `ℕ ⊕ ℕ`; `f3rt` checks `f3 (mullinMap xs) = xs`
for all walks n ≤ 8. With a canonical `v̄` the fibre of `(M̄,T,C¹,C²)` over the markers has exactly
`(|ba|+1)(H+1)` elements (`H` = number of half edges), as Lemma 2.10 needs.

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
`(b-1,b)`, a black one has step `b = (0,-1)`, `tpair` is injective on `E`, and the **corrected window rule** (S2-F2 / D1A-6): the arrows of `E_{c,d}`
(built from the shifted walk and carried by time labels) are exactly the arrows of `E_{0,d}` with, for a red
dart `(b-1,b)`: `c ≤ a` (equivalently the triangle `Δ_b` has `c < b`), and for a black dart `(a,b)`:
`c < a` and `b ≤ d` (the triangle of step `a` must lie in `(c,d]`). The printed rule
(`prelim.tex` L575: `c ≤ a < b ≤ d` for both kinds) is false for black darts with `a = c` (smallest example
the walk `NS`, `c = 1`, `d = 2`: the black edge `(1,2)` needs the step-1 triangle, which is not in `m_{1,2}`);
`windowOK` checks the corrected rule on all `c ≤ d ≤ n ≤ 6` (0 failures) and the printed rule fails 2 672 times.
Lemma 2.21 (`lem:disjoint orientation`) is unaffected. Injectivity of `tpair` is part of the same battery. Proof by the
contour correspondence of (a): the time at which `x` (resp. `α̂ x`) is processed is `b` (resp. `a`).
(c) **Lemma 2.10** (L1204): second claim immediate; the *first* claim (conditional uniformity of `v̄`, `ē`) is
a counting statement about the fibre of `(M̄, T, C¹, C²)`, hence needs that the marker-changed
tuples are again literal maps: this is another consumer of the intrinsic surjectivity (granted by AUTO-1).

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
* *Left and right sets* of `I = ba ∪ P` (Def 2.15), **corrected (D1A-2)**: `R̂(I)` = faces of `M̄` reachable
  from the external face across edges not in `I`. An edge or half edge `e ∉ I` belongs to the left set iff
  its face(s) are not in `R̂(I)`, and to the right set iff they are in `R̂(I)`; edges of `I` are in the left
  set; edges of `P` are in **both** sets; edges of `ba ∖ P` are in the **left set only** (the external face
  lies in `R̂`, but the paper's right set is `P ∪` the open unbounded component of `ℂ∖I`, which does not contain
  `ba ∖ P`); a vertex is left if it is on `I` or lies in a left face, right if it is on `P` or lies in an `R̂`
  face. "Bounded connected components of `ℂ∖I`" never appears. Implemented as `cutMaps`
  (`DL`, `DR`: darts of the two cut maps; rotation restricted by `firstIn`).

**(J) Combinatorial Jordan lemma** (infrastructure `PlanarMap/Jordan.lean`): for a connected genus-0
map and a simple cycle `C`, the faces split into two classes `L̂(C)`, `R̂(C)` with `L̂ ∩ R̂ = ∅`, and
adjacent faces across a non-`C` edge lie in the same class. Two routes: (R-a) through Euler's formula
(restrict to the submap `C`, which has exactly two faces; each face of `M̄` lies in one of them) or
(R-b) by induction along the procedure using the dual-tree property (faces of `m_n` = {ext} ∪ black
edges; checked n ≤ 7). Size 1 500-2 500 lines, medium risk; used by 2.11, 2.12, 2.16, 4.2, the leftmost
geodesic and the cut maps.

**Helper lemmas (D1A-11).** (H1) *Faces of the left set are dual-connected to the external face by a path
avoiding `P`* (they cross `ba` edges): needed in Lemma 2.16 to conclude that the closed curve `P[x,x'] ∪ S`
has the external face on its left; checked (`cutStruct`: with only `P`-edges removed, all faces are reachable).
(H2) *Interface lemma (S)*: every dart of `m_n` born after `a` whose base is a vertex of `m_a` is based in
`V̄(m_a) = UV`, and at `u_a` only when the red arc of `t_a` is empty (checked on all darts, n ≤ 7, `decompOK`).

**Per lemma** (statement numbers as in the PDF; TeX labels in brackets):

| Lemma | planar notion in the statement | proof route on this carrier | needs |
|---|---|---|---|
| 2.11 [no clockwise directed cycle], L1223 | "clockwise simple cycle" | The paper's argument with faces. Crossing dart `z` moves the contour from `face (α̂ z)` to `face z`; the first crossing of a black edge (its `E`-dart) goes right to left; classes `L̂,R̂` of `C` are closed under non-`C` crossings; the contour starts in the external face; if the external face is in `L̂`, the first time the contour enters `R̂` is the second crossing of some `C`-edge, whose first crossing happened earlier in `R̂`: contradiction. A non-tree edge exists in every simple cycle (`T` acyclic) and the contour crosses it. | (J); contour = the list of Q3; first-crossing lemma |
| 2.12 [no cycle determines orientation], L1249 | fundamental cycle `I_e = e ∪ B_e`, "clockwise order of `I_e`", ccw boundary arc | `B_e` = tree path (unique in `T`); orient `I_e` clockwise (external face on the left); local dart fact: a `ba` dart has the external face on its left, so `B_e` traversed clockwise is a directed path in both orientations (uses (J)); requirement (4) then forces `e` against it. Second claim: the ccw arc of `∂` from `x¹` to `x²` is `E`-directed (cases cut edge in `ba`, tree edge outside `ba`, non-tree edge via `I_e`). | (J), 2.11 |
| 2.13 [aj bj increasing], L1350 | "closure of bounded component of `ℂ∖I`", "point set `I`", "topological reasons" | Replace the point-set argument by the **interface lemma (S)**: in `m_n`, an edge between `V(m_b)` and its complement has its `V(m_b)`-endpoint in `UV(m_b)`, and an arrow with `a' ≤ b < b'` leaves a half edge of `∂^R m_b` (stack discipline: future steps touch only stack tops). With (S), the two cases `a_{j+1} < b_{j+1} ≤ b_j` and `a_{j+1} < b_j < b_{j+1}` are handled by: the first produces a clockwise simple directed cycle in `m_{b_j}` (first hitting vertex of the remaining path on `∂m_{b_j}`) and contradicts 2.11 *applied to `m_{b_j}`*, available because `E_{b} ⊆ E_n` (checked); the second needs non-crossing of black edges (parenthesis structure of the stack) to exclude. | (S), 2.11, `E_b ⊆ E_n`, non-crossing lemma |
| 2.16 [ST in left and right], L1537 | left/right sets, "segment `S` of the branch" | `T^L` has no cycle, no half edge, spans `V(m^L)`; connectivity: if the branch from `x²` leaves `m^L` then a segment `S` outside `ig` with doubly oriented edges closes a clockwise cycle with a piece of `ig`; contradict 2.11 (here the cycle is shown clockwise from (J), (H1) and the definition of the right set). | (J), (H1), 2.11, Q5 definitions |
| 3.2 [boundary cut vertex], L2005 | none ("path in `m_{0,∞}`") | **Purely graph-theoretic invariant, no topology**: at a critical time `n` (`L(n) = min L`, `R(n) = min R` up to `n`; (3.1)) both arcs `∂^L`, `∂^R` are empty, so every `M̄`-edge created later has both ends in `{u_n} ∪ {vertices born after n}` (new red edges attach to `u_n` or to later vertices; later pops only touch later red edges; black edges pair half edges of later triangles). Hence every path from old to new passes `u_n`. ~300 lines. | WF invariant + (3.1) = Def 3.3 |
| 3.11 [every geodesic into two parts], L2227 | none | already time-pair based: from 2.13, split at the first `T` with `b_T > n`. | 2.13, 3.2, shift lemma |
| 4.2 [geodesic in submap], L2504 | "clockwise directed simple cycle in `m_{0,η_k}`" | as in the paper, with 2.11 on the finite map `m_{0,η_k}` and the first-edge facts of the stack; `x_{-k}` is born at `τ_k`. | 2.11, 3.11, `E_{0,n}` monotone |
| 2.20, 2.21 [infinite boundary / disjoint orientation] | none | 2.20 = Lemma 2.3 plus stability of stack bottoms; 2.21 = time pairs with `b ≤ a` versus `a' ≥ a`, injectivity of `tpair`. | Q3(b), Q7 |
| 3.1, 3.3 (definitions) | `u_n ∈ ∂_L t_{0,∞}` | `∂_L t_{0,∞} := ⋃_n` yellow arcs (vertex ids stable); critical iff `u_n` yellow-arc vertex and `v_n` purple-arc vertex; lemma `critical n ↔ L(n)=min L ∧ R(n)=min R` (L2020 eq (3.1)). | Q1, Q7 |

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
  (`geoArrows`, `bfsDist` standing in for `sdp` in the probe). The union `U` is the submap with these edges
  (and their reverses), rotation inherited from `σ̂` (`firstIn`: the first `U`-dart in rotation order).
* **Leftmost directed geodesic (Def 2.14)**, S2-Q1: *defined* as the greedy path (below); the literal
  definition (clockwise boundary arc of `U` from `x¹` to `x²`, the `φ_U`-segment from the first `U`-dart
  clockwise after the sector `C¹` to the first one after `C²`, `leftmostArc`) is kept as a lemma and the two
  agree on all walks n ≤ 7 (0 disagreements, 19 790 nontrivial instances). **Greedy**: starting with `C¹`, at
  each step take the first geodesic *arrow* in clockwise order after `α̂` of the previous dart (`greedyArc`).
  Proof route for the equivalence: induction along the arc; the only non-arrow darts of `U` are reverses.
* **Cut maps (Def 2.15), exact.** Given a directed geodesic `P` from `x¹` to `x²` (any simple directed path
  works, S2): `I = ba ∪ P` as undirected edges, `R̂(I)` as in Q4. Objects (vertices, edges, half edges):
  left `= I ∪ {e ∉ I : faces ∉ R̂}`, right `= P ∪ {e ∉ I : faces ∈ R̂}` (so `ba ∖ P` is **not** in `M̄^R`).
  `M̄^L`, `M̄^R` carry the restriction of `(σ̂, α̂)` to their dart sets (first dart of the set in clockwise order).
  `T^L = T ∩ M̄^L`, `T^R = P ∪ (T ∩ M̄^R)` (`P` may use black edges, which become tree edges of `m^R`).
  Orientations: `E^L = E ∩ M̄^L`, `E^R = E ∩ M̄^R` with the edges of `P` singly oriented along `P`.
  **Marks and corners of the cut maps**: `m^L = (M̄^L, T^L, C^{1,L}, C^{2,L}, x², ∅)` with
  `C^{1,L}` named by the first dart of `ba` (bottom of the left stack), `C^{2,L} = φ_L(last dart of ba)`,
  `vidx = |ba| = ℓ` (so `v̄ = x²`, `#∂^L = 0`), `ebar = none`; `m^R = (M̄^R, T^R, C^{1,R}, C^{2,R}, x², ∅)` with the
  same rule for `P` (`vidx = |P| = s`). Degenerate case `x¹ = x²`: `I = {x¹}`, left = the point map, right = `m`
  (`MMap.point`, encoding walk `[]`), `Φ` is the identity on the right factor.
  Implemented as `cutMaps`; `cutCheck` verifies, for each `A`-walk: `f3(m^L)`, `f3(m^R)` have length `size`,
  `s(m) = s(m^L) + s(m^R) - s`, and `m^L ≅ f2f1(f3 m^L)`, `m^R ≅ f2f1(f3 m^R)` (this *is* the surjectivity
  statement on these maps, checked by `isoCheck`: a bijection of darts commuting with `α`, `σ`, `tree`,
  `C¹, C²`, `vidx`, `ebar`). 9 109 maps, 0 failures. The orientation identities `E^L = E_{m^L}`,
  `E^R = E_{m^R}` are lemmas via 2.11 + 2.12 and were checked by D1A.
* **Infinite (Def 3.7), D1A-5.** Predicate, not choice. Work in `m_{0,∞}` with the eventual rotation `IsRotInf`
  (Q7). `IsInfGeodesic P x`: every finite prefix of the arrow sequence `P` from `x` is a geodesic.
  `U∞(x)`: the arrows that are some `P i` of some infinite geodesic from `x`. The start sector of `x = x_k` is the
  external-face corner at `x_k` containing the dart `∂_L`-incoming (for `k ≤ 0`, the corner after the arrow
  `x_{k+1} → x_k`) or the green dart `λ_{η_k}` (for `k > 0`). `IsLeftmostInfGeodesic P x` :=
  `IsInfGeodesic P x ∧` the first arrow `P 1` is the first element of `U∞(x)` in clockwise order after the
  start sector `∧ ∀ i ≥ 1`, `P (i+1)` is the first element of `U∞(x)` in clockwise order after `α̂ (P i)`,
  where every vertex of `P` has a functional `IsRotInf`. This is the boundary arc of the union of all infinite
  geodesics from `x` having the union on its right ("relative to the incoming dart", arrows of `U∞(x)`, not
  "darts that start some infinite geodesic"). Cor 3.8 is `∃! P, IsLeftmostInfGeodesic P x_k`, proved via
  boundary cut vertices (`Cut_vertex.tex`, proof of Cor 3.8).

### Q6. Lemma 2.19 under R1 / AUTO-1: see §4.

### Q7. Infinite maps (§2.7, L1817-1950), Def 4.1 and decompositions

* Walk: `Z : ℕ → Step`; `t_{0,n} = build (take n Z)`; `build` is append-only, so `t_{0,n}` is an initial segment of
  `t_{0,n+1}` in `vred`, `edges`, `tris` (`prefStable`) and the dart ids of `M̄` are stable: the maps are an
  **increasing union** in the literal sense. Recolouring is a view (`yellow ↦ red`, `purple ↦ blue`).
* Orientation `E_{0,∞} := ⋃_n E_{0,n}` (total; monotone, `EdirsMono`); the FUIST map is `m_{0,∞}` minus half edges
  (R1); `Quiver` instance as in Q3. `x_{-k}`, `y_k`: bottoms of the yellow/purple arcs (stable), `τ_k`, `η_k` hitting times
  (`Option ℕ`), `x_k` (k ≥ 1) = red vertex of `Δ_{η_k}`. Theorems quantify over the a.s. event `(2.27)`.
* **Window rule and the embedding of `m_{a,b}`** (corrected, D1A-6): see Q3(b). The time-label map is a well-defined
  injection of vertices and carries `E_{c,d}` onto the window of `E_{0,d}`; `m_{a,n}` is *not* a subcomplex of
  `m_{0,n}` (a `(-1,0)` that pushes yellow in the shifted construction pops an old red edge in the full one).
* **Decomposition at a time `a` (D1A-4; supports Lemma 4.3 (4.5), the identities after Lemma 4.4, Lemma 5.1, `E^cross`).**
  Write `m_{0,n}` for the map at stage `n ≥ a`. (i) *Old part*: `E_{0,a} = {arrows of E_{0,n} with q ≤ a}` and the
  darts of `M̄_{0,a}` are the darts of `M̄_{0,n}` of birth `≤ a` (stable ids). (ii) *New part*: the arrows of
  `E_{a,n}` (shifted, by time labels, corrected window). (iii) *Cross arrows* `E^cross_a`: the black arrows with `p ≤ a < q`;
  each is a blue half edge of `m_{0,a}` (in `∂^R t_a`) paired with a purple half edge `∂_R` of `m_{a,n}` (checked:
  `inr p` is an unpaired blue half edge of `m_{0,a}` and `inr (q-a)` an unpaired purple half edge of `m_{a,n}`).
  (iv) *Interface lemma (S)*: darts born after `a` at vertices of `m_{0,a}` are based in `V̄(m_{0,a})`; **if
  `∂^L t_a = ∅` (the case `a = τ_k`)** they are based at `u_a` only, the new darts of `m_{0,n}` are in bijection
  (time labels) with the darts of `m_{a,n}` (`decompDarts`), and the old darts at `u_a` form one interval of the
  rotation (contiguity: the new part is inserted at the corner `C²` of `m_{0,a}`); **if `∂^R t_a = ∅`
  (`a = η_k`)** there is no cross arrow. All checked for all walks n ≤ 7 and all `a` (`decompOK`,
  `decompDarts`). The paper's unions `M̄^{-k,R}_{0,∞} = M̄^R_{τ_k,∞} ∪ M̄_{0,τ_k}` etc. are then statements about
  dart sets with the half-edge pairing across the cut; the rotation compatibility at `u_a` is the contiguity
  statement.
* **Def 4.1 (infinite geodesic maps), D1A-3.** For `k ≤ 0` the curve `I_k = P_k ∪ (red arc of ∂_L from x_k to ∞)` consists
  of `M̄`-edges and the flood-fill rule of Q4 applies in `M̄_{0,∞}` (with the eventual rotation). For `k > 0`, `I_k`
  contains the green edge `λ_{η_k}`, the blue arc `y_k → y_0`, `λ_0` and the yellow arc: objects of `t_{0,∞}`. Faithful
  definition: let `R` be the **common refinement** of `t` and `M̄`: vertices = red vertices, blue vertices, midpoints
  of blue/purple edges; edges = red/yellow edges, green edges, the two halves of each blue/purple edge, and, for
  each blue/purple triangle, the black half edge from its red vertex to the midpoint. `R` is a planar map with the
  same dart-level data as `TS` (`phi`, `rotCW`, append-only), its faces are the sub-triangles. `I_k` is a set of
  `R`-edges: `P_k` (a black edge of `P_k` is the pair of black half edges through its midpoint, locally
  crossing the blue edge), `λ_{η_k}`, the blue halves on the arc `y_k → y_0` (boundary blue edges of
  `t_{0,η_k}`), `λ_0`, the yellow arc. The left set is `I_k` plus the `R`-faces not reachable from the external
  face across non-`I_k` edges; objects of `M̄_{0,∞}` (vertices, edges, half edges) are read from `R`. This is the
  same flood-fill definition as in Q4, one level finer. **Lemma to prove (remark (2) after Def 4.1)**: a half
  edge `h_j` at `x_k` is in `M̄^{k,L}` iff `j ≤ η_k` (equivalently it lies in a blue triangle of
  `t_{0,η_k}`), all others are in `M̄^{k,R}`. Support: at `x_k` the corners of triangles with birth `≤ η_k` form a single rotation interval
  (`fanContig`, all `k`, n ≤ 8), so `λ_{η_k}` and the first arrow of `P_k` cut the rotation at `x_k` into exactly
  the old and the new fan. Size ≈ 800-1 200 lines on top of Q4; the `infiniteGeodesicMap` anchor depends on it.
* **Eventual rotation** (Q5): `IsRotInf e e' := ∃ N, ∀ n ≥ N, σ̂_n e = e'` as a relation; functional once every
  vertex is active finitely often (a consequence of `(2.27)`); faces, `U∞`, Def 3.7, Def 4.1 hypotheses use it.
  Statements needing `(2.27)`: Thm 1.5, Cor 3.8-3.10, existence of `x_{-k}, y_k, x_k`; Lemma 3.2 does not.

### Q8. Discrete mated map `t*_{0,n}` (§7.1, L4200-4240; (7.4)-(7.6), L4390-4425)

**Definition (literal)**: vertices `{1..n}` (triangles `Δ_j`), with **one edge for every edge of `t_n` that has both
darts in triangles `Δ_i`, `Δ_j`** (the dual cubic map minus the external face and its incident edges): a
**multigraph** (D1A-10), `matedKinds`; `E*` = the edges `i* → j*` with `i < j`. Double edges occur (the walks
`EW`, `NS`: shared red/blue edge and the green edge; `hasMulti` counts 2, 16, 92, 464, ... walks for n = 2, 3, 4, 5, ...).
All consumers (Prop 7.1, `SDP`) are insensitive to multiplicity; the Lean quiver is built on the *set* of pairs
(`Hom i j` a `Prop`-valued edge relation) and the multigraph facts are kept as a remark. **(7.4)-(7.6) are lemmas**:
the multiset of `(i,j,kind)` over the edges of `t_n` equals the multiset of `(i,j,kind)` over the three conditions
`L(i-1) = L(j) < min_{i≤k≤j-1} L(k)` (kind red), the `R` analogue (blue), `j = i + 1` (green) (`matedFormulaK`,
`matedMulti`, n ≤ 8); the set version `matedOK` also holds. Proof: the red edge created at step `i` is popped at
the first `j > i` with `L(j) = L(i-1)` (Lemma 2.3), the green case is `λ_i` shared by `Δ_i, Δ_{i+1}`. ~600 lines. The induced
maps `t*_{i,j}` are the induced subgraphs on `{i+1..j}`. Prop 7.1 uses time pairs (Q3(b)), Lemma 2.13 (7.3) and the
degree event `E_n`.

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
| `Geodesic/{Def,Greedy,Cut,Refined,InfCut}.lean` | Defs 2.14, 2.15, 3.7, 4.1 (refined map `R`, `IsRotInf`), greedy lemma, Lemma 2.16 | 4 800 | Topology |
| `Infinite/{Maps,Embedding,Boundary,Decomp}.lean` | `m_{0,∞}`, `m_{a,b}`, corrected window rule, decomposition at a time `a`, `E^cross`, Lemmas 2.20, 2.21, 3.2, 3.11, `x_k, y_k` | 3 800 | Orientation |
| `Mated.lean` | `t*`, (7.4)-(7.6) | 1 000 | Triangulation |
| **M4 total** | | **≈ 29 500** | |
| `Intrinsic/{Def,Peel,Surj}.lean` | `IsMullin` (Def 2.5 + simple `ba`, point case), peeling, `f2∘f1∘f3 = id` (AUTO-1) | 6 000-8 000 | Bijection, Planar |
| `Glue.lean`, `Phi.lean` | cut/glue, `Φ`, `Φ⁻¹`, size additivity (2.25), Lemma 2.19 | 6 000-9 000 | Intrinsic, Geodesic |
| **M5 total** | | **≈ 12 000-17 000** | |

Parallel plan (two workers at a time): after `Basic/Procedure` land, worker A does
`Triangulation/*` then `MapOfTri`; worker B does `Planar/*` (independent) and `Mated.lean`. Then A:
`Contour`, `Bijection`, `Orientation`; B: `Topology`. Then `Geodesic` (A or B) and `Infinite` (the
other). M5 after `Geodesic`; `Intrinsic/Peel` can start as soon as `MData` and `Bijection` exist.

---------------------------------------------------------------------------------------------------

## 4. The Boltzmann law and Lemma 2.19 (AUTO-1: route (b) granted)

### 4.1 The Boltzmann law, corrected Lemma 2.18 (D1A-1 / S2-F1)

**The printed Lemma 2.18 is false for ℓ ≥ 1.** Definition 2.17 weights *every* Mullin map with
`#∂_L = ℓ, #∂_R = r, #∂^L = #∂^R = 0` by `4^{-n}`, i.e. every walk that ends at its simultaneous running minimum
`(-ℓ,-r)`: `A_{ℓ,r}`. The conditioned-walk law of Lemma 2.18 only charges the walks of `A_{ℓ,r}` that have **no earlier**
`τ`-time (an index `m` with `L(m) = min_{j<m} L(j) - 1` and `R(m) = min_{j≤m} R(j)`). Smallest counterexample
`(ℓ,r) = (1,0)`, `w = [(-1,0)]`: `w ∈ A_{1,0}` and `tauBefore w` holds, hence it has probability 0 under the
conditioned law and `C_{1,0} ≠ 4 P[E_{1,0}]` (Lean: `example : isW 1 0 [.n1] = true ∧ tauBefore [.n1] = true := by decide`).
Re-run counts by length (Appendix B, `Acount`, `Fcount`, `quadCount`), `A = F` coefficientwise exactly when ℓ = 0:

| (ℓ,r) | `A[n]`, n = 0..8 | `F[n]` |
|---|---|---|
| (0,0) | 1,0,2,0,10,0,70,0,588 | same |
| (0,1) | 0,1,0,5,0,35,0,294,0 | same |
| (1,0) | 0,1,0,5,0,35,0,294,0 | 0,0,0,1,0,11,0,114,0 |
| (1,1) | 0,0,2,0,16,0,140,0,1344 | 0,0,0,0,2,0,30,0,376 |
| (2,1) | 0,0,0,3,0,35,0,378,0 | 0,0,0,0,0,2,0,41,0 |

and `A_{ℓ,r}[n]` equals the number of quadrant walks `0 → (ℓ,r)` of length `n` (time reversal, `quadCount`), all rows checked.

**Definition (replaces "via Lemma 2.18").** `boltzmannMullin ℓ r` is the measure on `A_{ℓ,r}` (equivalently on
intrinsic Mullin maps with the four boundary counts, through the bijection of Prop 2.7 once AUTO-1 holds) with
weight `4^{-|w|} / C_{ℓ,r}`, `C_{ℓ,r} := Σ_{w ∈ A_{ℓ,r}} 4^{-|w|}`. Elaborated: `IsA`, `boltzWeight`, `boltzC`.

**Candidate statements replacing the anchor "Lemma 2.18"** (elaborated, Appendix A):
1. *(finiteness and positivity)* `boltzC_bounds : ∀ ℓ r, 0 < C_{ℓ,r} ∧ C_{ℓ,r} ≤ 4^{ℓ+1}`. Proof sketch: by time reversal
   `C_{ℓ,r} = Σ_n 4^{-n}·#{quadrant walks 0 → (ℓ,r)} = G(0,(ℓ,r))`, the Green function of the simple walk killed on leaving
   the quadrant. Positivity: one path `0 → (ℓ,r)`. Upper bound: `G(0,x) ≤ G(x,x) = 1/(1-p)` where `p` = probability to return to
   `x` before leaving the quadrant, and `p ≤ 1 - 4^{-(ℓ+1)}` because `ℓ+1` steps `W` from `x` leave the quadrant without returning
   (`Cnum`: `Σ_{n ≤ N} A[n]4^{N-n} < 4^{ℓ+1}·4^N` checked for five `(ℓ,r)`, `N ≤ 8`; e.g. `(0,0)`: 77 996 vs 262 144 at `N = 8`). (The audit's "≤ 2" argument is only for ℓ = r = 0.)
2. *(the true content of the paper's later use, `lem:existence of Boltzmann Mullin map`)* the Mullin bijection restricts to a
   bijection `A_{ℓ,r} ↔ {maps with the four boundary counts}` (immediate from `f3∘f2∘f1 = id` plus Lemma 2.8) and
   `size = |w|`; the law of the map `m` of `Z|[0,τ_m]` given `Z|[τ_m,∞)`, for `τ_m` the simultaneous-running-minimum time, is this Boltzmann
   law (a strong Markov statement for the walk, lives in the M6/M7 packets).
3. *(the true ℓ = 0 identity)* `lem218_ell0 : ∀ r w, IsA 0 r w → tauBefore w = false`, hence for ℓ = 0 the conditioned
   law of Lemma 2.18 is Boltzmann(0,r) and `C_{0,r} = 4 P[E_{0,r}]`. (Checked: `A = F` for ℓ = 0.)

Lemma 2.19 uses only the weights of Def 2.17, not Lemma 2.18; the paper's main line is unaffected. The orchestrator logs
the erratum and replaces the PLAN anchor list entry "Lemma 2.18" by statements 1 and 3 (statement 2 is a walk-law statement).

### 4.2 Lemma 2.19 on encoding walks

**What the proof needs** (prelim.tex): (i) `m^L`, `m^R` are Mullin maps in the intrinsic Def 2.5 sense with orientations
`E^L = E_{m^L}`, `E^R = E_{m^R}` (Lemma 2.12 uniqueness + Lemma 2.11); (ii) `Φ : S_W → S_L × S_R` is a bijection
(inverse: glue along the geodesic); (iii) `s(m) = s(m^L) + s(m^R) - s` (2.25) and weights `4^{-s}`.

**Route (b), granted by AUTO-1** (route (a), walk-level surgery, stays rejected: the counting identity shows a bijection exists,
but verifying a surgered walk encodes the cut maps is as hard as (b) without a safety net).

1. **`IsMullin (m : MData D)`** = Def 2.5 plus the S1-P2 repair: `PMap.Laws`, `tree` `α`-invariant without half edges,
   `V - E + F = 2` (genus 0), `T` a spanning tree (`|T edges| = V - 1`, connected), `C¹, C²` corners of the same face
   (the external face), `ba = baSeg` consists of tree darts with **no repeated vertex** (simple path; the clause D1A-8 asked for),
   `vidx ≤ |ba|`, `ebar` a half-edge dart on the boundary from `C²`. Elaborated as `MData.IsMullinB` (decidable, on a dart list);
   it holds for all literal maps n ≤ 7 and for both cut maps of all 9 821 `A`-walks tested (`isMullinLit`, `cutMullin`).
   `MMap.point` is the size-0 map (`IsMullin` is true by definition, `f3 = []`).
2. **Surjectivity** `IsMullin m → m ≅ toM (build (f3 m))` by induction on size: *peeling* by the type of the last contour dart
   (the six kinds of `lastKind`); each undo preserves `IsMullin` (planarity by Euler count, connectivity, simple `ba`) and
   `step ∘ peel = id` up to isomorphism. `cutCheck`'s `isoCheck` is the executable form of the isomorphism notion
   (bijection of darts commuting with `α, σ, tree, C¹, C², vidx, ebar`).
3. **Cut** (Q5): `IsMullin m^L`, `IsMullin m^R` (Lemma 2.16), marks `v̄ = x²`, `ē = ∅`, corners as specified, orientations by 2.11/2.12.
4. **Glue**: union of dart sets, identification of `ba`-like arcs dart by dart, `IsMullin` of the glued map, `cut ∘ glue = id`,
   `glue ∘ cut = id`, size additivity.
5. **Statement (D1A-12), on encoding walks.** With `F_L, F_R : A_{ℓ,r} → List Step` the encoding walks of the cut maps and
   `|P|` the length of the leftmost geodesic (`encWalks`), for all `ℓ r s a b`:
   `P[F_L = a, F_R = b, |P| = s] · P[|P| = s] = P[F_L = a, |P| = s] · P[F_R = b, |P| = s]` under the Def 2.17 law
   (cross-multiplied to avoid division; `lem219`, elaborated). When `s = 0` (`ℓ = 0`) `F_L = []`, `F_R = f3 m`, trivially true.
   The marks `v̄ = x²`, `ē = ∅` are part of the map; `E^L, E^R` are functions of `(F_L, F_R)` (and conversely, by `f3` injectivity,
   i.e. AUTO-1).

**Evidence.** (a) the counting identity `W = A * B'` exactly (six `(ℓ,r,s)`, n ≤ 8: e.g. `(1,0,1)`: `[0,1,0,5,0,35,0,294,0]`,
`(1,1,1)`: `[0,0,2,0,16,0,140,0,1344]`, `(3,1,2)`: `[0,0,0,0,0,0,6,0,120]`); (b) for **every** `A`-walk with 1 ≤ ℓ ≤ 4, r ≤ 4, n ≤ 8
(9 109 walks): the implemented cut gives maps with `|f3| = size`, `size(m) = size(m^L) + size(m^R) - s`, `m^L ≅ f2f1(f3 m^L)`,
`m^R ≅ f2f1(f3 m^R)`, `f3(m^L) ∈ S_L`, `f3(m^R) ∈ S_R`, no `Φ`-collisions, right set excludes `ba ∖ P`, all faces reachable from
the external face avoiding `P` — 0 failures; with (a) this makes `Φ` a bijection in that range. D1A re-derived (b) independently in
Python up to n = 9 (175 groups, 44 008 walks).

---------------------------------------------------------------------------------------------------

---------------------------------------------------------------------------------------------------

## 5. Definitions that would become frozen anchors (proposed names, namespace `DirectedUST.Mullin`)

| Name | Source | Notes |
|---|---|---|
| `Step`, `Step.vec`, `walkPos` | (2.2), (2.7) increments | carrier of walks (departure 1) |
| `triangulation : List Step → MullinTriangulation` (`build`) | Def 2.1 | with `TS.step`; loop-freeness is a lemma (OQ4) |
| `MullinTriangulation.leftLower/leftUpper/rightLower/rightUpper` | Properties (1)-(3), L895-940 | the four boundary arcs |
| `mullinMap : List Step → MMap` (`f2 ∘ f1`), `MData`, `MMap` | Def 2.4, L962-1010 | `MData` with canonical `vidx`, `ebar : Option`, point case |
| `MData.IsMullin`, `MData.size` | Def 2.5, L1014 (+ simple `ba`, S1-P2) | intrinsic |
| `MData.contour` | L1053-1065 | contour exploration |
| `encodingWalk` (`f3`) | Def 2.6, L1083 | |
| `boundaryPieces`, `LV`, `UV` | L1066-1077, L1278-1300 | |
| `orientation`, `directedMap` (quiver) | Def 2.9, L1157 | `Quiver`, DLQG1 `sdp` |
| `timePair` | L1305-1349 | definition by the right triangle / blue edge; window rule **corrected** (red `c ≤ a`, black `c < a`) |
| `IsDirectedGeodesic`, `leftmostGeodesic` (greedy) | Def 2.14, L1450 | literal arc form is a lemma |
| `leftGeodesicMap`, `rightGeodesicMap` | Def 2.15, L1470 | flood fill over faces of `I`; right excludes `ba ∖ P`; marks `x²`, `∅` |
| `AMap ℓ r`, `boltzmannMullin ℓ r`, `boltzC` | Def 2.17, L1579 | defined on `A_{ℓ,r}` directly (not via Lemma 2.18) |
| `futureMullinTriangulation`, `futureMullinMap`, `shiftedMap a b`, `x k`, `y k` | §2.7, L1817-1950 | window rule corrected; decomposition at a time `a` |
| `IsCritical`, `IsBoundaryCutVertex`, `simultaneousRunningMinTimes` | Defs 3.1, 3.3 | |
| `IsLeftmostInfiniteGeodesic`, `IsRotInf` | Def 3.7, L2142 | predicate (Q5) |
| `refinedMap`, `infiniteGeodesicMap` | Def 4.1 (Increments.tex) | refinement `R` of Q7, k ≤ 0 and k > 0 |
| `matedMap`, `matedOrientation` | §7.1, L4200-4240 | multigraph; (7.4)-(7.6) as lemmas |

Theorem anchors whose *form* this design determines (not frozen here): Prop 2.7 in full for `IsMullin` maps (AUTO-1), Lemmas 2.3/2.8, 2.10
(with the `(|ba|+1)(H+1)` count), the replacements of Lemma 2.18 (§4.1), Lemma 2.19 on encoding walks (`lem219`), Lemmas 2.20, 2.21 (window rule).

---------------------------------------------------------------------------------------------------

## 6. Departures from the literal text, risks, open questions

**Departures (each with reason).**
1. Walks are `ℕ → Step` (steps), not `ℕ → ℤ²` with a hypothesis; `walkPos` recovers the walk. The increment condition becomes the type.
2. Dart ids are `ℕ` with `d xor 1` in the probe; production uses subtypes with a `WF` invariant (append-only ids, `#eval`/`decide`).
3. Black half edges are darts; the midpoint is not a vertex in `M̄` (it is one in the refinement `R` of Q7, used only for Def 4.1).
4. A corner of the external face is a dart whose left face is the external face (apex = its tail).
5. The contour stops by fuel at the first arrival at `C²` (at least one step); lemma: it stops after `s(m)` steps (tested).
6. "Clockwise" is `ext ∈ L̂(C)`; left/right sets are flood fills; faithful by (J).
7. `E_{0,∞} := ⋃ E_{0,n}`; eventual rotation as a relation; the a.s. event `(2.27)` is a theorem hypothesis.
8. `v̄` is `vidx` (index along `ba`), `ē` is `Option` of a half-edge dart; the size-0 map is a separate constructor (D1A-7).
9. **Boltzmann law on `A_{ℓ,r}`** (Def 2.17 directly), not through the false Lemma 2.18 (D1A-1).
10. **Right geodesic map excludes `ba ∖ P`**; cut maps carry `v̄ = x²`, `ē = ∅`.
11. The window rule for `E_{c,d} ⊂ E_{0,d}` is `c ≤ a` (red), `c < a` (black); the paper's L575 is off by one.
12. The mated map is a multigraph; the Lean quiver uses the edge relation.

**Risks.** (1) (J) and everything planar, 5 000 lines, medium. (2) Lemma 2.13 via the interface lemma (S): the formal argument is
new, high (evidence: 61 558 paths, 166 270 arrow/time checks by D1A). (3) Surjectivity/peeling and gluing (route (b)), highest;
mitigated by the executable `isoCheck`/`IsMullinB` probes, which are the unit tests. (4) Isomorphism of maps: `Φ` is stated on
encoding walks (AUTO-1), so no quotient types are needed. (5) Def 4.1 (k > 0) and `IsRotInf`: new definitions on the refinement, medium-high;
if too heavy the fallback is the stage-wise characterisation via boundary cut vertices (faithful, not literal).

**Open questions for the orchestrator** (OQ1 and OQ4 closed by AUTO-1, OQ2 closed: Lemma 2.19 on encoding walks, OQ3 answered by D1A §3 and by §4.2 here).
- **OQ5.** The orchestrator logs two source errata: Lemma 2.18 (false for ℓ ≥ 1; replacement statements in §4.1) and `prelim.tex` L575
  (window rule off by one for black edges), and updates the PLAN anchor list (replace "Lemma 2.18" by the statements of §4.1).
- **OQ6.** Def 4.1 (k > 0) is defined on the refinement `R` with the half-edge time rule as the lemma to prove; confirm this is accepted
  as the faithful definition (the alternative is the explicit time rule as the *definition*, which weakens faithfulness).
- **OQ7.** Lemma 2.12(b) when `C¹ = C²` (S2-Q5): the reading "every dart of the reversed boundary tour, half edges excluded, is oriented" is
  proposed; it was not probed in this revision.

---------------------------------------------------------------------------------------------------

## Appendix A. Elaborated code (verbatim; the `H1.lean` file of the deleted probe directory)

Compiles with `lake env lean` (0 errors; only unused-variable linter warnings) as a `module`, namespace `D1`.
It contains the construction, the generic intrinsic carrier (`PMap`, `MData`, `MMap`), cut maps, `IsMullinB`,
the candidate statements (`boltzC_bounds`, `lem218_ell0`, `lem219`) and every evidence battery of §2.
Departures from production style are listed in §6 (junk-state lookups with `[i]!`, `List`-based, `ℕ` ids,
no docstrings on helpers, laws as predicates).

```lean
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Sort
public import Mathlib.Topology.Instances.ENNReal.Lemmas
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
            (if (p.map (fun y => min (keyM y) (keyM (s.alp y)))).Nodup && p.length ≥ 1 then [p] else [])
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

/-! ### Intrinsic carrier (Def 2.4/2.5 data), revised (D1A-7): canonical `v̄`, point case -/
structure PMap (D : Type) where
  alp : D → D
  sig : D → D
  sigInv : D → D

/-- the laws a `PMap` must satisfy (kept as a predicate so the literal instance needs no proofs here) -/
def PMap.Laws {D : Type} (m : PMap D) : Prop :=
  (∀ d, m.alp (m.alp d) = d) ∧ (∀ d, m.sig (m.sigInv d) = d) ∧ (∀ d, m.sigInv (m.sig d) = d)

/-- Def 2.4 data. Corners are named by the dart following them clockwise. `v̄` is canonical:
`vidx` = number of `ba` edges before `v̄` (so `v̄` is the vertex at index `vidx` along `ba`);
`ē` is a half-edge dart or `none`. -/
structure MData (D : Type) extends PMap D where
  tree : D → Bool
  c1 : D
  c2 : D
  vidx : ℕ
  ebar : Option D

/-- a Mullin map is either the one-vertex map (size 0, encoding walk `[]`) or proper -/
inductive MMap (D : Type)
  | point
  | proper (m : MData D)

def MData.phi {D : Type} (m : MData D) (d : D) : D := m.sig (m.alp d)
def MData.cstep {D : Type} (m : MData D) (x : D) : D :=
  if m.tree x then m.sigInv (m.alp x) else m.sigInv x

def MData.contour {D : Type} [DecidableEq D] (m : MData D) (fuel : ℕ) : List D :=
  let rec go : ℕ → D → List D → List D
    | 0, _, acc => acc.reverse
    | k + 1, x, acc =>
      let y := m.cstep x
      if y = m.sigInv m.c2 then (x :: acc).reverse else go k y (x :: acc)
  go fuel (m.sigInv m.c1) []

/-- clockwise boundary segment from corner `C¹` to corner `C²` (empty if `C¹ = C²`): the arc `ba` -/
def MData.baSeg {D : Type} [DecidableEq D] (m : MData D) (fuel : ℕ) : List D :=
  let rec go : ℕ → D → List D → List D
    | 0, _, acc => acc.reverse
    | k + 1, x, acc => if x = m.c2 then acc.reverse else go k (m.phi x) (x :: acc)
  go fuel m.c1 []

/-- boundary segment clockwise from `C²` to `C¹` (the whole cycle if `C¹ = C²`) -/
def MData.restSeg {D : Type} [DecidableEq D] (m : MData D) (fuel : ℕ) : List D :=
  let rec go : ℕ → D → List D → List D
    | 0, _, acc => acc.reverse
    | k + 1, x, acc => let y := m.phi x; if y = m.c1 then (x :: acc).reverse else go k y (x :: acc)
  go fuel m.c2 []

/-- Def 2.6 on intrinsic data -/
def MData.f3 {D : Type} [DecidableEq D] (m : MData D) (fuel : ℕ) : List Step :=
  let c := m.contour fuel
  let ba := m.baSeg fuel
  let halves := (m.restSeg fuel).filter (fun x => m.alp x = x)
  let rec go : List D → List D → List Step
    | [], _ => []
    | x :: rest, seen =>
      let st : Step :=
        if ba.contains x then (if (ba.idxOf x) < m.vidx then .n1 else .e1)
        else if m.tree x then (if seen.contains (m.alp x) then .n1 else .e1)
        else if m.alp x = x then
          (match m.ebar with
           | some e => if halves.idxOf x ≤ halves.idxOf e then .e2 else .n2
           | none => .n2)
        else (if seen.contains (m.alp x) then .n2 else .e2)
      st :: go rest (x :: seen)
  go c []

def MData.sizeG {D : Type} [DecidableEq D] (m : MData D) (darts : List D) (fuel : ℕ) : ℕ :=
  let full := (darts.filter (fun x => m.alp x != x)).length / 2
  let H := (darts.filter (fun x => m.alp x = x)).length
  2 * full + H - (m.baSeg fuel).length

/-- the literal Mullin map as intrinsic data -/
def TS.toM (s : TS) : MData MD :=
  { alp := s.alp, sig := s.sig, sigInv := s.sigInv, tree := s.inT, c1 := s.startM, c2 := s.endM,
    vidx := (s.lst.filter (s.dcol · = .yellow)).length,
    ebar := ((s.rst.filter (s.dcol · = .blue)).getLast?).bind fun q =>
      (s.triOf (al q)).map fun t => Sum.inr t.birth }

def mullinMap (xs : List Step) : MMap MD :=
  if xs.isEmpty then .point else .proper (build xs).toM

def MMap.f3 : MMap MD → ℕ → List Step
  | .point, _ => []
  | .proper m, fuel => m.f3 fuel

def f3rt (xs : List Step) : Bool := (mullinMap xs).f3 (xs.length + 2) == xs

/-- `ba` is a simple path (D1A-8): distinct vertices along the arc -/
def baSimple (xs : List Step) : Bool :=
  xs.isEmpty ||
  (let s := build xs
   let m := s.toM
   let b := m.baSeg (xs.length + 2)
   let vs := (b.map s.tailM) ++ (match b.getLast? with | some x => [s.tailM (s.alp x)] | none => [s.tailM s.startM])
   vs.Nodup)

/-! ### Boltzmann weights on `A_{ℓ,r}` (D1A-1 / S2-F1) -/
structure Info where
  L : Int
  R : Int
  minL : Int
  minR : Int

def stepInfo (i : Info) (x : Step) : Info :=
  let L := i.L + x.vec.1
  let R := i.R + x.vec.2
  { L := L, R := R, minL := min i.minL L, minR := min i.minR R }

/-- all walks of length n with minL ≥ -ℓ, minR ≥ -r ending at simultaneous minima -/
def genB (ℓ r n : ℕ) : List (List Step) :=
  let rec go : ℕ → Info → List Step → List (List Step)
    | 0, i, acc => if i.L == i.minL && i.R == i.minR then [acc.reverse] else []
    | k + 1, i, acc =>
      [Step.e1, .e2, .n1, .n2].flatMap fun x =>
        let j := stepInfo i x
        if j.minL < -(ℓ : Int) || j.minR < -(r : Int) then [] else go k j (x :: acc)
  go n ⟨0, 0, 0, 0⟩ []

def isW (ℓ r : ℕ) (xs : List Step) : Bool :=
  let i := xs.foldl stepInfo ⟨0,0,0,0⟩
  i.minL == -(ℓ:Int) && i.minR == -(r:Int)

/-- `A_{ℓ,r}[n]`: walks of length n ending at the simultaneous running minimum `(-ℓ,-r)` -/
def Acount (ℓ r n : ℕ) : ℕ := ((genB ℓ r n).filter (isW ℓ r)).length

/-- there is an index `1 ≤ m ≤ n` with `L(m) = min_{j<m} L(j) - 1` and `R(m) = min_{j≤m} R(j)` (the `τ` test) -/
def tauBefore (xs : List Step) : Bool :=
  let ps := walkPos xs
  (List.range' 1 xs.length).any fun m =>
    let Ls := (ps.take (m + 1)).map (·.1)
    let Rs := (ps.take (m + 1)).map (·.2)
    Ls[m]! == (Ls.take m).foldl min 0 - 1 && Rs[m]! == Rs.foldl min 0

/-- `F_{ℓ,r}[m]`: walks of length m in `A_{ℓ,r}` with `τ = m + 1` (no earlier `τ`-time) -/
def Fcount (ℓ r m : ℕ) : ℕ := ((genB ℓ r m).filter fun w => isW ℓ r w && !(tauBefore w)).length

/-- quadrant walks `0 → (ℓ,r)` of length n (time reversal of `A_{ℓ,r}[n]`) -/
def quadCount (ℓ r n : ℕ) : ℕ :=
  let rec go : ℕ → Int → Int → ℕ
    | 0, l, q => if l == ℓ && q == r then 1 else 0
    | k + 1, l, q =>
      [Step.e1, .e2, .n1, .n2].foldl (fun acc x =>
        let l' := l + x.vec.1
        let q' := q + x.vec.2
        if l' < 0 || q' < 0 then acc else acc + go k l' q') 0
  go n 0 0

/-- partial sum `Σ_{n ≤ N} A[n] 4^{N-n}` (numerator of `C_N` over `4^N`) -/
def Cnum (ℓ r N : ℕ) : ℕ :=
  (List.range (N + 1)).foldl (fun acc n => acc + Acount ℓ r n * 4 ^ (N - n)) 0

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




def p4 (n : ℕ) : ℕ := (List.replicate n 4).foldl (· * ·) 1

/-! ### Cut maps (Def 2.15 corrected, D1A-2), as intrinsic data -/
structure Cut where
  mL : MData MD
  mR : MData MD
  DL : List MD
  DR : List MD
  ell : ℕ
  s : ℕ

def reach (adj : List (ℕ × ℕ)) (start : List ℕ) (fuel : ℕ) : List ℕ :=
  let rec bfs : ℕ → List ℕ → List ℕ
    | 0, seen => seen
    | f + 1, seen =>
      let nxt := adj.flatMap fun (a, b) => (if seen.contains a then [b] else []) ++ (if seen.contains b then [a] else [])
      let seen' := (seen ++ nxt).eraseDups
      if seen'.length == seen.length then seen else bfs f seen'
  bfs fuel start.eraseDups

def eidOf (t : TS) (y : MD) : ℕ := min (keyM y) (keyM (t.alp y))

/-- faces of `M̄` reachable from the external face across edges not in `I` -/
def rightFaces (t : TS) (IE : List ℕ) : List ℕ :=
  let full := t.mdarts.filter (fun y => !(t.isHalf y) && !(IE.contains (eidOf t y)))
  reach (full.map fun y => (t.faceId y, t.faceId (t.alp y))) [t.faceId t.endM] (t.mdarts.length + 2)

def cutMaps (xs : List Step) : Option Cut :=
  let t := build xs
  let c := t.contour (xs.length + 2)
  let arr := t.arrows c
  let nv := t.vred.length
  let x2 := t.dtail t.act
  let d1 := bfsDist nv arr 0
  let d2 := revDist nv arr x2
  match d1[x2]!, greedyArc xs with
  | some len, some P =>
    if len == 0 || t.lst.isEmpty then none else
    let N := t.mdarts.length + 2
    let baE := t.lst.map fun d => eidOf t (Sum.inl d)
    let PE := P.map (eidOf t)
    let IE := baE ++ PE
    let R := rightFaces t IE
    let darts := t.mdarts
    let inR := fun y => R.contains (t.faceId y)
    let leftD := fun y => IE.contains (eidOf t y) || !(inR y)
    let rightD := fun y => PE.contains (eidOf t y) || (!(IE.contains (eidOf t y)) && inR y)
    let DL := darts.filter leftD
    let DR := darts.filter rightD
    let sigOn := fun (S : List MD) (z : MD) => (firstIn t S N (t.sig z)).getD z
    let sigInvOn := fun (S : List MD) (y : MD) => (S.find? (fun x => sigOn S x == y)).getD y
    let baD : List MD := t.lst.reverse.map Sum.inl
    let phiOn := fun (S : List MD) (z : MD) => sigOn S (t.alp z)
    match baD.head?, baD.getLast?, P.head?, P.getLast? with
    | some b1, some bl, some p1, some pl =>
      let mL : MData MD := MData.mk (PMap.mk t.alp (sigOn DL) (sigInvOn DL))
        t.inT b1 (phiOn DL bl) baD.length none
      let mR : MData MD := MData.mk (PMap.mk t.alp (sigOn DR) (sigInvOn DR))
        (fun y => t.inT y || PE.contains (eidOf t y)) p1 (phiOn DR pl) P.length none
      some { mL := mL, mR := mR, DL := DL, DR := DR, ell := baD.length, s := P.length }
    | _, _, _, _ => none
  | _, _ => none

/-- isomorphism of intrinsic data: bijection extended from the start dart along `α`, `σ` -/
def isoCheck (m1 m2 : MData MD) (D1 D2 : List MD) : Bool :=
  let fuel := D1.length + D2.length + 4
  let rec go : ℕ → List (MD × MD) → List (MD × MD) → Option (List (MD × MD))
    | 0, _, acc => some acc
    | _, [], acc => some acc
    | f + 1, (x, y) :: rest, acc =>
      match acc.find? (fun p => p.1 == x), acc.find? (fun p => p.2 == y) with
      | some p, _ => if p.2 == y then go f rest acc else none
      | none, some _ => none
      | none, none =>
        if m1.tree x != m2.tree y || (m1.alp x == x) != (m2.alp y == y) then none else
        go f (rest ++ [(m1.alp x, m2.alp y), (m1.sig x, m2.sig y)]) ((x, y) :: acc)
  match go (4 * fuel) [(m1.c1, m2.c1)] [] with
  | none => false
  | some acc =>
    acc.length == D1.length && D1.length == D2.length &&
    (acc.find? (fun p => p.1 == m1.c2)).map (·.2) == some m2.c2 && m1.vidx == m2.vidx &&
    (match m1.ebar, m2.ebar with
     | none, none => true
     | some e1, some e2 => (acc.find? (fun p => p.1 == e1)).map (·.2) == some e2
     | _, _ => false)

/-- the full check of one walk in `A_{ℓ,r}`: returns `(ok, encodes)` -/
def cutCheck (xs : List Step) : Option (Bool × (List Step × List Step) × ℕ) :=
  match cutMaps xs with
  | none => none
  | some ct =>
    let t := build xs
    let fuel := xs.length + 6
    let wL := ct.mL.f3 fuel
    let wR := ct.mR.f3 fuel
    let szL := ct.mL.sizeG ct.DL fuel
    let szR := ct.mR.sizeG ct.DR fuel
    let okSize := szL == wL.length && szR == wR.length && xs.length + ct.s == szL + szR
    let litL := (build wL).toM
    let litR := (build wR).toM
    let okIsoL := isoCheck ct.mL litL ct.DL (build wL).mdarts
    let okIsoR := isoCheck ct.mR litR ct.DR (build wR).mdarts
    some (okSize && okIsoL && okIsoR, (wL, wR), ct.s)


def sdpOf (xs : List Step) : Option ℕ :=
  let s := build xs
  let c := s.contour (xs.length + 2)
  let arr := s.arrows c
  (bfsDist s.vred.length arr 0)[s.dtail s.act]!

def ccwUnique (xs : List Step) (s : ℕ) : Bool :=
  let t := build xs
  let c := t.contour (xs.length + 2)
  let arr := t.arrows c
  match t.lst.getLast? with
  | none => false
  | some d0 =>
    let orb := t.faceOrb (Sum.inl d0)
    let rest := orb.drop t.lst.length
    let arc := rest.reverse.map t.alp
    let E := t.Edirs c
    decide (rest.length = s) && arc.all (fun y => E.contains y) &&
      (countPaths t.vred.length arr 0 (t.dtail t.act) s == 1)

/-- extra structural checks of the cut: right object set excludes `ba ∖ P`; faces reach the external face avoiding `P` only -/
def cutStruct (xs : List Step) : Bool :=
  match cutMaps xs, greedyArc xs with
  | some ct, some P =>
    let t := build xs
    let PE := P.map (eidOf t)
    let baE := t.lst.map fun d => eidOf t (Sum.inl d)
    let exclOK := ct.DR.all fun y => !(baE.contains (eidOf t y)) || PE.contains (eidOf t y)
    let full := t.mdarts.filter (fun y => !(t.isHalf y) && !(PE.contains (eidOf t y)))
    let R' := reach (full.map fun y => (t.faceId y, t.faceId (t.alp y))) [t.faceId t.endM] (t.mdarts.length + 2)
    let allFaces := (t.mdarts.map t.faceId).eraseDups
    exclOK && allFaces.all R'.contains
  | _, _ => true

/-- tallies over all walks of `A_{ℓ,r}` with ℓ ≥ 1 of length ≤ N: (checked, failures, structFailures, memberFailures, dupPairs) -/
def cutBattery (N : ℕ) (maxL maxR : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let groups := (List.range (maxL + 1)).flatMap fun l => (List.range (maxR + 1)).map fun r => (l, r)
  groups.foldl (fun (acc : ℕ × ℕ × ℕ × ℕ × ℕ) (l, r) =>
    if l == 0 then acc else
    (List.range (N + 1)).foldl (fun (a : ℕ × ℕ × ℕ × ℕ × ℕ) n =>
      let ws := (genB l r n).filter (isW l r)
      let res := ws.filterMap fun w => (cutCheck w).map fun x => (w, x)
      let fails := (res.filter fun (_, x) => !x.1).length
      let st := (res.filter fun (w, _) => !(cutStruct w)).length
      let mem := (res.filter fun (_, x) =>
        !(isW l 0 x.2.1.1 && sdpOf x.2.1.1 == some x.2.2 && ccwUnique x.2.1.1 x.2.2 &&
          isW x.2.2 r x.2.1.2 && sdpOf x.2.1.2 == some x.2.2)).length
      let pairs := res.map fun (_, x) => (x.2.1, x.2.2)
      let dup := pairs.length - pairs.eraseDups.length
      (a.1 + res.length, a.2.1 + fails, a.2.2.1 + st, a.2.2.2.1 + mem, a.2.2.2.2 + dup)) acc) (0, 0, 0, 0, 0)


/-! ### Evidence batteries carried over (D1A-9) -/
def orbitsOf (f : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  let rec go (fuel : ℕ) (todo : List ℕ) (seen : List ℕ) (cnt : ℕ) : ℕ :=
    match fuel, todo with
    | 0, _ => cnt
    | _, [] => cnt
    | fuel+1, d :: rest =>
      if seen.contains d then go fuel rest seen cnt
      else
        let orb := (List.range ds.length).foldl (fun (acc : List ℕ) _ =>
          let l := acc.getLast?.getD d
          if acc.contains (f l) then acc else acc ++ [f l]) [d]
        go fuel rest (seen ++ orb) (cnt + 1)
  go (ds.length + 1) ds [] 0

/-- orbits of `rotCW` are exactly the vertices -/
def eulerOK (xs : List Step) : Bool :=
  let s := build xs
  decide (orbitsOf s.rotCW (List.range (2 * s.edges.length)) = s.vred.length)

def contourPrefix (xs : List Step) : Bool :=
  if xs.isEmpty then true else
  let a := (build xs.dropLast).contour (xs.length + 1)
  let b := (build xs).contour (xs.length + 2)
  a.isPrefixOf b && b.length == xs.length

def lastKind (xs : List Step) : String :=
  let s := build xs
  let c := s.contour (xs.length + 2)
  match c.getLast?, xs.getLast? with
  | some (.inl d), some x => s!"{repr x} inl col={repr (s.dcol d)} ba={decide ((ba s).contains (d/2))}"
  | some (.inr j), some x => s!"{repr x} inr half={s.isHalf (.inr j)}"
  | _, _ => "none"

def dualTree (xs : List Step) : Bool :=
  xs.isEmpty ||
  (let s := build xs
   let c := s.contour (xs.length + 2)
   let blackFirst := c.filter fun x => match x with
     | .inr _ => !(s.isHalf x) && (List.idxOf x c) < (List.idxOf (s.alp x) c)
     | _ => false
   let childFaces := blackFirst.map s.faceId
   let allFaces := (s.mdarts.map s.faceId).eraseDups
   let ext := s.faceId s.endM
   childFaces.Nodup && !(childFaces.contains ext) && (childFaces.length + 1 == allFaces.length) &&
   allFaces.all fun f => f == ext || childFaces.contains f)

def prefStable (xs : List Step) : Bool :=
  let a := build xs.dropLast
  let b := build xs
  xs.isEmpty || (a.vred.isPrefixOf b.vred &&
    (a.edges.map (fun e => (e.tail, e.head, e.birth))).isPrefixOf (b.edges.map (fun e => (e.tail, e.head, e.birth))) &&
    (a.tris.map (fun t => (t.d1,t.d2,t.d3,t.birth))).isPrefixOf (b.tris.map (fun t => (t.d1,t.d2,t.d3,t.birth))))

/-- the counting identity of Lemma 2.19 on literal walk sets -/
def classCount (ℓ r s N : ℕ) (extra : List Step → Bool) : List ℕ :=
  (List.range (N + 1)).map fun n =>
    ((genB ℓ r n).filter fun xs => isW ℓ r xs && sdpOf xs == some s && extra xs).length

def convCheck (ℓ r s N : ℕ) : String :=
  let Nn := N + s
  let W := classCount ℓ r s N (fun _ => true)
  let A := classCount ℓ 0 s Nn (fun xs => ccwUnique xs s)
  let B := classCount s r s Nn (fun _ => true)
  let conv := (List.range (N + 1)).map fun n =>
    ((List.range (n + s + 1)).map fun a => (A[a]?.getD 0) * (B[n + s - a]?.getD 0)).foldl (· + ·) 0
  s!"(l,r,s)=({ℓ},{r},{s}) W={W} conv={conv} ok={decide (W = conv)}"

/-! ### Corrected window rule and decomposition at a time `a` (D1A-4, D1A-6, S2-F2) -/
def edgeK (xs : List Step) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=   -- (kind 0 red | 1 black, p, q, tailV, headV)
  let s := build xs
  let c := s.contour (xs.length + 2)
  (s.Edirs c).map fun x =>
    let p := s.tpair x
    ((match x with | .inl _ => 0 | .inr _ => 1), p.1, p.2, s.tailM x, s.hd x)

def keyK (e : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := e.1 + 2 * (e.2.1 + 100 * (e.2.2.1 + 100 * (e.2.2.2.1 + 100 * e.2.2.2.2)))
def sortK (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  l.mergeSort (fun a b => decide (keyK a ≤ keyK b))

/-- `E_{c,d}` (built from the shifted walk, mapped by time labels) versus `E_{0,d}` filtered by the window.
`black0`: the threshold for black arrows (`corrected` : `c < p`, printed: `c ≤ p`). -/
def windowOK (corrected : Bool) (xs : List Step) (c : ℕ) : Bool :=
  let ys := xs                      -- ambient m_{0,d}
  let zs := xs.drop c               -- m_{c,d}
  let u0 := uList ys
  let ua := uList zs
  let E0 := edgeK ys
  let Ea := (edgeK zs).map fun (k, p, q, vt, vh) =>
    (k, p + c, q + c, u0[c + ua.idxOf vt]!, u0[c + ua.idxOf vh]!)
  let want := E0.filter fun (k, p, _, _, _) => if k == 0 then c ≤ p else (if corrected then c < p else c ≤ p)
  decide (sortK Ea = sortK want)
where uList (ws : List Step) : List ℕ := (List.range (ws.length + 1)).map (uAt ws)

def windowFails (corrected : Bool) (N : ℕ) : ℕ :=
  (List.range (N + 1)).foldl (fun acc n =>
    acc + ((allWalks n).foldl (fun a w => a + ((List.range (n + 1)).filter fun c => !(windowOK corrected w c)).length) 0)) 0

def birthM (s : TS) : MD → ℕ
  | .inl d => (s.edges[d / 2]!).birth
  | .inr j => j

/-- decomposition at time a: E_{0,a} part, cross arrows, interface lemma (S), contiguity at u_a -/
def decompOK (xs : List Step) (a : ℕ) : Bool :=
  let s0 := build xs
  let ys := xs.take a
  let zs := xs.drop a
  let sa := build ys
  let sz := build zs
  let E0 := edgeK xs
  -- (1) E_{0,a} = arrows with q ≤ a
  let part1 := sortK (edgeK ys) == sortK (E0.filter fun (_, _, q, _, _) => q ≤ a)
  -- (3) cross arrows: black with p ≤ a < q: half edge at stage a (blue boundary), purple half edge of the shifted map
  let cross := E0.filter fun (k, p, q, _, _) => k == 1 && p ≤ a && a < q
  let blueHalf := (sa.mdarts.filter fun x => sa.isHalf x && (match x with | .inr j => sa.dcol (sa.ng (sa.tri j)) = .blue | _ => false))
  let purpHalf := (sz.mdarts.filter fun x => sz.isHalf x && (match x with | .inr j => sz.dcol (sz.ng (sz.tri j)) = .purple | _ => false))
  let part3 := cross.all fun (_, p, q, _, _) => blueHalf.contains (Sum.inr p) && purpHalf.contains (Sum.inr (q - a))
  -- (4) interface lemma (S): new darts at old vertices are based at V̄(m_a); if the red arc is empty, at u_a only
  let oldV := (List.range sa.vred.length).filter fun v => sa.vred[v]!
  let ua := uAt xs a
  let redEmpty := (sa.lst.filter (sa.dcol · = .red)).isEmpty
  let part4 := s0.mdarts.all fun y =>
    !(a < birthM s0 y) || !(oldV.contains (s0.tailM y)) ||
      (sa.UV.contains (s0.tailM y) && (!redEmpty || s0.tailM y == ua))
  -- (5) contiguity of old darts in the rotation at u_a
  let atUa := s0.mdarts.filter fun y => s0.tailM y == ua
  let part5 :=
    match atUa.head? with
    | none => true
    | some y0 =>
      let orb := (List.range (atUa.length + 1)).foldl (fun (acc : List MD) _ =>
        let l := acc.getLast?.getD y0
        let nx := s0.sig l
        if acc.contains nx then acc else acc ++ [nx]) [y0]
      let flags := orb.map fun y => decide (birthM s0 y ≤ a)
      let runs := (List.range flags.length).filter (fun i => flags[i]! && !(flags[(i + flags.length - 1) % flags.length]!))
      runs.length ≤ 1
  part1 && part3 && part4 && part5

/-- Def 4.1, k > 0: corners of the triangulation at `x_k` with birth ≤ η_k form one rotation interval -/
def fanContig (xs : List Step) : Bool :=
  let s := build xs
  let ps := walkPos xs
  let etas := (List.range' 1 8).filterMap fun k =>
    (List.range' 1 xs.length).find? (fun m => (ps[m]!).2 == -(k : Int) && (ps.take m).all (fun q => q.2 > -(k : Int)))
  etas.all fun η =>
    let xk := s.redV (s.tri η)
    match (List.range (2 * s.edges.length)).find? (fun d => s.dtail d == xk) with
    | none => true
    | some d0 =>
      let orb := (List.range (2 * s.edges.length + 1)).foldl (fun (acc : List ℕ) _ =>
        let l := acc.getLast?.getD d0
        let nx := s.rotCW l
        if acc.contains nx then acc else acc ++ [nx]) [d0]
      let flags := orb.map fun e => match s.triOf (s.rotCW e) with | some t => decide (t.birth ≤ η) | none => false
      let runs := (List.range flags.length).filter (fun i => flags[i]! && !(flags[(i + flags.length - 1) % flags.length]!))
      runs.length ≤ 1

/-! ### Mated map as a multigraph (D1A-10) -/
def matedKinds (xs : List Step) : List (ℕ × ℕ × ℕ) :=
  let s := build xs
  (List.range s.edges.length).filterMap fun k =>
    match s.triOf (2 * k), s.triOf (2 * k + 1) with
    | some t1, some t2 =>
      some (min t1.birth t2.birth, max t1.birth t2.birth,
        (match s.edges[k]!.col with | .red => 0 | .yellow => 0 | .blue => 1 | .purple => 1 | .green => 2))
    | _, _ => none

def matedFormulaK (xs : List Step) : List (ℕ × ℕ × ℕ) :=
  let n := xs.length
  let ps := walkPos xs
  let L := fun k => (ps[k]!).1
  let R := fun k => (ps[k]!).2
  let ks := fun i j => List.range' i (j - i)
  (List.range' 1 n).flatMap fun i => (List.range' (i + 1) (n - i)).flatMap fun j =>
    (if L (i-1) == L j && (ks i j).all (fun k => L j < L k) then [(i, j, 0)] else []) ++
    (if R (i-1) == R j && (ks i j).all (fun k => R j < R k) then [(i, j, 1)] else []) ++
    (if j == i + 1 then [(i, j, 2)] else [])

def matedMulti (xs : List Step) : Bool :=
  let srt := fun (l : List (ℕ × ℕ × ℕ)) => l.mergeSort (fun a b => decide (a.1 + 100 * (a.2.1 + 100 * a.2.2) ≤ b.1 + 100 * (b.2.1 + 100 * b.2.2)))
  srt (matedKinds xs) == srt (matedFormulaK xs)

/-- multiplicity ≥ 2 occurs -/
def hasMulti (xs : List Step) : Bool :=
  let l := (matedKinds xs).map fun p => (p.1, p.2.1)
  l.length != l.eraseDups.length


/-- decomposition, dart level (D1A-4): with empty red arc at time a, new darts of m_{0,n} are in bijection (by time labels) with darts of m_{a,n} and
there is no cross arrow when the blue arc is empty -/
def decompDarts (xs : List Step) (a : ℕ) : Bool :=
  let s0 := build xs
  let sa := build (xs.take a)
  let sz := build (xs.drop a)
  let redEmpty := (sa.lst.filter (sa.dcol · = .red)).isEmpty
  let blueEmpty := (sa.rst.filter (sa.dcol · = .blue)).isEmpty
  let newD := (s0.mdarts.filter fun y => a < birthM s0 y).length
  let E0 := edgeK xs
  let crossEmpty := (E0.filter fun (k, p, q, _, _) => k == 1 && p ≤ a && a < q).isEmpty
  (!redEmpty || newD == sz.mdarts.length) && (!blueEmpty || crossEmpty)


/-! ### `IsMullin` (Def 2.5 with AUTO-1's repair: `ba` is a simple path), as a decidable check on a dart list -/
def MData.orb {D : Type} [DecidableEq D] (f : D → D) (x : D) (fuel : ℕ) : List D :=
  (List.range fuel).foldl (fun (acc : List D) _ =>
    let l := acc.getLast?.getD x
    if acc.contains (f l) then acc else acc ++ [f l]) [x]

def MData.IsMullinB (m : MData MD) (darts : List MD) : Bool :=
  let fuel := darts.length + 2
  let lawsOK := darts.all fun d => m.alp (m.alp d) == d && m.sig (m.sigInv d) == d && m.sigInv (m.sig d) == d &&
    darts.contains (m.alp d) && darts.contains (m.sig d)
  let nOrb := fun (f : MD → MD) =>
    (darts.foldl (fun (acc : List (List MD)) d =>
      if acc.any (fun o => o.contains d) then acc else acc ++ [MData.orb f d fuel]) []).length
  let V := nOrb m.sig
  let F := nOrb m.phi
  let fullE := (darts.filter fun d => m.alp d != d).length / 2
  let eulerOK := (V : Int) - fullE + F == 2
  let T := darts.filter m.tree
  let treeSym := T.all fun d => m.tree (m.alp d) && m.alp d != d
  let treeCount := T.length / 2 + 1 == V
  let vOf := fun d => MData.orb m.sig d fuel
  let tconn :=
    let rec go : ℕ → List MD → List MD
      | 0, seen => seen
      | f + 1, seen =>
        let ext := ((T.filter fun d => seen.contains d).map m.alp).flatMap vOf
        let seen' := (seen ++ ext).eraseDups
        if seen'.length == seen.length then seen else go f seen'
    let r := go fuel (vOf m.c1)
    darts.all fun d => r.contains d
  let ba := m.baSeg fuel
  let vKey := fun d => (MData.orb m.sig d fuel).foldl (fun a e => min a (keyM e)) (keyM d)
  let baOK := ba.all (fun d => m.tree d) &&
    ((ba.map vKey) ++ (match ba.getLast? with | some d => [vKey (m.alp d)] | none => [])).Nodup
  let c12 := (MData.orb m.phi m.c1 fuel).contains m.c2
  let vOK := decide (m.vidx ≤ ba.length)
  let eOK := match m.ebar with
    | none => true
    | some e => (m.restSeg fuel).contains e && m.alp e == e
  lawsOK && eulerOK && treeSym && treeCount && tconn && baOK && c12 && vOK && eOK

def isMullinLit (xs : List Step) : Bool := xs.isEmpty || (build xs).toM.IsMullinB (build xs).mdarts

def cutMullin (xs : List Step) : Bool :=
  match cutMaps xs with
  | none => true
  | some ct => ct.mL.IsMullinB ct.DL && ct.mR.IsMullinB ct.DR

/-! ### Candidate statements (Lemma 2.18 corrected, Lemma 2.19 on encoding walks) -/
/-- Def 2.17 support: walks ending at the simultaneous running minimum `(-ℓ,-r)` -/
def IsA (ℓ r : ℕ) (w : List Step) : Prop :=
  let i := w.foldl stepInfo ⟨0, 0, 0, 0⟩
  i.L = i.minL ∧ i.R = i.minR ∧ i.minL = -(ℓ : Int) ∧ i.minR = -(r : Int)

open ENNReal Classical in
/-- Boltzmann weight `4^{-|w|}` on `A_{ℓ,r}` -/
noncomputable def boltzWeight (ℓ r : ℕ) (w : List Step) : ℝ≥0∞ :=
  if IsA ℓ r w then (4⁻¹ : ℝ≥0∞) ^ w.length else 0

open ENNReal in
noncomputable def boltzC (ℓ r : ℕ) : ℝ≥0∞ := ∑' w : List Step, boltzWeight ℓ r w

/-- candidate: finiteness and positivity, with the explicit bound `4^{ℓ+1}` -/
def boltzC_bounds : Prop := ∀ ℓ r : ℕ, 0 < boltzC ℓ r ∧ boltzC ℓ r ≤ (4 : ENNReal) ^ (ℓ + 1)

/-- candidate: the true `ℓ = 0` identity (no walk of `A_{0,r}` has an earlier `τ`-time, so `C_{0,r} = 4 P[E_{0,r}]`) -/
def lem218_ell0 : Prop := ∀ r : ℕ, ∀ w : List Step, IsA 0 r w → tauBefore w = false

/-- the printed claim fails for ℓ = 1: the walk `[W]` has an earlier τ-time (itself) -/
example : isW 1 0 [Step.n1] = true ∧ tauBefore [Step.n1] = true := by decide

/-- encoding walks `(F_L, F_R)` of the cut maps and `|P|` -/
def encWalks (w : List Step) : Option (List Step × List Step × ℕ) :=
  (cutCheck w).map fun x => (x.2.1.1, x.2.1.2, x.2.2)

open ENNReal Classical in
/-- Lemma 2.19 on encoding walks, cross-multiplied: `P[a,b,s]·P[s] = P[a,s]·P[b,s]` under the Def 2.17 law -/
def lem219 : Prop := ∀ ℓ r s : ℕ, ∀ a b : List Step,
  (∑' w : List Step, if IsA ℓ r w ∧ encWalks w = some (a, b, s) then boltzWeight ℓ r w else 0) *
    (∑' w : List Step, if IsA ℓ r w ∧ (encWalks w).map (·.2.2) = some s then boltzWeight ℓ r w else 0) =
  (∑' w : List Step, if IsA ℓ r w ∧ (encWalks w).map (fun x => (x.1, x.2.2)) = some (a, s) then boltzWeight ℓ r w else 0) *
    (∑' w : List Step, if IsA ℓ r w ∧ (encWalks w).map (fun x => (x.2.1, x.2.2)) = some (b, s) then boltzWeight ℓ r w else 0)


/-- time pairs determine the arrow -/
def tpInj (xs : List Step) : Bool :=
  let E := (edgeK xs).map fun e => (e.1, e.2.1, e.2.2.1)
  E.Nodup

/-
Evidence batteries (run as `#eval` on copies of this module; outputs in Appendix B):
  lemma23 / `testF3` / `f3rt` / `baOK` / `baSimple` / `eulerOK` / `contourPrefix` / `dualTree` / `prefStable` / `tpairOK` / `tpInj` /
  `EdirsMono` : `(List.range 9).map fun n => (allWalks n).all <battery>`   (n ≤ 8; some n ≤ 7, see Appendix B)
  `cycStats`, `revStats`, `lem213`, `cmpLeftmost` : summed over `allWalks n`, n ≤ 7
  `windowFails true 6`, `windowFails false 6`, `decompOK`, `decompDarts`, `fanContig`, `matedMulti`, `hasMulti`, `matedOK`
  `convCheck ℓ r s 8` for (1,0,1) (1,1,1) (2,0,1) (2,1,2) (2,0,2) (3,1,2)
  `cutBattery 8 4 4`, `isMullinLit`, `cutMullin`, `Acount`/`Fcount`/`quadCount`/`Cnum`, `quadExc`/`thm22`, `stats fig6`, `stats fig9mid`
-/

end D1
```

---------------------------------------------------------------------------------------------------

## Appendix B. Probe commands and results (Revision 2 re-runs)

All commands from `P = ~/directed-distance-ust`, after `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`:
`lake env lean .lake/probes/D1/<File>.lean` (copies of Appendix A with one `#eval` battery each; harmless
`getpwuid_r`/canonicalize warnings filtered). `allWalks n` enumerates all `4^n` walks. Files: `Rev2b`, `E1`-`E6`, `G1`, `H2`-`H5`.

| Battery (file) | Range | Output |
|---|---|---|
| `f3rt` (generic canonical-`v̄` `f3`), `baSimple` (Rev2b) | n ≤ 8 | `[true ×9]`, `[true ×9]` |
| `Acount`, `quadCount`, `Fcount` for (ℓ,r) = (0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1), n = 0..8 (Rev2b) | | `A = quadCount` in all rows; `F = A` for ℓ = 0 only; `A_{1,0} = [0,1,0,5,0,35,0,294,0]`, `F_{1,0} = [0,0,0,1,0,11,0,114,0]`; `A_{1,1} = [0,0,2,0,16,0,140,0,1344]`, `F_{1,1} = [0,0,0,0,2,0,30,0,376]`; `A_{2,1} = [0,0,0,3,0,35,0,378,0]`, `F_{2,1} = [0,0,0,0,0,2,0,41,0]` |
| `Cnum l r N < 4^(l+1)·4^N`, N = 0..8, (ℓ,r) ∈ {(0,0),(1,0),(1,1),(2,1),(0,2)} (H5) | | all `true`; N = 8: (0,0) 77 996 < 262 144, (1,0) 24 920 < 1 048 576, (1,1) 15 872 < 1 048 576, (2,1) 6 824 < 4 194 304 |
| `eulerOK` (E1) | n ≤ 6 | `[true ×7]` |
| `contourPrefix` (E1) | n ≤ 8 | `[true ×9]` |
| `dualTree` (E1) | n ≤ 7 | `[true ×8]` (the empty walk counts as true) |
| `prefStable` (E1) | n ≤ 7 | `[true ×8]` |
| `lastKind` over n = 5 (E1) | | six kinds: `e1 inl red ba`, `e2 inr half`, `n1 inl red non-ba` (pop), `n2 inr half`, `n2 inr paired` (black 2nd crossing), `n1 inl yellow ba` (push) |
| `matedMulti`, `hasMulti` counts, `matedOK` (E1) | n ≤ 8 | `[true ×9]`; `[0,0,2,16,92,464,2184,9856,43248]`; `[true ×9]` |
| `windowFails true 6`, `windowFails false 6` (E2) | all `c ≤ n ≤ 6` | `0` (corrected rule), `2672` (printed rule) |
| `decompOK` (E3) | n ≤ 7, all `a ≤ n` | `[true ×8]` |
| `fanContig` (E3) | n ≤ 8 | `[true ×9]` |
| `decompDarts` (G1) | n ≤ 7, all `a` | `[true ×8]` |
| `convCheck` six triples (E4), 61 s | n ≤ 8 | `(1,0,1) W=conv=[0,1,0,5,0,35,0,294,0]`; `(1,1,1) [0,0,2,0,16,0,140,0,1344]`; `(2,0,1) [0,0,0,0,1,0,13,0,146]`; `(2,1,2) [0,0,0,3,0,33,0,346,0]`; `(2,0,2) [0,0,1,0,8,0,71,0,694]`; `(3,1,2) [0,0,0,0,0,0,6,0,120]`, all `ok=true` |
| `cutBattery 8 4 4` (E6), 85 s | `A_{ℓ,r}`, 1 ≤ ℓ ≤ 4, r ≤ 4, n ≤ 8 | `(9109, 0, 0, 0, 0)` = (checked, failures of size/f3/iso, structural failures, `S_L/S_R` membership failures, `Φ` collisions) |
| `isMullinLit` (H2) | n ≤ 7 | `[true ×8]` |
| `cutMullin` (H3) | ℓ,r ≤ 3, n ≤ 8 | `(9821, 0)` (walks, failures; ℓ = 0 gives no cut) |
| `tpInj` (H4) | n ≤ 8 | `[true ×9]` |
| `testF3`, `tpairOK`, `EdirsMono`, `baOK` (E5) | n ≤ 8 / 7 / 7 / 7 | all `true` |
| `quadExc`/`thm22` (E5) | n = 0..5 | `[(1,true),(2,true),(10,true),(70,true),(588,true),(5544,true)]` |
| `cycStats` with loops, `revStats` with loops (G1) | n ≤ 7 | `[(0,0),(0,0),(0,1),(0,8),(0,54),(0,312),(0,1693),(0,8688)]` (clockwise, cycles); reversed: `[(0,0),(0,0),(1,1),(8,8),(54,54),(312,312),(1693,1693),(8688,8688)]` (without loops, E5: `(0,4),(0,40),(0,307),(0,1952)` for n = 4..7) |
| `eulerM` (E5) | n ≤ 7 | `[true ×8]` |
| `lem213` (E5) | n ≤ 7 | `(0,0),(0,2),(0,15),(0,92),(0,502),(0,2586),(0,12788),(0,61558)` (violations, paths) |
| `cmpLeftmost` (E5) | n ≤ 7 | `(0,0,1),(2,0,2),(11,0,5),(50,0,14),(214,0,42),(892,0,132),(3667,0,429),(14954,0,1430)` (agree, disagree, trivial) |
| `stats fig6`, `stats fig9mid`, `f3rt` on both (E5) | | Fig. 6: `redV=6 |T|=5 black=3 half=2 |ba|=2 size=16 contourLen=16 arcs=(1,1,1,1) C1==C2:false`; Fig. 9 mid: `redV=6 |T|=5 black=2 half=6 |ba|=0 size=20 contourLen=20 arcs=(0,0,4,2) C1==C2:true`; `f3rt` true, true |
| decided examples (G1) | | `isW 1 0 [n1] = true`, `tauBefore [n1] = true`, `Fcount 1 0 1 = 0`, `Acount 1 0 1 = 1`; no walk of `A_{0,r}` (r ≤ 2, n ≤ 8) has an earlier `τ`-time |

Elaborated statements (no proofs): `boltzC_bounds`, `lem218_ell0`, `lem219` (Appendix A); the one proved fact is
`example : isW 1 0 [Step.n1] = true ∧ tauBefore [Step.n1] = true := by decide`.

Probe directory `.lake/probes/D1/` is deleted after this document is written; the only file written outside it is
this one. No `lake build` was run; nothing under `DirectedUST/`, `.lake/packages/` or `tools/ref/` was touched;
S1's `tools/ref/mullin.py` was not used.
