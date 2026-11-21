# D1-A audit: refute-first review of the carrier design (`review/plans/carriers.md`)

Auditor: fresh Sonnet. Inputs read: `CLAUDE.md`, `PLAN.md` §§5-6, `ERRATA.md` (R1, AUTO-1), `review/source-audit/S1.md`,
`review/plans/carriers.md` (all, incl. Appendix A), TeX `prelim.tex` (§§2.1-2.7), `Increments.tex` (Defs 4.x, Lemmas 4.2-4.4),
`Cut_vertex.tex` (Defs 3.1/3.7), `paper.txt` §7.1, PDF pp. 18-19 (Figures 6, 7). No subagents. Transient files only in
`.lake/probes/D1A/` (deleted) and the session scratchpad.

## 0. Verdicts

| Component | Verdict |
|---|---|
| Q1 procedure `build` / `TS`, stacks, arcs, `φ`, `rotCW = φ∘α` | SOUND (oracle-identical on 21 845 walks) |
| Q2 Mullin map `M̄` (darts, `α̂`, `σ̂`, marked data, size, `V`, `V̄`) | SOUND-WITH-GAPS (D1A-7, D1A-8) |
| Q3 contour, `f3`, Def 2.9 orientation, time pairs | SOUND; shift lemma as written is false for black edges (D1A-6) |
| Q4 planar notions (clockwise, left/right sets, (J)) | SOUND-WITH-GAPS (D1A-2, D1A-11) |
| Q5 finite geodesics, Defs 2.14/2.15 | SOUND-WITH-GAPS (D1A-2); cut maps verified (§3) |
| Q5 Def 3.7 predicate wording | UNSOUND as worded, easy fix (D1A-5) |
| Q7 infinite maps, `m_{a,b}`, Def 4.1 | SOUND-WITH-GAPS: Def 4.1 for k>0 and the union identities of Lemma 4.4 are not covered (D1A-3, D1A-4) |
| Q8 mated map | SOUND |
| §4 route (b) for Lemma 2.19 (peel, cut, glue) | SOUND-WITH-GAPS (D1A-1, D1A-7, D1A-12); the cut/Φ part was run and holds for all n ≤ 9 |
| Lemma 2.18 as an anchor / Boltzmann law via τ | UNSOUND: the printed statement is false for ℓ ≥ 1 (D1A-1) |

## 1. Findings

### D1A-1 (BLOCKER for the Lemma 2.18 anchor and for `boltzmannMullin` as designed). Lemma 2.18 is false for ℓ ≥ 1
- Source: `prelim.tex` Def 2.17 (L433-441) and Lemma 2.18 `lem:Boltzmann from walk` (L443-470); paper.txt L1579 ff.
- Def 2.17 puts weight `4^{-n}` on **every** Mullin map with `#∂_L = ℓ, #∂_R = r, #∂^L = #∂^R = 0`, i.e. on every walk that
  ends at a simultaneous running minimum `(-ℓ,-r)` (the set `A_{ℓ,r}` of `Increments.tex`, proof of `lem:existence of
  Boltzmann Mullin map`). Lemma 2.18 claims that Z|[0,τ-1] conditioned on `E_{ℓ,r}` has this law, where τ is the **first**
  n with `L(n) = min_{j<n} L(j) - 1` and `R(n) = min_{j≤n} R(j)`. But for ℓ ≥ 1 many walks in `A_{ℓ,r}` have an earlier such
  time and so are never of the form Z|[0,τ-1]. Smallest counterexample: (ℓ,r) = (1,0), the walk `W` (one step (-1,0)): it
  is a size-1 map with the four counts (1,0,0,0), so Def 2.17 gives it probability `4^{-1}/C`; but τ = 1 for it (n = 1 is
  already a new strict minimum of L with R at its minimum), so `L(τ-1) = 0 ≠ -1`: it has probability 0 under the conditioned walk.
- Evidence (exhaustive, Python): |A_{ℓ,r}| versus the number F of walks whose τ equals n+1, by length n:
  (0,0): A = 1,2,10,70 / F = 1,2,10,70 (n = 0,2,4,6); (0,1): equal; (1,0): A = {1:1, 3:5, 5:35}, F = {3:1, 5:11};
  (1,1): A = {2:2, 4:16, 6:140}, F = {4:2, 6:30}. Equal exactly when ℓ = 0. So the claim `C_{ℓ,r} = 4 P[E_{ℓ,r}]` is false too.
- Impact: `carriers.md` §4 says "under R1 the Boltzmann law (Def 2.17 via Lemma 2.18) is the law of m_{τ-1} conditioned on
  E_{ℓ,r}"; `PLAN.md` §6 lists Lemma 2.18 as an anchor; §5 proposes `boltzmannMullin ℓ r` "via Lemma 2.18". All three inherit the
  error. The later use in the paper (`lem:existence of Boltzmann Mullin map`) goes through `A_{ℓ,r}` directly and is correct, and
  Lemma 2.19 only uses the weights of Def 2.17, so the paper's main line is unaffected.
- Correction: (i) log a source erratum (ERRATA.md, "Source errata") for Lemma 2.18; (ii) define `boltzmannMullin ℓ r` directly as
  the measure on `A_{ℓ,r}` (walks of any length ending at the simultaneous running minimum `(-ℓ,-r)`) with weight
  `4^{-|w|}/C_{ℓ,r}`, `C_{ℓ,r} = Σ_{w∈A_{ℓ,r}} 4^{-|w|}`; (iii) prove `0 < C_{ℓ,r} < ∞` as a lemma: `C = E[#{n : Z_n=(-ℓ,-r), both coordinates at running minima}]`
  and after each such time the walk returns to that point within the quadrant with probability ≤ 1/2 (first step E or N is
  needed, and a step W or S leaves), so `C ≤ 2`; (iv) the Lean replacement for the anchor "Lemma 2.18" is the statement "the
  Mullin bijection restricts to a bijection `A_{ℓ,r}` ↔ {maps with the four boundary counts}, and the law of the `m` of
  `Z|[0,τ_m]` given `Z|[τ_m,∞)` is this Boltzmann law" (the true content of `lem:existence of Boltzmann Mullin map`), or the
  literal τ-statement restricted to ℓ = 0. The orchestrator must put this in the statement packet: the anchor text changes.

### D1A-2 (MAJOR). Left/right sets: the right map must exclude `ba ∖ P`; marks and corners must be specified
- Source: Def 2.15 (L404-412), Lemma 2.19 proof (L482-520).
- `carriers.md` Q5 says "vertices/edges/half edges of m^L/m^R are the incident objects" of the left set (faces not in R̂(I)) and
  of the right set. For m^R this is wrong: the external face is in R̂(I) and is incident to the edges of `ba ∖ P`; the paper's
  right set is `P ∪` (the open unbounded component of ℂ∖I), which does **not** contain `ba ∖ P`. Correct rule (implemented in
  my probe): `Ê^L = I ∪ {e ∉ I : faces of e ∉ R̂}`, `Ê^R = P ∪ {e ∉ I : faces of e ∈ R̂}`; same for vertices and half edges
  (vertices of `I` are left; vertices of `P` are also right). `T^L = T ∩ Ê^L`, `T^R = P ∪ (T ∩ Ê^R)`. Note P may use black
  edges; they become tree edges in m^R.
- The cut maps are `m^L = (M̄^L, T^L, C^{1,L}, C^{2,L}, x², ∅)`, `m^R = (M̄^R, T^R, C^{1,R}, C^{2,R}, x², ∅)`: the marked
  vertex is `x²` (so `#∂^L = 0`) and the marked half edge is empty, as in the proof of Lemma 2.19. OQ3 does not say this.
  `C^{1,L}` has the first dart of `ba` as its clockwise-starting dart, `C^{2,L}` is the corner after the last dart of `ba`;
  `C^{1,R}`, `C^{2,R}` likewise with `P` (L506-509).
- Faithfulness of "leftmost" (Def 2.14): my literal implementation (restrict the rotation to the union U of geodesic
  arrows, outer-face boundary walk from the corner of U containing C¹ to the one containing C²) gives an arc of geodesic
  arrows in all 44 008 walks tested; x¹, x² are not cut vertices of U when x¹ ≠ x² so the corners are unique.
- Verification: §3.

### D1A-3 (MAJOR). Def 4.1 (infinite geodesic maps) for k > 0 cannot be expressed by dual reachability in `M̄_{0,∞}` alone
- Source: `Increments.tex` `def:infinite geodesic map` (L74-94), remark (2) after it.
- For k > 0, `I_k` contains the green edge `λ_{η_k}`, the purple/blue arc from `y_k` to `y_0`, `λ_0` and the yellow arc: objects
  of the triangulation `t_{0,∞}`, not of the map. In `M̄_{0,∞}` the half edges at `x_k` all lie in the external face, and the
  curve `I_k` separates them: those in blue triangles of `t_{0,η_k}` are in the left map, the others in the right map
  (remark (2), needed for `lem:left and right geodesic map characterization`). A face-based left set (carriers Q4) puts
  them all on one side. For k ≤ 0 `I_k` consists of `M̄`-edges and Q4 works.
- Correction: define left/right sets for Def 4.1 on the common refinement (the planar map `t ∪ black edges`, blue/purple edges
  subdivided at their midpoints; dart-level data exist in `TS`), or add the explicit time rule "a half edge at `x_k` is left
  iff its triangle has birth time ≤ η_k" and prove it equals the topological definition. Either way this is a new design item
  (≈ 500-1000 lines) and the `infiniteGeodesicMap` anchor depends on it.

### D1A-4 (MAJOR). The union identities of `lem:left and right geodesic map characterization` and `E^cross_{τ_k}` have no carrier support
- Source: `Increments.tex` L148-170 (equations after `lem:left and right geodesic map characterization`), Lemma 5.1 uses.
- The identities `M̄^{-k,R}_{0,∞} = M̄^R_{τ_k,∞} ∪ M̄_{0,τ_k}` etc. glue **maps with half edges**: the half edges of
  `∂^R t_{0,τ_k}` pair with the first purple half edges of `m_{τ_k,∞}` into black edges (`E^cross`). `carriers.md` Q7 only
  records a vertex/arrow embedding of `m_{a,n}` into `m_{0,n}` and states that `m_{a,n}` is not a subcomplex. For the
  statements one needs a dart-level decomposition of `m_{0,n}` at a time `a`: shared darts (time-labelled), the pairing of
  half edges across the cut (black pairs `(a',b')` with `a' ≤ a < b'`), and compatibility of `σ̂` at `u_a`. For `a = τ_k`
  (red arc empty) and `a = η_k` the rotation compatibility is the content of the paper's "= ∪"; none of this was probed.
- Correction: add to the Q7 deliverables an explicit lemma "decomposition at a time `a` with empty `∂^L` (resp. empty `∂^R`)"
  and probe it (walks ≤ 7, all such `a`) before freezing `shiftedMap`/`futureMullinMap`.

### D1A-5 (MAJOR, easy). Def 3.7 leftmost infinite geodesic: the predicate in Q5 is mis-worded
- Source: `Cut_vertex.tex` `def:infinite directed geodesic` (L108): the leftmost infinite geodesic is "the unique directed
  infinite boundary arc of the union of all infinite directed geodesics from x, started from x and having the union on its right".
- Q5 says "at every vertex, takes the leftmost outgoing dart (in the eventual rotation) among those starting an infinite
  geodesic". Two errors: (a) leftmost must be **relative to the incoming dart** (first U-dart clockwise after the reverse
  of the incoming dart), as in the finite `greedyArc`; (b) the candidate darts are the arrows of `U_∞(x)` (arrows lying on
  some infinite geodesic **from x**), not arrows from which some infinite geodesic starts. Also state it with `IsRotInf`
  functional at each vertex of the path (guaranteed a.s. since each vertex is active finitely often).

### D1A-6 (MINOR, source erratum + a lemma of the design is false as written). Shift lemma off by one for black edges
- Source: `prelim.tex` L575 ("`e_{(a,b)} ∈ E_{c,d}` iff `c ≤ a < b ≤ d`"); `carriers.md` Q3(b) states the same as the
  "shift lemma" and Q7 says it was checked (`shiftOK`).
- Evidence: independent Python check, all 21 845 walks of length ≤ 7 and all `0 ≤ c ≤ d ≤ n` (730 604 cases): the time
  pairs of `E_{c,d}` (shifted by c) equal `{(p,q) of E_{0,n} : c ≤ p, q ≤ d}` **only** after replacing `c ≤ a` by `c < a`
  for black edges (steps `N`,`S`): 41 220 failures with the printed rule, 0 with the corrected one (e.g. walk `NS`, c = 1,
  d = 2: the black edge (1,2) needs the triangle of step 1, which is not in `m_{1,2}`). Correct statement: red `(b-1,b)`:
  `c ≤ a` (⇔ triangle b ∈ (c,d]); black `(a,b)`: `c < a` and `b ≤ d`. Lemmas 2.21 / `lem:disjoint orientation` are unaffected.
- Correction: freeze the corrected lemma; log an erratum for L575.

### D1A-7 (MAJOR for 2.19 completeness). Size-0 Mullin maps and the representation of `v̄`
- Source: L441 ("`m(ℓ,r)` is also allowed to be of size 0, that is, a single point"), Def 2.15 degenerate case (L413), Lemma
  2.19 proof (`|P| = 0`).
- `MData D` (carriers Appendix A) needs `c1 c2 vbar : D`, so the single-point map (no darts) is not representable although
  it is a Boltzmann sample (ℓ = r = 0, n = 0) and the left cut map when `x¹ = x²`. `mullinMap []` is fine (it is the
  literal `t_0`), but `IsMullin` and the cut/glue statements need a separate "point" case (encoding walk `[]`), or corners as
  `Option D` with the convention that `none` means the vertex-only map.
- `vbar : D` "a dart based at the marked vertex" is not canonical: a vertex has several darts, so tuples with different
  `vbar` darts at the same vertex are different `MData` for the same Mullin map, and `f2∘f1∘f3 = id up to iso` would count
  several preimages (and Lemma 2.10's product `(|ba|+1)(H+1)` would be wrong). Mark `v̄` by its index along `ba`
  (`Fin (|ba|+1)`) or by an `Option`-dart on `ba` with the vertex `x¹` when `ba` is empty.

### D1A-8 (MINOR). `IsMullin` list omits "the arc `ba` is a simple path"
- Source: S1-P2, AUTO-1; `carriers.md` §4(b) lists "ba = φ̂-segment from C¹ to C² with no half edge and all in T" only. The
  simplicity (no repeated vertex/edge) must be an explicit clause; without it surjectivity and the visit-count claim fail
  (S1 counterexample). The cut maps satisfy it (every f3 call in §3 asserts a unique `v̄` position on the arc).

### D1A-9 (MINOR, process). Appendix A is not self-contained for the evidence
- The batteries `eulerOK`, `convCheck`, `shiftOK`, `tpInj`, `contourPrefix`, `lastKind`, `dualTree`, `prefStable` are not in
  Appendix A (probe files deleted), so these rows of the §2 evidence table could not be re-run in Lean. I re-ran everything
  that is present or re-derivable: `testF3`, `baOK`, `tpairOK`, `cycStats`, `lem213`, `matedOK`, `EdirsMono`, `quadExc`/`thm22`,
  `cmpLeftmost`, the two figure walks; all reproduce the stated numbers (§2). Euler/prefix-stability/dual-tree/`convCheck` are
  covered only through the oracle's `check()` and my §3 run (Euler asserted in `mullin.py`; the Φ counting identity re-derived
  at the level of actual maps).

### D1A-10 (MINOR). Mated map is a multigraph
- `matedEdges` deduplicates (`eraseDups`); the paper's `t*` is the dual cubic map, in which `i*`, `i+1*` can be joined by two
  edges (e.g. step `E` then `W`: shared red and green edge). Irrelevant for `sdp`, but the quiver `E*` should be stated as the
  set of darts or the doc should say "simple graph; multiplicities are irrelevant to every consumer" (§7.1 only uses `SDP`).

### D1A-11 (MINOR). Missing helper lemmas on the planar side
- Lemma 2.16/`lem:ST in left and right` needs "every face of the left set is dual-connected to the external face by a path
  avoiding `P`" (to conclude the closed curve `P[x,x'] ∪ S` has the external face on its left); not listed in Q4.
- Lemma 2.13's interface lemma (S) is correct: I checked it on 166 270 (arrow, time b) pairs with one endpoint in `V(m_b)`
  and one outside, all walks ≤ 7: the `V(m_b)`-endpoint always lies in `V̄(m_b)`; 0 violations. Route credible.

### D1A-12 (statement choice). Lemma 2.19 on encoding walks: faithful, with conditions
- Faithful if: (i) marks are `v̄ = x²`, `ē = ∅` (D1A-2); (ii) the law is Def 2.17 on `A_{ℓ,r}` (D1A-1); (iii) the `|P| = 0`
  case has `f3 m^L = []` and `m^R = m` (D1A-7); (iv) `E^L = E_{m^L}`, `E^R = E_{m^R}` are lemmas (verified, §3).
  Then `(m^L, E^L, m^R, E^R)` is a function of `(f3 m^L, f3 m^R)` and conversely (f3 injective on Def 2.5 maps; this
  is the AUTO-1 surjectivity, verified at the level of maps by `f2∘f1∘f3 = id` in all 175 groups of §3). Suggested anchor shape: for ℓ,r ≥ 0
  and `s`, `a`, `b`: `P[F_L = a, F_R = b | |P| = s] = P[F_L = a | |P| = s]·P[F_R = b | |P| = s]`, where `F_L, F_R : A_{ℓ,r} → List Step`
  are the encoding walks of the cut maps. The a.s. hypotheses (2.27) are correctly placed in theorems (not definitions): the design makes
  `x_k, y_k, τ_k, η_k : Option` total functions; Lemmas 3.2 and the finite statements need no a.s. event.

## 2. Oracle cross-check (Lean Appendix A vs `tools/ref/mullin.py`)

Recreated Appendix A as `.lake/probes/D1A/Base.lean` (module, 586 lines, elaborates with only the linter warning). Commands from
`P` after `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`: `lake env lean .lake/probes/D1A/{Run1,Run2,Run3}.lean`.

Per walk, all 21 845 walks of length 0..7, the canonical line `(walk | V | T | black | half | u_0..u_n | ∂_L arcs as (tail,head)
| ∂^L arcs | ∂_R half-edge tails | ∂^R half-edge tails | V(m) | V̄(m) | size | contour length | sdp(x¹,x²) | orientation as sorted
(tail, head, time pair) triples)` was produced on both sides and compared as strings after canonical sorting. Vertex ids are the
creation order of `t`, identical on both sides, so the "relabeling" is the identity on vertices; edges are compared through
their (tail, head, time-pair) triples.

| Field | Walks compared | Disagreements |
|---|---|---|
| red-vertex count, `|T|`, black count, half-edge count | 21 845 | 0 |
| `u_0,…,u_n` | 21 845 | 0 |
| four boundary pieces (yellow/red arcs as darts, purple/blue half edges as ordered tails; Lean splits by colour, Python by `v̄`, `ē`) | 21 845 | 0 |
| `V(m)`, `V̄(m)` | 21 845 | 0 |
| size = `n`, contour length, `sdp(x¹,x²)` | 21 845 | 0 |
| orientation `E` as (tail, head, time pair) triples | 21 845 | 0 |

(First comparison showed only formatting differences and tuple-order sorting in my harness, no semantic ones; two earlier runs
were discarded for that reason.) Also re-run in Lean: `f3∘f2∘f1 = id` for all walks n ≤ 7 (`[true ×8]`); Lemma 2.3 (my own
`lemma23`, min over `0 ≤ j ≤ n`) n ≤ 7; `baOK` n ≤ 6; `tpairOK` n ≤ 6; `cycStats` n ≤ 6 = `(0,0),(0,0),(0,0),(0,0),(0,4),(0,40),(0,307)`;
`lem213` n ≤ 6 = `(0,0),(0,2),(0,15),(0,92),(0,502),(0,2586),(0,12788)`; `matedOK`, `EdirsMono` n ≤ 7; quadrant excursions
`1,2,10,70,588,5544 = C_nC_{n+1}` with `thm22` true; `cmpLeftmost` = `(0,0,1),(2,0,2),(11,0,5),(50,0,14),(214,0,42),(892,0,132),(3667,0,429)`
for n = 0..6 (all as in Appendix B). Figure 6 walk: size 16, `redV=6, |T|=5, black=3, half=2, |ba|=2`, arcs (1,1,1,1), C¹≠C²,
walk read from PDF p. 18 equals `ENESNSSNWESNWWWE`; Figure 9 middle: size 20, `C¹=C²`, `|ba|=0`, arcs (0,0,4,2); both
`f3∘f2∘f1 = id`. Which side matches the paper: no disagreement arose, so none had to be decided; both sides
match the printed figure data. Python self-test is S1's tracked deliverable (not re-run).

## 3. New evidence: the cut maps and Φ (OQ3, answered positively for n ≤ 9)

Python harness (`tools/ref/mullin.py` imported, not edited; harness in the scratchpad): for every walk `w` of length ≤ 9 that ends at
a simultaneous running minimum (the set `A_{ℓ,r}`, 44 008 walks; 175 groups `(ℓ,r,s,n)` with ℓ ≥ 1, s ≥ 1), build the literal
leftmost geodesic from the union of geodesic arrows, the left/right sets by dual reachability as in D1A-2, the restricted rotations,
corners and marks, and check:
- the arc `ba` / `P` equals the clockwise walk from `C¹` to `C²` of the cut map; Euler `V - E + F = 2`; `T^L`, `T^R` spanning trees;
- `f3` of each cut map succeeds (contour length = size), and `f2∘f1∘f3 = id` (contour codes, arc length, marks equal);
- `E_{m^L}` = restriction of `E`; `E_{m^R}` = restriction with `P` singly oriented (Lemma 2.19 (Left)/(Right));
- size additivity `s(m) = s(m^L) + s(m^R) - s`;
- the `S_L` conditions (`#∂_L = ℓ`, no half edge, `sdp = s`, counterclockwise arc is the unique geodesic) and the `S_R` conditions
  (`#∂_L = s`, `r` half edges, `sdp = s`, clockwise arc geodesic);
- `Φ : A_{ℓ,r,s}[n] → S_L × S_R` (as walks `(f3 m^L, f3 m^R)`) is injective, lands in the walk-level sets `S_L`, `S_R` computed from the
  literal maps, and its cardinality equals `Σ_{a+b-s=n} |S_L[a]|·|S_R[b]|` in every group. Counts per n, e.g. (1,0,1): 1,5,35,294,2772 (n = 1,3,5,7,9);
  (1,1,1): 2,16,140,1344 (n = 2,4,6,8); (2,1,2): 3,33,346,3748 (n = 3,5,7,9).
Result: 0 problems, 0 mismatching groups. The first run failed because
my harness counted edges outside the cut map in `size()`; fixed in the harness, not a design issue.

## 4. Proof routes (item 3)

- **2.11**: route sound. The needed core is only "L̂(C) ∩ R̂(C) = ∅" (Jordan); with it the argument of Q4 closes (contour is a walk in
  faces; a first crossing of a C-edge goes right→left; every cycle contains a non-tree edge). Contour-as-face-walk must be proved
  (the face of a corner is constant along tree moves). (J) via Euler needs "genus of a connected submap ≤ genus"; R-b (induction along the procedure, dual-tree
  property) is cheaper because every intrinsic map is literal after AUTO-1. Size 1 500-2 500 credible.
- **2.12**: sound; second claim (ccw arc directed) uses the "infinite curve to ∞" fact: formal replacement is "the left face of a `ba`/external dart is the external face".
- **2.13**: sound via the interface lemma (S) (verified numerically, D1A-11); the topological step "closure of bounded component" is correctly replaced. High but credible.
- **2.16**: sound, needs D1A-2 definitions and D1A-11 helper.
- **3.2**: sound, purely graph-theoretic (checked by hand against the stack discipline: after a critical time both lower/upper arcs are empty, so pops only touch later edges and black edges only pair later half edges; purple never pairs). 300 lines credible.
- **3.11, 4.2**: sound given 2.13, 3.2; 4.2 additionally needs the leftmost-in-submap compatibility (D1A-4: rotation of `m_{τ_k,∞}` versus `m_{0,∞}`), not just arrows.
- **Prop 2.7 surjectivity (peeling)**: route (b) is sound; the six undo-cases are those of Q3(a); "planarity by Euler count" is only local if peeling removes a leaf/pairs a half edge. Needs D1A-7/8 clauses in `IsMullin`.
- **Lemma 2.19 (cut, glue, Φ)**: sound; the glue operation needs the arcs identified dart by dart and the corner rule of D1A-2. Estimates (12-17 k lines) are credible; the "cut" half is now backed by §3.
- **Hidden planar facts**: besides (J), the carrier needs "left-set faces connected to the external face" (D1A-11) and the splitting of the external face at `x_k` for Def 4.1 (D1A-3); both are expressible with darts.

## 5. Corrections the orchestrator must apply before freezing

1. Log a source erratum for Lemma 2.18 (false for ℓ ≥ 1); replace the anchor and define `boltzmannMullin` on `A_{ℓ,r}` with a finiteness lemma (D1A-1).
2. Fix the left/right object rule: right objects exclude `ba ∖ P`; cut maps carry marks `x²`, `∅` and the corners of D1A-2.
3. Add a "point" case (size 0) to `IsMullin`/`MData` and represent `v̄` canonically (index on `ba`); add "arc is simple" to `IsMullin` (D1A-7, D1A-8).
4. Correct the shift lemma (red `c ≤ a`, black `c < a`) and note the erratum at L575 (D1A-6).
5. Reword Def 3.7's predicate (relative to incoming, arrows of `U_∞(x)`) (D1A-5).
6. Add design items for Def 4.1 (k > 0) and for the dart-level decomposition at a time `a` (D1A-3, D1A-4) with a probe before freezing `shiftedMap`, `futureMullinMap`, `infiniteGeodesicMap`.
7. Note the multigraph convention of `t*` (D1A-10) and keep the batteries of Appendix B with the code in the final design document (D1A-9).

## 6. Not checked

Figure 7 / Figure 9 right (22-step walk is a drawing, not legible as a step list); Lemma 2.10 and the contour-prefix property
(`contourPrefix`) were not re-derived in Lean (batteries absent, D1A-9), though f3∘f2∘f1 = id and the oracle comparison cover
their consequences; no probe of Def 4.1 / `E^cross` / Lemma 5.1 relations beyond arrows and time pairs; the Boltzmann τ-law
(F-support) was not tested for conditional independence (irrelevant once D1A-1 is applied); infinite-map statements were only
checked through finite prefixes; (J) and the interface lemma (S) were not proved, only (S) tested (n ≤ 7).
