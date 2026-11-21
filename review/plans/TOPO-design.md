# TOPO-design: Tier B planar topology, time pairs, and Thm 1.7 (3), (4) on the frozen carriers (D4)

Author: D4 design agent (Sonnet). Date 2026-11-21. Nothing in `DirectedUST/` was touched; probes lived in `.lake/probes/D4/` (deleted at the end;
their elaborated statements are reproduced verbatim in Appendices A-C, the evaluation harness in Appendix D).

## 0. Verdict

1. **No defect in any frozen definition.** `orientation`/`MData.orient`, `MData.phi`, `baSeg`, `restSeg`, `halves`, `lowerVertices`, `upperVertices`,
   `startM`/`endM`, `MullinTriangulation.u`, `tailM`/`headM`, `Quiver FutureVertex`, `xVertex`, `IsBusemann` were evaluated on all 21 844 walks of
   length 1..7 (Section 1.3). Two documentation errors in *non-frozen* design text were found (Section 1.5): carriers.md Q7 (iv)/(S) "based at `u_a`
   only when the red arc is empty" is false as printed (correct: (S3) below), and the INF-design `VL` is only the left half of `V(m)`.
2. **Thm 1.7 (3), (4) need no planar topology at all.** The paper's route (Lemma 2.12 last claim, "right/left boundary arc is a directed path",
   Jordan-type pictures) can be replaced by a *dart-level dictionary*: the time-pair set of `E_{0,n}` is explicit in the walk
   (`tpairSet_eq`, Section 3.1), so the arrows `x_k -> x_{k-1}` (k <= 0) and the chain `x_0 -> x_1` of length `<= N-1`
   (`N = #{n : R(n) = 0 = min R}`) are read off the walk. The deterministic part (`busemann_path_bound`) is **already proved in a probe**; both frozen
   statements assemble from three sorried lemmas in the probe (Appendix C). This is a re-route keeping the statement (AUTO candidate, Q1 below):
   the graph nodes `sec4#boundary-arcs-directed`, `lem:2.12#ccw-arc-directed`, `def:fui-mullin-map#topological-lemmas` leave the Lean path of
   `thm:1.7.3`/`thm:1.7.4` (they remain needed only if the orchestrator wants the paper's route; `ccwArc_directed` is cheap and kept optional).
3. **Planar topology without the Jordan curve theorem, route chosen = parity potential on the dual tree** (Section 2). The combinatorial Jordan
   lemma (J) (`LHat ∩ RHat = ∅`) is proved from three landed/cheap facts: the dual graph (non-tree edges) is a tree (`dual_facts`), the fundamental cut
   of a tree edge is the dual path between its two sides (contour windows `[i,j]`, `two_cross`), and a cycle meets every vertex cut evenly. Carriers
   Q4's route (R-a) (Euler count for submaps) is *not* needed. Lemma 2.11 then follows from J plus the first contour crossing (`ctrX`, `wf`, `orient`),
   Lemma 2.12 (uniqueness) from J + 2.11, with all statements generic over `MData D` (`IsMullin`), hence reusable for the cut maps of Lemma 2.19.
4. **Lemma 2.13 is the riskiest packet** (planar separation in the induction, four endpoint cases). Both consumers (Lemma 3.11 at a cut time; Prop 7.1
   (7.3) for a geodesic `u_0 -> u_n`) end at the apex `u_n = x²`, so the first target is the apex-ending form `lemma_2_13_apex`.

Sizes: planar topology (J, 2.11, 2.12, (S), 2.13) ≈ 7.4k lines; time pairs + window + 2.21 ≈ 2.0k; Thm 1.7 (3), (4) ≈ 2.8k (of which 150 proved);
total ≈ 12.2k vs `INF-design` Tier B1-B4 ≈ 6.8k (+ geodesics B5-B7 ≈ 3.5k out of scope here) and carriers Q4 ≈ 4-5k. The increase is 2.13 (≈3k vs 1.8k)
and the dictionary/window (the oracle shows the window theorem is a walk-level statement, Section 3.2, but proving the dictionary is real work).

## 1. Frozen carriers and what "clockwise" means

### 1.1 Data
`m = (ofWalk xs).toData : MData MDart`: `alp` = `α̂`, `sig` = `σ̂` (clockwise rotation, `sigInv` = ccw), `phi x = sig (alp x)` (`MData.phi`),
faces = `phi`-orbits (`Fc h`, `fc h x`), vertices = `sig`-orbits (`Vtx h`, `vt h x`; head of `x` = tail of `alp x`), `tree` = `inT`, `c1`/`c2` = corners of the
external face named by the dart following the corner clockwise, `baSeg` = `iterList phi _ c1` up to `c2` (clockwise boundary arc `∂M(C¹,C²)`, a list
of darts, it is `yellow ++ red` arcs of `t_n`; verified `tailM` chain `x¹ -> x²` with `x² = u_n`), `restSeg`/`halves` = boundary from `c2` to `c1`,
`contour` = list of states `ctrX m t` (landed: `ctrX_succ`, `contour_eq_some`, `ctrX_inj`, `contour_ofWalk_append`).

### 1.2 Left, right, clockwise (definitions fixed by evaluation)
* **Left of a dart `x`** = face `fc h x`; **right** = `fc h (alp x)`. Evidence: for `x ∈ baSeg`, `fc_ba : fc h x = fc h c1` = the external face; `baSeg` is the
  clockwise boundary arc, which has the *unbounded* face on its left (paper: clockwise = unbounded component on the left). The contour state at time `t`
  sits in `wf h t = fc h (alp (ctrX t))` (the right face of the state); a non-tree step crosses from `fc (alp x)` (right) to `fc x` (left)
  (`wf_succ_nt`): "the first crossing is from the right to the left" of the paper's proof of Lemma 2.11, verbatim.
* `FReach h C S` = closure of a seed set `S` of faces under dual steps across edges not in `C`. `LHat h C` = closure of `{fc x | x ∈ C}`, `RHat h C` = closure of
  `{fc (alp x) | x ∈ C}`. `IsCW h C := fc h c1 ∈ LHat h C` (external face on the left, "unbounded component on the left"). This is **exactly** the notion used
  by the frozen cut maps (`floodFaces I (faceId endM)` = faces reachable from the external face across edges not in `I`) and by the Python oracle
  (`has_clockwise_directed_simple_cycle`, `right_has_ext` which closes the *left* faces and tests the external face).
* `IsSimpleCycle h C` : nonempty list of full darts of `dom`, closed chain (`vt (alp C[i]) = vt C[i+1 mod]`), pairwise distinct vertices (`vt`) and edges. Length 1 (black loop) and 2
  (parallel edges) are allowed; a tree edge with its reverse is *not* a simple cycle (same edge twice).
* The dual graph used by the landed `dualGraph h` has only non-tree edges (it is a tree: `dual_facts`); `LHat/RHat` use **all** non-`C` edges (tree and non-tree).

### 1.3 What the evaluation shows (Appendix D harness; frozen data dumped from Lean, analysed in Python independently of `tools/ref/mullin.py`)
All counts are over every walk of the stated length range, all simple cycles of the underlying undirected map.

| check | walks | instances | failures |
|---|---|---|---|
| (J) `LHat ∩ RHat = ∅` and `LHat ∪ RHat = all faces`, every simple cycle (both directions) | 1..7 | 976 cycles (n≤5), 5 400 (n≤6), 22 708 (n=7 alone) | 0 |
| parity potential `π_C` (route of §2.1): constant across non-`C` edges, flips across every `C` edge, constant on left faces, opposite on right faces | 1..7 | 5 400 (n≤6), 22 708 (n=7) cycles | 0 |
| Lemma 2.11 (no `E`-directed simple cycle with `ext ∈ LHat`) | 1..7 | 7 694 directed cycles at n=7, 353 at n≤5 | 0 |
| Lemma 2.12 uniqueness: enumerating all orientations of non-tree edges with (1)(2)(3) fixed, exactly one satisfies (4) and it equals `orientation` | 1..5 | 1 364 maps (all 2^{#nontree} choices) | 0 |
| Lemma 2.12 last claim (ccw arc from `x¹` to `x²`, half edges removed, is an `E`-directed chain) | 1..7 | 5 460 (n≤6) + 16 384 (n=7) walks | 0 |
| time pairs: `tail = u_a`, `head = u_b`, `a < b ≤ n`, red `⇔ b = a+1 ∧ step b ∈ {E,W}`, black `⇔ step b = S`, `(kind, tpair)` injective | 1..6 | all oriented darts | 0 |
| time pair dictionary: `tpairSet xs = {(red, j-1, j) : step j ∈ {E,W}} ∪ {(black, a, b) : N at a, S at b, first return of R}` (the walk-level description of §3.1) | 1..7 | 21 844 walks | 0 |
| stage lemma: `E_{0,b} = {x ∈ E_{0,n} : tpair.2 ≤ b}` and `tpair` stable | 1..6 | 30 948 (walk, b) | 0 |
| window theorem, **AUTO-4 corrected rule** (red `c ≤ a`, black `c < a`, `b ≤ d`) for the shifted walk `(xs.take d).drop c` | 1..6 | 140 780 (walk, c, d) | 0 (printed rule `c ≤ a` for both: 6 856 failures) |
| Lemma 2.13 on the **frozen** `lowerVertices` -> `upperVertices`, all simple directed paths | 1..7 | 15 985 paths (n≤6), 61 558 (n=7) | 0 |
| frozen `lowerVertices`/`upperVertices` = paper's characterization (`∂_L t` ∪ red vertex of purple triangles on `∂_R t`; `∂^L t` ∪ red vertex of blue triangles on `∂^R t`) | 1..7 | 21 844 walks | 0 |
| (S) interface: dart born after stage `s` with tail a vertex of `m_s` has tail in `upperVertices (m_s)` | 1..6 | 42 446 darts | 0 |
| (S2) red arc empty ⇒ such a tail is `u_s` | same | same | 0 |
| (S3) such a tail is `u_s` or a vertex of the red arc (`upperLeft`) | same | same | 0 |
| Thm 1.7(3) chain, Lean frozen data: for `R`-levels 0..2, consecutive times `n_i` with `R = min`, plus `η_{k+1}`: `u_{n_i} = u_{n_{i+1}}` or an arrow in `orientation (take n_{i+1})` | random 400 walks len 10..49 | 708 | 0 |
| Thm 1.7(4) chain: arrow `u_{τ_m} -> u_{τ_{m+1}}` in `orientation (take τ_{m+1})` | same | 686 | 0 |
| `sdp_{E_{0,η_1}}(x_0,x_1) ≤ N-1` (Python `Prefix`) | random 5 018 walks len ≤ 120 | 5 018 | 0 (strict `<` in 1 888) |

### 1.4 Statement of the faithful notions
The five notions above are what the proofs and all downstream statements use. No frozen definition needs a ruling. (The frozen `leftmostGeodesic`,
`geodesicCutMaps` were not re-evaluated here: out of scope; they use the same `floodFaces` notion, consistent with 1.2.)

### 1.5 Documentation findings (non-frozen text, no ruling needed)
* carriers.md Q4 H2 / Q7 (iv): "based in `V̄(m_a)`, and at `u_a` only when the red arc of `t_a` is empty" is false as printed (12 720 counterexamples: an `E` step
  attaches a new red edge at `u_s` with a non-empty red arc). The true statements are (S2) and (S3) above; `interface_tail` uses (S3).
* INF-design App. C `VL` (`lst` darts' endpoints) is not the paper's `V(m)`; use the frozen `lowerVertices`/`upperVertices` (validated above). The App. C statement
  `lemma_2_13` also lacked `hxs : xs ≠ []` (the empty walk has an empty `ofWalk` data) — added below.
* INF-design/carriers `lemma_2_21` as printed is arithmetic once the window rule is *defined*; its content is the **window theorem** (`window_tpairSet`): the orientation of
  the shifted walk is the window of `E_{0,n}`. Lemma 2.21 follows in 5 lines from it (`lemma_2_21` below).

## 2. Planar topology without the Jordan curve theorem

All statements are generic over `m : MData D` with `h : m.IsMullin` (so they apply verbatim to the cut maps `m^L, m^R` of Lemma 2.19), file prefix
`DirectedUST/Infrastructure/Mullin/Orientation/`. Elaborated: Appendix A (`T1.lean`).

### 2.1 (J) combinatorial Jordan lemma — route "parity potential on the dual tree" (replaces carriers Q4 (R-a)/(R-b))
Statements: `jordan_disjoint : Disjoint (LHat h C) (RHat h C)`, `jordan_cover : f ∈ LHat ∨ f ∈ RHat` (cover is easy, disjointness is the content).
Proof (checked numerically, row 2 of the table: 28 000+ cycles):
1. **Potential.** `T* := dualGraph h` is a tree (`dual_facts`: connected and acyclic; vertices = faces, edges = non-tree edges). Root it at `f0 = fc h c1`. For the set `S_C` of
   non-tree edges of `C` put `π_C f := |S_C ∩ path_{T*}(f0, f)| mod 2` (unique path, `SimpleGraph.IsTree`).
2. **(P1)** For a non-tree edge `e ∉ C` joining `f, g` (T*-adjacent): `π f = π g`; for `e ∈ C` non-tree: `π f ≠ π g`. (path extension in a tree.)
3. **(P2) Tree cut lemma** (the only place where planarity enters, and it is already encoded in the contour): for a tree dart `x`, `π (fc x) + π (fc (alp x)) = |S_C ∩ δ(x)| mod 2`,
   where `δ(x)` = non-tree edges with exactly one endpoint in the `T`-component below `x`. Proof: `TPair i j` (the two visits of the tree edge `x`; landed `tpair_data`,
   `tpair_other`) bounds a contour window; by `two_cross` the vertex walk `wv` is on the far side exactly for `i < t ≤ j`; a non-tree pair `NTPair p q` has endpoints `wv p, wv q` so it
   lies in `δ(x)` iff exactly one of `p,q` is in the window; the dual walk `wf` on `[i, j]` goes from `fc x`-side to `fc (alp x)`-side
   (`wf_succ_tree`, `wf_succ_nt`) crossing each non-tree edge once or twice; a walk in a tree crosses an edge an odd number of times iff the edge lies on the path (new small lemma
   `walk_parity_tree`, ~150 lines on top of `WalkBridge.Rch`/`one_cross`).
4. **(P3) Even cuts.** `|C ∩ δ| ` is even for every vertex cut `δ` of the graph and every simple cycle `C` (graph-theoretic; `C` is a closed chain of distinct vertices).
   With (P2) and `x ∉ C ∪ α C`: `π (fc x) = π (fc (alp x))`; with `x ∈ C ∪ αC` tree: they differ (`|C∩δ(x)|` even and contains `x`).
5. **(P4) Fan lemma** (rotation interval): for consecutive darts `x_i, x_{i+1}` of `C` at the vertex `v`, the faces `fc x_i` and `fc x_{i+1}` are joined by dual steps across the darts
   strictly between `alp x_i` and `x_{i+1}` in `σ̂`-order at `v` (all non-`C` since `C` is simple), hence `π (fc x_i) = π (fc x_{i+1})` (and the same on the right).
   (Same lemma, in the "joined across deleted edges" form, is the transfer lemma of §5.3.)
6. Hence `π_C` is constant `= a` on the seed of `LHat`, `= a+1` on the seed of `RHat`, constant along `FReach` steps: disjoint.
Size: `TreeCut` (P2, `walk_parity_tree`) ≈ 700, potential + P1/P3 ≈ 450, fan lemma ≈ 500, assembly + `IsSimpleCycle` API ≈ 350: **J ≈ 2.0k lines, risk medium-high**
(P2 is the only genuinely new combinatorial argument; every ingredient it uses is landed).

### 2.2 Lemma 2.11 (`no_cw_cycle`)
Statement (Appendix A): `IsSimpleCycle h C → (∀ x ∈ C, x ∈ m.orient) → ¬ IsCW h C`. Proof, following the paper:
(a) `C` contains a non-tree dart (`tree_facts`: `T` acyclic; loops and parallel tree edges are excluded by `vertices_nodup`/`edges_nodup`).
(b) Let `i` be the least contour position with `ctrX m i` a non-tree dart whose edge lies in `C`. By induction along the contour (`wf_succ_tree` stays, `wf_succ_nt` crosses a non-`C` edge)
    `wf h t ∈ FReach` from `wf h 0 = fc h c1` avoiding `C` for `t ≤ i`; `FReach` is symmetric.
(c) At `i`, `z = ctrX i` is the first crossing of its edge, so by `MData.orient` (`idxOf z < idxOf (alp z)`, positions from `ntpair_data`) `z` is the only `E`-dart of the edge and therefore `z ∈ C`;
    `wf h i = fc h (alp z)` is a right seed, so `fc h c1 ∈ RHat h C`.
(d) `IsCW` says `fc h c1 ∈ LHat h C`; contradiction with `jordan_disjoint`. Size ≈ 700. Also export `isCW_of_left_face_ext` (a cycle containing a dart `x` with `fc h x = fc h c1`, e.g. any
dart of `baSeg`, is clockwise by definition: used in 2.13 and Lemma 4.2).

### 2.3 Lemma 2.12 (`orient_isOrientationL212`, `orient_unique`, `ccwArc_directed`)
`IsOrientationL212 h E` packages (1)-(4) (Appendix A; `ba_single` encodes "singly oriented clockwise along `∂m`"; (3) is an `iff` with the negation, i.e. exactly one dart).
* `orient_isOrientationL212` (non-vacuity): (1)-(3) are the definition of `MData.orient` (`alp_ba_ne_ba`, `tree_alp`), (4) is `no_cw_cycle`. ≈ 250.
* `orient_unique`: for a non-tree edge `e`, `B_e` = the `T`-path between its endpoints (`treeReach`/`rch_ba_path`); `I_e = B_e ∪ e` is a simple cycle; by (1),(2) the darts of `B_e` in the direction
  that has `ext` on the left of every `baSeg` dart are in `E`; of the two directions of `I_e`, exactly one is `IsCW` (`jordan_cover` + `jordan_disjoint` applied to `I_e` and its reverse, whose
  `LHat/RHat` swap); (4) forces the dart of `e` into the other one, which is `orient`'s dart (compare with (2.11)(c)). ≈ 700.
* `ccwArc_directed` (only for the paper's route to Thm 1.7(3), (4), not needed by the re-route of §4): for `e` on the ccw arc, cases `e ∈ baSeg` / tree off `ba` / non-tree via `I_e`. ≈ 250. Optional.
Total ≈ 1.1k, risk medium (the direction bookkeeping of `I_e`).

## 3. Time pairs, the window theorem, Lemma 2.21, the interface lemma (S), Lemma 2.13

Files `DirectedUST/Infrastructure/Mullin/Orientation/{TimePairs,Window,Interface,Increasing}.lean`; elaborated: Appendix B (`T2.lean`).

### 3.1 Definitions
`tpair xs x` as in INF-design App. C (validated: tail `u_a`, head `u_b`). **Recommendation:** also define the walk-level sets
`redTimes xs := {j | 1 ≤ j ≤ |xs| ∧ xs[j-1] ∈ {e1, n1}}` and `blackPairs xs := {(a,b) | xs[a-1] = e2 ∧ xs[b-1] = n2 ∧ R(a-1) = R(b) ∧ ∀ j ∈ [a, b), R(j) > R(b)}`
(first return of `R`, the stack matching of blue half edges) and prove the **dictionary**

`tpairSet_eq : tpairSet xs = {(false, j-1, j) | j ∈ redTimes xs} ∪ {(true, a, b) | (a,b) ∈ blackPairs xs}`

(statement `tpairSet` in Appendix B). Every other time-pair statement is then a statement about walks: `tpair_lt`, `tpair_red`, `tpair_injOn`, `mem_orientation_take_iff`, `tpair_take`, `tpair_prefix_stable`
(the last two also follow from `orientation_prefix_stable`). Verified in the table (rows 6-8): red darts are exactly the `E`/`W` steps, black darts exactly the matched `N`/`S` pairs, one dart per pair.
Proof route of the dictionary: the landed `contour_ofWalk_append` (`contour (xs ++ [x]) = contour xs ++ [contourDart xs x]`), `MData.orient`'s `idxOf` rule (`idxOf_snoc_new/old`), `step_cases`,
the stack invariants `ofWalk_lst_inv`/`ofWalk_rst_inv` (blue half edge `inr a` is paired with `inr b` exactly at the first return of `R`), and `ofWalk_baSeg` (red edges stay singly oriented in `ba`
until popped, then both darts are oriented). ≈ 1.5k lines, risk medium (same material as Prop 2.7 `P4`).

### 3.2 Window theorem and Lemma 2.21
There is no frozen `E_{c,d}`; define it as `orientation ((xs.take d).drop c)` (the orientation of the shifted walk, vertices of the window map identified with those of `m_{0,d}` **only through time labels**:
the window map is not a submap, `carriers` Q7). `window_tpairSet` (Appendix B) states `shiftSet c (tpairSet window) = {q ∈ tpairSet xs | InWindow c d}` with the AUTO-4 rule. By the dictionary it is
pure walk combinatorics (red: steps `j ∈ (c, d]`; black: matched pairs inside the window are the pairs of `xs` with `c < a, b ≤ d` since the matching only looks at `R` between `a` and `b`), ≈ 300 lines.
`lemma_2_21` (Appendix B) ≈ 150. Verified: corrected rule 0 failures / 140 780, printed rule 6 856.
**Consequence for Sections 4/6/7 owners:** do not build `E_{c,d}` as an `MData` map; consume `tpairSet`, `tpair_tail/head` (via `uAt`) and the identification rule.

### 3.3 Interface lemma (S) (`Interface.lean`, ≈ 600)
`interface_tail` (S3) and `interface_tail_upper` (frozen `upperVertices` form) in Appendix B; proof by induction on `zs` with the red-path invariant "the active vertex `u_t` of a stage `t ≥ s` is a vertex born after `s`
or lies in `{u_s} ∪ redArcVerts (ofWalk (take s))`" (a pop moves `u` to its parent on the red path, a yellow push and `e1` create new vertices, `e2`/`n2` do not move `u`;
darts attach only at `u`: `step_facts`, `ofWalk_lst_inv`). Needs `AppendOnly` (landed in `Monotone`). The consequence used in 2.13: old interior vertices (not in `upperVertices`) receive no later dart,
so every dart at such a vertex lies in `E_s` or has a time pair `≤ s`.

### 3.4 Lemma 2.13 (`Increasing.lean`, ≈ 2.5-3.5k lines, **riskiest**)
Statement `lemma_2_13` (Appendix B, uses the frozen `lowerVertices`/`upperVertices` instead of INF-design `VL`) and its apex-ending form `lemma_2_13_apex` (`b.val = u`). Consumers: Lemma 3.11 at a cut time `T`
(path from `x_k ∈ lowerVertices` to `u_T = x²`, `upperVertices = {u_T}` because both upper arcs are empty at a critical time), Prop 7.1 (7.3) (`u_0 -> u_n`). The infinite statement used by Lemma 3.11 is `lemma_2_13_cut`
(a simple path to the cut vertex stays in `m_{0,T}`: `arrow_leave`, `arr_restrict_critical`, `stage_path_lift`, all landed; then `lemma_2_13_apex`).
Route: induction on `j` as in the paper, with every point-set statement replaced as follows (the oracle row "Lemma 2.13 on frozen data" validates the end statement; the intermediate claims below are *not yet evaluated* except (S)):
* `b_j ≤ a_{j+1}` case `step b_j = e1`: `u_{b_j}` is born at `b_j`, `u_{a_{j+1}} = u_{b_j}` exists at stage `a_{j+1}`: birth ≤ `a_{j+1}` (`isVert_mono`, `tpair_tail`). ≈ 150.
* Stage facts (T1): `e_1..e_j ∈ E_{b_j}` (stage lemma), `u_{b_j} = x²(m_{b_j})` (`tpair_head`, `endM`), `baSeg (m_{b_j})` is an `E_{b_j}`-directed clockwise simple path from `x¹` to `x²` (`ofWalk_baSeg`; `orient` rule).
* Case `a_{j+1} < b_{j+1} ≤ b_j` (the paper's "inside"): the closed curve `Γ = P(u_{a_1},u_{b_j}) ∪ ba(u_{a_1} -> u_{b_j})` is an undirected simple cycle; vertices not on `Γ` get a class `L/R`
  from any incident face (fan lemma P4); adjacent off-`Γ` vertices have the same class (an edge's two faces are `FReach`-adjacent), so a path from an `L`-class vertex to an `R`-class vertex meets `Γ`
  (**(SEP)**, replaces "for topological reasons", ≈ 400 lines from J); first hit `u_{b_i}` on `ba(m_{b_j})` gives the simple directed cycle `PC` in `E_{b_j}`
  (the part of `P` after `e_{j+1}` consists of `E_{b_j}` darts up to the first hit by (S3): later darts are based only at `u_{b_j}`/red-arc vertices, both on `Γ`'s boundary part), clockwise
  by `isCW_of_left_face_ext` (it contains a `ba` dart); contradiction with `no_cw_cycle` for `ofWalk (take b_j)`.
* Case `a_{j+1} < b_j < b_{j+1}` ("crossing"): `e_{j+1}` is black with half edge in `∂^R m_{b_j}`; by (S3) it is based at `u_{b_j}`/red arc; non-crossing `ntpair_nested` + (SEP) with the
  blue stack order of the half edges exclude it as in the paper; **to be worked out** (the paper's argument is by Figure 12; no evaluation done).
* Endpoint cases: start in `lowerVertices` is either a yellow-arc vertex (`I = (2.16)`) or a purple-triangle red vertex (`I` with `e_start, ∂^R t_n, λ_0`, (2.17)); end is `u_n` (apex form) or in the red arc / a blue-triangle
  red vertex. The apex form removes the end cases.
Plan: **TP6a** apex-ending + yellow-arc start (covers Prop 7.1 and Lemma 3.11 for `k ≤ 0`), **TP6b** purple start (`k > 0`) and the general ends. If TP6a fails after one Sonnet attempt, a Fable attempt is warranted (CLAUDE.md rule).

## 4. Thm 1.7 (3), (4)

Files `DirectedUST/Internal/Thm17/{PathBound,StepArrows,LChain,RChain,GeomTail}.lean`, providers `Internal/Anchors/Thm_1_7_{3,4}.lean`. Appendix C is the probe (elaborates; `PathBound` proved, two cores assembled from sorried inputs).

* **T17-A `busemann_path_bound`** (PROVED in the probe, 20 lines): `IsBusemann Z X`, `xVertex k = some a`, `xVertex k' = some b`, `p : Path a b` ⇒ `X k - X k' ≤ p.length`. Uses `exists_admissible` (landed) + `sdp_triangle`. (Footnote 3's admissible sequence is exactly that lemma.)
* **Thm 1.7(4)** (`thm_1_7_4_core` assembled in the probe): `exists_arrow_xneg` (`k ≤ 0`, `x_k ⟶ x_{k-1}`): `τ = τ_{|k|+1}` (`hitTimeL`), the step `Z (τ-1) = n1` at `L = min = k` is a yellow push (`lemma_2_3`:
  `lst` has no red dart), `u_{τ-1} = x_k` (`u_eq_of_lmin`, `xVertex_negSucc_eq`), the new dart is in `baSeg` hence in `orientation` (Prop 2.7 packet `ofWalk_baSeg`, `orient`), tail `u_{τ-1}`, head `u_τ = x_{k-1}`. ≈ 450.
  Then `thm_1_7_4_assembled` = `filter_upwards [hB, thm_1_7_4_core]`.
* **Thm 1.7(3)**: `rMinTimes Z := {n | R(n) = 0 ∧ ∀ j ≤ n, 0 ≤ R(j)}`, `rMinCount := ncard`. **`exists_path_x0_x1`**: a path of length `+1 ≤ rMinCount` (i.e. `≤ N - 1`) from `x_0` to `x_1` when `x_1` exists.
  Chain: consecutive times `s < t` of `rMinTimes` (then `t = s+1` with step `e1`/`n1`, or step `e2` at `s+1` matched by `n2` at `t`): arrow `u_s -> u_t` is the red dart `(s, s+1)` or the black dart `(s+1, t)` of the dictionary
  (both in `orientation (take t)`, `u_{s+1} = u_s` for `e2`); last time `s_max`: `Z s_max = n2` at the empty `∂^R`, `u` unchanged, so `u_{s_max} = u_{η_1} = x_1` (`xVertex_nat_eq`); `u_0 = x_0`.
  Lifting to the infinite quiver by `uVert_val` + `arr_prefix_mono`. ≈ 800 (+ dictionary). Python: 5 018 cases, `sdp ≤ N-1` (the paper's `d = N-1`).
* **`walkLaw_rMinCount`**: `walkLaw {Z | m + 1 ≤ rMinCount Z} ≤ (3/4)^m`. With `τ := first n ≥ 1 with R_n ∈ {0,-1}` and `iterTime τ` (`Infrastructure/Walk/StrongMarkov.lean`): `{N ≥ m+1} ⊆ {σ_m < ∞ ∧ ∀ i < m, first step of block i ≠ n2}`
  and by `strongMarkov_inter` + induction the measure is `≤ (3/4)^m` (no recurrence of `R` needed; `strongMarkov_inter` is stated with `{τ < ∞}`). ≈ 700-900.
* **Assembly** `thm_1_7_3_assembled`: `c := log (4/3)`; a.s. `X 1 - X 0 ≥ -(N-1)` ⇒ `{X 1 - X 0 ≤ -x} ⊆ᵐ {⌈x⌉₊ + 1 ≤ N}` ⇒ `≤ (3/4)^⌈x⌉₊ ≤ (3/4)^x = exp(-c x)`. ≈ 120 (probe has the statement; routine real analysis).
* The frozen statements do not use `hX : Measurable X` (the proof is a.s. deterministic + a null set): both assemblies elaborate with `hX` unused.
Dependency on the paper: `thm:1.7.3#green-edge-chain`, `#edges-oriented`, `sec4#fuist-vs-fui-mullin-map`, `sec4#boundary-arcs-directed` are replaced by the walk-level chain; `thm:1.7.3#d-count` (Lemma 2.20) is *not* needed because
`rMinCount` is the count itself (the identification `d + 1 = N` of the paper is replaced by the inequality `p.length + 1 ≤ N`).

## 5. Exports

### 5.1 To Lemma 2.19 (cut maps, Lemma 2.16)
Generic over `MData D` + `IsMullin`: `IsSimpleCycle`, `LHat/RHat/IsCW`, `jordan_*`, `no_cw_cycle`, `orient_isOrientationL212`, `orient_unique` (applies to `m^L, m^R`, the identification `E^L = E_{m^L}`, `E^R = E_{m^R}` of `Phi-orientation-left/right`).
Missing and **not** in this design: the **transfer lemma** (TR): for a submap `m'` (restriction of `σ̂, α̂` to a dart set, as in `geodesicCutMaps`), a simple cycle `C` of `m'` that is `IsCW` in `m'` is `IsCW` in `m`. Route: each `φ'`-step is a chain of `φ`-faces
joined across deleted edges (the fan lemma P4 in "deleted edges" form), so `FReach`-reach in `m'` implies `FReach`-reach in `m` avoiding `C`; and `ext_{m'}`'s seed dart `c1'` lies in `fc h c1`'s class. ≈ 500 lines, to be added to the 2.19 plan. Also needed there: (H1) of carriers Q4 (faces of the left set are
reachable from `ext` avoiding `P`): `FReach` API (`symm`, `trans`, `mono_in_avoided_set`).
### 5.2 To Thm 1.7 (1), (2) / §4 / §7
`tpairSet_eq`, `tpair_tail/head`, `tpair_prefix_stable`, `window_tpairSet` (+ `lemma_2_21`) for Lemmas 4.2-4.7, Prop 4.4, Thm 6.4, Prop 7.1; `lemma_2_13_cut` for Lemma 3.11 and Cor 3.10; `busemann_path_bound` for any
"geodesic ⇒ increment" use; `no_cw_cycle` for Lemma 4.2 (`isCW_of_left_face_ext`). Lemma 3.11's second half (first exit time `T`) is `InWindow` arithmetic.
### 5.3 Infinite-map versions (`def:fui-mullin-map#topological-lemmas`)
Discharged by finite statements plus stability, not by an infinite-map notion of clockwise: (2.11) every finite simple cycle lives at a stage and is checked there (`no_cw_cycle` at that stage; no infinite `IsCW` is defined, nothing in Tier B consumes one);
(2.12 boundary arcs) the left arc is the arrows of §4 (`exists_arrow_xneg`), the right arc is the chain of §4 (`exists_path_x0_x1` and its general-level version); (2.13) is `lemma_2_13_cut`; time pairs are stable by `tpair_prefix_stable`, `arr_prefix_mono`.
Recommendation: mark the node as discharged through these.

## 6. Packet plan

Sizes: S < 500, M < 3000. Two workers; Tier B starts after `thm_1_5` (sealed), no dependency on unfinished work. Owned files:
`Infrastructure/Mullin/Orientation/{Cycle,TreeCut,Potential,Fan,Jordan,NoCwCycle,Characterize,TimePairs,Window,Interface,Increasing}.lean`, `Internal/Thm17/{PathBound,StepArrows,LChain,RChain,GeomTail}.lean`, providers `Internal/Anchors/Thm_1_7_{3,4}.lean` (currently quarantined empties).

| packet | content | est. | size | deps | risk |
|---|---|---|---|---|---|
| **TH1** | `PathBound` (proved in the probe) + provider skeleton | 150 | S | landed | low |
| **TP4** | `TimePairs.lean` dictionary `tpairSet_eq`, `tpair_*` lemmas, stage lemma, `Window.lean` (`window_tpairSet`, `lemma_2_21`) | 1.9k (M) | M | landed (`contour_ofWalk_append`, `ofWalk_baSeg/halves/lst_inv/rst_inv`) | medium |
| **TH2** | `LChain` (`exists_arrow_xneg`, `thm_1_7_4`, provider 1.7(4)) | 450 | S | TP4 (or `ofWalk_baSeg` directly) | low-medium |
| **TH3** | `RChain` (`exists_path_x0_x1`) | 800 | M | TP4 | medium |
| **TH4** | `GeomTail` (`walkLaw_rMinCount`, `thm_1_7_3` assembly, provider 1.7(3)) | 900 | M | StrongMarkov; independent of TP4 | medium |
| **TP1** | `Cycle`, `TreeCut`, `Potential`, `Fan`, `Jordan` (J) | 2.0k | M | landed `DualTree/TreeContour/WalkBridge` | **medium-high** |
| **TP2** | `NoCwCycle` (2.11) | 700 | S/M | TP1 | medium |
| **TP3** | `Characterize` (2.12; `ccwArc_directed` optional) | 1.1k | M | TP1, TP2 | medium |
| **TP5** | `Interface` (S) | 600 | M | landed | medium |
| **TP6a** | `Increasing` apex form, yellow start; `lemma_2_13_cut` | 2.0k | M | TP2, TP4, TP5 | **high** |
| **TP6b** | purple start, general ends, `lemma_2_13` | 1.2k | M | TP6a | high |
| TR (not here) | transfer lemma for cut maps | 500 | S | TP1 | medium |
| total | | ≈ 11.8k (+ TR 0.5k) | | | |

Two-worker schedule: **W1:** TH1 → TP4 → TH2 → TH3 → TH4 (Thm 1.7 (3), (4) sealed after ≈ 4.8k lines, no topology on the path; TH4 can start any time in parallel to TP4);
**W2:** TP1 → TP2 → TP3 → TP5 → TP6a → TP6b. Lemma 2.19 (BZ stubs) can start on TP1-TP3 exports as soon as TP3 lands.
Risks, riskiest first: (1) TP6 separation argument and the crossing case (Figure 12, no evaluation of the intermediate claims yet; mitigate: run the claims on the dump harness before coding, spike one week, Fable on failure);
(2) TP1 (P2) parity of the fundamental cut = dual path (the `wv/wf` windows; mitigation: the parity row of the table, plus an `#eval`-checkable Bool version of `π` on small maps before proving);
(3) TP4 dictionary on `inl`/`inr` dart ids (`triOf`/`dartRev` junk values: `tpair` is a function with junk `(0,0)` on half edges and unoriented darts; all lemmas carry `x ∈ orientation xs`);
(4) TH4 strong-Markov bookkeeping (index shifts between `iterTime` and `rMinTimes`);
(5) the window theorem's definition of `E_{c,d}` (Q4 below) if Section 4 owners need `MData`-level shifted maps.

Comparison. carriers Q4: (J) 1.5-2.5k with Euler route; here 2.0k via the dual tree, no Euler/genus argument. INF-design B1-B4: 6.8k; here J+2.11+2.12 ≈ 3.8k (vs 3.5k), time pairs+window ≈ 1.9k (vs 1.5k),
(S)+2.13 ≈ 3.8k (vs 1.8k): the difference is 2.13, whose separation argument is not "robust" at the level of detail needed. Thm 1.7 (3),(4): 2.8k beyond TP4 (INF-design had none; the paper's route would additionally need 2.11/2.12 + a black-edge/boundary-arc argument ≈ 4k+).

## 7. Open questions
Q1 (orchestrator, AUTO candidate). Log the Thm 1.7(3), (4) re-route (dictionary instead of Lemma 2.12's ccw arc): statements unchanged, graph nodes `thm:1.7.3#green-edge-chain`, `#edges-oriented`, `sec4#boundary-arcs-directed`, `thm:1.7.4#proof` are discharged by `exists_arrow_xneg`/`exists_path_x0_x1`.
Q2. Define `E_{c,d}` as `orientation ((xs.take d).drop c)` with the time-label identification (§3.2)? Needed by §4/§7 packets; AUTO-4 then applies to exactly this object.
Q3. General `lemma_2_13` (graph node) or only the apex form for the audit? Both consumers need the apex form; the general form (TP6b) is ≈ 1.2k extra. Recommendation: apex first, general only if the audit of `lem:2.13` insists.
Q4. TP6 spike: allow a Fable attempt for TP6a if the first Sonnet attempt does not close the "inside" case in one packet.
Q5. Faithfulness of the frozen `lowerVertices`/`upperVertices` (validated for n ≤ 7); no author item.

## Appendix A. Planar topology statements (probe `T1.lean`, verbatim; elaborates, `sorry` only here)

```lean
import DirectedUST.Infrastructure.Mullin.Generic.TreeContour
import DirectedUST.Infrastructure.Mullin.Generic.DualTree
import DirectedUST.Infrastructure.Mullin.Generic.HalfOrder
import DirectedUST.Infrastructure.Mullin.Infinite.Monotone
import DirectedUST.Infrastructure.Mullin.Procedure.Contour
import DirectedUST.Internal.Thm15.Busemann
import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerVertices
import DirectedUST.Frozen.Triangulation.MullinTriangulation_upperVertices

open DirectedUST DirectedUST.Mullin

namespace DirectedUST.Mullin.Orientation
variable {D : Type} [DecidableEq D] {m : MData D}

/-! ## Combinatorial notions on a Mullin map (orientation-agnostic) -/

/-- a simple cycle of full darts: closed chain (head of `C[i]` = tail of `C[i+1]`), distinct vertices, distinct edges -/
structure IsSimpleCycle (h : m.IsMullin) (C : List D) : Prop where
  ne_nil : C ≠ []
  mem_dom : ∀ x ∈ C, x ∈ m.dom ∧ m.alp x ≠ x
  chain : ∀ i (hi : i < C.length), vt h (m.alp C[i]) = vt h (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))
  vertices_nodup : (C.map (vt h)).Nodup
  edges_nodup : (C.map fun x => s(x, m.alp x)).Nodup

/-- faces reachable from a seed set by dual steps across edges not in `C` -/
inductive FReach (h : m.IsMullin) (C : List D) (S : Set (Fc h)) : Fc h → Prop
  | seed {f} : f ∈ S → FReach h C S f
  | step {f} (x : D) : FReach h C S f → x ∈ m.dom → fc h x = f → x ∉ C → m.alp x ∉ C →
      FReach h C S (fc h (m.alp x))

/-- faces on the left of `C` (the left faces of its darts and everything reachable from them) -/
def LHat (h : m.IsMullin) (C : List D) : Set (Fc h) := {f | FReach h C {g | ∃ x ∈ C, fc h x = g} f}
/-- faces on the right of `C` -/
def RHat (h : m.IsMullin) (C : List D) : Set (Fc h) := {f | FReach h C {g | ∃ x ∈ C, fc h (m.alp x) = g} f}

/-- `C` is clockwise: the external face (the face of the corner `c1`) is on its left -/
def IsCW (h : m.IsMullin) (C : List D) : Prop := fc h m.c1 ∈ LHat h C

/-- (J) combinatorial Jordan lemma -/
theorem jordan_disjoint (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) :
    Disjoint (LHat h C) (RHat h C) := sorry
theorem jordan_cover (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) (f : Fc h) :
    f ∈ LHat h C ∨ f ∈ RHat h C := sorry

/-- Lemma 2.11 -/
theorem no_cw_cycle (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C)
    (hE : ∀ x ∈ C, x ∈ m.orient) : ¬ IsCW h C := sorry

/-- the requirements (1)-(4) of Lemma 2.12 on a set `E` of darts -/
structure IsOrientationL212 (h : m.IsMullin) (E : D → Prop) : Prop where
  subset : ∀ x, E x → x ∈ m.dom ∧ m.alp x ≠ x
  tree_off_ba : ∀ x ∈ m.dom, m.tree x = true → x ∉ m.baSeg → m.alp x ∉ m.baSeg → E x
  ba_single : ∀ x ∈ m.baSeg, E x ∧ ¬ E (m.alp x)
  nontree_single : ∀ x ∈ m.dom, m.tree x = false → m.alp x ≠ x → (E x ↔ ¬ E (m.alp x))
  no_cw : ∀ C, IsSimpleCycle h C → (∀ x ∈ C, E x) → ¬ IsCW h C

theorem orient_isOrientationL212 (h : m.IsMullin) : IsOrientationL212 h (· ∈ m.orient) := sorry
theorem orient_unique (h : m.IsMullin) {E : D → Prop} (hE : IsOrientationL212 h E) :
    ∀ x, E x ↔ x ∈ m.orient := sorry

/-- the ccw boundary arc from `x¹` to `x²`, half edges excluded: reverses of the full darts of `restSeg`, in reverse order -/
def ccwArc (m : MData D) : List D := (m.restSeg.filter fun x => m.alp x ≠ x).reverse.map m.alp
theorem ccwArc_directed (h : m.IsMullin) : (∀ x ∈ ccwArc m, x ∈ m.orient) ∧
    (ccwArc m).IsChain (fun x y => vt h (m.alp x) = vt h y) := sorry

end DirectedUST.Mullin.Orientation
```

## Appendix B. Time pairs, window, interface, Lemma 2.13 statements (probe `T2.lean`, verbatim)

```lean
import DirectedUST.Infrastructure.Mullin.Infinite.Monotone
import DirectedUST.Infrastructure.Mullin.Infinite.CutPaths
import DirectedUST.Infrastructure.Mullin.Procedure.Contour
import DirectedUST.Internal.Thm15.Busemann
import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerVertices
import DirectedUST.Frozen.Triangulation.MullinTriangulation_upperVertices
import DirectedUST.Frozen.Triangulation.MullinTriangulation_triOf
import DirectedUST.Frozen.Triangulation.DartRev
import DirectedUST.Frozen.Triangulation.MullinTriangulation_u
import DirectedUST.Frozen.Triangulation.TTri
import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex

open DirectedUST DirectedUST.Mullin

namespace DirectedUST.Mullin.Orientation

/-- time pair of an oriented dart of `m_{|xs|}` (INF-design App. C; checked: tail `u_a`, head `u_b`, `a < b`, window rule) -/
def tpair (xs : List Step) (x : MDart) : ℕ × ℕ :=
  let t := MullinTriangulation.ofWalk xs
  match x with
  | .inl d => let b := ((t.triOf (dartRev d)).map TTri.birth).getD 0; (b - 1, b)
  | .inr j => match t.alp x with
     | .inr j' => (min j j', max j j')
     | .inl _ => (0, 0)

/-- `u_j` of the walk `xs` (stage `j`) -/
def uAt (xs : List Step) (j : ℕ) : ℕ := (MullinTriangulation.ofWalk (xs.take j)).u

/-- kind of the dart: red/yellow (`inl`) or black (`inr`) -/
def isBlack : MDart → Bool | .inr _ => true | .inl _ => false

/-! ### B3: time pairs -/
theorem tpair_lt {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (tpair xs x).1 < (tpair xs x).2 ∧ (tpair xs x).2 ≤ xs.length := sorry
theorem tpair_tail {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (MullinTriangulation.ofWalk xs).tailM x = uAt xs (tpair xs x).1 := sorry
theorem tpair_head {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (MullinTriangulation.ofWalk xs).headM x = uAt xs (tpair xs x).2 := sorry
theorem tpair_red {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) (hr : isBlack x = false) :
    (tpair xs x).1 + 1 = (tpair xs x).2 := sorry
theorem tpair_injOn {xs : List Step} {x y : MDart} (hx : x ∈ orientation xs) (hy : y ∈ orientation xs)
    (h : tpair xs x = tpair xs y ∧ isBlack x = isBlack y) : x = y := sorry
/-- stage lemma: `x ∈ E_{0,n}` lies in `E_{0,b}` for every `b ≥` its second time, and only for those -/
theorem mem_orientation_take_iff {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) {b : ℕ} (hb : b ≤ xs.length) :
    x ∈ orientation (xs.take b) ↔ (tpair xs x).2 ≤ b := sorry
theorem tpair_take {xs : List Step} {x : MDart} {b : ℕ} (hx : x ∈ orientation (xs.take b)) :
    tpair xs x = tpair (xs.take b) x := sorry
theorem tpair_prefix_stable (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {x : MDart}
    (hx : x ∈ orientation (prefixList Z m)) : tpair (prefixList Z n) x = tpair (prefixList Z m) x := sorry

/-! ### B3: window rule (AUTO-4) and Lemma 2.21 -/
def InWindow (c d : ℕ) (x : MDart) (p : ℕ × ℕ) : Prop :=
  (match x with | .inl _ => c ≤ p.1 | .inr _ => c < p.1) ∧ p.2 ≤ d

/-- the set of (kind, time pair) of the oriented darts of a walk -/
def tpairSet (xs : List Step) : Set (Bool × ℕ × ℕ) :=
  {q | ∃ x ∈ orientation xs, q = (isBlack x, tpair xs x)}
/-- the same set shifted by `c` -/
def shiftSet (c : ℕ) (S : Set (Bool × ℕ × ℕ)) : Set (Bool × ℕ × ℕ) :=
  {q | ∃ r ∈ S, q = (r.1, r.2.1 + c, r.2.2 + c)}

/-- window theorem: `E_{c,d}` (orientation of the window walk) = the window of `E_{0,n}` as sets of (kind, time pair) -/
theorem window_tpairSet (xs : List Step) (c d : ℕ) (hcd : c ≤ d) (hd : d ≤ xs.length) :
    shiftSet c (tpairSet ((xs.take d).drop c)) =
      {q | ∃ x ∈ orientation xs, q = (isBlack x, tpair xs x) ∧ InWindow c d x (tpair xs x)} := sorry

/-- Lemma 2.21: `E_{0,a}` and `E_{a,∞}` are disjoint (as (kind, time pair) sets) -/
theorem lemma_2_21 (xs : List Step) (a : ℕ) (ha : a ≤ xs.length) :
    Disjoint (tpairSet (xs.take a)) (shiftSet a (tpairSet (xs.drop a))) := sorry

/-! ### B4: interface lemma (S) and Lemma 2.13 -/
/-- the vertices on the red arc `∂^L t_s` of the stage -/
def redArcVerts (s : MullinTriangulation) : List ℕ :=
  s.toData.upperLeft.flatMap fun x => [s.tailM x, s.headM x]

theorem interface_tail (xs zs : List Step) (hxs : xs ≠ []) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk (xs ++ zs)).mdarts)
    (hnew : x ∉ (MullinTriangulation.ofWalk xs).mdarts)
    (hv : IsVert xs ((MullinTriangulation.ofWalk (xs ++ zs)).tailM x)) :
    (MullinTriangulation.ofWalk (xs ++ zs)).tailM x = (MullinTriangulation.ofWalk xs).u ∨
      (MullinTriangulation.ofWalk (xs ++ zs)).tailM x ∈ redArcVerts (MullinTriangulation.ofWalk xs) := sorry
theorem interface_tail_upper (xs zs : List Step) (hxs : xs ≠ []) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk (xs ++ zs)).mdarts)
    (hnew : x ∉ (MullinTriangulation.ofWalk xs).mdarts)
    (hv : IsVert xs ((MullinTriangulation.ofWalk (xs ++ zs)).tailM x)) :
    (MullinTriangulation.ofWalk (xs ++ zs)).tailM x ∈ (MullinTriangulation.ofWalk xs).upperVertices := sorry

def pathDarts {xs : List Step} : {a b : MullinVertex xs} → Quiver.Path a b → List MDart
  | _, _, .nil => []
  | _, _, .cons p e => pathDarts p ++ [e.1]

/-- Lemma 2.13 (frozen `lowerVertices` / `upperVertices` as endpoint sets) -/
theorem lemma_2_13 (xs : List Step) (hxs : xs ≠ []) {a b : MullinVertex xs} (p : Quiver.Path a b)
    (hsimple : p.vertices.Nodup)
    (ha : a.val ∈ (MullinTriangulation.ofWalk xs).lowerVertices)
    (hb : b.val ∈ (MullinTriangulation.ofWalk xs).upperVertices) :
    ((pathDarts p).map (tpair xs)).IsChain (fun u v => u.2 ≤ v.1) ∧
    ∀ x ∈ pathDarts p, (tpair xs x).1 < (tpair xs x).2 ∧ (tpair xs x).2 ≤ xs.length := sorry
/-- apex-ending specialisation used by Lemma 3.11 and Prop 7.1 -/
theorem lemma_2_13_apex (xs : List Step) (hxs : xs ≠ []) {a b : MullinVertex xs} (p : Quiver.Path a b)
    (hsimple : p.vertices.Nodup) (ha : a.val ∈ (MullinTriangulation.ofWalk xs).lowerVertices)
    (hb : b.val = (MullinTriangulation.ofWalk xs).u) :
    ((pathDarts p).map (tpair xs)).IsChain (fun u v => u.2 ≤ v.1) := sorry

/-! ### infinite-map version (Lemma 3.11 consumer): a simple infinite-quiver path from `x_k` to the cut vertex `u_T` stays in `m_{0,T}`,
 and its time pairs chain -/
theorem lemma_2_13_cut (Z : ℕ → Step) {T : ℕ} (hT : IsCriticalAt (prefixList Z T)) (hT1 : 1 ≤ T)
    {a : FutureVertex Z} (ha : a.val ∈ (MullinTriangulation.ofWalk (prefixList Z T)).lowerVertices)
    (p : Quiver.Path a (uVert Z T)) (hsimple : p.vertices.Nodup) :
    ∃ (a' b' : MullinVertex (prefixList Z T)) (q : Quiver.Path a' b'),
      a'.val = a.val ∧ b'.val = (uVert Z T).val ∧ q.length = p.length ∧
      q.vertices.Nodup ∧ ((pathDarts q).map (tpair (prefixList Z T))).IsChain (fun u v => u.2 ≤ v.1) := sorry
end DirectedUST.Mullin.Orientation
```

## Appendix C. Thm 1.7 (3), (4): path bound proved, cores assembled (probe `T3.lean`, verbatim)

```lean
import DirectedUST.Internal.Thm15.Busemann
import DirectedUST.Internal.Thm15.Hit
import DirectedUST.Internal.Prop35.Infinite
import DirectedUST.Infrastructure.Mullin.Infinite.CutPaths
import DirectedUST.Frozen.Probability.WalkLaw
import DirectedUST.Frozen.Future.IsBusemann

open MeasureTheory DirectedUST DirectedUST.Mullin
open scoped ENNReal

namespace DirectedUST.Thm17

/-! ### T17-A: Busemann increments are bounded by directed path lengths (deterministic) -/
theorem busemann_path_bound (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (hx : ∀ k, (xVertex Z k).isSome) {X : ℤ → ℤ} (hB : IsBusemann Z X) {k k' : ℤ}
    {a b : FutureVertex Z} (ha : xVertex Z k = some a) (hb : xVertex Z k' = some b)
    (p : Quiver.Path a b) : X k - X k' ≤ p.length := by
  obtain ⟨K, w, hinj, -, hreach⟩ := exists_admissible Z hS hx a b
  obtain ⟨J, hJ⟩ := hB.2 k k' a b ha hb w hinj hreach
  have h := hJ J le_rfl
  obtain ⟨h1, h2⟩ := hreach J
  have tri : DirectedDistances.sdp a (w J) ≤ p.length + DirectedDistances.sdp b (w J) :=
    (DirectedDistances.sdp_triangle a b (w J)).trans (add_le_add (DirectedDistances.sdp_le_length p) le_rfl)
  lift DirectedDistances.sdp a (w J) to ℕ using h1 with sa
  lift DirectedDistances.sdp b (w J) to ℕ using h2 with sb
  have : sa ≤ p.length + sb := by exact_mod_cast tri
  simp only [ENat.toNat_natCast] at h
  omega

/-! ### T17-B: the left boundary arrows (Thm 1.7(4)) -/
/-- for `k ≤ 0` there is an arrow `x_k ⟶ x_{k-1}` (a dart of `ba` of the stage `τ_{|k|+1}`) -/
theorem exists_arrow_xneg (Z : ℕ → Step) {k : ℤ} (hk : k ≤ 0) {a b : FutureVertex Z}
    (ha : xVertex Z k = some a) (hb : xVertex Z (k - 1) = some b) : Nonempty (a ⟶ b) := sorry

theorem thm_1_7_4_core : ∀ᵐ Z ∂walkLaw, ∀ X : ℤ → ℤ, IsBusemann Z X → ∀ k : ℤ, k ≤ 0 → X k - X (k - 1) ≤ 1 := by
  filter_upwards [DirectedUST.Internal.Prop35.ae_srm_infinite, DirectedUST.Internal.ae_xVertex_isSome] with Z hS hx X hB k hk
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hx k)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hx (k - 1))
  obtain ⟨f⟩ := exists_arrow_xneg Z hk ha hb
  have := busemann_path_bound Z hS hx hB ha hb (Quiver.Path.nil.cons f)
  simpa using this

/-! ### T17-C: the right chain at level 0 (Thm 1.7(3)) -/
/-- the times `n` at which `R(n) = 0` is the running minimum of `R` -/
def rMinTimes (Z : ℕ → Step) : Set ℕ := {n | (walkAt Z n).2 = 0 ∧ ∀ j ≤ n, 0 ≤ (walkAt Z j).2}
noncomputable def rMinCount (Z : ℕ → Step) : ℕ := (rMinTimes Z).ncard

theorem exists_path_x0_x1 (Z : ℕ → Step) {a b : FutureVertex Z} (ha : xVertex Z 0 = some a)
    (hb : xVertex Z 1 = some b) : ∃ p : Quiver.Path a b, p.length + 1 ≤ rMinCount Z := sorry

theorem walkLaw_rMinCount (m : ℕ) : walkLaw {Z | m + 1 ≤ rMinCount Z} ≤ ((3 : ℝ≥0∞) / 4) ^ m := sorry

theorem thm_1_7_3_core : ∀ᵐ Z ∂walkLaw, ∀ X : ℤ → ℤ, IsBusemann Z X →
    X 1 - X 0 ≥ -((rMinCount Z : ℤ) - 1) := by
  filter_upwards [DirectedUST.Internal.Prop35.ae_srm_infinite, DirectedUST.Internal.ae_xVertex_isSome] with Z hS hx X hB
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hx 0)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hx 1)
  obtain ⟨p, hp⟩ := exists_path_x0_x1 Z ha hb
  have := busemann_path_bound Z hS hx hB ha hb p
  have h0 : X 0 = 0 := hB.1
  omega


theorem thm_1_7_4_assembled (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → X ω k - X ω (k - 1) ≤ 1 := by
  filter_upwards [hB, thm_1_7_4_core] with ω h1 h2 k hk using h2 (X ω) h1 k hk

theorem thm_1_7_3_assembled (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → walkLaw.real {ω | ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x} ≤ Real.exp (-(c * x)) := by
  refine ⟨Real.log (4 / 3), Real.log_pos (by norm_num), fun x hx => ?_⟩
  sorry -- routine: ae-inclusion into {ceil x + 1 ≤ rMinCount} (omega), measure_mono_ae, walkLaw_rMinCount, (3/4)^ceil x ≤ (3/4)^x = exp(-log(4/3) x)

end DirectedUST.Thm17
```

## Appendix D. Evaluation harness

Commands (from `P`, `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`): `lake env lean .lake/probes/D4/Dump.lean > dump6.txt` (n = 1..6, 32 s) and with `for n in [7:8]` (n = 7);
`python3 -I an2.py dump6.txt 6 4` (parity, Lemma 2.12 for n ≤ 4, Lemma 2.13), `an.py dump7.txt 7` (J, 2.11, time pairs), `an3.py` (ccw arc), `an4.py` (window), `an5.py/an6.py` (interface),
`an7.py` (stage lemma), `an8.py` (dictionary); `E2.lean` (Thm 1.7 (3),(4) chain on frozen Lean data), `E3.lean` (`lowerVertices`/`upperVertices`). Outputs are quoted in §1.3.

## D.1 `Dump.lean`

```lean
import DirectedUST.Frozen.MullinMap.Orientation
import DirectedUST.Frozen.MullinMap.MData_contour
import DirectedUST.Frozen.MullinMap.MData_baSeg
import DirectedUST.Frozen.MullinMap.MData_halves
import DirectedUST.Frozen.MullinMap.MData_phi
import DirectedUST.Frozen.Triangulation.MullinTriangulation_toData
import DirectedUST.Frozen.Triangulation.MullinTriangulation_ofWalk
import DirectedUST.Frozen.Triangulation.MullinTriangulation_tailM
import DirectedUST.Frozen.Triangulation.MullinTriangulation_headM
import DirectedUST.Frozen.Triangulation.MullinTriangulation_u
import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerVertices
import DirectedUST.Frozen.Triangulation.MullinTriangulation_upperVertices
import DirectedUST.Frozen.Triangulation.MullinTriangulation_triOf
import DirectedUST.Frozen.Triangulation.MullinTriangulation_tri
import DirectedUST.Frozen.Triangulation.DartRev
import DirectedUST.Frozen.Triangulation.TTri
import DirectedUST.Frozen.Triangulation.MullinTriangulation_dcol
import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerLeft
import DirectedUST.Frozen.Triangulation.MullinTriangulation_upperRight
open DirectedUST

def stepChar : Step → String | .e1 => "E" | .e2 => "N" | .n1 => "W" | .n2 => "S"
def allWalks : ℕ → List (List Step)
  | 0 => [[]]
  | n+1 => (allWalks n).flatMap fun w => [Step.e1, Step.e2, Step.n1, Step.n2].map fun s => w ++ [s]

def tpair (xs : List Step) (x : MDart) : ℕ × ℕ :=
  let t := MullinTriangulation.ofWalk xs
  match x with
  | .inl d => let b := ((t.triOf (dartRev d)).map TTri.birth).getD 0; (b - 1, b)
  | .inr j => match t.alp x with
     | .inr j' => (min j j', max j j')
     | .inl _ => (0, 0)

def idx (dom : List MDart) (x : MDart) : Int := (dom.idxOf? x).map (fun i => (i:Int)) |>.getD (-1)

def dumpWalk (xs : List Step) : String :=
  let t := MullinTriangulation.ofWalk xs
  let m := t.toData
  let dom := m.dom
  let ori := orientation xs
  let col := fun (x : MDart) => match x with | .inl d => (match t.dcol d with | .red => "r" | .yellow => "y" | _ => "?") | .inr _ => "h"
  let us := (List.range (xs.length + 1)).map fun j => (MullinTriangulation.ofWalk (xs.take j)).u
  s!"W {String.join (xs.map stepChar)}\n" ++
  s!"dom {dom.map (fun x => (match x with | .inl d => s!"l{d}" | .inr j => s!"r{j}"))}\n" ++
  s!"alp {dom.map (idx dom ∘ m.alp)}\n" ++
  s!"sig {dom.map (idx dom ∘ m.sig)}\n" ++
  s!"tree {dom.map (fun x => if m.tree x then 1 else 0)}\n" ++
  s!"col {dom.map col}\n" ++
  s!"c {idx dom m.c1} {idx dom m.c2}\n" ++
  s!"tail {dom.map t.tailM}\n" ++
  s!"ori {ori.map (idx dom)}\n" ++
  s!"tp {ori.map (fun x => let p := tpair xs x; (p.1, p.2))}\n" ++
  s!"contour {m.contour.map (idx dom)}\n" ++
  s!"ba {m.baSeg.map (idx dom)}\n" ++
  s!"halves {m.halves.map (idx dom)}\n" ++
  s!"lowV {t.lowerVertices}\n" ++
  s!"upV {t.upperVertices}\n" ++
  s!"lst {t.lst.map (fun d => (d, col (.inl d)))}\n" ++
  s!"us {us}\n" ++
  s!"vidx {m.vidx}\n"

def main : IO Unit := do
  for n in [7:8] do
    for w in allWalks n do
      IO.println (dumpWalk w)
#eval main
```

## D.2 `an.py`

```python
import sys, ast, itertools
from collections import defaultdict
def parse(fn):
    recs=[];cur=None
    for line in open(fn):
        line=line.rstrip('\n')
        if line.startswith('W '):
            cur={'w':line[2:]};recs.append(cur);continue
        if not line.strip() or cur is None: continue
        k,_,v=line.partition(' ')
        if k=='dom': cur[k]=v.strip()[1:-1].split(', ') if v.strip()!='[]' else []
        elif k=='col': cur[k]=v.strip()[1:-1].split(', ') if v.strip()!='[]' else []
        elif k in('c',):
            cur[k]=[int(x) for x in v.split()]
        elif k=='vidx': cur[k]=int(v)
        elif k in('lst',): cur[k]=v
        else:
            cur[k]=ast.literal_eval(v.replace('(','(').replace(')',')'))
    return recs
class M: pass
def build(r):
    m=M();m.w=r['w'];n=len(r['dom']);m.n=n
    m.alp=r['alp'];m.sig=r['sig'];m.tree=r['tree'];m.tail=r['tail']
    m.phi=[m.sig[m.alp[d]] for d in range(n)]
    fid=[-1]*n;nf=0
    for d in range(n):
        if fid[d]<0:
            x=d
            while fid[x]<0:
                fid[x]=nf;x=m.phi[x]
            nf+=1
    m.fid=fid;m.nf=nf
    m.ext=fid[r['c'][0]]
    m.half=[d for d in range(n) if m.alp[d]==d]
    m.ori=set(r['ori'])
    m.contour=r['contour'];m.ba=r['ba']
    m.head=[ (m.tail[m.alp[d]] if m.alp[d]!=d else m.tail[d]) for d in range(n)]
    m.verts=sorted(set(m.tail))
    return m
def simple_cycles(m, allowed):
    """yield all simple directed cycles (lists of darts) using darts in allowed (full edges only)"""
    adj=defaultdict(list)
    for d in allowed:
        if m.alp[d]!=d: adj[m.tail[d]].append(d)
    seen=set()
    def dfs(start,x,path,vis,edges):
        for d in adj.get(x,()):
            e=frozenset((d,m.alp[d]))
            if e in edges: continue
            y=m.head[d]
            if y==start:
                cyc=path+[d]
                key=frozenset(cyc)
                if key not in seen:
                    seen.add(key);yield cyc
            elif y>start and y not in vis:
                yield from dfs(start,y,path+[d],vis|{y},edges|{e})
    for s in m.verts:
        yield from dfs(s,s,[],{s},frozenset())
def classes(m,cyc):
    edges={frozenset((d,m.alp[d])) for d in cyc}
    # dual adjacency across non-cycle full edges
    nbr=defaultdict(set)
    for d in range(m.n):
        if m.alp[d]!=d and frozenset((d,m.alp[d])) not in edges:
            nbr[m.fid[d]].add(m.fid[m.alp[d]]);nbr[m.fid[m.alp[d]]].add(m.fid[d])
        # half edges: same face both sides; no adjacency
    def clo(start):
        got=set(start);st=list(start)
        while st:
            f=st.pop()
            for g in nbr[f]:
                if g not in got: got.add(g);st.append(g)
        return got
    L=clo({m.fid[d] for d in cyc}); R=clo({m.fid[m.alp[d]] for d in cyc})
    return L,R
def main(fn,nmax):
    recs=parse(fn)
    stats=defaultdict(int)
    for r in recs:
        if len(r['w'])>nmax: continue
        m=build(r)
        stats['walks']+=1
        # J: all simple cycles of the underlying graph (both directions as separate cycles)
        allowed=[d for d in range(m.n) if m.alp[d]!=d]
        for cyc in simple_cycles(m,allowed):
            stats['cycles']+=1
            L,R=classes(m,cyc)
            if L&R: stats['J_fail']+=1; print('J fail',m.w)
            if (L|R)!=set(range(m.nf)): stats['cover_fail']+=1; print('cover fail',m.w)
        # 2.11
        for cyc in simple_cycles(m,[d for d in m.ori if m.alp[d]!=d]):
            stats['Ecycles']+=1
            L,R=classes(m,cyc)
            if m.ext in L: stats['2.11_fail']+=1; print('2.11 fail',m.w)
        # parity potential check on dual tree (nontree edges)
        # dual tree
        nt=[d for d in range(m.n) if not m.tree[d] and m.alp[d]!=d and d<m.alp[d]]
        if len(nt)+1!=m.nf: stats['dualcount_fail']+=1
        # time pairs
        for x,(a,b) in zip(r['ori'],r['tp']):
            us=r['us']
            if not (a<b and us[a]==m.tail[x] and us[b]==m.head[x]): stats['tp_fail']+=1
        # lowV/upV vs characterization
    print(dict(stats))
if __name__=='__main__':
    main(sys.argv[1],int(sys.argv[2]))
```

## D.2 `an2.py`

```python
import sys
from collections import defaultdict, deque
sys.path.insert(0,'.')
from an import *
def edge(m,d): return frozenset((d,m.alp[d]))
def parity_check(m,cyc,st):
    cedges={edge(m,d) for d in cyc}
    # dual tree
    adj=defaultdict(list)
    for d in range(m.n):
        if not m.tree[d] and m.alp[d]!=d:
            adj[m.fid[d]].append((m.fid[m.alp[d]],edge(m,d)))
    pi={m.ext:0};q=deque([m.ext])
    while q:
        f=q.popleft()
        for g,e in adj[f]:
            if g not in pi:
                pi[g]=pi[f]^(1 if e in cedges else 0);q.append(g)
    if len(pi)!=m.nf: st['pi_not_spanning']+=1;return
    for d in range(m.n):
        if m.alp[d]==d: continue
        e=edge(m,d)
        a,b=pi[m.fid[d]],pi[m.fid[m.alp[d]]]
        if e in cedges:
            if a==b: st['pi_cedge_fail']+=1
        else:
            if a!=b: st['pi_noncedge_fail']+=1
    # left faces equal parity
    ls={pi[m.fid[d]] for d in cyc}
    rs={pi[m.fid[m.alp[d]]] for d in cyc}
    if len(ls)!=1 or len(rs)!=1 or ls==rs: st['pi_LR_fail']+=1
def check212(m,r,st):
    ba=set(r['ba'])
    base=set()
    fixed_edges=set()
    for d in range(m.n):
        if m.alp[d]==d: continue
        if m.tree[d]:
            e=edge(m,d)
            if d in ba: base.add(d)
            elif m.alp[d] in ba: pass
            else: base.add(d)
    nt=sorted({min(d,m.alp[d]) for d in range(m.n) if not m.tree[d] and m.alp[d]!=d})
    if len(nt)>9: return
    sols=[]
    for bits in itertools.product((0,1),repeat=len(nt)):
        o=set(base)|{ (k if b==0 else m.alp[k]) for k,b in zip(nt,bits)}
        ok=True
        for cyc in simple_cycles(m,list(o)):
            L,R=classes(m,cyc)
            if m.ext in L: ok=False;break
        if ok: sols.append(o)
    st['2.12_checked']+=1
    exp={d for d in m.ori if m.alp[d]!=d}
    if len(sols)!=1 or sols[0]!=exp: st['2.12_fail']+=1; print('2.12 fail',m.w,len(sols))
def simple_paths(m,starts,ends,allowed):
    adj=defaultdict(list)
    for d in allowed:
        if m.alp[d]!=d: adj[m.tail[d]].append(d)
    def rec(path,vis):
        v=m.head[path[-1]]
        if v in ends: yield list(path)
        for d in adj.get(v,()):
            y=m.head[d]
            if y not in vis:
                path.append(d);yield from rec(path,vis|{y});path.pop()
    for s in starts:
        for d in adj.get(s,()):
            y=m.head[d]
            if y!=s: yield from rec([d],{s,y})
def main(fn,nmax,n212):
    recs=parse(fn);st=defaultdict(int)
    for r in recs:
        if len(r['w'])>nmax: continue
        m=build(r);st['walks']+=1
        for cyc in simple_cycles(m,[d for d in range(m.n) if m.alp[d]!=d]):
            st['cycles']+=1; parity_check(m,cyc,st)
        if len(r['w'])<=n212: check212(m,r,st)
        # 2.13 on frozen lowV/upV
        tp={x:p for x,p in zip(r['ori'],r['tp'])}
        for path in simple_paths(m,set(r['lowV']),set(r['upV']),[d for d in m.ori if m.alp[d]!=d]):
            st['paths']+=1
            ps=[tp[d] for d in path]
            ok=all(a<b for a,b in ps) and all(ps[i][1]<=ps[i+1][0] for i in range(len(ps)-1)) and ps[-1][1]<=len(r['w'])
            if not ok: st['2.13_fail']+=1; print('2.13 fail',m.w,path,ps)
    print(dict(st))
main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
```

## D.2 `an4.py`

```python
import sys
sys.path.insert(0,'.')
from an import *
from collections import defaultdict
recs=parse(sys.argv[1])
for f in sys.argv[2:]: recs+=parse(f)
by={r['w']:r for r in recs}
by['']={'w':'','ori':[],'tp':[],'dom':[]}
st=defaultdict(int)
def tpset(r):
    s=set()
    for x,p in zip(r['ori'],r['tp']):
        kind=r['dom'][x][0]
        s.add((kind,p))
    return s
for w,r in by.items():
    n=len(w)
    if n==0: continue
    full=tpset(r)
    for c in range(n+1):
        for d in range(c,n+1):
            sub=by[w[c:d]]
            S1={(k,(a+c,b+c)) for k,(a,b) in tpset(sub)}
            # corrected rule: red: c<=a ; black: c<a ; b<=d
            S2={(k,(a,b)) for k,(a,b) in full if b<=d and (c<=a if k=='l' else c<a)}
            S3={(k,(a,b)) for k,(a,b) in full if b<=d and c<=a}  # printed rule
            st['checked']+=1
            if S1!=S2: st['corrected_fail']+=1
            if S1!=S3: st['printed_fail']+=1
print(dict(st))
```

## D.2 `an6.py`

```python
import sys
sys.path.insert(0,'.')
from an import *
from collections import defaultdict
recs=parse(sys.argv[1]); by={r['w']:r for r in recs}
st=defaultdict(int)
for w,r in by.items():
    n=len(w)
    for s in range(1,n):
        rs=by[w[:s]]; old=set(rs['dom']); V=set(rs['tail'])|{0}
        redempty = len(rs['ba'])==rs['vidx']
        us=rs['us'][s]
        # red arc vertices: heads/tails of ba.drop(vidx)
        redv=set()
        for i in rs['ba'][rs['vidx']:]:
            redv.add(rs['tail'][i]); redv.add(rs['tail'][rs['alp'][i]])
        for i,x in enumerate(r['dom']):
            if x in old: continue
            t=r['tail'][i]
            if t in V:
                st['n']+=1
                if redempty and t!=us: st['S2_fail']+=1
                if t!=us and t not in redv: st['S3_fail(not on red arc)']+=1
                if t==us or t in redv: pass
print(dict(st))
```

## D.2 `an8.py`

```python
import sys
sys.path.insert(0,'.')
from an import *
recs=parse(sys.argv[1]);bad=0;tot=0
for r in recs:
    w=r['w'];n=len(w)
    R=[0]
    for c in w: R.append(R[-1]+(1 if c=='N' else -1 if c=='S' else 0))
    red={('l',(j-1,j)) for j in range(1,n+1) if w[j-1] in 'EW'}
    blk=set()
    for a in range(1,n+1):
        if w[a-1]=='N':
            for b in range(a+1,n+1):
                if w[b-1]=='S' and R[b]==R[a-1] and all(R[j]>R[b] for j in range(a,b)):
                    blk.add(('r',(a,b)));break
    got={(r['dom'][i][0],p) for i,p in zip(r['ori'],r['tp'])}
    tot+=1
    if got!=red|blk: bad+=1
print(bad,tot)
```

## D.3 `E2.lean`

```lean
import DirectedUST.Frozen.MullinMap.Orientation
import DirectedUST.Frozen.Triangulation.MullinTriangulation_toData
import DirectedUST.Frozen.Triangulation.MullinTriangulation_ofWalk
import DirectedUST.Frozen.Triangulation.MullinTriangulation_tailM
import DirectedUST.Frozen.Triangulation.MullinTriangulation_headM
import DirectedUST.Frozen.Triangulation.MullinTriangulation_u
import DirectedUST.Frozen.Walk.Step_vec
open DirectedUST

def uAt (xs : List Step) (n : ℕ) : ℕ := (MullinTriangulation.ofWalk (xs.take n)).u
def arrIn (xs : List Step) (N a b : ℕ) : Bool :=
  let t := MullinTriangulation.ofWalk (xs.take N)
  (orientation (xs.take N)).any fun x => t.tailM x == a && t.headM x == b
def pos (xs : List Step) (n : ℕ) : Int × Int :=
  (xs.take n).foldl (fun p s => (p.1 + s.vec.1, p.2 + s.vec.2)) (0,0)

def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
def randWalk (seed len : ℕ) : List Step := Id.run do
  let mut s := seed
  let mut out := []
  for _ in [0:len] do
    s := lcg s
    let r := (s / 65536) % 4
    out := out ++ [(if r = 0 then Step.e1 else if r = 1 then Step.e2 else if r = 2 then Step.n1 else Step.n2)]
  return out

/-- R-chain at level k: times n < eta_{k+1} with R(n) = -k (R-min) then eta_{k+1}. returns true if consecutive arrows exist (or u equal) -/
def rchain (xs : List Step) (k : ℕ) : Option Bool := do
  let len := xs.length
  let eta := (List.range (len+1)).find? fun n => (pos xs n).2 == -((k+1 : ℕ) : Int)
  let e ← eta
  let ts := (List.range e).filter fun n => (pos xs n).2 == -(k : Int)
  -- k-th level: before eta_k the min is > -k ; we need min R(j)=-k: times with R(n) = -k and n >= eta_k
  let ts := ts.filter fun n => (List.range (n+1)).all fun j => (pos xs j).2 ≥ -(k:Int)
  let seq := ts ++ [e]
  let pairs := seq.zip seq.tail
  return pairs.all fun (s,t) => uAt xs s == uAt xs t || arrIn xs t (uAt xs s) (uAt xs t)

def lchain (xs : List Step) (m : ℕ) : Option Bool := do
  let len := xs.length
  let tau := fun j : ℕ => (List.range (len+1)).find? fun n => (pos xs n).1 == -(j : Int)
  let t1 ← tau m
  let t2 ← tau (m+1)
  return arrIn xs t2 (uAt xs t1) (uAt xs t2)

#eval Id.run do
  let mut bad := 0
  let mut tot := 0
  let mut badL := 0
  let mut totL := 0
  for seed in [0:400] do
    let xs := randWalk (seed*7919+1) (10 + seed % 40)
    for k in [0:3] do
      match rchain xs k with
      | some b => tot := tot + 1; if !b then bad := bad + 1
      | none => pure ()
    for m in [0:3] do
      match lchain xs m with
      | some b => totL := totL + 1; if !b then badL := badL + 1
      | none => pure ()
  return (bad, tot, badL, totL)
```

## D.3 `E3.lean`

```lean
import DirectedUST.Frozen.MullinMap.Orientation
import DirectedUST.Frozen.MullinMap.MData_contour
import DirectedUST.Frozen.Triangulation.MullinTriangulation_toData
import DirectedUST.Frozen.Triangulation.MullinTriangulation_ofWalk
import DirectedUST.Frozen.Triangulation.MullinTriangulation_tailM
import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerVertices
import DirectedUST.Frozen.Triangulation.MullinTriangulation_upperVertices
import DirectedUST.Frozen.Triangulation.MullinTriangulation_triOf
import DirectedUST.Frozen.Triangulation.MullinTriangulation_redV
import DirectedUST.Frozen.Triangulation.MullinTriangulation_dcol
import DirectedUST.Frozen.Triangulation.MullinTriangulation_dtail
import DirectedUST.Frozen.Triangulation.MullinTriangulation_dhead
import DirectedUST.Frozen.Triangulation.MullinTriangulation_startM
import DirectedUST.Frozen.Triangulation.MullinTriangulation_endM
import DirectedUST.Frozen.Triangulation.DartRev
import DirectedUST.Frozen.Triangulation.TTri
open DirectedUST
def allWalks : ℕ → List (List Step)
  | 0 => [[]]
  | n+1 => (allWalks n).flatMap fun w => [Step.e1, Step.e2, Step.n1, Step.n2].map fun s => w ++ [s]
def sameSet (a b : List ℕ) : Bool := a.all (b.contains ·) && b.all (a.contains ·)
def paperLow (xs : List Step) : List ℕ :=
  let t := MullinTriangulation.ofWalk xs
  [t.tailM t.toData.c1] ++ (t.lst.filter fun d => t.dcol d = .yellow).flatMap (fun d => [t.dtail d, t.dhead d]) ++
   (t.rst.filter fun d => t.dcol d = .purple).filterMap (fun d => (t.triOf (dartRev d)).map t.redV)
def paperUp (xs : List Step) : List ℕ :=
  let t := MullinTriangulation.ofWalk xs
  [t.tailM t.toData.c2] ++ (t.lst.filter fun d => t.dcol d = .red).flatMap (fun d => [t.dtail d, t.dhead d]) ++
   (t.rst.filter fun d => t.dcol d = .blue).filterMap (fun d => (t.triOf (dartRev d)).map t.redV)
#eval Id.run do
  let mut badL := 0; let mut badU := 0; let mut tot := 0
  for n in [1:8] do
    for w in allWalks n do
      let t := MullinTriangulation.ofWalk w
      tot := tot + 1
      if !sameSet t.lowerVertices (paperLow w) then badL := badL + 1
      if !sameSet t.upperVertices (paperUp w) then badU := badU + 1
  return (badL, badU, tot)
```
