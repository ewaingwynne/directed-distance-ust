# C0: design of the combinatorial core: proof plan for `prop_2_7` (Prop 2.7) and `lemma_2_10` on the frozen carriers

Author: Sonnet design agent C0, 2026-11-21. Read-only on `DirectedUST/`; the only artifacts are this file and transient probes
(`.lake/probes/C0/`, deleted at the end). All statements in §3-§4 and Appendix A were elaborated (with `sorry`, probes only)
against the frozen modules; every numerical claim was run with `#eval` on the frozen definitions (commands and outputs in
Appendix B).

## 0. Verdict

1. **No defect found in the frozen definitions.** Every fuel/window bound in the closure of `prop_2_7`/`lemma_2_10` is adequate on
   all inputs tested (all 4^n walks, n <= 7; random walks of length 12; abstract rotation systems, §1.3). No counterexample, no
   author ruling needed.
2. **The frozen intrinsic definition `MData.IsMullin` is exactly strong enough for conjunct 2.** Exhaustive search over *abstract*
   rotation systems (not images of walks) with up to 5 darts finds 29 520 + 1 752 + 132 + 14 + 2 maps satisfying `IsMullin`; every one
   satisfies `encodingWalk.length = size` and is isomorphic (marks included) to `mullinMap m.encodingWalk` (0 failures). Control: with
   the simple-path conjunct (AUTO-3) removed the same search finds 36 / 552 / 11 280 non-images for 3 / 4 / 5 darts (e.g. 3 darts,
   `alp = [0,2,1]`, `sig = [1,0,2]`, tree = darts 1,2, `c1 = 1`, `c2 = 0`), so the search is sensitive.
3. **Conjunct 2 is feasible** on these carriers, but it is not a "peeling" argument. The recommended route is *reconstruction from
   the contour*: planarity (Euler) makes the dual graph of the non-tree edges a tree, a closed walk on a tree that uses each edge once
   in each direction is parenthesised, hence the encoding walk determines the map (§2.3). This needs a new generic layer
   (`Infrastructure/Mullin/Generic/`, about 14 k lines) that does not exist in `carriers.md`, because the frozen carriers are
   *list-computational with fuel windows* (`iterList`, `orbit`, `contour`, `baSeg`), not `Equiv.Perm`.
4. **Total size.** `prop_2_7` + `lemma_2_10`: **about 24 k lines (range 18-32 k)** in 13 packets, vs about 15-17 k in `carriers.md`
   Q9 for the same content (Procedure 0.7 k + Triangulation 2.5 k + MapOfTri 1.4 k + Contour 1.5 k + Bijection 2.5 k + Intrinsic
   6-8 k, plus part of Orientation 1.8 k). The increase is the adequacy layer (new, ~2 k), the DLQG Euler bridge (new, ~1.2 k), and
   a more honest estimate of the surgery step (§5, §6).
5. **Biggest risks (order of attack):** R1 the reconstruction theorem `iso_of_encodingWalk_eq` (C3, no precedent, ~3.5 k);
   R2 the single-cycle lemma for the contour permutation via the DLQG Euler inequality (C2-B, bridge into `Equiv.Perm`);
   R3 the procedure surgery lemma (P2: `sig = nextFrom` across green skipping at the active corner).
6. Needs an orchestrator decision: building 3 DLQG modules (`PlanarMap.CombinatorialMapEulerBound` and its two imports, 1 483
   lines) writes under `.lake/packages/` (§7, OQ1). Their `.olean` files are not built today, so I could not elaborate against
   `eulerChar_le_two_of_isConnected`; the statement was read from the source.

## 1. Frozen-definition reconnaissance

### 1.1 What each definition computes, its fuel, the adequacy lemma it forces

Notation: `E = s.edges.length`, `n = xs.length`, `N = m.dom.length`. "Evidence" = probe of Appendix B.

| Definition (frozen file) | Computes | Fuel / window | Adequacy lemma (to prove first) | Evidence |
|---|---|---|---|---|
| `iterList f n x` (`Triangulation/IterList`) | `[x, f x, ..., f^(n-1) x]` | `n` | `getElem_iterList : (iterList f n x)[i]? = if i < n then some (f^[i] x) else none` (trivial) | def |
| `MData.orbit f x = iterList f N x` | the `f`-orbit of `x` | `N` | `iterate_mem_orbit`: if `f` permutes the nodup list `dom` and `x ∈ dom` then `f^[k] x ∈ orbit f x` for all `k` (pigeonhole) | §3 A |
| `MData.orbKey f x` | min `dom`-position of the orbit | via `orbit` | `orbKey_eq_iff : orbKey f x = orbKey f y ↔ ∃ k, f^[k] x = y` | §3 A |
| `MData.orbCount f` | `(dom.map orbKey).eraseDups.length` = number of cycles | via `orbKey` | `orbCount_eq_card : = Nat.card (Quot (∃ k, f^[k] x = y))` | §3 A |
| `MData.treeReach` | darts of vertices reachable from `c1` by tree edges | `N` rounds | each round adds a new vertex unless closed and `V <= N`, so the closure is reached; `d ∈ treeReach ↔` tree-connected to `c1` | conj 6 |
| `MData.baSeg` | `phi`-arc `c1 → c2` | window `N`, `takeWhile (≠ c2)` | with `c2 ∈ orbit phi c1` (conj 7) the window contains `c2`, so `baSeg` is the genuine arc (empty iff `c1 = c2`) | §3 B |
| `MData.restSeg` | `phi`-arc `c2 → c1` (full cycle if `c1 = c2`) | window `N+1` | as above; `baSeg ++ restSeg` is the whole `phi`-cycle if `c1 ≠ c2`, `baSeg = []` and `restSeg =` cycle if `c1 = c2` | §3 B |
| `MData.contour` | states `x_0 = σ⁻¹ c1, x_1 = cstep x_0, ...` until the next state is `σ⁻¹ c2` | `st` has `N+2` entries, `takeWhile` window `N` | **`σ⁻¹ c2` occurs at some index `1 <= k <= N` of the `cstep`-orbit of `σ⁻¹ c1`**; equivalent to "`ρ := cstep` is a single cycle on `dom`" (§2.2) | probes P2/P7 |
| `MData.halves`, `lowerLeft`, `upperLeft`, `lowerRight`, `upperRight` | filters/`take`/`drop` of `restSeg`/`baSeg` | none | `halves ⊆ dom`, `idxOf` rank properties | conj 11/12 |
| `MData.cstep` | `σ⁻¹ ∘ α` on `T`, `σ⁻¹` off `T` | none | `ρ = σ⁻¹ ∘ β`, `β := (α on T, id off T)` an involution of `dom`, so `ρ` permutes `dom` (`permOn_cstep`) | §3 B |
| `MData.size` | `2·(#non-fixed/2) + #fixed − |ba|` | none | `contour.length = size` (needs `contour` coverage, §3 B) | P7 |
| `MData.encodingWalk` | label of each contour dart from `ba`, `tree`, first/second occurrence, `halves` rank vs `ebar` | none | `encodingWalk.length = contour.length` (`mapIdx`), label lemmas of §3 D | P2 |
| `MData.orient` | `dom.filter` using `contour.idxOf` | none | `idxOf` transported along an unmarked isomorphism (needs `contour ⊆ dom`, nodup) | §4 |
| `MullinTriangulation.fuel = 2E+3`, `nextFromAux`, `nextFrom` | next `M̄`-dart clockwise at the tail of `e` (skip green darts, blue/purple corner gives the half edge) | recursion fuel `2E+3` | `nextFrom_spec`: for every dart `e` with red tail the first non-skipped dart is found within `<= 2E` rotations (degree bound); in fact within 3 (below) | probe P5: max fuel use 3 (n <= 6, fuel up to 29) and 2 (random n = 100, fuel 339) |
| `faceId` (`iterList phiM (|mdarts|+1)`) | least key in the `φ̂`-orbit | `|mdarts|+1` | `phiM` permutes `mdarts` (follows from the laws), so the orbit window suffices | `IsMullin` laws probe |
| `floodFaces` (`mdarts.length+2` rounds), `firstIn`, `sigOn`, `sigInvOn`, `lowerVertices`, `upperVertices` | geodesic cut-map helpers | `|mdarts|+2` | **not in the closure of `prop_2_7`/`lemma_2_10`**; belong to the `lemma_2_19` packets (flood: rounds >= number of faces) | n/a |
| `cycNext l d` | successor of `d` in the boundary list, junk `l[1]!` if `d ∉ l` | none | `phi_spec`: `triOf d = none ↔ d ∈ bdry` for `d < 2E`, `bdry` nodup of length `>= 2` (WF invariant) | P2 (indirect) |
| `ng`, `outD`, `redV` (`getD 0`), `tri j = tris[j-1]!`, `dcol`/`dtail` (`edges[d/2]!`) | local lookups with junk defaults | none | WF: every triangle has exactly one non-green dart; `outD t` exists for blue/purple triangles; `tris[j-1].birth = j`; `d/2 < E` | P2, P8 |
| `step`/`popL`/`popR`/`pushL`/`pushR`, `ofWalk` | Def 2.1 | none | WF preservation (§3 E) | P2: `f3∘f2∘f1 = id` |
| `MullinTriangulation.toData` fields (`alp`, `sig`, `sigInv`, `inT`, `startM`, `endM`, `vidx`, `ebar`) | Def 2.4 | via `nextFrom`, `find?` over `mdarts` | `sigInv` is the true inverse on `mdarts` (`sig` injective on `mdarts`) = conj 2 of `IsMullin` | P2 |

### 1.2 Structural facts discovered by probes (used as targets; proofs are packets)

All verified for every walk of length <= 6 (4 096 walks, P7/P8), and the first three also by the full probes of §1.3.

* **Dictionary** (P8): `toData.baSeg = lst.reverse.map Sum.inl`; `toData.halves = rst.map (fun q => inr (triOf (dartRev q)).birth)` (clockwise
  from `c2`, nearest to the active edge first); `toData.c2 = endM`; `toData.vidx = lowerLeft.length` (the number of yellow darts).
  This identifies the procedure stacks with the intrinsic arcs, so Lemma 2.3/2.8 (`#∂ = −min L`, ...) fall out of the stack-height
  invariants.
* **Locality of one step** (P7): for `m_j = toData (ofWalk (take j xs))`, `m_{j+1}`: `dom_j ⊆ dom_{j+1}` as lists of the literal
  `MDart` names (append-only naming `inl (2k)`, `inr j`), the rotation `sig` differs on **at most one old dart**, `alp` on **at most
  one old dart**, `tree` on none. So the procedure side needs *no isomorphism*: `m_{j+1}` is `m_j` plus explicitly named new darts
  spliced into one corner.
* **Contour prefix** (P5): `contour m_j` is a prefix of `contour m_{j+1}` (and of `contour m_n`) for all j; precisely
  `contour m_{j+1} = contour m_j ++ [d_{j+1}]` with `d_{j+1} = inl (2E)` (`e1`; `n1` with yellow push), `inr j'` (`e2`, `n2`), and
  `inl (dartRev p)` (`n1` pop of the red top `p`) (P8, 0 failures).
* **Contour coverage** (P7): `contour.Nodup`, `contour ⊆ dom`, for `d ∈ dom`: `d ∈ contour ↔ d ∉ baSeg.map alp`, hence `contour.length =
  size`.
* **Face count** (P7): `orbCount phi = (#non-tree full edges) + 1` (the dual graph with one edge per non-tree edge is a tree).

### 1.3 Adequacy and correctness evidence (frozen definitions as they are)

| Probe | What | Result |
|---|---|---|
| P2 | for all 4^n walks, n = 1..6 (5 460 walks): all 12 conjuncts of `IsMullin` (re-implemented as `Bool`, each conjunct separately), `encodingWalk = xs`, `size = length` | 0 failures |
| P3c/P3e | all 4^7 walks; 80 random/pop-biased walks of length 12 | 0 failures |
| P5 | contour prefix property all n <= 6, 60 random n = 40; `nextFrom` fuel use | 0 failures; max use 3 of fuel >= 29 |
| P7, P8 | coverage/face count/locality/dictionary/last dart | 0 failures |
| P4_1..P4_7 | every abstract rotation system on N <= 5 labelled darts (all involutions `alp`, all permutations `sig`, all tree subsets, all `c1, c2`, all marks) that passes `IsMullin`: is `encodingWalk.length = size` and `Iso` to `mullinMap encodingWalk`? | N = 1..5: 2, 14, 132, 1 752, 29 520 maps, **0 failures** (N=6,7 not finished) |
| P4c_3..5 | same with the simple-path conjunct (9) dropped | 36/168, 552/2 304, 11 280/40 800 failures: the search detects the AUTO-3 phenomenon |

Conclusion: no off-by-one, fuel starvation or junk value is observable on any tested input; the frozen `IsMullin` + `encodingWalk`
+ `mullinMap` triple is consistent with Prop 2.7 (all three conjuncts) and with the paper's claims `|contour| = size`, `E_m` etc.

## 2. Mathematical design

### 2.1 Layers

```
Layer A  Generic/Orbit, OrbCount        list-bounded orbits  <->  Equiv.Perm cycle counts (adequacy)         [no source dependency]
Layer B  Generic/{Laws,Transport,Tree,ContourCycle,DualTree,Reconstruct}
         everything about an arbitrary `m : MData D` with `m.IsMullin`: conj 3, conj 2 (reconstruction), Lemma 2.10(1)
Layer C  Procedure/{WF,Surgery,Euler,Contour}
         the literal side: `ofWalk xs` is intrinsic Mullin, size, `encodingWalk = xs`  (conj 1)
Provider Internal/Prop27/*, Internal/Lemma210/*    assemblies; Internal/Anchors/{Prop_2_7,Lemma_2_10}.lean unchanged stubs
```

### 2.2 The contour permutation is one cycle (Layer B, `ContourCycle`)

`ρ := cstep = σ⁻¹ ∘ β`, with `β` the involution of `dom` that swaps the two darts of every tree edge and fixes every other dart. Under
`IsMullin`, `ρ` is a permutation of `dom`. The contour is the initial segment of the `ρ`-orbit of `σ⁻¹ c1` up to `σ⁻¹ c2`.
**Claim**: `ρ` has exactly one cycle on `dom`.

Proof idea (the only place where a genus inequality is used): `T` is a tree (`E_T = V − 1` by conj 5 and connected by conj 6, so
`SimpleGraph.isTree_iff_connected_and_card` applies to the vertex graph on `σ`-orbits). Add one pendant edge for every non-tree dart `y`
(new dart `y'`, new singleton vertex): the result is a fixed-point-free connected combinatorial map `M₂` in DLQG's sense
(`DirectedDistances.PlanarMap.CombinatorialMap`; carrier `{d // d ∈ dom} ⊕ {d // d ∈ dom ∧ ¬ tree d}`), with `V₂ = V + h`,
`E₂ = (V−1) + h` and `F₂ = #cycles(ρ)` (the pendant darts only lengthen cycles). DLQG's
`eulerChar_le_two_of_isConnected` gives `V₂ − E₂ + F₂ <= 2`, hence `#cycles(ρ) <= 1`; `dom ≠ ∅` gives `>= 1`.
Consequences (each a short lemma): `σ⁻¹ c2` lies on the `ρ`-orbit of `σ⁻¹ c1` (adequacy of the `contour` window, `k <= N`),
`contour` is duplicate-free, `contour.length = N − |ba|` (the missing states are exactly `alp '' ba`), hence `contour.length = size`.
Fallback if the DLQG bridge is blocked: induction on `|T|` by removing a leaf (about +1 k lines).

### 2.3 Planarity gives non-crossing; reconstruction (Layer B, `DualTree` and `Reconstruct`)

* Corner `K(x)` between `x` and `σ x` lies in the face `orbit_φ(α x)`; a tree step `x ↦ σ⁻¹ α x` stays in that face, a non-tree step
  `x ↦ σ⁻¹ x` crosses the edge `{x, α x}` from `orbit_φ(α x)` to `orbit_φ(x)` (identity: `φ(α σ⁻¹ x) = x`, `φ = σ α`).
* The faces are therefore the vertices of a connected multigraph `G*` (connected because the contour covers every state) with one edge
  per non-tree edge. `F = k + 1` (`IsMullin` conj 3 and 5: `F = 2 − V + E`, `E = V − 1 + k`) forces `G*` to be a **tree**
  (`isTree_iff_connected_and_card` after observing that a loop or double edge would drop the simple-graph edge count below `F − 1`).
* The contour is a closed walk in `G*` crossing each edge exactly twice, once in each direction. In a tree such a walk is
  parenthesised: removing the dual edge `e` disconnects `G*` (`isAcyclic_iff_forall_adj_isBridge`), so between the two crossings of `e`
  the walk stays in the component beyond `e`. This gives `ntpair_nested` and, since the outer face (the face of `c1`) lies on the root side
  and carries every half edge, `ntpair_no_unmatched`.
* The same argument for `T` (a tree) gives `tpair_nested` and `tpair_no_unmatched` (a dart of `ba` is never visited inside the pair of a
  tree edge, because the contour starts at `x¹` and `ba` is a path from `x¹`).
* Reconstruction (`iso_of_encodingWalk_eq`): the word determines (i) the type of each position, (ii) by the four properties above, the
  *greedy stack matching* of positions in each coordinate (uniqueness of a nested matching with no unmatched symbol inside a pair), (iii)
  `|ba|`, `vidx`, the number of half edges and `eIdx` (unmatched `e1/n1/e2/n2`, Lemma 2.8). The map `dom \ alp '' ba ≃ positions` of the two
  maps then identifies them, `σ` is read off the contour (`σ x_{i+1} = x_i` or `α x_i`) and `α` off the matching, so the bijection extends over
  `alp '' ba` and is an isomorphism of all data.

Conjunct 2 then follows with no peeling: for intrinsic Mullin `m`, `w := encodingWalk m`; by conj 1 `mullinMap w` is Mullin with
`encodingWalk = w`; the reconstruction theorem gives `Iso m (mullinMap w)`.

### 2.4 Procedure side (Layer C)

Induction on `xs` with the strong invariant `Inv(xs)` := `WF(ofWalk xs)` and the dictionary of §1.2; the step lemma is **literal** (no
quotient): `m_{j+1}` is `m_j` with named new darts spliced into the corner `c2`. Per step type (6 cases: `e1`; `e2`; `n1` push (yellow) /
pop (red); `n2` push (purple) / pop (blue)) one proves: new darts, the unique changed `sig`/`alp` entry, the change of `c2`, `vidx`,
`ebar`, and the orbit-count deltas (`Δ(V, E, F) = (+1,+1,0), (0,0,0), (+1,+1,0)/(0,0,0), (0,0,0)/(0,+1,+1)`), so `χ = 2` is
preserved (orbit-count deltas use the cycle-count insertion lemmas of Layer A). Then `contour m_{j+1} = contour m_j ++ [d_{j+1}]`
(requires the contour-cycle lemma of §2.2 on `m_{j+1}` to know the window) and the label of position `j+1` in `encodingWalk m_{j+1}` equals
the step, while labels of earlier positions are stable (dictionary: `ba`/`halves`/`ebar` change only at the active end).

## 3. Lemma chain for `prop_2_7` (elaborated statements)

All statements below are in Appendix A (file `P6`, elaborates; `sorry` only in the probe). Namespace `DirectedUST.Mullin`.

**A. Adequacy (Layer A)**: `PermOn`, `iterate_mem_orbit`, `orbKey_eq_iff`, `orbCount_eq_card`. Realizes: nothing in the graph (new
infrastructure node, to be added as `claim:orbit-adequacy` by the orchestrator).

**B. Generic consequences of `IsMullin`**: `permOn_sig`, `permOn_cstep`, `contour_nodup`, `mem_contour_iff`, `contour_length`, `size_pos`,
`faces_eq`, `encodingWalk_length`. Realizes `claim:contour-visit-counts` (and `def:contour-exploration` well-posedness).

**C. Non-crossing**: `NTPair`, `TPair`, `Unmatched`, `ntpair_nested`, `ntpair_no_unmatched`, `tpair_nested`, `tpair_no_unmatched`.
Realizes the substance of `prop:2.7#surjectivity` (the part the source calls "follows from the definitions").

**D. Reconstruction and invariance**: `encodingWalk_iso_invariant` (conj 3, node `prop:2.7#iso-invariance`),
`iso_of_encodingWalk_eq` (node `prop:2.7#surjectivity`).

**E. Procedure**: `ofWalk_isMullin` (node `prop:2.7#image-is-mullin`, with `claim:mullin-map-wellposed`, `claim:mullin-prop-1..3`,
`claim:mullin-no-loops` as the WF lemmas), `ofWalk_size`, `ofWalk_encodingWalk` (node `prop:2.7#f3f2f1`).

**F. Assembly (proved in the probe from the sorried ingredients, so the chain closes)**: `prop27_conj1`, `prop27_conj2`, `prop27_conj3`; node
`prop:2.7#bijections` and `prop:2.7` are then the three conjuncts (the bijection statements of the paper are the frozen conjuncts).

## 4. Lemma chain for `lemma_2_10`

* (1) `orient_iso_invariant` (generic, needs only `IsMullin` of both sides: it uses `sigInv` commutes with `f` via the rotation laws,
  `contour` transported elementwise, `idxOf` preserved, `baSeg` transported). `lemma210_part1` (proved in the probe from it and
  `prop27_conj1`). Node `lem:2.10#orientation-unmarked`.
* (2) Counting: `arcLen_halfCount_unmarkedIso` (invariance of `|ba|`, `#halves` under unmarked isomorphisms), `remark` (change the marks of `m`),
  `remark_isMullin` (conjuncts 1-9 and 11 do not mention `vidx, ebar`, so only conjuncts 10 and 12 change), `exists_unique_walk_with_marks`
  (existence: `remark` + conj 2 (`prop_2_7`) gives a walk `w := encodingWalk (remark m i j)` with `mullinMap w ≅ remark m i j`; uniqueness: two such
  walks give unmarked-isomorphic maps with the same `vidx` and `eIdx`, the rank of `ebar` among `halves` is preserved by an unmarked isomorphism
  (`halves` is transported in order), so full `Iso`, so equal encoding walks (conj 3), so equal walks (conj 1)), `marks_in_range` (`vIdx <= arcLen`,
  `eIdx <= halfCount` by conj 10, 11, 12), `class_ncard` (the class is in bijection with the `(arcLen+1)(halfCount+1)` cells), `uniformWalk_cond`
  (`uniformWalk n` is uniform on a finite type, so `μ[|A] B = |A ∩ B| / |A|`), then `lemma210_part2` (**proved in the probe** from these).
  Node `lem:2.10#marking-count`.

## 5. Packet plan

Files under `DirectedUST/Infrastructure/Mullin/` (source-independent) and `DirectedUST/Internal/Prop27/`, `Internal/Lemma210/` (providers).
Sizes are Lean lines including proofs; S < 500, M < 3 000. Nothing here imports a `DRAFT_SORRY` anchor or a provider; frozen *definition*
modules (sealed by definition) are imported, as in the probes.

| Packet | Size | Content (files) | Depends on | Risk |
|---|---|---|---|---|
| **C1-A** | M 1.8 k | `Generic/Orbit` (`PermOn`, `iterate_mem_orbit`, `orbKey_eq_iff`), `Generic/OrbCount` (`orbCount` = `Nat.card` of cycles; insertion/pairing deltas used later by P3) | Mathlib | low |
| **C1-B** | M 1.8 k | `Generic/Laws` (permutations from `IsMullin`, `cstep`), `Generic/Transport` (everything transported along `IsUnmarkedIso`): **conj 3**, `orient_iso_invariant`, `arcLen_halfCount_unmarkedIso` | C1-A | low |
| **C2-A** | M 1.8 k | `Generic/Tree` (vertex graph on `σ`-orbits, `T` is a tree, `treeReach` adequacy, `\|ba\| <= E_T`, `size_pos`) | C1-A | medium |
| **C2-B** | M 2.5 k | `Generic/EulerBridge` (doubled map to DLQG `CombinatorialMap`), `Generic/ContourCycle` (`ρ` one cycle, `contour_nodup/mem/length`) | C1-A, C2-A, DLQG (OQ1) | **medium-high** |
| **C2-C** | M 2.2 k | `Generic/Faces` (face quotient, corner-face identities), `Generic/DualTree` (`G*` tree, `faces_eq`, nested + no-unmatched, the first half of the `Planar/{Faces,DualTree}` promised in `carriers.md`) | C2-B | medium-high |
| **C3-A** | M 1.5 k | `Generic/WordMatching` (greedy stack matching of a `List Step`, uniqueness of nested matchings, Lemma 2.8 counts from the word) | none (pure `List Step`) | low |
| **C3-B** | M 2.0 k | `Generic/Reconstruct` (`iso_of_encodingWalk_eq`) | C2-C, C3-A | **high** |
| **P1** | M 2.0 k | `Procedure/WF` (`WF` invariant, `step_wf`, `ofWalk_wf`, `nextFrom_spec`, `phi_spec`, junk-freeness, stack dictionary of §1.2, Lemma 2.3) | none | medium |
| **P2** | M 2.8 k | `Procedure/Surgery` (`toData (step x)` from `toData`: new darts, the one changed `sig`/`alp` entry, 6 cases) | P1 | **high** |
| **P3** | M 2.5 k | `Procedure/Euler` (orbit-count deltas, `χ = 2`), `Procedure/IsMullin` (all 12 conjuncts, `size`, via C1-A, C2-A) | P2, C1-A, C2-A | medium |
| **P4** | M 1.5 k | `Procedure/Contour` (`contour m_{j+1} = contour m_j ++ [d]`, label stability, `ofWalk_encodingWalk`) | P3, C2-B | medium |
| **A1** | S 0.4 k | `Internal/Prop27/Assembly` (`prop27_conj1..3`, `prop_2_7`; Appendix A F) | C1-B, C3-B, P3, P4 | low |
| **L1** | M 1.2 k | `Internal/Lemma210/Marks` (`remark`, `remark_isMullin`, `marks_in_range`, `exists_unique_walk_with_marks`) | A1, C1-B | low-medium |
| **L2** | S 0.4 k | `Internal/Lemma210/Measure` (`uniformWalk_cond`, `class_ncard`, `lemma_2_10`) | L1 | low |

Total about 24 k lines. Sum of the generic layer (C1-A..C3-B) ≈ 13.6 k, procedure layer (P1..P4) ≈ 8.8 k, providers ≈ 2.0 k.

**Two workers.** Worker X (generic): C1-A -> (C2-A, C3-A in parallel on the same worker) -> C2-B -> C2-C -> C3-B -> C1-B. Worker Y (procedure): P1 -> P2 ->
(needs C1-A for the delta lemmas from P3 on) P3 -> P4. A1, L1, L2 are afterwards (either worker). The two workers meet only at C1-A, so
**C1-A first**, then the rest runs without interaction; P4 needs C2-B.

**Order of attack (riskiest first).**
1. *Spike C3-B (S, 3 days of agent time):* prove `iso_of_encodingWalk_eq` in the abstract setting "positions + matching + unmatched" with the four
   properties of §3 C as *hypotheses of a conditional helper package* (a `Prop` with a non-vacuity lemma for the images of walks, per hard rule 3),
   to confirm that the reconstruction closes; this removes the largest unknown before the topology is built.
2. *Spike C2-B:* the doubled-map bridge to DLQG (`F₂ = #cycles ρ`); decides OQ1 and the fallback.
3. *Spike P2:* the `e1` and `n2`-pop cases of the surgery lemma (the extremes: new vertex vs. pairing of two half edges).
4. Then in dependency order.

## 6. Comparison with `carriers.md` Q9 and what changed

| `carriers.md` Q9 | This plan | Change |
|---|---|---|
| `Procedure.lean` 0.7 k, `Triangulation/{Arcs,Properties,Euler}` 2.5 k, `MapOfTri` 1.4 k | P1 2.0 k + P2 2.8 k + part of P3 | The frozen carriers are *append-only dart lists with literal `MDart` names*: no isomorphism is needed on the procedure side (locality of one step, §1.2), but each of the 6 step cases needs an explicit `nextFrom` computation. Properties (1)-(3) of the paper are lemmas inside P1/P3 only as far as `IsMullin` needs them. |
| `Contour.lean` + `Generic.lean` 1.5 k | C1-A, C1-B, C2-A, C2-B (~7.9 k) | **New**: the frozen `MData` is list-computational (fuel windows `iterList`, `orbit`, `treeReach`, `contour`); every window needs an adequacy lemma before anything else (Layer A), and the contour is shown to cover `dom` through a genus inequality (DLQG bridge). |
| `Bijection.lean` 2.5 k (`f3∘f2∘f1 = id`, injectivity, size) | P3 (IsMullin, size) + P4 (contour, `ew`) ≈ 4.0 k | Done by the literal step lemma, not by a separate injectivity argument. |
| `Intrinsic/{Def,Peel,Surj}` 6-8 k via *peeling* (`f2∘f1∘f3 = id`) | C2-C + C3-A + C3-B ≈ 5.7 k via *reconstruction from the contour* | **Route changed.** Peeling needs the non-crossing lemma at every case anyway (the first crossing of the last non-tree edge must be the nearest half edge); reconstruction proves it once, from planarity through the dual tree, and then no case analysis of the last step. |
| `Planar/{Faces,DualTree,Jordan}` 3.5 k (independent of Mullin) | C2-C includes `Faces` and `DualTree` | The dual-tree part is shared (reuse for (J) and Lemmas 2.11-2.16); the Jordan lemma itself stays out of this scope. |
| Orientation incl. Lemma 2.10 second claim 1.8 k | C1-B (part 1), L1 + L2 (part 2) ≈ 3.2 k | Statement-bound counting over `uniformWalk` is explicit work (`remark`, bijection of the class with cells, measure arithmetic), which the older plan did not itemise. |

Net: carriers estimated 15-17 k for this content; this plan says 24 k (18-32 k). The ordering also changes: the generic layer is *independent of
the procedure* (it is about any `MData`), so one worker can start immediately and the procedure worker is only coupled through C1-A.

## 7. Risks and open questions

Risks (see order of attack): R1 reconstruction (C3-B); R2 DLQG bridge / contour single cycle; R3 surgery (`nextFrom` across green skipping,
`outD` and `ng` junk defaults to be shown unreachable); R4 build cost: DLQG import is 3 modules (1 483 lines) but their `.olean`s are not built; R5
list-vs-`Perm` friction (Layer A decides it: all counting is done after a one-time transfer to `Equiv.Perm {d // d ∈ dom}`).

Open questions for the orchestrator:
* **OQ1.** May the packet C2-B build `DirectedDistances.PlanarMap.CombinatorialMapEulerBound` (and `PlanarFaceCycleSpace`) in the shared
  package build directory (writes under `.lake/packages/DirectedDistances/.lake/build`, as for the other DLQG modules in use)? If not, C2-B falls
  back to the leaf-removal induction (+1 k lines, no DLQG dependency).
* **OQ2.** The new files import frozen *definition* modules (`DirectedUST.Frozen.MullinMap.*`, `Triangulation.*`) from `Infrastructure/`. The rule "never
  import a frozen anchor in state `DRAFT_SORRY`" is respected (definitions are sealed-by-definition at the freeze, R4); confirm that is the intended
  reading, because `CLAUDE.md` describes `Infrastructure/` as "source-independent".
* **OQ3.** `lemma_2_19` and later packets will need the generic API (`contour`, dual tree, `ba`/`halves` transport). Should C1-B/C2-C expose
  the isomorphism-transport lemmas for `MData` in a form reusable for `cutMaps` (restriction of `sig` by `firstIn`)? The design here assumes yes, at no
  extra size.
* **OQ4 (note, no action).** Nothing in the frozen definitions needs a ruling. `Prop 2.7` conjunct 2 for `D` an arbitrary `Type` (not only `MDart`)
  is handled because the generic layer is parametric in `D`.

---

## Appendix A. Elaborated statements (file `.lake/probes/C0/P6.lean`, verbatim; `sorry` only in the probe)

```lean
import DirectedUST.Frozen.MullinMap.MullinMap
import DirectedUST.Frozen.MullinMap.MData_IsMullin
import DirectedUST.Frozen.MullinMap.MData_encodingWalk
import DirectedUST.Frozen.MullinMap.MData_size
import DirectedUST.Frozen.MullinMap.MData_orient
import DirectedUST.Frozen.MullinMap.MData_Iso
import DirectedUST.Frozen.MullinMap.MData_IsIso
import DirectedUST.Frozen.MullinMap.MData_IsUnmarkedIso
import DirectedUST.Frozen.MullinMap.MMap_Iso
import DirectedUST.Frozen.MullinMap.MMap_IsMullin
import DirectedUST.Frozen.MullinMap.MMap_size
import DirectedUST.Frozen.MullinMap.MMap_encodingWalk
import DirectedUST.Frozen.MullinMap.MMap_UnmarkedIso
import DirectedUST.Frozen.MullinMap.MMap_vIdx
import DirectedUST.Frozen.MullinMap.MMap_eIdx
import DirectedUST.Frozen.MullinMap.MMap_arcLen
import DirectedUST.Frozen.MullinMap.MMap_halfCount
import DirectedUST.Frozen.Probability.UniformWalk
open DirectedUST

namespace DirectedUST.Mullin
variable {D D' : Type} [DecidableEq D] [DecidableEq D']

/-! ## A. Adequacy of the list-bounded orbit computations (generic, `Mullin/Generic/Orbit.lean`) -/

/-- `f` is a permutation of the dart list. -/
def PermOn (m : MData D) (f : D → D) : Prop :=
  (∀ d ∈ m.dom, f d ∈ m.dom) ∧ (∀ d ∈ m.dom, ∀ e ∈ m.dom, f d = f e → d = e)

theorem iterate_mem_orbit {m : MData D} {f : D → D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    {x : D} (hx : x ∈ m.dom) (k : ℕ) : f^[k] x ∈ m.orbit f x := sorry

theorem orbKey_eq_iff {m : MData D} {f : D → D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    m.orbKey f x = m.orbKey f y ↔ ∃ k, f^[k] x = y := sorry

/-- `orbCount` is the number of cycles. -/
theorem orbCount_eq_card {m : MData D} {f : D → D} (hnd : m.dom.Nodup) (hf : PermOn m f) :
    m.orbCount f = Nat.card (Quot fun x y : {d // d ∈ m.dom} => ∃ k, f^[k] x.1 = y.1) := sorry

/-! ## B. Consequences of `IsMullin` (generic, `Mullin/Generic/Contour.lean`) -/

theorem IsMullin.permOn_sig {m : MData D} (h : m.IsMullin) : PermOn m m.sig := sorry
theorem IsMullin.permOn_cstep {m : MData D} (h : m.IsMullin) : PermOn m m.cstep := sorry

/-- (adequacy of `contour`'s window) the contour is a duplicate-free list of darts, one per dart of `dom`
except the reverses of the darts of `ba`, and its length is the size. -/
theorem IsMullin.contour_nodup {m : MData D} (h : m.IsMullin) : m.contour.Nodup := sorry
theorem IsMullin.mem_contour_iff {m : MData D} (h : m.IsMullin) {d : D} (hd : d ∈ m.dom) :
    d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp := sorry
theorem IsMullin.contour_length {m : MData D} (h : m.IsMullin) : m.contour.length = m.size := sorry
theorem encodingWalk_length (m : MData D) : m.encodingWalk.length = m.contour.length := by
  simp [MData.encodingWalk]
theorem IsMullin.size_pos {m : MData D} (h : m.IsMullin) : 0 < m.size := sorry

/-- number of non-tree full edges -/
def nontreeEdges (m : MData D) : ℕ := (m.dom.filter fun d => !m.tree d && m.alp d ≠ d).length / 2

/-- planarity ⇒ the dual graph (faces; one edge per non-tree edge) is a tree. -/
theorem IsMullin.faces_eq {m : MData D} (h : m.IsMullin) : m.orbCount m.phi = nontreeEdges m + 1 := sorry

/-! ## C. Non-crossing structure of the contour (generic, `Mullin/Generic/DualTree.lean`) -/

/-- positions `i < j` of the first and second crossing of a non-tree edge -/
def NTPair (m : MData D) (i j : ℕ) : Prop :=
  i < j ∧ ∃ x, m.contour[i]? = some x ∧ m.contour[j]? = some (m.alp x) ∧ m.tree x = false ∧ m.alp x ≠ x
/-- positions `i < j` of the first and second visit of a tree edge outside `ba` -/
def TPair (m : MData D) (i j : ℕ) : Prop :=
  i < j ∧ ∃ x, m.contour[i]? = some x ∧ m.contour[j]? = some (m.alp x) ∧ m.tree x = true ∧
    x ∉ m.baSeg ∧ m.alp x ∉ m.baSeg
/-- a position carrying a half edge or a dart of `ba` ("unmatched") -/
def Unmatched (m : MData D) (t : ℕ) : Prop :=
  ∃ x, m.contour[t]? = some x ∧ (m.alp x = x ∨ x ∈ m.baSeg)

theorem IsMullin.ntpair_nested {m : MData D} (h : m.IsMullin) {i j k l : ℕ}
    (hij : NTPair m i j) (hkl : NTPair m k l) (hik : i < k) (hkj : k < j) : l < j := sorry
theorem IsMullin.ntpair_no_unmatched {m : MData D} (h : m.IsMullin) {i j t : ℕ}
    (hij : NTPair m i j) (hit : i < t) (htj : t < j) : ¬ Unmatched m t := sorry
theorem IsMullin.tpair_nested {m : MData D} (h : m.IsMullin) {i j k l : ℕ}
    (hij : TPair m i j) (hkl : TPair m k l) (hik : i < k) (hkj : k < j) : l < j := sorry
theorem IsMullin.tpair_no_unmatched {m : MData D} (h : m.IsMullin) {i j t : ℕ}
    (hij : TPair m i j) (hit : i < t) (htj : t < j) : ¬ Unmatched m t := sorry

/-! ## D. Reconstruction and isomorphism invariance (generic, `Mullin/Generic/Reconstruct.lean`) -/

theorem encodingWalk_iso_invariant {m : MData D} {m' : MData D'} (hm : m.IsMullin) (hm' : m'.IsMullin)
    (h : MData.Iso m m') : m.encodingWalk = m'.encodingWalk := sorry

/-- the key theorem: the encoding walk determines a Mullin map up to isomorphism (marks included). -/
theorem iso_of_encodingWalk_eq {m : MData D} {m' : MData D'} (hm : m.IsMullin) (hm' : m'.IsMullin)
    (h : m.encodingWalk = m'.encodingWalk) : MData.Iso m m' := sorry

/-! ## E. The procedure side (`Mullin/Procedure/*`) -/

theorem ofWalk_isMullin (xs : List Step) (hxs : xs ≠ []) : (MullinTriangulation.ofWalk xs).toData.IsMullin := sorry
theorem ofWalk_size (xs : List Step) (hxs : xs ≠ []) : (MullinTriangulation.ofWalk xs).toData.size = xs.length := sorry
theorem ofWalk_encodingWalk (xs : List Step) (hxs : xs ≠ []) : (MullinTriangulation.ofWalk xs).toData.encodingWalk = xs := sorry

/-! ## F. Assembly of Proposition 2.7 -/

theorem prop27_conj1 (xs : List Step) : (mullinMap xs).IsMullin ∧ (mullinMap xs).size = xs.length ∧
    (mullinMap xs).encodingWalk = xs := by
  by_cases h : xs = []
  · subst h; simp [mullinMap, MMap.IsMullin, MMap.size, MMap.encodingWalk]
  · have h' : xs.isEmpty = false := by simpa using h
    simp only [mullinMap, h', Bool.false_eq_true, ite_false, MMap.IsMullin, MMap.size, MMap.encodingWalk]
    exact ⟨ofWalk_isMullin xs h, ofWalk_size xs h, ofWalk_encodingWalk xs h⟩

theorem prop27_conj2 (m : MMap D) (hm : m.IsMullin) :
    m.encodingWalk.length = m.size ∧ MMap.Iso m (mullinMap m.encodingWalk) := by
  cases m with
  | point => simp [mullinMap, MMap.encodingWalk, MMap.size, MMap.Iso]
  | proper d =>
    have hd : d.IsMullin := hm
    have hlen : d.encodingWalk.length = d.size := by
      rw [encodingWalk_length]; exact IsMullin.contour_length hd
    have hne : d.encodingWalk ≠ [] := by
      intro h0; have := IsMullin.size_pos hd; simp [h0] at hlen; omega
    have h' : d.encodingWalk.isEmpty = false := by simpa using hne
    refine ⟨hlen, ?_⟩
    simp only [mullinMap, h', Bool.false_eq_true, ite_false, MMap.Iso, MMap.encodingWalk]
    exact iso_of_encodingWalk_eq hd (ofWalk_isMullin _ hne) (ofWalk_encodingWalk _ hne).symm

theorem prop27_conj3 (m : MMap D) (m' : MMap D') (hm : m.IsMullin) (hm' : m'.IsMullin) (h : MMap.Iso m m') :
    m.encodingWalk = m'.encodingWalk := by
  cases m <;> cases m' <;> simp_all [MMap.Iso, MMap.encodingWalk, MMap.IsMullin]
  exact encodingWalk_iso_invariant hm hm' h

/-! ## G. Lemma 2.10 -/

/-- Lemma 2.10 (1) for arbitrary Mullin data (generic, `Mullin/Generic/Orient.lean`). -/
theorem orient_iso_invariant {m : MData D} {m' : MData D'} (hm : m.IsMullin) (hm' : m'.IsMullin) {f : D → D'}
    (hf : MData.IsUnmarkedIso f m m') : ∀ d ∈ m.dom, (d ∈ m.orient ↔ f d ∈ m'.orient) := sorry

theorem arcLen_halfCount_unmarkedIso {m : MData D} {m' : MData D'} (hm : m.IsMullin) (hm' : m'.IsMullin) {f : D → D'}
    (hf : MData.IsUnmarkedIso f m m') : m.baSeg.length = m'.baSeg.length ∧ m.halves.length = m'.halves.length := sorry

/-- re-marking: for valid marks `i ≤ |ba|`, `j ≤ #half edges` there is a Mullin map with the same unmarked data. -/
def remark (m : MData D) (i j : ℕ) : MData D :=
  { m with vidx := i, ebar := if j = 0 then none else m.halves[j - 1]? }

theorem remark_isMullin {m : MData D} (hm : m.IsMullin) {i j : ℕ} (hi : i ≤ m.baSeg.length) (hj : j ≤ m.halves.length) :
    (remark m i j).IsMullin ∧ MData.IsUnmarkedIso id m (remark m i j) ∧ (remark m i j).vidx = i ∧
      (MMap.proper (remark m i j)).eIdx = j := sorry

/-- (2) counting: in the unmarked class of `w₀`, exactly one walk has marks `(i, j)`. -/
theorem exists_unique_walk_with_marks (n : ℕ) (w₀ : Fin n → Step) (i j : ℕ)
    (hi : i ≤ (mullinMap (List.ofFn w₀)).arcLen) (hj : j ≤ (mullinMap (List.ofFn w₀)).halfCount) :
    ∃! w : Fin n → Step, (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀)) ∧
      (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j := sorry

theorem marks_in_range (n : ℕ) (w : Fin n → Step) :
    (mullinMap (List.ofFn w)).vIdx ≤ (mullinMap (List.ofFn w)).arcLen ∧
      (mullinMap (List.ofFn w)).eIdx ≤ (mullinMap (List.ofFn w)).halfCount := sorry


theorem unmarkedIso_refl (m : MMap D) : m.UnmarkedIso m := by
  cases m with
  | point => trivial
  | proper d =>
    refine ⟨id, ?_, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    exact Set.bijOn_id _

/-- Lemma 2.10 (1) from the generic statement, for mullinMaps of walks. -/
theorem lemma210_part1 (n : ℕ) :
    (∀ (w w' : Fin n → Step) (m m' : MData MDart), mullinMap (List.ofFn w) = .proper m →
      mullinMap (List.ofFn w') = .proper m' → ∀ f : MDart → MDart, MData.IsUnmarkedIso f m m' →
        ∀ d ∈ m.dom, (d ∈ m.orient ↔ f d ∈ m'.orient)) := by
  intro w w' m m' hm hm' f hf
  have h1 := (prop27_conj1 (List.ofFn w)).1
  have h2 := (prop27_conj1 (List.ofFn w')).1
  rw [hm] at h1; rw [hm'] at h2
  exact orient_iso_invariant h1 h2 hf

open MeasureTheory ProbabilityTheory in
theorem uniformWalk_cond (n : ℕ) (A B : Set (Fin n → Step)) (hA : A.Nonempty) :
    (uniformWalk n)[| A] B = ((A ∩ B).ncard : ENNReal) / (A.ncard : ENNReal) := sorry

theorem class_ncard (n : ℕ) (w₀ : Fin n → Step) :
    {w : Fin n → Step | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}.ncard =
      ((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) := sorry

open MeasureTheory ProbabilityTheory in
theorem lemma210_part2 (n : ℕ) (w₀ : Fin n → Step) (i j : ℕ)
    (hi : i ≤ (mullinMap (List.ofFn w₀)).arcLen) (hj : j ≤ (mullinMap (List.ofFn w₀)).halfCount) :
    (uniformWalk n)[| {w | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}]
        {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j} =
      ((((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) : ℕ) : ENNReal)⁻¹ := by
  have hne : {w : Fin n → Step | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}.Nonempty :=
    ⟨w₀, unmarkedIso_refl _⟩
  rw [uniformWalk_cond n _ _ hne, class_ncard]
  obtain ⟨w, hw, hu⟩ := exists_unique_walk_with_marks n w₀ i j hi hj
  have : {w : Fin n → Step | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))} ∩
      {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j} = {w} := by
    ext v; constructor
    · intro hv; exact hu v ⟨hv.1, hv.2.1, hv.2.2⟩
    · intro hv; rw [Set.mem_singleton_iff] at hv; subst hv; exact ⟨hw.1, hw.2.1, hw.2.2⟩
  rw [this, Set.ncard_singleton]
  simp [ENNReal.div_eq_inv_mul]

end DirectedUST.Mullin

```

## Appendix B. Probe commands and outputs

Environment: `cd ~/directed-distance-ust && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`; each probe `lake env lean .lake/probes/C0/X.lean`
(all frozen modules imported as definitions only). Disk checked first: `df -h ~` = 13 G free, nothing built.

| Probe | Content | Output |
|---|---|---|
| P1 | smoke: `#eval` of `ofWalk`/`mullinMap` on `[e1,e2,n1,n2]` | `7` edges; `([e1,e2,n1,n2], 4, 4)` |
| P2 | `Bool` re-implementation of the 12 conjuncts of `IsMullin` + `encodingWalk = xs` + `size = length`, all walks of length 1..6 | `(4^n, [])` for n = 1..6 (77 s) |
| P3c_0..3 | same, all 4^7 = 16 384 walks (4 processes by first step) | `(4096, [])` four times |
| P3e | 80 random and pop-biased walks of length 12 | `(80, [])`. Longer random walks (25, 50, 100) were started but not finished within the session budget (interpreted `orbCount` is cubic); not claimed. |
| P5 | contour of `m_j` is a prefix of the contour of `m_n` (j = 1..n); max rotations used by `nextFrom` | 0 failures on all 4 096 walks (n=6) and 60 random n=40; max use 3 (fuel 29) and 2 (fuel 339, random n=100) |
| P7 | `contour` nodup, `⊆ dom`, `d ∈ contour ↔ d ∉ ba.map alp`, `length = size`; `orbCount phi = k+1`; one-step locality | 0 failures (n=6); locality `(sig, alp, tree) differences = (<=1, <=1, 0)`, `dom_j ⊆ dom_{j+1}` |
| P8 | dictionary `baSeg = lst.reverse.map inl`, `halves = rst.map ...`, `c2 = endM`, `vidx = lowerLeft.length`; last contour dart = explicit expected dart per step type | `0`, `0`, `[]` (n=6) |
| P4_1..5 | all abstract rotation systems on N darts passing `IsMullin`: `conj2` (length = size and `isoTo` mullinMap of the encoding walk, marks included) | `(2,0,[])`, `(14,0,[])`, `(132,0,[])`, `(1752,0,[])`, `(29520,0,[])` |
| P4_6, P4_7 | N = 6, 7 | not finished (about 2·10^7 candidate pairs), not claimed |
| P4c_3..5 | control: conjunct 9 (simple `ba`) dropped | `(168,36,..)`, `(2304,552,..)`, `(40800,11280,..)` with the first counterexample shown above |
| P6 | all statements of Appendix A | elaborates; only `declaration uses sorry` warnings |
| P9 | `import DirectedDistances.PlanarMap.CombinatorialMapEulerBound` | fails: `.olean` not built (OQ1) |

No `#print axioms` is reported: nothing was proved in tracked files (no tracked file was created or changed; only this document).
All probe files in `.lake/probes/C0/` were deleted at the end.

