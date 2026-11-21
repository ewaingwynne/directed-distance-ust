# F0a: frozen-candidate carrier definitions (statement-surface probe, part 1)

Brief `briefs/F0a-surface-carriers.md`. Design implemented: `review/plans/carriers.md` Revision 2 with its audit
`review/audits/D1A.md`, `ERRATA.md` R1, AUTO-1…AUTO-7. Nothing here is frozen, tracked or proved; the deliverable is
an untracked candidate for a fresh audit and for the author's approval.

## 1. Files and commands

All under `P/.lake/probes/surface/` (untracked, not to be deleted), `P = ~/directed-distance-ust`:

| file | role |
|---|---|
| `Carriers.lean` | the candidate: one `namespace DirectedUST`, 176 declarations, 1334 lines, imports Mathlib and DLQG1 `DirectedDistances.DirectedPath.Extremal` only |
| `CarriersTests.part.lean` | the tests section (oracle batteries, test-only helpers) |
| `gen.sh` | generator: `cat Carriers.lean CarriersTests.part.lean > CarriersTest.lean` (the tested bytes are exactly the candidate's) |
| `CarriersTest.lean` | generated test probe |
| `run_all.sh` | runs the batteries of `CarriersTest.lean` in parallel (`BATTERY=<name>`, optional `SEG=<n>[:<C>]`) |
| `check_oracle.py` | parses the batteries' output and compares with `tools/ref/{mullin,geodesic,busemann,mated}.py` (imported read-only) |
| `check_format.py` | checks the freeze format and the hard-rule greps on `Carriers.lean` |
| `out_*.txt`, `run.log` | raw outputs of the final run |

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`; compile with
`lake env lean .lake/probes/surface/<File>.lean` from `P`; no `lake build`/`clean`/`update` was run;
nothing under `DirectedUST/`, `tools/ref/`, `.lake/packages/` or any tracked file was touched; no subagents.

Design in one paragraph. Walks are `List Step` / `ℕ → Step` (`Step := e1,e2,n1,n2`). `MullinTriangulation` is the
append-only dart structure of carriers.md Q1 (`init`, `step` = Def 2.1, `ofWalk` = `f₁`); its four boundary arcs are
`lowerLeft/upperLeft/upperRight/lowerRight`. `MullinTriangulation.toData : MData MDart` is Def 2.4 (darts, `α̂`, `σ̂`,
`T`, corners `C¹, C²`, canonical marks `vidx : ℕ`, `ebar : Option MDart`); `MMap = point | proper`.
`MData` carries contour, `baSeg`, `encodingWalk` (= `f₃`), `size`, the boundary pieces, `orient` (Def 2.9) and the
intrinsic predicate `MData.IsMullin` (Def 2.5 with the simple-`ba` clause) and `IsIso`. The quiver
`instQuiverMullinVertex` has `DirectedDistances.sdp` = SDP. Geodesics: `IsDirectedGeodesic`,
`leftmostGeodesic(With)`, `geodesicCutMaps`/`leftGeodesicMap`/`rightGeodesicMap`. Laws: `boltzmannLaw` on `A_{ℓ,r}`.
Infinite: `futureMullinMap`, `shiftWalk`, `windowArrows`, `xVertex(Id)`, `yVertexId`, `simultaneousRunningMinTime`,
`IsCriticalEdge`, `IsBoundaryCutVertex`, `IsLeftmostInfGeodesic`, the refinement `RDart` with
`InLeftSet/InRightSet`, `leftInfGeodesicMap/rightInfGeodesicMap`, `leftGeoSub/rightGeoSub` with `DMapClass`;
`MatedVertex` + its quiver, `ArcDiagram`, `MeandricSystem`, `OpenMeandricVertex` + quiver.

## 2. Declaration table (every declaration of `Carriers.lean`)

Source locators are those of the docstrings (`paper.txt:Lx`). "departure / note" cites the carriers.md/D1A/ERRATA item; `—` means the literal text.

| # | name | kind | source | meaning | departure / note |
|---|---|---|---|---|---|
| 1 | `Step` | inductive | L792-830 | A step of the Mullin walk: the four increments `(1,0)`, `(0,1)`, `(-1,0)`, `(0,-1)` of Definition 2.1, equation (2.2). | type, not `ℕ² → ℕ²` with an increment hypothesis (carriers.md §6.1); `inductive` is not matched by the freeze tool's `DECL` regex (open item 1) |
| 2 | `Step.vec` | def | L792-830 | The increment of a step as a vector of `ℤ²`. | — |
| 3 | `walkPos` | def | L792-830 | The positions `W(0), …, W(n)` of the walk with increments `xs`, started at the origin. | — |
| 4 | `prefixList` | def | L1817-1840 | The first `n` increments `W\|[0,n]` of an infinite walk, as a list. | — |
| 5 | `walkAt` | def | L1817-1840 | The position `W(n)` of the one-sided infinite walk with increments `Z 0, Z 1, …` (so that `W(j) - W(j-1)` is `Z (j-1)`), started at the origin. | — |
| 6 | `windowList` | def | L1925-1950 | The increments of the window `W\|[a,b]` of an infinite walk (steps `a+1, …, b`, i.e. `Z a, …, Z (b-1)`), which encode the maps `m_{a,b}`. | — |
| 7 | `EdgeColor` | inductive | L880-895 | The colours of edges of a Mullin triangulation (Property (1), `paper.txt:L880-895`). | `inductive` (open item 1) |
| 8 | `TEdge` | structure | L792-860 | An edge of a Mullin triangulation: colour, tail vertex, head vertex and the step of the Mullin procedure at which it was created. | — |
| 9 | `TTri` | structure | L792-860 | A triangle `Δ_j` of a Mullin triangulation: its three darts in the cyclic order of the face (interior on the left) and the step `j` at which it was added. | — |
| 10 | `MullinTriangulation` | structure | L792-940 | A finite Mullin triangulation `t_n` (Definition 2.1, `paper.txt:L792-940`) as an append-only dart structure: the colour of each vertex (`true` = red; vertex `0` is `u_0`, vertex `1` is `v_0`), the edges and the triangles in order of creation, the active dart `u_n → v_n`, and the two boundary stacks of darts (`lst`: left, nearest the active edge first, yellow at the bottom; `rst`: right, nearest the active edge first, purple at the bottom). | append-only dart structure instead of a planar embedding (carriers.md Q1); junk defaults in lookups (open item 2) |
| 11 | `dartRev` | def | L792-860 | The reverse of a dart: `2k ↔ 2k+1`. | — |
| 12 | `MullinTriangulation.init` | def | L797-800 | The triangulation `t_0`: one green edge `λ_0` from the red vertex `u_0` to the blue vertex `v_0`, which is the active edge (Definition 2.1, `paper.txt:L797-800`). | — |
| 13 | `MullinTriangulation.dtail` | def | L880-895 | The tail vertex of a dart. | — |
| 14 | `MullinTriangulation.dhead` | def | L880-895 | The head vertex of a dart. | — |
| 15 | `MullinTriangulation.dcol` | def | L880-895 | The colour of the edge carrying a dart. | — |
| 16 | `MullinTriangulation.pushL` | def | L792-860 | Cases `(1,0)` and `(-1,0)`(ii) of Definition 2.1: add a red vertex `w`, an edge `u → w` of colour `c` (red or yellow) pushed on the left stack, and the new active green edge `w → v`. | — |
| 17 | `MullinTriangulation.popL` | def | L792-860 | Case `(-1,0)`(i) of Definition 2.1: the preceding boundary edge `p` is red with endpoints `x`, `u`; add the green edge `x → v` closing a triangle and pop `p` from the left stack. | — |
| 18 | `MullinTriangulation.pushR` | def | L792-860 | Cases `(0,1)` and `(0,-1)`(ii) of Definition 2.1: add a blue vertex `w`, an edge `w → v` of colour `c` (blue or purple) pushed on the right stack, and the new active green edge `u → w`. | — |
| 19 | `MullinTriangulation.popR` | def | L792-860 | Case `(0,-1)`(i) of Definition 2.1: the following boundary edge `q` is blue with endpoints `y`, `v`; add the green edge `u → y` closing a triangle and pop `q` from the right stack. | — |
| 20 | `MullinTriangulation.step` | def | L792-860 | One step `j` of the Mullin procedure (Definition 2.1, `paper.txt:L792-860`): the colour of the top of the relevant stack decides between pushing a new triangle and popping. | — |
| 21 | `MullinTriangulation.ofWalk` | def | L792-860 | The Mullin triangulation `t_n` encoded by the walk with increments `xs` (`f₁` of Proposition 2.7; Definition 2.1): `t_0` followed by the steps `1, …, n`. | — |
| 22 | `MullinTriangulation.u` | def | L797-830 | The red endpoint `u_n` of the active edge `λ_n`. | — |
| 23 | `MullinTriangulation.v` | def | L797-830 | The blue endpoint `v_n` of the active edge `λ_n`. | — |
| 24 | `MullinTriangulation.lowerLeft` | def | L895-940 | The lower-left boundary `∂_{LL} t` (the yellow arc): the darts of the yellow edges on the boundary, clockwise from `u_0` (Property (2), `paper.txt:L895-940`). | — |
| 25 | `MullinTriangulation.upperLeft` | def | L895-940 | The upper-left boundary `∂_{UL} t` (the red arc): the darts of the red edges on the boundary, clockwise from the end of the yellow arc to the active edge (Property (2), `paper.txt:L895-940`). | — |
| 26 | `MullinTriangulation.upperRight` | def | L895-940 | The upper-right boundary `∂_{UR} t` (the blue arc): the darts of the blue edges on the boundary, clockwise from the active edge (Property (2), `paper.txt:L895-940`). | — |
| 27 | `MullinTriangulation.lowerRight` | def | L895-940 | The lower-right boundary `∂_{LR} t` (the purple arc): the darts of the purple edges on the boundary, clockwise from the end of the blue arc to `λ_0` (Property (2), `paper.txt:L895-940`). | — |
| 28 | `MullinTriangulation.bdry` | def | L895-940 | The clockwise boundary cycle of the external face of `t` as a list of darts, starting at the starting edge `λ_0` (dart `1`): `λ_0`, the left arcs, the active edge, the right arcs. | — |
| 29 | `cycNext` | def | L895-940 | The successor of `d` in a cyclic list of darts (junk `0` if `d` is not in the list). | — |
| 30 | `MullinTriangulation.triOf` | def | L792-860 | The triangle containing a dart in its cyclic order, if any. | — |
| 31 | `MullinTriangulation.phi` | def | L895-940 | The face permutation `φ`: the next dart around the face on the left (a triangle, or the external face whose boundary is `bdry`). | — |
| 32 | `MullinTriangulation.rotCW` | def | L895-940 | The vertex rotation: the next dart clockwise around the tail of `e`, `φ ∘ α`. | — |
| 33 | `MDart` | abbrev | L985-1013 | The darts of the Mullin map `M̄` built from a Mullin triangulation (Definition 2.4, `paper.txt:L985-1013`): `inl d` is a dart of a red or yellow edge of `t`, `inr j` is the dart at the red vertex of the black half edge of the blue/purple triangle `Δ_j`. | — |
| 34 | `MullinTriangulation.isRY` | def | L985-1013 | Is the dart carried by a red or yellow edge (so that it is a dart of `T` in `M̄`)? | — |
| 35 | `TTri.darts` | def | L985-1013 | The darts of a triangle. | — |
| 36 | `MullinTriangulation.ng` | def | L985-1013 | The non-green dart of a triangle (every triangle has exactly two green edges, Property (1)). | — |
| 37 | `MullinTriangulation.isBlueTri` | def | L985-1013 | Is the triangle blue or purple (its non-green edge has two blue vertices)? | — |
| 38 | `MullinTriangulation.tri` | def | L792-860 | The triangle `Δ_j` added at step `j ≥ 1`. | — |
| 39 | `MullinTriangulation.redV` | def | L985-1013 | The unique red vertex of a triangle with a blue/purple edge. | — |
| 40 | `MullinTriangulation.outD` | def | L985-1013 | The dart of a triangle leaving its red vertex (the dart whose rotation corner holds the half edge of a blue/purple triangle). | — |
| 41 | `MullinTriangulation.fuel` | def | L985-1013 | The recursion fuel for rotations: the number of darts of `t` plus a constant. | — |
| 42 | `MullinTriangulation.nextFromAux` | def | L985-1013 | The next dart of `M̄` clockwise around the tail of the dart `e` of `t`, after `e`: green darts are skipped and a corner inside a blue/purple triangle yields the half-edge dart of that triangle. | fuel recursion, junk `inl 0` if the fuel is exhausted (never for a well-formed state) |
| 43 | `MullinTriangulation.nextFrom` | def | L985-1013 | `nextFromAux` with the fuel `fuel`: the first `M̄`-dart clockwise after the dart `e` of `t`. | — |
| 44 | `MullinTriangulation.sig` | def | L985-1013 | The clockwise rotation `σ̂` of `M̄` (Definition 2.4). | — |
| 45 | `MullinTriangulation.alp` | def | L985-1013 | The edge involution `α̂` of `M̄`: red/yellow darts are reversed, the half edges of two blue/purple triangles sharing their blue/purple edge are paired into a black edge, all other half edges are fixed points (Definition 2.4). | — |
| 46 | `MullinTriangulation.tailM` | def | L985-1013 | The vertex (red vertex of `t`) at the tail of a dart of `M̄`. | — |
| 47 | `MullinTriangulation.headM` | def | L985-1013 | The vertex at the head of a dart of `M̄` (the tail of its reverse; for a half edge the tail). | — |
| 48 | `MullinTriangulation.inT` | def | L985-1013 | The spanning tree `T` of `M̄`: the red and yellow darts (yellow edges are red in `M̄`). | — |
| 49 | `MullinTriangulation.mdarts` | def | L985-1013 | All darts of `M̄`: the red and yellow darts of `t` and one half-edge dart per blue/purple triangle (Definition 2.4). | — |
| 50 | `MullinTriangulation.sigInv` | def | L985-1013 | The inverse `σ̂⁻¹` of the clockwise rotation (junk identity outside the darts of `M̄`). | — |
| 51 | `MullinTriangulation.startM` | def | L985-1013 | The corner `C¹` of the external face of `M̄` containing the starting edge `λ_0`, named by the dart following it clockwise (Definition 2.4, `paper.txt:L985-1013`). | — |
| 52 | `MullinTriangulation.endM` | def | L985-1013 | The corner `C²` of the external face of `M̄` containing the active edge `λ_n`, named by the dart following it clockwise (Definition 2.4, `paper.txt:L985-1013`). | — |
| 53 | `MullinTriangulation.vidx` | def | L985-1013 | The index along `ba` of the marked vertex `v̄`: the number of yellow edges of the arc `ba` (`v̄` is the common vertex of the yellow and red arcs; `x¹` if there is no yellow edge, `x²` if there is no red edge) (Definition 2.4, `paper.txt:L985-1013`; D1A-7). | — |
| 54 | `MullinTriangulation.ebar` | def | L985-1013 | The marked half edge `ē`: the half edge of the last blue triangle incident to `∂t` when going clockwise from the active edge, i.e. of the blue-arc triangle nearest `λ_0`; `none` if there is no blue triangle on the boundary (Definition 2.4, `paper.txt:L985-1013`). | — |
| 55 | `iterList` | def | — | The first `n` iterates `x, f x, …, f^{n-1} x` (computed in one pass); used for the bounded loops of the contour exploration, boundary arcs, orbits and rotations. | helper (bounded iteration in one pass); no source counterpart |
| 56 | `MData` | structure | L985-1013 | The data of a Mullin map `(M̄, T, C¹, C², v̄, ē)` (Definition 2.4, `paper.txt:L985-1013`) in intrinsic form (Definition 2.5): a finite set `dom` of darts with the edge involution `alp` (fixed points are the half edges), the clockwise rotation `sig` with inverse `sigInv`, the spanning tree `tree` (a set of darts closed under `alp`), the corners `c1`, `c2` of the external face named by the dart following the corner clockwise, the marked vertex `v̄` given by its index `vidx` along the arc `ba` (so `v̄` is canonical, D1A-7) and the marked half edge `ē` (`none` = empty). | `v̄` by index `vidx`, `ē : Option` of a half-edge dart (D1A-7); laws not in the structure but in `MData.IsMullin` |
| 57 | `MMap` | inductive | L1579-1600 | A Mullin map: either the one-vertex map of size 0 (a Boltzmann sample for `ℓ = r = 0`, the left geodesic map when `x¹ = x²`; its encoding walk is empty; `paper.txt:L1579-1600`, `L413`) or a map with at least one dart (D1A-7). | `inductive` (open item 1); `point` is the size-0 map (D1A-7) |
| 58 | `MData.phi` | def | L1053-1065 | The face permutation `φ̂ = σ̂ ∘ α̂` (the next dart around the face on the left). | — |
| 59 | `MData.cstep` | def | L1053-1065 | One step of the contour exploration: from the state `x` (the next dart met going counterclockwise) visit the tree edge to its head if `x ∈ T`, otherwise cross `x`. | — |
| 60 | `MData.contour` | def | L1053-1065 | The contour exploration `η` of a Mullin map: the darts visited or crossed, in order, starting from the corner `C¹` and stopping when the next state is `C²` (at least one step; a full tour if `C¹ = C²`). | bounded by `dom.length`; equal to the paper's contour exactly when the map is Mullin (lemma: it stops after `size` steps) |
| 61 | `MData.baSeg` | def | L985-1013 | The clockwise boundary arc `ba` of `∂M̄` from the apex of `C¹` to the apex of `C²`, as the list of its darts (empty if `C¹ = C²`; Definition 2.4(3), `paper.txt:L985-1013`). | bounded by `dom.length`; `C¹ = C²` gives the empty arc |
| 62 | `MData.restSeg` | def | L1066-1077 | The boundary segment of the external face clockwise from `C²` to `C¹` (the whole boundary cycle if `C¹ = C²`): the part of `∂M̄` that carries all the half edges. | — |
| 63 | `MData.halves` | def | L1066-1077 | The half edges of `M̄` met when going clockwise from `C²` around the boundary, in order (the darts of `restSeg` fixed by `α̂`). | — |
| 64 | `MData.encodingWalk` | def | L1083-1100 | The encoding walk `f₃(m)` (Definition 2.6, `paper.txt:L1083-1100`; Proposition 2.7): the `j`-th step is read off the `j`-th visit or crossing of the contour exploration. | classification by position relative to `v̄`, `ē` (literal Def 2.6); `f3rt` battery n ≤ 8 |
| 65 | `MData.size` | def | L1014-1020 | The size `s(m)` of a Mullin map: twice the number of edges plus the number of half edges minus the number of edges of `ba` (Definition 2.5, `paper.txt:L1014-1020`). | — |
| 66 | `MMap.size` | def | L1014-1020 | The size of a Mullin map (`0` for the point map). | — |
| 67 | `MMap.encodingWalk` | def | L1083-1100 | The encoding walk `f₃` of a Mullin map (empty for the point map; Definition 2.6). | — |
| 68 | `MData.orbit` | def | L1014-1020 | The orbit list of `f` through `x` (long enough to contain the whole orbit of a permutation of `dom`). | — |
| 69 | `MData.orbKey` | def | L1014-1020 | A canonical index of the orbit of `f` through `x`: the least position in `dom` of an element of the orbit. | — |
| 70 | `MData.orbCount` | def | L1014-1020 | The number of orbits of `f` on `dom`. | — |
| 71 | `MData.treeReach` | def | L1014-1020 | The darts of the vertices reachable from the vertex of `c1` through edges of the tree `T`: `dom.length` rounds of closure under `T`-edges. | — |
| 72 | `MData.IsMullin` | def | L1014-1020 | The intrinsic definition of a Mullin map (Definition 2.5, `paper.txt:L1014-1020`, with the repair AUTO-3: `ba` is a simple path): `dom` has no repeated dart and is closed under `α̂`, `σ̂`, `σ̂⁻¹`, which satisfy the laws of a rotation system; the map is connected and planar (`V - E + F = 2`, half edges not counted as edges); `T` is a set of full edges forming a spanning tree; `C¹`, `C²` are corners of one face, the external face; the clockwise arc `ba` from `C¹` to `C²` consists of `T`-edges and has no repeated vertex; `v̄` lies on `ba`; every half edge lies in the external face (on the boundary from `C²` to `C¹`), and `ē` is empty or a half edge. | adds to Def 2.5: `ba` is a simple path (AUTO-3/E3), every half edge lies on the boundary from `C²` to `C¹`, `T` is a set of full edges; decidable, tested on all literal maps (n ≤ 7) and all cut maps |
| 73 | `MMap.IsMullin` | def | L1014-1020 | A Mullin map in the intrinsic sense: the point map, or proper data satisfying `MData.IsMullin` (Definition 2.5; D1A-7). | — |
| 74 | `MData.IsIso` | def | L1112-1134 | `f` is an isomorphism of Mullin data `m₁ → m₂`: a bijection of the dart sets commuting with the rotation, the edge involution and the tree, preserving the corners, the marked index and the marked half edge (the isomorphism notion of Proposition 2.7). | — |
| 75 | `MData.Iso` | def | L1112-1134 | Two Mullin data are isomorphic. | — |
| 76 | `MMap.Iso` | def | L1112-1134 | Two Mullin maps are isomorphic: both are the point map, or both proper and isomorphic. | — |
| 77 | `MullinTriangulation.toData` | def | L985-1013 | The literal Mullin map of a nonempty Mullin triangulation as intrinsic data (Definition 2.4, `paper.txt:L985-1013`): the darts `MullinTriangulation.mdarts`, `α̂`, `σ̂`, `σ̂⁻¹`, `T`, the corners `C¹`, `C²` and the canonical marks `v̄`, `ē`. | — |
| 78 | `mullinMap` | def | L985-1013 | The Mullin map `m_n = f₂(f₁(xs))` encoded by the walk with increments `xs` (Definitions 2.1, 2.4; Proposition 2.7): the point map for the empty walk. | `f₂ ∘ f₁`; the empty walk gives `MMap.point` |
| 79 | `MData.lowerLeft` | def | L1066-1077 | The lower-left boundary `∂_L m` of a Mullin map: the edges of `ba` before `v̄` (as darts, in order along `ba`; `paper.txt:L1066-1077`). | — |
| 80 | `MData.upperLeft` | def | L1066-1077 | The upper-left boundary `∂^L m`: the edges of `ba` after `v̄`. | — |
| 81 | `MData.upperRight` | def | L1066-1077 | The upper-right boundary `∂^R m`: the half edges visited up to and including `ē` when going clockwise from `C²` (none if `ē` is empty; `paper.txt:L1066-1077`). | — |
| 82 | `MData.lowerRight` | def | L1066-1077 | The lower-right boundary `∂_R m`: the half edges visited after `ē` (all of them if `ē` is empty; `paper.txt:L1066-1077`). | — |
| 83 | `MData.orient` | def | L1157-1204 | The orientation `E_m` of a Mullin map (Definition 2.9, `paper.txt:L1157-1204`), as the list of oriented darts: both darts of a tree edge outside `ba`; the dart of `ba` along the clockwise boundary for edges of `ba`; for a non-tree edge the dart crossed first by the contour exploration. | — |
| 84 | `orientation` | def | L1157-1204 | The oriented darts of the directed Mullin map `(m_n, E_{m_n})` encoded by the walk `xs`. | Def 2.9 read from the contour (first crossing before second crossing) |
| 85 | `MullinVertex` | structure | L239-260 | The vertices of the Mullin map `m_n` encoded by `xs`: the red vertices of `t_n` (vertex `0 = u_0` is always red). | vertex `0` is always a member (so `MullinVertex.u` is total); the other members are the red vertices |
| 86 | `instQuiverMullinVertex` | instance | L1157-1204 | The directed Mullin map `(m_n, E_{m_n})` (Definition 2.9) as a quiver on its vertices: one arrow for each oriented dart (doubly oriented edges give two arrows, half edges give none). | `DirectedDistances.sdp` of this quiver is SDP (Def 1.3) |
| 87 | `MullinVertex.u` | def | L797-830 | The vertex `u_t` of `m_n`: the red endpoint of the `t`-th active edge `λ_t`. | total; falls back to vertex `0` if `u_t` were not red (never: lemma) |
| 88 | `MullinTriangulation.lowerVertices` | def | L1278-1300 | The set `V(m)` of vertices (`LV` in the paper's notation `V(m)`, `paper.txt:L1278-1300`): `x¹` together with the vertices incident to an edge of `∂_L m` or a half edge of `∂_R m`. | — |
| 89 | `MullinTriangulation.upperVertices` | def | L1278-1300 | The set `V̄(m)` of vertices (`UV` in the paper's notation `V̄(m)`, `paper.txt:L1278-1300`): `x²` together with the vertices incident to an edge of `∂^L m` or a half edge of `∂^R m`. | — |
| 90 | `MullinTriangulation.timePair` | def | L1305-1349 | The time pair `(a,b)` of a dart of `M̄`: a red or yellow dart `d` has the pair `(b-1, b)` where `Δ_b` is the triangle incident to and on the right of `d`; a black dart has the pair `(a,b)` of the steps adding the two triangles incident to the crossed blue/purple edge (`(0,0)` for a half edge). | defined from the triangles, not from the walk description (D1A; carriers.md Q3(b)); junk `(0,0)` for half edges |
| 91 | `IsDirectedGeodesic` | def | L1450-1470 | A directed geodesic (Definition 2.14, `paper.txt:L1450-1470`): a directed path of minimal length among all directed paths with the same endpoints, in any quiver. | — |
| 92 | `MullinVertex.pathDarts` | def | L239-260 | The darts (arrows) traversed by a directed path of the directed Mullin map, in order. | — |
| 93 | `MullinVertex.dist` | def | L239-260 | The directed distance `sdp` between two vertex ids of the directed Mullin map of `xs`, as a natural number, `none` if it is infinite (no directed path) or an id is not a vertex: the distance function used to define geodesic arrows (`DirectedDistances.sdp` of `MullinVertex`). | `Option ℕ` instead of `ℕ∞` (the interpreter has no IR for `instLinearOrderENat`) |
| 94 | `MullinTriangulation.firstIn` | def | L1450-1470 | The first dart of the list `S` met by `z, σ̂ z, σ̂² z, …` (the first element of `S` clockwise at or after `z` around its vertex). | — |
| 95 | `geodesicArrows` | def | L1450-1470 | The arrows of `E_m` lying on some directed geodesic from vertex `x` to vertex `y`, for a distance function `dist` (`none` = infinite; instantiated with `MullinVertex.dist` for the definition): arrows `a` with `dist x (tail a) + 1 + dist (head a) y = dist x y`, all finite (Definition 2.14, `paper.txt:L1450-1470`). | — |
| 96 | `leftmostGeodesicWith` | def | L1450-1470 | The leftmost directed geodesic from `x¹ = u_0` to `x² = u_n` in the directed Mullin map of `xs` (Definition 2.14, `paper.txt:L1450-1470`), as its list of arrows, for the distance function `dist`: starting from the corner `C¹`, at each step take the first arrow lying on a geodesic clockwise after the reverse of the previous arrow. | greedy form (S2-Q1, carriers.md §5); parametrised by the distance function so that tests can instantiate BFS (the interpreter cannot run `sdp`) |
| 97 | `leftmostBoundaryArcWith` | def | L1450-1470 | The literal form of Definition 2.14: the clockwise boundary arc, from the corner of `C¹` to the corner of `C²`, of the union of all directed geodesics from `u_0` to `u_n` (restricting the rotation `σ̂` to the geodesic arrows and their reverses and following the face permutation). | literal Def 2.14 (boundary arc of the union of geodesics); `greedy = arc` is a lemma to prove |
| 98 | `leftmostGeodesic` | def | L1450-1470 | The leftmost directed geodesic from `x¹` to `x²` of the directed Mullin map of `xs` (Definition 2.14), as its list of arrows. | instantiation with `MullinVertex.dist` (sdp) |
| 99 | `MDart.key` | def | L1470-1530 | The key of a dart of `M̄` (an injective encoding into `ℕ`). | — |
| 100 | `MullinTriangulation.phiM` | def | L1470-1530 | The face permutation `φ̂ = σ̂ ∘ α̂` of `M̄`. | — |
| 101 | `MullinTriangulation.faceId` | def | L1470-1530 | A canonical identifier of the face of `M̄` on the left of a dart: the least key in its `φ̂`-orbit. | — |
| 102 | `MullinTriangulation.edgeId` | def | L1470-1530 | A canonical identifier of the edge or half edge of a dart of `M̄`. | — |
| 103 | `MullinTriangulation.floodFaces` | def | L1470-1530 | The faces of `M̄` reachable from the face `start` by dual steps across full edges whose identifier is not in `blocked` (flood fill over the dual map; the dual steps are symmetric). | — |
| 104 | `MullinTriangulation.sigOn` | def | L1470-1530 | The restriction of the clockwise rotation to a set `S` of darts: the first dart of `S` clockwise after `z` (junk `z` if none). | — |
| 105 | `MullinTriangulation.sigInvOn` | def | L1470-1530 | The inverse of the restricted rotation on `S` (junk identity outside `S`). | — |
| 106 | `geodesicCutMaps` | def | L1470-1530 | The left and right geodesic maps `(m^L, m^R)` of the Mullin map of `xs` cut by the directed geodesic `P` from `x¹` to `x²` (given by its arrows), Definition 2.15 with the corrections D1A-2: let `I = ba ∪ P`; the left set is `I` together with the faces not reachable from the external face across edges not in `I`, the right set is `P` together with the faces reachable from the external face (so `ba ∖ P` is not in the right set); `m^L` is the restriction of `M̄`, `T` to the left set (corners: the first dart of `ba`, and the corner after its last dart; marked vertex `x²` = index `\|ba\|`, no marked half edge), `m^R` is the restriction to the right set with `T^R = P ∪ (T ∩ right set)` (corners from `P` likewise, marked vertex index `\|P\|`). | Def 2.15 with D1A-2 corrections: right set excludes `ba ∖ P`, marks `v̄ = x²`, `ē = ∅`, corners from `ba` and `P`; degenerate case `P = []` gives `(point, m)`; arbitrary `P` (any directed geodesic) as in the source |
| 107 | `leftGeodesicMap` | def | L1470-1530 | The left geodesic map `m^L` of the Mullin map of `xs` cut by the directed geodesic `P` from `x¹` to `x²` (Definition 2.15). | total function of `(xs, P)`; the junk branch of `geodesicCutMaps` is for ill-formed `P` |
| 108 | `rightGeodesicMap` | def | L1470-1530 | The right geodesic map `m^R` of the Mullin map of `xs` cut by the directed geodesic `P` from `x¹` to `x²` (Definition 2.15; `P` itself is singly oriented and in the tree `T^R`). | see `geodesicCutMaps` |
| 109 | `IsA` | def | L1579-1600 | The weight support `A_{ℓ,r}`: walks ending at the simultaneous running minimum `(-ℓ,-r)`, i.e. the encoding walks of the Mullin maps of Definition 2.17: `w(len) = (-ℓ,-r)` with both coordinates never below their final value. | support of Def 2.17 |
| 110 | `instMeasurableSpaceListStep` | instance | L1579-1600 | The measurable structure on lists of steps (all subsets are measurable). | — |
| 111 | `boltzWeight` | def | L1579-1600 | The Boltzmann weight `4^{-\|w\|}` of the encoding walk `w` of a Mullin map with `#∂_L = ℓ`, `#∂_R = r`, `#∂^L = #∂^R = 0` (Definition 2.17, `paper.txt:L1579-1600`); zero off `A_{ℓ,r}`. | — |
| 112 | `boltzC` | def | L1579-1600 | The normalizing constant `C_{ℓ,r} = ∑_{w ∈ A_{ℓ,r}} 4^{-\|w\|}` of Definition 2.17 (the sum of the Boltzmann weights over all encoding walks; never through the stopping time `τ`, D1A-1: Lemma 2.18 is false for `ℓ ≥ 1`). | `0 < C < ∞` is a lemma (carriers.md §4.1), not part of the definition |
| 113 | `boltzmannLaw` | def | L1579-1600 | The Boltzmann law of parameter `(ℓ,r)` on the encoding walks of Mullin maps (Definition 2.17, `paper.txt:L1579-1600`): the probability of `w` is `4^{-\|w\|} 1{w ∈ A_{ℓ,r}} / C_{ℓ,r}`. | defined on `A_{ℓ,r}` directly, never via Lemma 2.18 (D1A-1, E1); `MeasurableSpace (List Step)` is `⊤` |
| 114 | `futureMullinTriangulation` | def | L1817-1840 | The Mullin triangulation `t_{0,n}` of the FUI Mullin triangulation `t_{0,∞}` of the walk `Z`: `t_{0,∞}` is the increasing union of these (the construction only appends darts, so dart ids are stable). | — |
| 115 | `futureMullinMap` | def | L1879-1905 | The finite Mullin map `m_{0,n}` of the FUI Mullin map `m_{0,∞}` of the walk `Z`; `m_{0,∞}` is the increasing union of these, and the FUIST map is `m_{0,∞}` with its half edges deleted (Definition 1.4, ruling R1). | — |
| 116 | `hitTimeL` | def | L2380-2400 | The first time `n` with `L(n) = -k` of the infinite walk (`τ_k` of equation (4.1), `paper.txt:L2380-2400`), `none` if there is none. | `Nat.find`, classical; `none` if never |
| 117 | `hitTimeR` | def | L2380-2400 | The first time `n` with `R(n) = -k` of the infinite walk (`η_k` of equation (4.1), `paper.txt:L2380-2400`), `none` if there is none. | — |
| 118 | `xVertexId` | def | L378-416 | The red vertex id `x_k` (`k ∈ ℤ`) of the FUI Mullin map: for `k ≤ 0`, `x_k` is the red endpoint `u_{τ_{-k}}` of the active edge at the first time `L` hits `k` (the `(-k+1)`-th vertex of the infinite red boundary path); for `k ≥ 1`, `x_k` is the red vertex of the blue triangle added at time `η_k` (the vertex of the `k`-th half edge). | `x_k` for `k > 0` is `u_{η_k}` (red vertex of the blue triangle added at time `η_k`), cf. remark after Def 1.4 |
| 119 | `yVertexId` | def | L2380-2420 | The blue vertex id `y_k` (`k ≥ 0`) of the FUI Mullin triangulation: the `(k+1)`-th vertex of the infinite blue boundary path, equal to the blue endpoint `v_{η_k}` of the active edge when `R` first hits `-k`. | — |
| 120 | `FutureVertex` | structure | L1879-1905 | A vertex of the FUI Mullin map `m_{0,∞}`: a red vertex id of some `t_{0,n}` (vertex `0 = u_0` is always red). | red vertices of the increasing union |
| 121 | `instQuiverFutureVertex` | instance | L1880-1950 | The directed FUI Mullin map `(m_{0,∞}, E_{0,∞})` as a quiver: the orientation `E_{0,∞}` is the increasing union of the orientations `E_{0,n}` (stable dart ids); one arrow for each oriented dart. | `E_{0,∞} := ⋃ E_{0,n}` (monotone by `EdirsMono`) |
| 122 | `xVertex` | def | L378-416 | The vertex `x_k` of the directed FUI Mullin map as an element of `FutureVertex`, for `k ∈ ℤ` (`none` iff it does not exist, i.e. the hitting time is infinite; `paper.txt:L378-416`). | `Option` of a vertex of the quiver (D1A §5) |
| 123 | `IsSimultaneousRunningMin` | def | L2036-2050 | The time `n ≥ 1` is a simultaneous running minimum time of the walk: both coordinates of `W(n)` are at their running minima (Definition 3.3, equation (3.2), `paper.txt:L2036-2050`). | — |
| 124 | `simultaneousRunningMinTimes` | def | L2036-2050 | The set `S` of simultaneous running minimum times (Definition 3.3, `paper.txt:L2036-2050`). | — |
| 125 | `simultaneousRunningMinTime` | def | L2031-2050 | The `k`-th simultaneous running minimum time `T_k` (Definition 3.3): `T_0 = 0`, `T_{k+1}` the least element of `S` larger than `T_k`, and `⊤` if there is none (so `T_k = ∞` for `k > #S`). | `⨅`; `⊤` for `T_k` with `k > #S` |
| 126 | `IsCriticalEdge` | def | L1990-2010 | The `n`-th active edge `λ_n` of the FUI Mullin triangulation is a critical edge (Definition 3.1, `paper.txt:L1990-2010`): its red endpoint `u_n` lies on the infinite red boundary path `∂_{LL} t_{0,∞}` (is some `x_{-k}`) and its blue endpoint `v_n` lies on the infinite blue boundary path (is some `y_k`). | literal Def 3.1 via `x_{-k}`, `y_k`; equals (3.1) by a lemma |
| 127 | `IsBoundaryCutVertex` | def | L1992-2010 | The vertex `v` (a vertex id of `t_{0,∞}`) is a boundary cut vertex of `m_{0,∞}` (Definition 3.1): it is the red endpoint `u_n` of a critical edge `λ_n`. | — |
| 128 | `shiftWalk` | def | L1925-1950 | The shifted walk `W(a + ·) - W(a)`: the increments `Z a, Z (a+1), …` (so that the maps `m_{a,b}`, `m_{a,∞}` are the maps `m_{0,b-a}`, `m_{0,∞}` of the shifted walk; `paper.txt:L1925-1950`). | — |
| 129 | `shiftedMap` | def | L1925-1950 | The finite Mullin map `m_{a,b}` encoded by `W\|[a,b]`. | — |
| 130 | `shiftedTriangulation` | def | L1925-1950 | The Mullin triangulation `t_{a,b}` encoded by `W\|[a,b]`. | — |
| 131 | `windowArrows` | def | L1930-1950 | The time-labelled arrows of the directed Mullin map `(m_{c,d}, E_{c,d})`: for each oriented dart its kind (`true` = black) and its time pair `(a,b)` of `m_{c,d}` shifted by `c` to the absolute time labels of `W`. | carries the corrected window rule (AUTO-4, D1A-6) as the statement to prove about time labels; tested for all `c ≤ d ≤ n ≤ 6` |
| 132 | `futureWindowArrows` | def | L1925-1950 | The time pairs `(kind, a, b)` of the arrows of the directed FUI Mullin map `(m_{c,∞}, E_{c,∞})` in absolute time labels: the increasing union over `d` of `windowArrows Z c d` (Section 2.7, `paper.txt:L1925-1950`). | — |
| 133 | `IsRotInf` | def | L2142-2170 | The eventual rotation of the infinite map `M̄_{0,∞}`: `σ̂_∞ e = e'` iff `σ̂_n e = e'` for all large `n`. | eventual rotation (D1A-5) |
| 134 | `IsAlpInf` | def | L2142-2170 | The eventual edge involution of the infinite map `M̄_{0,∞}`: `α̂_∞ e = e'` iff `α̂_n e = e'` for all large `n` (a half edge is paired once the other triangle sharing its blue edge is added). | — |
| 135 | `rotIterInf` | def | L2142-2170 | The `k`-fold iterate of the eventual rotation as a relation. | — |
| 136 | `IsFirstInfFrom` | def | L2142-2170 | `a` is the first element of `S` met going clockwise (eventual rotation) from `z`, `z` included. | — |
| 137 | `InfDirectedPath` | structure | L2142-2170 | An infinite directed path of the directed FUI Mullin map from a vertex `x`: a sequence of vertices and arrows `vtx i → vtx (i+1)` starting at `x`. | — |
| 138 | `InfDirectedPath.IsGeodesic` | def | L2142-2160 | An infinite directed geodesic from `x` to `∞` (Definition 3.7, `paper.txt:L2142-2160`): an infinite directed path each of whose finite segments is a directed geodesic, i.e. a path of minimal length between its endpoints. | — |
| 139 | `infGeodesicArrows` | def | L2142-2170 | The arrows (darts) lying on some infinite directed geodesic from `x`: the set `U_∞(x)` whose boundary arc defines the leftmost infinite geodesic (Definition 3.7, D1A-5). | — |
| 140 | `IsInfStartDart` | def | L2142-2170 | The start corner `z` at the vertex `x_k` of the leftmost infinite geodesic, named by the dart following it clockwise (Definition 3.7, D1A-5, `paper.txt:L2142-2170`): for `k < 0` the external corner after the boundary arrow `x_{k+1} → x_k` (the yellow dart `a` pushed at time `τ_{-k}`), i.e. the eventual `σ̂ α̂ a`; for `k = 0` and `k > 0` the external corner containing the green edge `λ_{n_k}` with `n_k = 0` resp. | `k < 0`: eventual `σ̂ α̂` of the boundary arrow into `x_k` (stabilisation tested, S9); `k = 0, k > 0`: eventual first `M̄`-dart after `λ_{n_k}` (`k = 0`: equals `startM`, S9); a first reading with `λ_{τ_j}` for `k < 0` was refuted by S9 and corrected |
| 141 | `IsLeftmostInfGeodesic` | def | L2142-2170 | `p` is the leftmost infinite directed geodesic from `x = x_k` (Definition 3.7, `paper.txt:L2142-2170`, wording D1A-5): `x` is the vertex `x_k`; `p` is an infinite directed geodesic from `x`; its first arrow is the first element of `U_∞(x)` clockwise from the start corner of `x = x_k`; and each later arrow is the first element of `U_∞(x)` clockwise (at or after) the reverse of the previous arrow, in the eventual rotation: the infinite boundary arc of the union of all infinite geodesics from `x` having the union on its right. | D1A-5 wording: relative to the incoming arrow, arrows of `U_∞(x)`, start corner after `λ_{n_k}`; NOT tested on infinite objects |
| 142 | `MullinTriangulation.dualEdge` | def | L4187-4240, L4400-4425 | The triangles `Δ_a, Δ_b` (`a < b`) incident to the two darts of edge `k` of a Mullin triangulation, if both darts lie in a triangle (edge `k` is then an edge of the dual cubic map `t*` minus the external face; `paper.txt:L4187-4240, L4400-4425`). | — |
| 143 | `MatedVertex` | structure | L4187-4240, L4400-4425 | The vertices `i*` (`lo < i ≤ hi`) of the induced discrete mated map `t*_{lo,hi}` of the walk `xs`: the triangles `Δ_i` of `t_n`. | — |
| 144 | `instQuiverMatedVertex` | instance | L4187-4240, L4400-4425 | The (directed) induced discrete mated map `t*_{lo,hi}` of the walk `xs`: a multigraph with one arrow `i* → j*` (`i < j`) for every edge of the dual cubic map of `t_n` shared by the triangles `Δ_i`, `Δ_j` (so it has parallel arrows when two triangles share two edges, D1A-10). | multigraph (D1A-10); equals (7.6) with multiplicities (S5) |
| 145 | `ArcDiagram` | def | L556-575 | An arc diagram of size `n` (Definition 1.9, `paper.txt:L556-575`): a non-crossing perfect matching of `{1, …, 2n}`, here of `Fin (2n)`, as a fixed-point-free involution with no crossing pair of arcs. | `Fin (2n)` instead of `{1..2n}` |
| 146 | `instFiniteArcDiagram` | instance | L556-575 | There are finitely many arc diagrams of a given size. | — |
| 147 | `MeandricSystem` | def | L556-575 | A meandric system of size `n` (Definition 1.9): a pair of an upper and a lower arc diagram. | — |
| 148 | `MeandricPoint` | structure | L556-575 | The points `1, …, 2n` of a meandric system, as the vertices of the planar map `MS_n` (Definition 1.9). | — |
| 149 | `instQuiverMeandricPoint` | instance | L556-575 | The directed meandric system `(MS_n, E_{MS_n})` (Definition 1.9, `paper.txt:L556-575`) as a quiver on the points `{1, …, 2n}`: an arrow `a → b` with `a < b` for each of the three kinds of edges joining them: the segment `[a, a+1]` (kind `0`), an arc of the upper diagram (kind `1`), an arc of the lower diagram (kind `2`); parallel edges give parallel arrows. | multigraph: kind `0` segment, `1` upper arc, `2` lower arc |
| 150 | `IsMeandricArc` | def | L4455-4485 | The two points `i < j` of `ℤ` are joined by an arc of the infinite arc diagram of the walk `S : ℤ → ℤ` (equation (7.7), `Universality.tex` Section 7.1, `paper.txt:L4455-4485`): `S(i-1) = S(j) < min_{i ≤ k ≤ j-1} S(k)`. | — |
| 151 | `OpenMeandricVertex` | structure | L4455-4485 | The vertices `lo < k ≤ hi` of the induced open meandric system `IMS_{lo,hi}` of the pair of walks `(SL, SR)`. | — |
| 152 | `instQuiverOpenMeandricVertex` | instance | L4455-4485 | The directed induced open meandric system `(IMS_{lo,hi}, E_{IMS_{lo,hi}})` of a pair `(SL, SR)` of two-sided walks (equation (7.7), `paper.txt:L4455-4485`): the subgraph of the infinite meandric system induced by `{lo+1, …, hi}`, with an arrow `a → b` (`a < b`) for each of the three kinds of edges joining them: the segment `[a, a+1]` (kind `0`), an upper arc (`SL`, kind `1`), a lower arc (`SR`, kind `2`). | — |
| 153 | `RDart` | abbrev | L2380-2420 | The darts of the common refinement `R` of the FUI Mullin triangulation `t_{0,∞}` and the FUI Mullin map `M̄_{0,∞}` (D1A-3, `paper.txt:L2380-2420`): `inl d` is a dart of a red, yellow or green edge of `t`; `inr (inl (d, i))` is the first (`i = false`, tail to midpoint) or second (`i = true`, midpoint to head) half of a dart `d` of a blue or purple edge, subdivided at its midpoint; `inr (inr (j, i))` is the black half edge of the blue/purple triangle `Δ_j` from its red vertex to the midpoint of its blue/purple edge (`i = false`) or the reverse (`i = true`). | common refinement `R` of `t` and `M̄` (D1A-3); finite-stage twin checked against the cut maps (S8) |
| 154 | `RDart.rev` | def | L2410-2440 | The reverse of a dart of the refinement `R`. | — |
| 155 | `futureTriBirth` | def | L2410-2440 | The triangle (its step `j`) of `t_{0,∞}` containing the dart `d` of `t`, if any (a dart is in at most one triangle, and triangles never change once added). | — |
| 156 | `futureRFace` | def | L2410-2440 | The face of the refinement `R` on the left of a dart, as `none` (the external face) or `some (j, c)`: `c = 0` for the whole triangle `Δ_j` when it is red/yellow, and `c ∈ {1, 2}` for the two sub-triangles of a blue/purple triangle `Δ_j` cut by its black half edge (`c = 1` contains the first half of the blue dart and the green dart entering the red vertex, `c = 2` the second half and the green dart leaving it). | face of `R` as `none` (external) or a (sub-)triangle index; `futureTriBirth` is classical |
| 157 | `futureYellowDart` | def | L2410-2440 | The yellow edge of the infinite red boundary path `∂_{LL} t_{0,∞}` whose new vertex is `x_{-j}` (`j ≥ 1`): the dart pushed at step `τ_j`. | — |
| 158 | `futurePurpleDart` | def | L2410-2440 | The purple edge of the infinite blue boundary path `∂_{LR} t_{0,∞}` whose new vertex is `y_j` (`j ≥ 1`): the dart pushed at step `η_j`. | — |
| 159 | `RInBoundary` | def | L2400-2420 | The edges of `R` of the curve `I_k` lying on the boundary of `t_{0,∞}` (Definition 4.1, `paper.txt:L2400-2420`): for `k ≤ 0` the part of the infinite red boundary path from `x_k` to `∞`; for `k > 0` the infinite red boundary path, the starting edge `λ_0`, the active green edge `λ_{η_k}` and the part of the blue boundary path from `y_k` to `y_0`. | — |
| 160 | `RInPath` | def | L2410-2440 | The edges of `R` of an infinite directed path `p` (the geodesic `ig_k`): a red or yellow arrow gives its edge, a black arrow gives the two black half edges of the black edge. | — |
| 161 | `RInI` | def | L2410-2440 | The edges of `R` of the curve `I_k = ig_k ∪ (boundary part)` of Definition 4.1. | — |
| 162 | `RReach` | def | L2410-2440 | The faces of `R` reachable from the external face by dual steps across edges of `R` not in the set `blocked` (symmetric in the two sides of an edge since `blocked` is closed under reverse). | — |
| 163 | `MDart.toR` | def | L2410-2440 | The representative dart of `R` of an object of `M̄_{0,∞}`: the red or yellow dart itself, or the black half edge `r → midpoint` of the half-edge dart `inr j`. | — |
| 164 | `InLeftSet` | def | L2400-2420 | The object `x` of `M̄_{0,∞}` lies in the left set with respect to `ig_k` (Definition 4.1, `paper.txt:L2400-2420`, on the common refinement `R`, D1A-3): `x` is on `I_k`, or its faces are not reachable from the external face across edges not in `I_k` (the closure of the bounded components of the complement of `I_k`). | flood fill over `R`-faces, left set = `I_k` ∪ faces not reachable; for `k > 0` the half-edge time rule is the lemma of remark (2) after Def 4.1 |
| 165 | `InRightSet` | def | L2410-2440 | The object `x` of `M̄_{0,∞}` lies in the right set with respect to `ig_k` (Definition 4.1): `x` is on `ig_k`, or not on `I_k` with faces reachable from the external face (the unbounded component of the complement of `I_k`); in particular the edges of `I_k ∖ ig_k` are not in the right set. | right set excludes `I_k ∖ ig_k` |
| 166 | `InfGeodesicMap` | structure | L2380-2430 | An infinite directed geodesic map `(gm^{k,L}_{0,∞}, E^{k,L}_{0,∞})` or `(gm^{k,R}_{0,∞}, E^{k,R}_{0,∞})` (Definition 4.1, `paper.txt:L2380-2430`): the set of darts of its map `M̄^{k,·}`, its marked edge set `T^{k,·}`, its orientation `E^{k,·}`, and the marked infinite directed boundary path `ig_k`; corners are forgotten. | — |
| 167 | `leftInfGeodesicMap` | def | L2410-2440 | The directed left geodesic map `(gm^{k,L}_{0,∞}, E^{k,L}_{0,∞})` cut by the infinite directed geodesic `p = ig_k` (Definition 4.1): `M̄^{k,L}` is `M̄_{0,∞}` restricted to the left set, `T^{k,L}` and `E^{k,L}` are the restrictions of `T_{0,∞}` and `E_{0,∞}` (the tree edges are the red darts). | parametrised by the leftmost infinite geodesic `p` |
| 168 | `rightInfGeodesicMap` | def | L2410-2440 | The directed right geodesic map `(gm^{k,R}_{0,∞}, E^{k,R}_{0,∞})` cut by the infinite directed geodesic `p = ig_k` (Definition 4.1): `M̄^{k,R}` is `M̄_{0,∞}` restricted to the right set, `T^{k,R}` is `ig_k` together with `T_{0,∞}` restricted to the right set, and `E^{k,R}` is `E_{0,∞}` restricted to the right set except that every edge of `ig_k` is singly oriented along `ig_k`. | parametrised by the leftmost infinite geodesic `p`; `ig_k` singly oriented and in `T^R` |
| 169 | `DMapClass` | abbrev | L3013-3030 | The countable discrete type of isomorphism classes of finite directed maps with a marked boundary path used for the finite sub-maps of Proposition 4.4: the number `n` of darts, and for the canonical labelling `0, …, n-1` (breadth-first from the first dart of the marked path) the edge involution, the rotation, the tree indicator, the orientation indicator and the marked path. | countable discrete type (`ℕ × List ℕ × …`) |
| 170 | `canonOrder` | def | L3013-3030 | The canonical discovery order of the darts of a finite connected map from a root dart, alternately following the rotation and the edge involution (invariant under isomorphism). | — |
| 171 | `canonDMap` | def | L3013-3030 | The isomorphism class of a finite connected directed map with a marked boundary path: the canonical relabelling of its darts from the first dart of `path` (of `dom` if `path` is empty). | canonical labelling valid for connected maps |
| 172 | `futureOrigin` | def | L2142-2170 | The vertex `x_0 = u_0`, the origin of the leftmost infinite geodesic `ig_0`. | — |
| 173 | `leftmostInfGeodesic0` | def | L2142-2170 | The leftmost infinite directed geodesic `ig_0` from `x_0` to `∞` (Definition 3.7), chosen among the infinite paths satisfying `IsLeftmostInfGeodesic` (unique almost surely, Corollary 3.8); `none` if there is none (outside the almost sure event). | — |
| 174 | `finiteSubMap` | def | L3013-3030 | The finite directed sub-map of an infinite directed map given by a closed set `S` of darts of `M̄_{0,∞}` (with its marked tree set, orientation and boundary path), as an isomorphism class (`DMapClass`): the darts of `S` are all born before some stage `N`; `α̂` and the rotation restricted to `S` are read at that stage (relative orders of existing darts never change). | — |
| 175 | `leftGeoSub` | def | L3013-3030 | The finite directed sub-map `(gm_s^L, E_s^L)` of the left geodesic map `(gm^L_{0,∞}, E^L_{0,∞})` (proof of Proposition 4.4, `paper.txt:L3013-3030`): find the smallest `k ≥ s` such that `x_{-k}` lies on `ig_0`, and take the intersection of the left geodesic map with the closed region bounded by the arc of the infinite red boundary path from `x_0` to `x_{-k}` and the part of `ig_0` from `x_0` to `x_{-k}` (the region is the set of faces of `R` not reachable from the external face across edges of that curve), as a class of finite directed maps with the marked path. | classical choice of `ig_0`; `none` off the a.s. event; NOT validated |
| 176 | `rightGeoSub` | def | L3013-3030 | The finite directed sub-map `(gm_s^R, E_s^R)` of the right geodesic map `(gm^R_{0,∞}, E^R_{0,∞})` (proof of Proposition 4.4): find the smallest `k ≥ s` such that `y_k` is joined by a green edge of `t_{0,∞}` to some vertex of `ig_0`, let `x` be the vertex of `ig_0` closest to `x_0` joined to `y_k`, and take the intersection of the right geodesic map with the closed region bounded by the arc of the infinite blue boundary path from `x_0` (through `λ_0`) to `y_k`, the green edge from `y_k` to `x` and the part of `ig_0` from `x_0` to `x`. | classical choice of `ig_0`; `none` off the a.s. event; NOT validated |

## 3. Validation (commands and outputs)

All commands from `P`, after `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"` (the harmless
`getpwuid_r` / `could not canonicalize path` warnings are filtered out).

**3.1 The candidate compiles.**
`lake env lean .lake/probes/surface/Carriers.lean` prints nothing: no error, no warning, no `sorry`.
`python3 -I .lake/probes/surface/check_format.py .lake/probes/surface/Carriers.lean` prints

```
declarations: 176 {'inductive': 3, 'def': 152, 'structure': 11, 'abbrev': 3, 'instance': 7} lines: 1334
PROBLEM: freeze regex does not match: inductive Step
PROBLEM: freeze regex does not match: inductive EdgeColor
PROBLEM: freeze regex does not match: inductive MMap
format check: FAIL
```
(the only problems are the three `inductive` declarations of open item 1; every other format and hard-rule
grep passes: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`,
`set_option`, `theorem`, `variable`, no line beginning with `axiom`/`unsafe`).

**3.2 Oracle comparison and D1 batteries.** The test probe is generated and run as

```
.lake/probes/surface/gen.sh        # CarriersTest.lean = Carriers.lean ++ CarriersTests.part.lean
JOBS=26 .lake/probes/surface/run_all.sh \
  S1 S3 S4 S5 S6 S7 S9 S10=<seed> (12 seeds) S2=0-5 S2=6 S2=7:E S2=7:N S2=7:W S2=7:S S8=0-7 S8=8:E S8=8:N S8=8:W S8=8:S \
  D1b=0-6 D1b=7 D1b=8:<XY> (XY = the 16 two-letter prefixes over E,N,W,S) \
  D1c=0-7 D1c=8:E D1c=8:N D1c=8:W D1c=8:S D1d=0-5 D1d=6 D1d=7:E D1d=7:N D1d=7:W D1d=7:S \
  D1e=0-5 D1e=6:E D1e=6:N D1e=6:W D1e=6:S D1f=0-5 D1f=6 D1f=7:E D1f=7:N D1f=7:W D1f=7:S
cat .lake/probes/surface/out_*.txt > all.txt
python3 -I .lake/probes/surface/check_oracle.py all.txt
```
(`BATTERY=<name>` selects a battery inside `CarriersTest.lean`, `SEG` a segment of walks; each Lean process
prints lines tagged `@S1`, … that `check_oracle.py` recomputes with the Python oracles.) Output of the final run:

```
D1: compared 51, disagreements 0
S1: compared 21847, disagreements 0
S10: compared 40, disagreements 0
S2: compared 21847, disagreements 0
S3: compared 72, disagreements 0
S4: compared 4, disagreements 0
S5: compared 21848, disagreements 0
S6: compared 6, disagreements 0
S7: compared 36409, disagreements 0
S8: compared 5, disagreements 0
S9: compared 6, disagreements 0
S7 window rule (python oracle): arrows compared 36409 | corrected-rule failures 0 | printed-rule failures 2672
D1 cutBattery: checked 9109, failures 0
D1 decompDarts: checked 21845, failures 0
D1 decompOK: checked 21845, failures 0
D1 f3rt: checked 87381, failures 0
D1 isMullinLit: checked 21845, failures 0
D1 lemma23: checked 87381, failures 0
D1 windowFails (corrected-rule failures, printed-rule failures) = (0, 2672)  [carriers.md Appendix B: (0, 2672)]
TOTAL disagreements: 0
```

What each battery compares (zero disagreements everywhere):

| tag | Lean side (carrier definitions) | oracle | range |
|---|---|---|---|
| S1 | counts of red vertices, tree edges, black edges, half edges; `u_0..u_n`; `|ba|`; the four boundary pieces `∂_L, ∂^L` (as (tail, head) darts), `∂_R, ∂^R` (half-edge tails); `V(m)`, `V̄(m)`; `size`; contour length; `f₃ ∘ f₂ ∘ f₁ = id`; BFS SDP from `u_0` in the quiver of `orientation`; the orientation as sorted (tail, head, time pair) quadruples | `mullin.py` (`mullin_procedure`, `f2`, `contour`, `f3`, `orientation`, `time_pairs`, `sdp`) | all 21 845 walks of length ≤ 7 and the Figure 6 and Figure 9-middle walks |
| S2 | `sdp(x¹, x²)`, leftmost geodesic (greedy `leftmostGeodesicWith`) and literal boundary arc (`leftmostBoundaryArcWith`) as arrows with time pairs; `leftGeodesicMap`/`rightGeodesicMap` encoding walks and sizes (cut maps) | `geodesic.py` (`leftmost_greedy`, `leftmost_boundary`, `geodesic_maps`, `f3`, `size`) | same 21 847 walks |
| S3 | `#{w : IsA ℓ r w, |w| = n}` | `geodesic.walks_ending_at` | (ℓ,r) ∈ 8 pairs, n ≤ 8 (72 counts) |
| S4 | `τ_k`, `η_k`, `x_{-k}`, `x_k` (`k ≥ 1`), `y_k` (creation steps), critical edges (finite twin of `IsCriticalEdge`) and `IsSimultaneousRunningMin` (carrier definition) for times ≤ 120, `walkAt = walkPos` | `busemann.Prefix` (`tau`, `eta`, `x`, `cut_times`) | 4 walks of 2000 steps from an LCG with seeds 11, 22, 33, 44 (the LCG is replicated in Python) |
| S5 | edge multiset of the discrete mated map from `dualEdge` (the arrows of `instQuiverMatedVertex`) on windows `(0,n)`, `(1,n)`, `(1,n-1)`, `(2,n)` | `mated.mated_edges` (7.6, with multiplicities), `mated_edges_bruteforce`, `dual_edges_of_triangulation` | 21 845 walks ≤ 7 and 3 walks of 40 steps |
| S6 | `ArcDiagram n` (the subtype predicate of the carrier) for `n ≤ 3`: counts and a polynomial hash of all diagrams; the edge multiset of the induced open meandric system (7.7) (twin of `IsMeandricArc`) on two windows | `mated.all_matchings`, `mated.ims_edges` | n = 1,2,3 (1, 2, 5 diagrams = Catalan); 3 pairs of ±1 walks of length 20 |
| S7 | `windowArrows` (time pairs of `E_{c,d}` in absolute labels) | `mullin.py` on the shifted walk; the corrected rule (red `c ≤ a`, black `c < a`) and the printed rule (`c ≤ a` for both) tested against `E_{0,d}` | all walks ≤ 6, all `c ≤ d` (36 409 cases): corrected rule 0 failures, printed rule 2 672 failures (as D1A-6) |
| S8 | the left/right object sets computed with the common refinement `R` (finite-stage twin of `futureRFace`, `RInPath`, `RReach`, `InLeftSet`, `InRightSet`) equal the dart sets of the cut maps `leftGeodesicMap`, `rightGeodesicMap` | the (oracle-validated) cut maps of S2 | 7 698 walks of `A_{ℓ,r}` (1 ≤ ℓ ≤ 3, r ≤ 3, n ≤ 8) |
| S9 | `nextFrom 0 = startM` at every stage; the dart `σ̂ α̂ a` (start dart of `IsInfStartDart` for `k < 0`) is stable once the vertex is no longer active (the first reading of `IsInfStartDart` through `λ_{τ_j}` for `k < 0` failed this test and was replaced) | internal consistency | 6 LCG walks of 150 steps |
| S10 | leftmost geodesic from `x_k` to `u_T` in `m_{0,T}` (`k = -2..2`, `T` a simultaneous running minimum time `≥ max(τ_2, η_2)`) by the greedy rule from the start corner of `IsInfStartDart` (`k < 0`: `σ̂ α̂` of the boundary arrow; `k ≥ 0`: first `M̄`-dart after `λ_{n_k}`), as a list of vertex creation steps | `busemann.leftmost_geodesic` (start at any external corner of `x_k`; it asserts the choice is irrelevant) | 12 LCG walks of 90 steps (seeds 11, 22, 33, 44, 55, 66, 77, 88, 99, 111, 122, 133); 8 pairs (walk, `T`) exist (seeds 11, 22, 33, 55), 40 comparisons |
| D1 | carriers.md Appendix B re-run on the final code: `f₃∘f₂∘f₁ = id` and Lemma 2.3 (n ≤ 8, 87 381 walks), `IsMullin` of all literal maps (n ≤ 7), window failures (corrected 0 / printed 2 672), decomposition at a time `a` (`decompOK`, `decompDarts`: n ≤ 7, all `a`), cut maps of all 9 109 walks of `A_{ℓ,r}` (1 ≤ ℓ ≤ 4, r ≤ 4, n ≤ 8): size additivity, `|f₃| = size`, `m ≅ f₂f₁f₃ m` (executable `isoCheckB`), `IsMullin` of `m^L`, `m^R`, `sdp = |P|` | exact counts of Appendix B (9 109 cut maps, 0 failures; 2 672 printed-rule failures) | as listed |

Not compared with an oracle (no independent object exists, or not executable): `IsIso`/`MMap.Iso`,
`boltzC`/`boltzmannLaw` (measure-theoretic; only the support `IsA` is tested), all `Quiver`-level `sdp`
values (the interpreter cannot run `sdp`; BFS stands in), `IsLeftmostInfGeodesic`, `leftInfGeodesicMap`,
`rightInfGeodesicMap`, `leftGeoSub`, `rightGeoSub`, `canonDMap`, `finiteSubMap` (compiled only).

## 4. Departures from the literal text, junk defaults, and open items

Numbering used in the table above ("open item n").

1. **Freeze-tool format (needs an orchestrator decision).** `tools/freeze_from_probe.py` recognises a
   declaration by `^(def|theorem|structure|abbrev|instance) (\S+)`. The candidate has three `inductive`
   declarations (`Step`, `EdgeColor`, `MMap`) that this regex does not match (the tool would report them as
   "not found in the probe"). Proposed one-line fix in the tool: add `inductive` to the alternation (and
   `class` if wanted). Everything else follows the format (one `namespace DirectedUST`, one blank line
   between paragraphs, none inside, docstring on every declaration, no `variable`, no `theorem`, no
   `sorry`/`axiom`/`unsafe`/`opaque`/`set_option`); `check_format.py` (in the probe directory) checks this.
2. **Junk defaults.** The triangulation is an append-only list structure, so lookups `edges[d/2]!`,
   `tris[j-1]!`, `vred[v]!`, `getD`, `cycNext`, the fuel of `nextFromAux`, `sigInv`/`sigOn` (identity
   outside the domain), `timePair` (`(0,0)` on a half edge) and the fall-backs of `MullinVertex.u`
   (vertex `0`), `geodesicCutMaps` (`(point, m)` for an ill-formed `P`) can return a value on indices that
   never occur for `ofWalk xs` or for a directed geodesic `P`. This is not "invented behaviour on the source
   carrier" (every one is unreachable by a `build_wf`-type lemma), but it is the weakest point of the
   "whole carrier" requirement; a `WF`-indexed version would need subtype-valued lookups throughout and was
   judged too heavy for a frozen statement surface. The auditor should decide.
3. **Bounded loops instead of recursion.** `MData.contour`, `baSeg`, `restSeg`, `orbit`, `treeReach`,
   `floodFaces`, `firstIn` iterate at most `dom.length` (resp. `mdarts.length + 2`) times. They agree with
   the paper's loops exactly on Mullin data (the contour stops after `size` steps: tested n ≤ 8 through
   `f3rt`); on junk data they truncate.
4. **`IsMullin` is stronger than the printed Def 2.5 in three ways, all intended:** `ba` is a simple path
   (AUTO-3/E3); every half edge lies on the boundary segment from `C²` to `C¹`; `T` consists of full edges.
   Satisfiability (non-vacuity) is tested: it holds for all literal maps with n ≤ 7 and for both cut maps of
   every walk of `A_{ℓ,r}` with 1 ≤ ℓ ≤ 4, r ≤ 4, n ≤ 8 (battery `D1`).
5. **Greedy leftmost geodesic is the definition**, the literal boundary arc is `leftmostBoundaryArcWith`
   (S2-Q1); `leftmostGeodesicWith`, `leftmostBoundaryArcWith` and the geodesic arrows are parametrised by a
   distance function `Option ℕ`. The frozen instantiation `leftmostGeodesic` uses
   `DirectedDistances.sdp`; the tests instantiate BFS, because the Lean interpreter has no code for `sdp`
   (`ℕ∞`, `instLinearOrderENat`) nor for `Finset.sum` (`Multiset.map`), which is also why `walkAt` is
   defined through `walkPos`. The statement `MullinVertex.dist = BFS` is a graph-theoretic lemma, not
   tested; all other code is exactly the tested code.
6. **Cut maps are defined for any arrow list `P`** (Def 2.15 allows any directed geodesic); for an invalid
   `P` the result is junk. The left/right maps carry the D1A-2 marks (`v̄ = x²`, `ē = ∅`).
7. **Infinite objects (Defs 3.7, 4.1, Prop 4.4 sub-maps) are not executable** (they use `Nat.find`,
   `Classical`, eventual relations and reachability in the refinement `R`). What was validated: the finite
   prefix analogues of `x_k`, `y_k`, `τ_k`, `η_k`, `IsSimultaneousRunningMin`, critical edges (battery S4,
   2000-step walks, 4 seeds); the time pairs and window rule of `windowArrows` (S7); the `R`-based left/right
   classification on finite stages against the cut maps (S8, 7 698 maps; the test twin `rFaceS`, `reachS`
   mirrors `futureRFace`, `RInPath`, `RReach`, so it checks the design, not Lean's elaboration of the
   infinite versions); and the start corners of `IsInfStartDart` (stabilisation, S9; greedy leftmost
   geodesic from `x_k` to `u_T` in `m_{0,T}` against `busemann.leftmost_geodesic`, S10, 40 comparisons,
   `k = -2..2`). **Not validated at all:** the eventual-relation reading `IsLeftmostInfGeodesic` itself
   (only its finite shadow in S10), `leftInfGeodesicMap`/`rightInfGeodesicMap` for `k > 0` (the
   half-edge time rule of remark (2) after Def 4.1 is a lemma to be proved; `fanContig` of carriers.md was
   not re-run), `leftGeoSub`/`rightGeoSub` and `canonDMap`/`finiteSubMap` (isomorphism-invariance and
   injectivity on connected maps are lemmas to be proved). Treat these as the highest audit risk. The S10
   instances are few (only 8 pairs (walk, `T`) in 12 short walks, because simultaneous running minimum
   times are rare; the test is slow because the interpreter recomputes the orientation).
8. **`x_k` for `k > 0`** is `u_{η_k}`; the paper also describes `x_k` as the vertex of the `k`-th half edge
   enumerated away from `λ_0`; equality is a lemma (not tested separately).
9. **Quivers.** The Mullin-map quiver has one arrow per oriented dart (a doubly oriented edge gives two
   arrows); the mated map and the meandric systems are multigraphs (D1A-10); `ArcDiagram n` is on
   `Fin (2n)` (shifted by one from `{1..2n}`). `MeasurableSpace (List Step) := ⊤` is declared here for the
   Boltzmann law; the `Step` measurable/finite instances belong to the probability packet (part 2).
10. **Names.** All names are in `DirectedUST`; DLQG1 uses `DirectedDistances.*`, Mathlib has no
    `DirectedUST`; `grep -rn "DirectedUST" .lake/packages` finds nothing (hard rule 12).
11. **Source errata used:** E1/D1A-1 (Boltzmann law defined directly), AUTO-3 (simple `ba`), AUTO-4
    (corrected window rule, reproduced: 0 failures vs 2672 for the printed rule in the S7 data), D1A-2
    (cut maps), D1A-3 (refinement), D1A-5 (Def 3.7 wording), D1A-7 (`vidx`, `Option`, `point`), D1A-10.
12. **Tested bytes.** `Carriers.lean` has md5 `ff95d5e5b2440743347fd4562ee778af`; `CarriersTest.lean` = `Carriers.lean` ++
    `CarriersTests.part.lean` (checked: byte equality). The batteries S1-S9 and D1 were run with the same
    `Carriers.lean`; the test section was edited only in the S10 battery after those runs (reduced walk
    length, seed selection by `SEG`), and S10 was re-run on the final file. During the work the interpreter
    limits (`Multiset.map`, `instLinearOrderENat` have no IR) forced `walkAt` to be defined through `walkPos`
    and the geodesic distance function to be `Option ℕ`-valued; both are the carrier code as frozen.
