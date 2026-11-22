# AU-LG2: audit of the class predicates of `Geodesic/Classes.lean` against Lemma 2.19

Auditor: fresh Sonnet. Target: `DirectedUST/Infrastructure/Mullin/Geodesic/Classes.lean` (and the restriction layer `Restrict.lean`).
Source: `paper.txt:L1682-1704` (`M^L_{ℓ,s}`, `M^R_{s,r}`), Defs 2.9, 2.14, 2.15, 2.17. Nothing edited except this report; probes deleted.

## Verdicts

| predicate | verdict |
|---|---|
| `SameVtx` | FAITHFUL |
| `DirPath` | FAITHFUL |
| `IsPath12` | FAITHFUL |
| `IsGeo12` | FAITHFUL (agrees with the frozen `MullinVertex.dist` / DLQG1 `sdp`, evaluated on all 5 460 walks of length 1-6) |
| `ccwArc` | FAITHFUL |
| `IsLeftClass` | FAITHFUL |
| `IsRightClass` | FAITHFUL (the conjunct `m.baSeg.length = s` is not excess, see 1.4) |
| `Restrict.lean` (`firstOn/sigOn/sigInvOn/restrict`) | FAITHFUL to the frozen `firstIn/sigOn/sigInvOn` (bridge lemmas `*_toData` are proved, no sorry); not a class predicate, only reviewed for agreement with the frozen definitions |

No FAIL, no recommended correction. Remarks (non-blocking) at the end.

## 1. Clause-by-clause reconstruction

Paper (L1682-1704), with `m = (M, T, C¹, C², x², ∅)` a Mullin map and `E_m` its orientation (Def 2.9):

* `M^L_{ℓ,s}`: (1) `#∂_L = ℓ`; (2) `#∂_R = 0` (no half edges); (3) `SDP_m(x¹,x²) = s`; (4) the counterclockwise boundary arc from `x¹` to `x²` is the unique directed geodesic `x¹ → x²`.
* `M^R_{s,r}`: (1) `#∂_L = s`; (2) `#∂_R = r`; (3) `SDP = s`; (4) the clockwise boundary arc from `x¹` to `x²` is *a* directed geodesic.

Lean side.

1.1 Carriers. A Mullin map is identified with its encoding walk (Prop 2.7: `mullinMap` is the bijection walks <-> Mullin maps of the relevant class); `mullinMap a = .proper m` is used, so the point map (empty walk) is excluded, consistent with `s ≥ 1` (the paper treats `|P| = 0` separately). Marks: for every `a ∈ A_{ℓ,r}` the Python oracle gives `v̄ = x²` and `ē = ∅` (3 436 walks of length 1-7, 0 exceptions; `tools/ref/mullin.py` implements Defs 2.4-2.6 independently), so the marks of the class are those of `mullinMap` and need not be re-asserted.

1.2 Boundary counts. `IsA ℓ 0 a` encodes (1) and (2) for `M^L` (final position `(-ℓ,0)`, never below: pll = ℓ, plr = 0, pul = pur = 0, the Def 2.17 / Lemma 4.5 description of `A_{ℓ,r}`); `IsA s r b` encodes (1), (2) for `M^R`. This is the frozen predicate already used by the Boltzmann law, so it matches the other side of the bijection Φ.

1.3 `ccwArc m = (m.restSeg.map m.alp).reverse`. `restSeg` is the clockwise arc `C² → C¹` (darts `c2, φ c2, …` up to but not including `c1`; the external face on the left of each dart); reversing the list and applying `α` gives the counterclockwise arc `x¹ → x²`, a list of darts that start at `x¹` and end at `x²`. Checked against the independent Python construction `reversed([d ^ 1 for d in cw_walk(C2, C1)])` (see 4).
Uniqueness clause: `∀ Q, IsGeo12 m Q → Q = ccwArc m` is equality of dart lists, which is "the unique directed geodesic" (a geodesic is determined by its dart list; its `x¹→x²` endpoints are built into `IsPath12`). `IsGeo12 m (ccwArc m)` together with `(ccwArc m).length = s` is (3) + the geodesic half of (4). `1 ≤ s` reflects the paper's setting `ℓ ≥ s ≥ 1` (for `s = 0` the left map is the point map, treated separately in the paper); `ℓ ≥ s` is not asserted but is implied (|ccw arc| = SDP ≤ |ba| = ℓ).

1.4 `IsRightClass`: `IsGeo12 m m.baSeg` is clause (4) (`baSeg` is the clockwise arc `x¹ → x²`, `ba` of Def 2.4; `IsPath12` forces its darts to lie in `E_m`, which Def 2.9 guarantees for `ba`) and `m.baSeg.length = s` is exactly clause (3) once `ba` is a geodesic (SDP = |ba|). It is not implied by `IsA s r b` by definition (it is implied by it empirically, see below, but proving it is the job of whoever uses it), and it is not an excess hypothesis: it is the literal statement `SDP = s`. In the evaluation, no walk with `s ≥ 1` has `ba` geodesic with `|ba| ≠ s` (the only `r(...; balen=...)` outputs on both sides have `balen = 0`, i.e. `s = 0`, excluded by `1 ≤ s`). So the conjunct is faithful and harmless.

1.5 Quantifier scope. `IsGeo12 m Q := IsPath12 m Q ∧ ∀ Q', IsPath12 m Q' → Q.length ≤ Q'.length`: a shortest `x¹ → x²` directed path among all lists of darts (paths may repeat vertices; a shortest one never does). The empty list is a path iff `x¹ = x²` (`SameVtx c1 c2`). `DirPath` requires every dart in `m.orient` and head(Q[i]) = tail(Q[i+1]) as `SameVtx (alp Q[i]) Q[i+1]`: "tail of `x`" is the `σ`-orbit of `x`, "head" the orbit of `α x`. Correct for Prop 2.7 maps (half edges are not in `orient`).

## 2. Agreement with the frozen notion of distance

The frozen quiver `instQuiverMullinVertex xs` has arrows `{x // x ∈ orientation xs ∧ tailM x = a ∧ headM x = b}` on `MullinVertex xs`; `orientation xs = (ofWalk xs).toData.orient = (mullinMap xs).orient`; `headM x = tailM (alp x)`; `DirectedDistances.sdp` is the quiver shortest path length (`⊤` if none); `MullinVertex.dist` is `sdp` as `Option ℕ`; `x¹ = u_0`, `x² = u_n`.
Precise argument: a directed path in the quiver from `u_0` to `u_n` is a list of arrows `d_1..d_k ∈ orientation xs` with `tailM (alp d_i) = tailM d_{i+1}`, `tailM c1 = u_0`, `tailM (alp d_k) = tailM c2 = u_n`; `IsPath12` is this with `tailM x = tailM y` replaced by `SameVtx` (σ-orbit equality). The two agree iff `tailM x = tailM y ↔ y ∈ orbit σ x` on `dom`. For `m.IsMullin`, `vt_eq_iff`/`sameVtx_iff_vt` give the generic version; for the frozen `tailM` I verified it by evaluation.
Transient Lean check (`#eval`, kernel-free, all 5 460 walks of length 1-6 over `{e1,e2,n1,n2}`; probe `.lake/probes/AU-LG2/Q.lean`, deleted):
* for every pair of darts `x,y ∈ dom`: `(tailM x == tailM y) == (y ∈ orbit σ x)`;
* `toData.alp = ofWalk.alp`; `headM x = tailM (alp x)`; `toData.orient = orientation w`;
* `tailM c1 = (MullinVertex.u w 0).val`, `tailM c2 = (MullinVertex.u w n).val`;
* BFS distance `u_0 → u_n` in the arrow list `orientation w` using `tailM/headM` equals the iterative-deepening shortest `IsPath12` length (`IsGeo12` length, Bool mirror using `SameVtx` only).
Output: `checked 5460 walks, bad 0, reachable 5460`.
Limit: `DirectedDistances.sdp` itself is noncomputable, so the Lean `sdp` was not evaluated; the BFS mirrors the quiver arrows exactly, and the identification of `sdp` with quiver BFS distance is the DLQG1 API (`IsShortest`), which is the bridge A0/LG6 will prove.

## 3. Non-vacuity

`isLeftClass_one : IsLeftClass 1 1 [n1]`, `isLeftClass_two : IsLeftClass 2 2 [n1,n1]`, `isRightClass_one_zero : IsRightClass 1 0 [n1]`, `isRightClass_one_one : IsRightClass 1 1 [n1,n2]` are all instances with `a` a concrete walk, `m := (MullinTriangulation.ofWalk a).toData = mullinMap a` (by `rfl`), `IsA` proved from `walkPos`, and the explicit dart lists for `orient`, `ccwArc`, `baSeg` computed by `decide +kernel`; the potential-criterion lemmas are applied with explicit vertex potentials. Not vacuous: the evaluation (4) independently returns `W: L(1,1) R(1,0)`, `WW: L(2,2) R(2,0)`, `WS: R(1,1)`, and `[n1,n2] = WS` with `R(1,1)`. `#print axioms` for all four and for `isLeftClass_of_potential`: `[propext, Classical.choice, Quot.sound]`. No sorry/native_decide in `Classes.lean` or `Restrict.lean`.

## 4. Evaluation against the paper's classes

Lean (probe `P.lean`): for every walk of length 1-6 (5 460), Bool mirrors of `IsA`, `SameVtx`, `IsPath12` (literal transcription), `ccwArc`, `baSeg`, and an exhaustive iterative-deepening enumeration of all `x¹ → x²` dart lists in `m.orient` (all lists of length ≤ |orient|; a shortest path cannot repeat a dart), giving `(min length, all geodesics)`. `IsLeftClass ℓ s a` is decided as: `IsA ℓ 0 a`, `1 ≤ |ccwArc|`, `ccwArc` is a path, `|ccwArc| = min length`, `geodesics = [ccwArc]`. `IsRightClass`: `IsA s r b`, `s ≥ 1`, `baSeg` a path of min length with `|baSeg| = s`.
Python (independent: `tools/ref/mullin.py` + `geodesic.py` helpers `geodesic_darts`, `count_geodesics`, `is_directed_path`; ccw arc computed as `[d^1 for d in reversed(m.cw_walk(C2, C1))]`, not through any Lean-derived object): `M^L_{ℓ,s}` iff walk in `A_{ℓ,0}`, ccw arc nonempty directed path `x¹→x²` in `E_m` of length `SDP`, and `count_geodesics = 1`; `M^R_{s,r}` iff walk in `A_{s,r}`, `ba = m.arc` directed path of length `SDP = s ≥ 1`.
Result: both sides list exactly **713** walks that are in some class (24 in `M^L`, 695 in `M^R`), with identical class labels `(ℓ,s)` / `(s,r)` for every walk: `True` (set equality of the per-walk records, 0 differences). Strength of the test: 149 walks in `A_{ℓ,0}` fail only (3)/(4) (e.g. 29 walks have a ccw arc that is a geodesic but not the unique one, so the "unique" clause is exercised; others have the ccw arc a path longer than SDP), and both oracles agree on all of them.
Limitation: lengths ≤ 6 only; `M^L` has just 24 members at that size (no `0 < s < ℓ` case among them is guaranteed); the larger-size evidence for the cut maps lives in the D7 harness (AUTO-22) and in packet LG16.

## Remarks (non-blocking)

1. The module docstring says the class is on "encoding walks" while the paper's classes are sets of maps; this identification is exactly Prop 2.7 + `A_{ℓ,r}` = walks of Boltzmann maps (Def 2.17); the Python oracle's docstring states the same equivalence and the check above is consistent with it. No change needed.
2. `IsLeftClass`/`IsRightClass` do not assert `ℓ ≥ s`; it is a consequence, not a premise. No change needed.
3. `Restrict.lean` was reviewed only for agreement with the frozen `firstIn/sigOn/sigInvOn`: the generic `firstOn` uses `m.dom.length + 2` iterations versus the frozen `mdarts.length + 2`; for `t.toData` these coincide (bridge theorem `firstOn_toData` is proved by `List.find?_congr`; I did not re-derive `dom = mdarts`). The orbits of a permutation of `dom` have length ≤ |dom|, so the bound is sufficient. Not part of the class semantics.
4. The end-to-end statement "cut maps of a walk lie in the classes" (`cut_mem_classes`, LG16) cannot be evaluated by Lean because `MullinVertex.dist`/`leftmostGeodesic` are noncomputable; it was evaluated in Python by the D7 harness (AUTO-22) and is out of scope here.
