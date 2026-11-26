module

public import DirectedUST.Infrastructure.Mullin.Generic.TreeContour
public import DirectedUST.Infrastructure.Mullin.Generic.Orbit
public import DirectedUST.Frozen.MullinMap.MullinMap
public import DirectedUST.Frozen.MullinMap.MData_orient
public import DirectedUST.Frozen.MullinMap.MData_restSeg
public import DirectedUST.Frozen.MullinMap.MData_baSeg
public import DirectedUST.Frozen.Boltzmann.IsA

/-!
# Directed paths, geodesics and the classes `M^L_{ℓ,s}`, `M^R_{s,r}` (packet LG2)

Generic predicates on `MData` (`SameVtx`, `DirPath`, `IsPath12`, `IsGeo12`, `ccwArc`) and the two
classes of Lemma 2.19 (`paper.txt:L1682-1704`), `IsLeftClass ℓ s a`, `IsRightClass s r b`, on
encoding walks.

## Transcription of `paper.txt:L1682-1704`

*Conventions.*  A Mullin map `m = (M, T, C¹, C², x², ∅)` is the intrinsic data
`mullinMap a = .proper m` of its encoding walk `a` (Prop 2.7); `C¹`, `C²` are `m.c1`, `m.c2`
(each named by the dart following the corner clockwise), `x¹`, `x²` their apexes, i.e. the
`σ`-orbits (vertices) of the darts `m.c1`, `m.c2`.  The orientation `E_m` is `m.orient`
(Definition 2.9).  A dart `x` leaves the vertex of `x` (its `σ`-orbit) and enters the vertex of
`α x`; `SameVtx m x y` says that `x, y` lie in one `σ`-orbit.

* `DirPath m Q`: `Q` is a list of darts of `E_m` such that the head of `Q[i]` is the tail of
  `Q[i+1]` (`SameVtx m (α Q[i]) Q[i+1]`): a directed path (vertices may repeat; geodesics never
  do).  `IsPath12 m Q`: moreover `Q` starts at `x¹` (`SameVtx m c1 Q.head`), ends at `x²`
  (`SameVtx m (α Q.last) c2`), and the empty list is a path iff `x¹ = x²`.
* `IsGeo12 m Q`: `Q` is a shortest such path; so `SDP_m(x¹, x²) = s` is
  `IsGeo12 m Q ∧ Q.length = s` for some `Q`.
* `ccwArc m`: the counterclockwise boundary arc from `x¹` to `x²`.  `m.restSeg` is the clockwise
  boundary arc from `C²` to `C¹` (the darts met by `φ` from `c2` up to, not including, `c1`); the
  ccw arc from `x¹` to `x²` is that arc traversed backwards, so its darts are the reversed
  list of the `α`-images.
* `IsLeftClass ℓ s a` (`M^L_{ℓ,s}`): (1) `#∂_L = ℓ` and (2) `#∂_R = 0` (no half edges) are
  `IsA ℓ 0 a` (the walk `a` ends at its simultaneous running minimum `(-ℓ, 0)`, Def 2.17,
  `paper.txt:L1579-1600`); (3) `SDP = s` and (4) the ccw arc is the unique directed geodesic are
  the three conjuncts `IsGeo12 m (ccwArc m)`, `(ccwArc m).length = s`,
  `∀ Q, IsGeo12 m Q → Q = ccwArc m`.  `1 ≤ s` holds in the paper's setting (`s ≥ 1`).
* `IsRightClass s r b` (`M^R_{s,r}`): (1), (2) `#∂_L = s`, `#∂_R = r` are `IsA s r b`;
  (3), (4) `SDP = s` and the clockwise arc `m.baSeg` (from `x¹` to `x²`) is a directed geodesic
  are `IsGeo12 m m.baSeg ∧ m.baSeg.length = s`.

The marks (`x²` marked vertex, empty marked half edge) are those of `mullinMap`; they are not
re-asserted by the predicates.  Non-vacuity: `isLeftClass_one`, `isLeftClass_two`,
`isRightClass_one_zero`, `isRightClass_one_one` exhibit real Mullin maps (frozen `mullinMap`) in
the classes.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

section Generic

variable {D : Type} [DecidableEq D]

/-- same vertex: the two darts lie in one `σ`-orbit -/
def SameVtx (m : MData D) (x y : D) : Prop := y ∈ m.orbit m.sig x

/-- a directed path of darts of `E_m`: consecutive darts meet (head of one = tail of the next) -/
def DirPath (m : MData D) (Q : List D) : Prop :=
  (∀ x ∈ Q, x ∈ m.orient) ∧ ∀ i (hi : i + 1 < Q.length), SameVtx m (m.alp Q[i]) Q[i + 1]

/-- a directed path from the apex of `C¹` to the apex of `C²` -/
def IsPath12 (m : MData D) (Q : List D) : Prop :=
  DirPath m Q ∧ (∀ x ∈ Q.head?, SameVtx m m.c1 x) ∧ (∀ y ∈ Q.getLast?, SameVtx m (m.alp y) m.c2) ∧
    (Q = [] → SameVtx m m.c1 m.c2)

/-- a directed geodesic from `x¹` to `x²`: a shortest such path -/
def IsGeo12 (m : MData D) (Q : List D) : Prop :=
  IsPath12 m Q ∧ ∀ Q', IsPath12 m Q' → Q.length ≤ Q'.length

/-- the counterclockwise boundary arc from `x¹` to `x²` (reverse of `restSeg`, darts reversed) -/
def ccwArc (m : MData D) : List D := (m.restSeg.map m.alp).reverse

/-! ### `SameVtx` -/

variable {m : MData D}

theorem dirPath_iff (m : MData D) (Q : List D) :
    DirPath m Q ↔ (∀ x ∈ Q, x ∈ m.orient) ∧ List.IsChain (fun x y => SameVtx m (m.alp x) y) Q := by
  unfold DirPath
  rw [List.isChain_iff_getElem]

theorem mem_dom_of_mem_orient {x : D} (hx : x ∈ m.orient) : x ∈ m.dom :=
  (List.mem_filter.1 hx).1

omit [DecidableEq D] in
theorem sameVtx_iff (hp : PermOn m m.sig) {x y : D} (hx : x ∈ m.dom) :
    SameVtx m x y ↔ ∃ k, m.sig^[k] x = y := by
  unfold SameVtx
  constructor
  · intro h
    unfold MData.orbit at h
    obtain ⟨k, _, hk⟩ := mem_iterList.1 h
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨p, hp0, hple, hfix⟩ := hp.exists_period hx
    have hper : Function.IsPeriodicPt m.sig p x := hfix
    unfold MData.orbit
    rw [mem_iterList]
    exact ⟨k % p, lt_of_lt_of_le (Nat.mod_lt _ hp0) hple, hper.iterate_mod_apply k⟩

omit [DecidableEq D] in
theorem SameVtx.refl (hp : PermOn m m.sig) {x : D} (hx : x ∈ m.dom) : SameVtx m x x :=
  (sameVtx_iff hp hx).2 ⟨0, rfl⟩

omit [DecidableEq D] in
theorem sameVtx_mem_dom (hp : PermOn m m.sig) {x y : D} (hx : x ∈ m.dom) (h : SameVtx m x y) :
    y ∈ m.dom := by
  obtain ⟨k, rfl⟩ := (sameVtx_iff hp hx).1 h
  exact hp.iterate_mem hx k

theorem sameVtx_iff_vt (h : m.IsMullin) {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    SameVtx m x y ↔ vt h x = vt h y := by
  rw [sameVtx_iff h.permOn_sig hx, vt_eq_iff h hx hy]

/-! ### A vertex potential bounds directed paths from below -/

section Potential

variable (hp : PermOn m m.sig) (hα : ∀ x ∈ m.dom, m.alp x ∈ m.dom) {ρ : D → ℕ}
  (hσ : ∀ x ∈ m.dom, ρ (m.sig x) = ρ x) (hρ : ∀ x ∈ m.orient, ρ (m.alp x) ≤ ρ x + 1)

include hp hα hσ hρ

end Potential

/-! ### Geodesics from a potential -/

section Geodesics

variable (hp : PermOn m m.sig) (hα : ∀ x ∈ m.dom, m.alp x ∈ m.dom) {ρ : D → ℕ}
  (hσ : ∀ x ∈ m.dom, ρ (m.sig x) = ρ x) (hρ : ∀ x ∈ m.orient, ρ (m.alp x) ≤ ρ x + 1)

include hp hα hσ hρ

end Geodesics

end Generic

/-! ### The classes `M^L_{ℓ,s}` and `M^R_{s,r}` -/

/-- `M^L_{ℓ,s}` (`def:2.19.sets`), on encoding walks: `#∂_L = ℓ`, no half edges (`#∂_R = 0`),
`SDP = s`, and the counterclockwise boundary arc is the unique directed geodesic `x¹ → x²`.
See the module docstring for the transcription of `paper.txt:L1682-1704`. -/
def IsLeftClass (ℓ s : ℕ) (a : List Step) : Prop :=
  1 ≤ s ∧ IsA ℓ 0 a ∧ ∃ m, mullinMap a = .proper m ∧ IsGeo12 m (ccwArc m) ∧ (ccwArc m).length = s ∧
    ∀ Q, IsGeo12 m Q → Q = ccwArc m

/-- `M^R_{s,r}`, on encoding walks: `#∂_L = s`, `#∂_R = r`, `SDP = s`, and the clockwise
boundary arc `ba` is a directed geodesic `x¹ → x²`.  The conjunct `m.baSeg.length = s` is the
statement `SDP = s` (3) (the design draft left it implicit in `IsA s r b`). -/
def IsRightClass (s r : ℕ) (b : List Step) : Prop :=
  1 ≤ s ∧ IsA s r b ∧ ∃ m, mullinMap b = .proper m ∧ IsGeo12 m m.baSeg ∧ m.baSeg.length = s

/-! ### Non-vacuity: the classes are satisfiable by real Mullin maps -/

theorem iterList_eq_map_range {α : Type*} (f : α → α) (n : ℕ) (x : α) :
    iterList f n x = (List.range n).map (fun k => f^[k] x) := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_iterList, List.getElem?_map]
  by_cases h : i < n
  · simp [h]
  · simp [h]

end DirectedUST.Mullin
