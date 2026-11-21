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

omit [DecidableEq D] in
/-- a function constant on `σ`-orbits (vertices) takes equal values at `SameVtx` darts -/
theorem pot_sameVtx (hp : PermOn m m.sig) {ρ : D → ℕ} (hσ : ∀ x ∈ m.dom, ρ (m.sig x) = ρ x)
    {x y : D} (hx : x ∈ m.dom) (h : SameVtx m x y) : ρ y = ρ x := by
  obtain ⟨k, hk⟩ := (sameVtx_iff hp hx).1 h
  rw [← hk]
  clear hk h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', hσ _ (hp.iterate_mem hx k), ih]

/-! ### A vertex potential bounds directed paths from below -/

section Potential

variable (hp : PermOn m m.sig) (hα : ∀ x ∈ m.dom, m.alp x ∈ m.dom) {ρ : D → ℕ}
  (hσ : ∀ x ∈ m.dom, ρ (m.sig x) = ρ x) (hρ : ∀ x ∈ m.orient, ρ (m.alp x) ≤ ρ x + 1)

include hp hα hσ hρ

theorem chain_pot : ∀ (Q : List D) (x : D), (∀ y ∈ x :: Q, y ∈ m.orient) →
    List.IsChain (fun a b => SameVtx m (m.alp a) b) (x :: Q) →
    ∀ y ∈ (x :: Q).getLast?, ρ (m.alp y) ≤ ρ x + Q.length + 1 := by
  intro Q
  induction Q with
  | nil =>
    intro x hx _ y hy
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hy
    subst hy
    simpa using hρ x (hx x (by simp))
  | cons z Q ih =>
    intro x hx hch y hy
    rw [List.isChain_cons_cons] at hch
    have hxo : x ∈ m.orient := hx x (by simp)
    have hz : ρ z = ρ (m.alp x) :=
      pot_sameVtx hp hσ (hα x (mem_dom_of_mem_orient hxo)) hch.1
    have := ih z (fun w hw => hx w (List.mem_cons_of_mem _ hw)) hch.2 y
      (by simpa [List.getLast?_cons_cons] using hy)
    have h1 := hρ x hxo
    simp only [List.length_cons] at this ⊢
    omega

theorem chain_level : ∀ (Q : List D) (x : D), (∀ y ∈ x :: Q, y ∈ m.orient) →
    List.IsChain (fun a b => SameVtx m (m.alp a) b) (x :: Q) →
    ∀ y ∈ (x :: Q).getLast?, ρ (m.alp y) = ρ x + Q.length + 1 →
    ∀ i (hi : i < Q.length + 1), ρ (x :: Q)[i] = ρ x + i := by
  intro Q
  induction Q with
  | nil =>
    intro x _ _ y _ _ i hi
    have : i = 0 := by simpa using hi
    subst this; rfl
  | cons z Q ih =>
    intro x hx hch y hy hyeq i hi
    rw [List.isChain_cons_cons] at hch
    have hxo : x ∈ m.orient := hx x (by simp)
    have hz : ρ z = ρ (m.alp x) :=
      pot_sameVtx hp hσ (hα x (mem_dom_of_mem_orient hxo)) hch.1
    have hy' : y ∈ (z :: Q).getLast? := by simpa [List.getLast?_cons_cons] using hy
    have hle := chain_pot hp hα hσ hρ Q z (fun w hw => hx w (List.mem_cons_of_mem _ hw)) hch.2 y hy'
    have h1 := hρ x hxo
    simp only [List.length_cons] at hyeq hi
    have hzx : ρ z = ρ x + 1 := by omega
    have := ih z (fun w hw => hx w (List.mem_cons_of_mem _ hw)) hch.2 y hy' (by omega)
    cases i with
    | zero => rfl
    | succ i =>
      have := this i (by omega)
      simp only [List.getElem_cons_succ]
      omega

/-- **Potential lower bound.**  If `ρ` is constant on vertices and increases by at most one along
each oriented dart, any `x¹ → x²` directed path is at least as long as `ρ(x²) − ρ(x¹)`. -/
theorem IsPath12.length_ge {Q : List D} (hQ : IsPath12 m Q) (hc1 : m.c1 ∈ m.dom) :
    ρ m.c2 ≤ ρ m.c1 + Q.length := by
  obtain ⟨hd, hhead, hlast, hnil⟩ := hQ
  rw [dirPath_iff] at hd
  cases Q with
  | nil =>
    have := pot_sameVtx hp hσ hc1 (hnil rfl)
    simp [this]
  | cons x Q =>
    have hxo := hd.1 x (by simp)
    have hx1 : ρ x = ρ m.c1 := pot_sameVtx hp hσ hc1 (hhead x (by simp))
    obtain ⟨y, hy⟩ : ∃ y, y ∈ (x :: Q).getLast? := by
      cases h : (x :: Q).getLast? with
      | none => simp at h
      | some y => exact ⟨y, rfl⟩
    have hyo : y ∈ m.orient := hd.1 y (List.mem_of_getLast? hy)
    have h2 : ρ m.c2 = ρ (m.alp y) :=
      pot_sameVtx hp hσ (hα y (mem_dom_of_mem_orient hyo)) (hlast y hy)
    have := chain_pot hp hα hσ hρ Q x hd.1 hd.2 y hy
    simp only [List.length_cons]
    omega

/-- Levels of an exact path: a path of length exactly `ρ(x²) − ρ(x¹)` climbs by one at each step. -/
theorem IsPath12.level {Q : List D} (hQ : IsPath12 m Q) (hc1 : m.c1 ∈ m.dom)
    (hlen : ρ m.c2 = ρ m.c1 + Q.length) :
    ∀ i (hi : i < Q.length), ρ Q[i] = ρ m.c1 + i := by
  obtain ⟨hd, hhead, hlast, hnil⟩ := hQ
  rw [dirPath_iff] at hd
  cases Q with
  | nil => intro i hi; simp at hi
  | cons x Q =>
    have hxo := hd.1 x (by simp)
    have hx1 : ρ x = ρ m.c1 := pot_sameVtx hp hσ hc1 (hhead x (by simp))
    obtain ⟨y, hy⟩ : ∃ y, y ∈ (x :: Q).getLast? := by
      cases h : (x :: Q).getLast? with
      | none => simp at h
      | some y => exact ⟨y, rfl⟩
    have hyo : y ∈ m.orient := hd.1 y (List.mem_of_getLast? hy)
    have h2 : ρ m.c2 = ρ (m.alp y) :=
      pot_sameVtx hp hσ (hα y (mem_dom_of_mem_orient hyo)) (hlast y hy)
    intro i hi
    have hlen' : ρ (m.alp y) = ρ x + Q.length + 1 := by
      simp only [List.length_cons] at hlen
      omega
    have := chain_level hp hα hσ hρ Q x hd.1 hd.2 y hy hlen' i (by simpa using hi)
    rw [this, hx1]

end Potential

/-! ### Geodesics from a potential -/

section Geodesics

variable (hp : PermOn m m.sig) (hα : ∀ x ∈ m.dom, m.alp x ∈ m.dom) {ρ : D → ℕ}
  (hσ : ∀ x ∈ m.dom, ρ (m.sig x) = ρ x) (hρ : ∀ x ∈ m.orient, ρ (m.alp x) ≤ ρ x + 1)

include hp hα hσ hρ

/-- A path whose length meets the potential bound is a directed geodesic. -/
theorem isGeo12_of_potential {Q : List D} (hQ : IsPath12 m Q) (hc1 : m.c1 ∈ m.dom)
    (hlen : ρ m.c2 = ρ m.c1 + Q.length) : IsGeo12 m Q :=
  ⟨hQ, fun Q' hQ' => by
    have := IsPath12.length_ge hp hα hσ hρ hQ' hc1
    omega⟩

/-- Uniqueness of the geodesic when the potential is injective on the oriented darts. -/
theorem eq_of_isGeo12_of_potential {Q Q0 : List D} (hQ : IsGeo12 m Q) (hQ0 : IsPath12 m Q0)
    (hc1 : m.c1 ∈ m.dom) (hlen : ρ m.c2 = ρ m.c1 + Q0.length)
    (hinj : ∀ x ∈ m.orient, ∀ y ∈ m.orient, ρ x = ρ y → x = y) : Q = Q0 := by
  have h1 := IsPath12.length_ge hp hα hσ hρ hQ.1 hc1
  have h2 := hQ.2 Q0 hQ0
  have hl : Q.length = Q0.length := by omega
  have hlev := IsPath12.level hp hα hσ hρ hQ.1 hc1 (by omega)
  have hlev0 := IsPath12.level hp hα hσ hρ hQ0 hc1 hlen
  refine List.ext_getElem hl fun i hi hi' => ?_
  have e1 := hlev i hi
  have e2 := hlev0 i hi'
  have ho : ∀ {R : List D}, IsPath12 m R → ∀ j (hj : j < R.length), R[j] ∈ m.orient :=
    fun {R} hR j hj => ((dirPath_iff m R).1 hR.1).1 _ (List.getElem_mem hj)
  exact hinj _ (ho hQ.1 i hi) _ (ho hQ0 i hi') (by omega)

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

/-- Criterion for membership in `M^L_{ℓ,s}` from a vertex potential (used for the explicit
instances below; also the shape of the argument for the maps cut by a geodesic). -/
theorem isLeftClass_of_potential {ℓ s : ℕ} {a : List Step} {m : MData MDart} (hs : 1 ≤ s)
    (ha : IsA ℓ 0 a) (hm : mullinMap a = .proper m) (hp : PermOn m m.sig)
    (hα : ∀ x ∈ m.dom, m.alp x ∈ m.dom) {ρ : MDart → ℕ}
    (hσ : ∀ x ∈ m.dom, ρ (m.sig x) = ρ x) (hρ : ∀ x ∈ m.orient, ρ (m.alp x) ≤ ρ x + 1)
    (hc1 : m.c1 ∈ m.dom) (hpath : IsPath12 m (ccwArc m)) (hlen : (ccwArc m).length = s)
    (hpot : ρ m.c2 = ρ m.c1 + s)
    (hinj : ∀ x ∈ m.orient, ∀ y ∈ m.orient, ρ x = ρ y → x = y) : IsLeftClass ℓ s a :=
  ⟨hs, ha, m, hm, isGeo12_of_potential hp hα hσ hρ hpath hc1 (hlen ▸ hpot), hlen,
    fun _ hQ => eq_of_isGeo12_of_potential hp hα hσ hρ hQ hpath hc1 (hlen ▸ hpot) hinj⟩

/-- Criterion for membership in `M^R_{s,r}` from a vertex potential. -/
theorem isRightClass_of_potential {s r : ℕ} {b : List Step} {m : MData MDart} (hs : 1 ≤ s)
    (hb : IsA s r b) (hm : mullinMap b = .proper m) (hp : PermOn m m.sig)
    (hα : ∀ x ∈ m.dom, m.alp x ∈ m.dom) {ρ : MDart → ℕ}
    (hσ : ∀ x ∈ m.dom, ρ (m.sig x) = ρ x) (hρ : ∀ x ∈ m.orient, ρ (m.alp x) ≤ ρ x + 1)
    (hc1 : m.c1 ∈ m.dom) (hpath : IsPath12 m m.baSeg) (hlen : m.baSeg.length = s)
    (hpot : ρ m.c2 = ρ m.c1 + s) : IsRightClass s r b :=
  ⟨hs, hb, m, hm, isGeo12_of_potential hp hα hσ hρ hpath hc1 (hlen ▸ hpot), hlen⟩

/-- the Mullin map of the walk `n1` -/
abbrev mapN1 : MData MDart := (MullinTriangulation.ofWalk [Step.n1]).toData

theorem mapN1_orient : mapN1.orient = [Sum.inl 2] := by
  simp only [MData.orient, iterList_eq_map_range, MData.baSeg]
  decide +kernel

theorem mapN1_ccwArc : ccwArc mapN1 = [Sum.inl 2] := by
  simp only [ccwArc, MData.restSeg, iterList_eq_map_range]
  decide +kernel

theorem isA_n1 : IsA 1 0 [Step.n1] := by
  simp [IsA, walkPos, Step.vec]

theorem isLeftClass_one : IsLeftClass 1 1 [Step.n1] := by
  have hor := mapN1_orient
  have hccw := mapN1_ccwArc
  refine isLeftClass_of_potential (m := mapN1) (ρ := fun x => if x = Sum.inl 3 then 1 else 0)
    le_rfl isA_n1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold PermOn; decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [hor]; decide +kernel
  · decide +kernel
  · rw [hccw]
    refine ⟨(dirPath_iff _ _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hor]; decide +kernel
    · exact List.isChain_singleton _
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', SameVtx,
        MData.orbit, iterList_eq_map_range]
      decide +kernel
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq, forall_eq', SameVtx,
        MData.orbit, iterList_eq_map_range]
      decide +kernel
    · intro h; simp at h
  · rw [hccw]; rfl
  · decide +kernel
  · rw [hor]; decide +kernel

theorem mapN1_baSeg : mapN1.baSeg = [Sum.inl 2] := by
  simp only [MData.baSeg, iterList_eq_map_range]
  decide +kernel

theorem isRightClass_one_zero : IsRightClass 1 0 [Step.n1] := by
  have hor := mapN1_orient
  have hba := mapN1_baSeg
  refine isRightClass_of_potential (m := mapN1) (ρ := fun x => if x = Sum.inl 3 then 1 else 0)
    le_rfl isA_n1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold PermOn; decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [hor]; decide +kernel
  · decide +kernel
  · rw [hba]
    refine ⟨(dirPath_iff _ _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hor]; decide +kernel
    · exact List.isChain_singleton _
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', SameVtx,
        MData.orbit, iterList_eq_map_range]
      decide +kernel
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq, forall_eq', SameVtx,
        MData.orbit, iterList_eq_map_range]
      decide +kernel
    · intro h; simp at h
  · rw [hba]; rfl
  · decide +kernel

/-- the Mullin map of the walk `n1 n1` -/
abbrev mapN1N1 : MData MDart := (MullinTriangulation.ofWalk [Step.n1, Step.n1]).toData

theorem isA_n1n1 : IsA 2 0 [Step.n1, Step.n1] := by
  simp [IsA, walkPos, Step.vec]

theorem isLeftClass_two : IsLeftClass 2 2 [Step.n1, Step.n1] := by
  have hor : mapN1N1.orient = [Sum.inl 2, Sum.inl 6] := by
    simp only [MData.orient, iterList_eq_map_range, MData.baSeg]
    decide +kernel
  have hccw : ccwArc mapN1N1 = [Sum.inl 2, Sum.inl 6] := by
    simp only [ccwArc, MData.restSeg, iterList_eq_map_range]
    decide +kernel
  refine isLeftClass_of_potential (m := mapN1N1)
    (ρ := fun x => if x = Sum.inl 7 then 2 else if x = Sum.inl 3 ∨ x = Sum.inl 6 then 1 else 0)
    (by norm_num) isA_n1n1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold PermOn; decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [hor]; decide +kernel
  · decide +kernel
  · rw [hccw]
    refine ⟨(dirPath_iff _ _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hor]; decide +kernel
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, SameVtx, MData.orbit,
        iterList_eq_map_range]
      decide +kernel
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', SameVtx,
        MData.orbit, iterList_eq_map_range]
      decide +kernel
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq, forall_eq', SameVtx, MData.orbit, iterList_eq_map_range]
      decide +kernel
    · intro h; simp at h
  · rw [hccw]; rfl
  · decide +kernel
  · rw [hor]; decide +kernel

/-- the Mullin map of the walk `n1 n2` (one boundary edge, one right half edge) -/
abbrev mapN1N2 : MData MDart := (MullinTriangulation.ofWalk [Step.n1, Step.n2]).toData

theorem isA_n1n2 : IsA 1 1 [Step.n1, Step.n2] := by
  simp [IsA, walkPos, Step.vec]

theorem isRightClass_one_one : IsRightClass 1 1 [Step.n1, Step.n2] := by
  have hor : mapN1N2.orient = [Sum.inl 2] := by
    simp only [MData.orient, iterList_eq_map_range, MData.baSeg]
    decide +kernel
  have hba : mapN1N2.baSeg = [Sum.inl 2] := by
    simp only [MData.baSeg, iterList_eq_map_range]
    decide +kernel
  refine isRightClass_of_potential (m := mapN1N2)
    (ρ := fun x => if x = Sum.inl 2 then 0 else 1) le_rfl isA_n1n2 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold PermOn; decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [hor]; decide +kernel
  · decide +kernel
  · rw [hba]
    refine ⟨(dirPath_iff _ _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hor]; decide +kernel
    · exact List.isChain_singleton _
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', SameVtx,
        MData.orbit, iterList_eq_map_range]
      decide +kernel
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq, forall_eq', SameVtx,
        MData.orbit, iterList_eq_map_range]
      decide +kernel
    · intro h; simp at h
  · rw [hba]; rfl
  · decide +kernel

end DirectedUST.Mullin
