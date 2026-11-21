module

public import DirectedUST.Infrastructure.Mullin.Generic.Laws
public import DirectedUST.Infrastructure.Mullin.Generic.Orbit
public import DirectedUST.Infrastructure.Mullin.Orientation.Fan
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_sigInvOn
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_toData

/-!
# The restriction of a Mullin data to a dart subset (Definition 2.15 carrier, packet LG1)

The left and right geodesic maps `m^L`, `m^R` of Definition 2.15 are restrictions of the rotation
system of one Mullin map `m` to a dart subset `S` (`DL`, `DR`): the rotation `σ_S` sends a dart to
the first dart of `S` met clockwise after it around its vertex.  This file is the generic form of
that restriction on `MData` (no triangulation involved):

* `firstOn`, `sigOn`, `sigInvOn`, `restrict`: generic forms of the frozen `firstIn`, `sigOn`,
  `sigInvOn` of `MullinTriangulation`; the bridge lemmas `firstOn_toData`, `sigOn_toData`,
  `sigInvOn_toData` identify them on `t.toData` (they are not defeq: the frozen `firstIn` uses the
  `BEq` of `Sum`, the generic one the `BEq` of `DecidableEq`; the lemmas are proved by
  `List.elem_eq_mem`).
* `sigOn_mem`, `sigOn_sigInvOn`, `sigInvOn_sigOn`, `sigInvOn_mem`: `σ_S` is a permutation of `S`
  with inverse `sigInvOn` (for every `S ⊆ dom`; no closure under `α` is needed here).
* `orbit_sigOn`: the `σ_S`-orbit of a dart of `S` is the `σ`-orbit intersected with `S`.
* `restrict_rotLaws`, `restrict_closed`, `permOn_*_restrict`: the restriction of a Mullin data to a
  duplicate-free `α`-closed dart set satisfies the rotation-system laws, so the transport API
  (`Closed`) applies.
* `phi_restrict_fan`, `phi_restrict_freach`: `φ_S = σ_S ∘ α` is a chain of `φ`-faces (fan form):
  `φ_S d = σ^k (φ d)` for the least `k` with `σ^k (φ d) ∈ S`, and the faces of `d` and `φ_S d` are
  joined by dual steps (`FReach`) across edges both of whose darts lie outside `S`, hence off any
  dart list `C ⊆ S`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D]

/-- the first dart of `S` met by `z, σ z, σ² z, …` (generic form of
`MullinTriangulation.firstIn`) -/
def firstOn (m : MData D) (S : List D) (z : D) : Option D :=
  (iterList m.sig (m.dom.length + 2) z).find? fun d => S.contains d

/-- the restricted rotation (generic form of `MullinTriangulation.sigOn`) -/
def sigOn (m : MData D) (S : List D) (z : D) : D := (firstOn m S (m.sig z)).getD z

/-- the restricted inverse rotation (generic form of `MullinTriangulation.sigInvOn`) -/
def sigInvOn (m : MData D) (S : List D) (y : D) : D := (S.find? fun x => sigOn m S x == y).getD y

/-- the sub-map of `m` on the dart set `S`, with the marks of Definition 2.15 -/
def restrict (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (vidx : ℕ) : MData D where
  dom := S
  alp := m.alp
  sig := sigOn m S
  sigInv := sigInvOn m S
  tree := tr
  c1 := c1
  c2 := c2
  vidx := vidx
  ebar := none

@[simp] theorem restrict_dom (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    (restrict m S tr c1 c2 v).dom = S := rfl
@[simp] theorem restrict_alp (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    (restrict m S tr c1 c2 v).alp = m.alp := rfl
@[simp] theorem restrict_sig (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    (restrict m S tr c1 c2 v).sig = sigOn m S := rfl
@[simp] theorem restrict_sigInv (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    (restrict m S tr c1 c2 v).sigInv = sigInvOn m S := rfl
@[simp] theorem restrict_tree (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    (restrict m S tr c1 c2 v).tree = tr := rfl
@[simp] theorem restrict_c1 (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    (restrict m S tr c1 c2 v).c1 = c1 := rfl
@[simp] theorem restrict_c2 (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    (restrict m S tr c1 c2 v).c2 = c2 := rfl
@[simp] theorem restrict_vidx (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    (restrict m S tr c1 c2 v).vidx = v := rfl
@[simp] theorem restrict_ebar (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    (restrict m S tr c1 c2 v).ebar = none := rfl
theorem restrict_phi (m : MData D) (S : List D) (tr : D → Bool) (c1 c2 : D) (v : ℕ) (d : D) :
    (restrict m S tr c1 c2 v).phi d = sigOn m S (m.alp d) := rfl

/-! ### Bridge to the frozen `firstIn`, `sigOn`, `sigInvOn` -/

theorem firstOn_toData (t : MullinTriangulation) (S : List MDart) (z : MDart) :
    firstOn t.toData S z = t.firstIn S z := by
  simp only [firstOn, MullinTriangulation.firstIn, MullinTriangulation.toData, List.contains,
    List.elem_eq_mem]
  exact List.find?_congr (fun x _ => by simp)

theorem sigOn_toData (t : MullinTriangulation) (S : List MDart) (z : MDart) :
    sigOn t.toData S z = t.sigOn S z := by
  unfold sigOn MullinTriangulation.sigOn
  rw [← firstOn_toData]
  rfl

theorem sigInvOn_toData (t : MullinTriangulation) (S : List MDart) (y : MDart) :
    sigInvOn t.toData S y = t.sigInvOn S y := by
  simp only [sigInvOn, MullinTriangulation.sigInvOn, sigOn_toData]
  congr 1
  exact List.find?_congr (fun x _ => by simp)

section Core

variable {m : MData D} {S : List D}

omit [DecidableEq D] in
theorem minimal_lt (hp : PermOn m m.sig) {z : D} (hz : z ∈ m.dom) {k : ℕ}
    (hk : m.sig^[k] z ∈ S) (hmin : ∀ j < k, m.sig^[j] z ∉ S) : k < m.dom.length := by
  obtain ⟨p, hp0, hple, hfix⟩ := hp.exists_period hz
  by_contra hge
  rw [not_lt] at hge
  have hpk : p ≤ k := le_trans hple hge
  apply hmin (k - p) (by omega)
  have e : m.sig^[k - p] z = m.sig^[k] z := by
    conv_rhs => rw [show k = (k - p) + p by omega, Function.iterate_add_apply, hfix]
  rw [e]; exact hk

theorem firstOn_eq_some_iff (hp : PermOn m m.sig) {z y : D} (hz : z ∈ m.dom) :
    firstOn m S z = some y ↔
      y ∈ S ∧ ∃ k, m.sig^[k] z = y ∧ ∀ j < k, m.sig^[j] z ∉ S := by
  unfold firstOn
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hy, i, hi, hiy, hmin⟩
    rw [getElem_iterList] at hiy
    refine ⟨by simpa using hy, i, hiy, fun j hj hjS => ?_⟩
    have hj' : j < (iterList m.sig (m.dom.length + 2) z).length := by omega
    have := hmin j hj
    rw [getElem_iterList] at this
    simp [hjS] at this
  · rintro ⟨hy, k, hk, hmin⟩
    have hlt := minimal_lt hp hz (S := S) (k := k) (hk ▸ hy) hmin
    have hlen : k < (iterList m.sig (m.dom.length + 2) z).length := by
      rw [length_iterList]; omega
    refine ⟨by simpa using hy, k, hlen, by rw [getElem_iterList]; exact hk, fun j hj => ?_⟩
    have hj' : j < (iterList m.sig (m.dom.length + 2) z).length := by omega
    rw [getElem_iterList]
    have := hmin j hj
    simpa using this

/-- If the orbit of `z` meets `S`, the first dart of `S` exists. -/
theorem firstOn_isSome (hp : PermOn m m.sig) {z : D} (hz : z ∈ m.dom)
    (hex : ∃ k, m.sig^[k] z ∈ S) : ∃ y, firstOn m S z = some y := by
  classical
  refine ⟨m.sig^[Nat.find hex] z, ?_⟩
  rw [firstOn_eq_some_iff hp hz]
  exact ⟨Nat.find_spec hex, Nat.find hex, rfl, fun j hj => Nat.find_min hex hj⟩

/-- Unfolding of `sigOn` at a dart whose forward orbit meets `S`: the first dart of `S` strictly
after `z` in its `σ`-orbit. -/
theorem sigOn_spec (hp : PermOn m m.sig) {z : D} (hz : z ∈ m.dom)
    (hex : ∃ k, m.sig^[k + 1] z ∈ S) :
    ∃ k, sigOn m S z = m.sig^[k + 1] z ∧ m.sig^[k + 1] z ∈ S ∧
      ∀ j < k, m.sig^[j + 1] z ∉ S := by
  have hex' : ∃ k, m.sig^[k] (m.sig z) ∈ S := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, by rwa [← Function.iterate_succ_apply]⟩
  obtain ⟨y, hy⟩ := firstOn_isSome hp (hp.1 z hz) hex'
  rw [firstOn_eq_some_iff hp (hp.1 z hz)] at hy
  obtain ⟨hyS, k, hk, hmin⟩ := hy
  refine ⟨k, ?_, ?_, ?_⟩
  · unfold sigOn
    rw [(firstOn_eq_some_iff hp (hp.1 z hz)).2 ⟨hyS, k, hk, hmin⟩]
    simp only [Option.getD_some]
    rw [Function.iterate_succ_apply, hk]
  · rw [Function.iterate_succ_apply, hk]; exact hyS
  · intro j hj
    have := hmin j hj
    rwa [← Function.iterate_succ_apply] at this

omit [DecidableEq D] in
/-- A dart of `S ⊆ dom` has a forward orbit (after at least one step) that meets `S`. -/
theorem meets_of_mem (hp : PermOn m m.sig) {z : D} (hz : z ∈ m.dom) (hzS : z ∈ S) :
    ∃ k, m.sig^[k + 1] z ∈ S := by
  obtain ⟨p, hp0, -, hfix⟩ := hp.exists_period hz
  exact ⟨p - 1, by rw [Nat.sub_add_cancel hp0, hfix]; exact hzS⟩

theorem sigOn_mem_aux (hp : PermOn m m.sig) (hS : S ⊆ m.dom) {z : D} (hz : z ∈ S) :
    sigOn m S z ∈ S := by
  obtain ⟨k, hk, hkS, -⟩ := sigOn_spec hp (hS hz) (meets_of_mem hp (hS hz) hz)
  rwa [hk]

theorem sigOn_mem_dom (hp : PermOn m m.sig) (hS : S ⊆ m.dom) {z : D} (hz : z ∈ S) :
    sigOn m S z ∈ m.dom := hS (sigOn_mem_aux hp hS hz)

omit [DecidableEq D] in
/-- injectivity of the restricted rotation on `S`, the case `k < k'` of the step counts -/
theorem sigOn_inj_aux (hp : PermOn m m.sig) {x x' : D} (hx : x ∈ m.dom) (hx' : x' ∈ m.dom)
    (hxS : x ∈ S) {k k' : ℕ} (hkk : k < k') (h : m.sig^[k + 1] x = m.sig^[k' + 1] x')
    (hmin' : ∀ j < k', m.sig^[j + 1] x' ∉ S) : False := by
  have e : m.sig^[k' + 1] x' = m.sig^[k + 1] (m.sig^[k' - k] x') := by
    rw [← Function.iterate_add_apply, show k + 1 + (k' - k) = k' + 1 by omega]
  rw [e] at h
  have := hp.iterate_inj (k + 1) hx (hp.iterate_mem hx' _) h
  apply hmin' (k' - k - 1) (by omega)
  rw [show k' - k - 1 + 1 = k' - k by omega, ← this]
  exact hxS

theorem sigOn_inj (hp : PermOn m m.sig) (hS : S ⊆ m.dom) {x x' : D} (hx : x ∈ S) (hx' : x' ∈ S)
    (h : sigOn m S x = sigOn m S x') : x = x' := by
  obtain ⟨k, hk, -, hmin⟩ := sigOn_spec hp (hS hx) (meets_of_mem hp (hS hx) hx)
  obtain ⟨k', hk', -, hmin'⟩ := sigOn_spec hp (hS hx') (meets_of_mem hp (hS hx') hx')
  rw [hk, hk'] at h
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · exact (sigOn_inj_aux hp (hS hx) (hS hx') hx hlt h hmin').elim
  · exact hp.iterate_inj _ (hS hx) (hS hx') h
  · exact (sigOn_inj_aux hp (hS hx') (hS hx) hx' hgt h.symm hmin).elim

theorem sigOn_surj (hp : PermOn m m.sig) (hS : S ⊆ m.dom) {y : D} (hy : y ∈ S) :
    ∃ x ∈ S, sigOn m S x = y := by
  classical
  obtain ⟨x, hx, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := S.toFinset) (t := S.toFinset)
    (fun a _ => sigOn m S a)
    (fun a ha => by simpa using sigOn_mem_aux hp hS (by simpa using ha))
    (fun a b ha hb h => sigOn_inj hp hS (by simpa using ha) (by simpa using hb) h)
    le_rfl y (by simpa using hy)
  exact ⟨x, by simpa using hx, e.symm⟩

theorem sigInvOn_spec (hp : PermOn m m.sig) (hS : S ⊆ m.dom) {y : D} (hy : y ∈ S) :
    sigInvOn m S y ∈ S ∧ sigOn m S (sigInvOn m S y) = y := by
  obtain ⟨x, hxS, hx⟩ := sigOn_surj hp hS hy
  have hsome : (S.find? fun x => sigOn m S x == y).isSome := by
    rw [List.find?_isSome]
    exact ⟨x, hxS, by simpa using hx⟩
  obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.1 hsome
  have h1 := List.find?_some hx0
  have h2 := List.mem_of_find?_eq_some hx0
  unfold sigInvOn
  rw [hx0]
  simp only [Option.getD_some]
  exact ⟨h2, by simpa using h1⟩

theorem sigInvOn_mem_aux (hp : PermOn m m.sig) (hS : S ⊆ m.dom) {y : D} (hy : y ∈ S) :
    sigInvOn m S y ∈ S := (sigInvOn_spec hp hS hy).1

theorem sigOn_sigInvOn_aux (hp : PermOn m m.sig) (hS : S ⊆ m.dom) {y : D} (hy : y ∈ S) :
    sigOn m S (sigInvOn m S y) = y := (sigInvOn_spec hp hS hy).2

theorem sigInvOn_sigOn_aux (hp : PermOn m m.sig) (hS : S ⊆ m.dom) {z : D} (hz : z ∈ S) :
    sigInvOn m S (sigOn m S z) = z :=
  sigOn_inj hp hS (sigInvOn_mem_aux hp hS (sigOn_mem_aux hp hS hz)) hz
    (sigOn_sigInvOn_aux hp hS (sigOn_mem_aux hp hS hz))


theorem sigOn_eq_sig (hp : PermOn m m.sig) {z : D} (hz : z ∈ m.dom) (h : m.sig z ∈ S) :
    sigOn m S z = m.sig z := by
  unfold sigOn
  rw [(firstOn_eq_some_iff hp (hp.1 z hz)).2 ⟨h, 0, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩]
  rfl

end Core

/-! ### The design-facing laws of the restricted rotation -/

section Laws

variable {m : MData D} {S : List D}

theorem sigOn_mem (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z : D}
    (hz : z ∈ S) : sigOn m S z ∈ S := sigOn_mem_aux hm.permOn_sig hS hz

theorem sigOn_sigInvOn (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z : D}
    (hz : z ∈ S) : sigOn m S (sigInvOn m S z) = z := sigOn_sigInvOn_aux hm.permOn_sig hS hz

theorem sigInvOn_sigOn (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z : D}
    (hz : z ∈ S) : sigInvOn m S (sigOn m S z) = z := sigInvOn_sigOn_aux hm.permOn_sig hS hz

theorem sigInvOn_mem (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z : D}
    (hz : z ∈ S) : sigInvOn m S z ∈ S := sigInvOn_mem_aux hm.permOn_sig hS hz

/-! #### Orbits -/

omit [DecidableEq D] in
theorem mem_orbit_iff_of_permOn {m : MData D} {f : D → D} (hf : PermOn m f) {x y : D}
    (hx : x ∈ m.dom) : y ∈ m.orbit f x ↔ ∃ k, f^[k] x = y := by
  constructor
  · intro h
    unfold MData.orbit at h
    obtain ⟨k, _, hk⟩ := mem_iterList.1 h
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨p, hp, hple, hfix⟩ := hf.exists_period hx
    have hper : Function.IsPeriodicPt f p x := hfix
    unfold MData.orbit
    rw [mem_iterList]
    exact ⟨k % p, lt_of_lt_of_le (Nat.mod_lt _ hp) hple, hper.iterate_mod_apply k⟩

theorem iterate_sigOn_spec (hp : PermOn m m.sig) (hS : S ⊆ m.dom) {z : D} (hz : z ∈ S) (k : ℕ) :
    (sigOn m S)^[k] z ∈ S ∧ ∃ j, (sigOn m S)^[k] z = m.sig^[j] z := by
  induction k with
  | zero => exact ⟨hz, 0, rfl⟩
  | succ k ih =>
    obtain ⟨hk, j, hj⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact sigOn_mem_aux hp hS hk
    · obtain ⟨i, hi, -, -⟩ := sigOn_spec hp (hS hk) (meets_of_mem hp (hS hk) hk)
      refine ⟨i + 1 + j, ?_⟩
      rw [Function.iterate_succ_apply', hi, hj, ← Function.iterate_add_apply]

theorem sigOn_reach (hp : PermOn m m.sig) (hS : S ⊆ m.dom) (j : ℕ) :
    ∀ {z : D}, z ∈ S → m.sig^[j] z ∈ S → ∃ k, (sigOn m S)^[k] z = m.sig^[j] z := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro z hz hjz
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨0, rfl⟩
    · obtain ⟨k, hk, hkS, hmin⟩ := sigOn_spec hp (hS hz) (meets_of_mem hp (hS hz) hz)
      have hkj : k + 1 ≤ j := by
        by_contra hlt
        rw [not_le] at hlt
        exact hmin (j - 1) (by omega) (by rwa [Nat.sub_add_cancel hj])
      have e : m.sig^[j] z = m.sig^[j - (k + 1)] (sigOn m S z) := by
        rw [hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hkj]
      obtain ⟨k', hk'⟩ := ih (j - (k + 1)) (by omega) (sigOn_mem_aux hp hS hz)
        (by rw [← e]; exact hjz)
      exact ⟨k' + 1, by rw [Function.iterate_succ_apply, hk', e]⟩

theorem permOn_sigOn (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) (tr : D → Bool)
    (c1 c2 : D) (v : ℕ) : PermOn (restrict m S tr c1 c2 v) (sigOn m S) :=
  ⟨fun _ hd => sigOn_mem m hm hS hd, fun _ hd _ he h => sigOn_inj hm.permOn_sig hS hd he h⟩

theorem permOn_sigInvOn (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (tr : D → Bool) (c1 c2 : D) (v : ℕ) : PermOn (restrict m S tr c1 c2 v) (sigInvOn m S) :=
  ⟨fun _ hd => sigInvOn_mem m hm hS hd, fun d hd e he h => by
    have h1 := sigOn_sigInvOn m hm hS hd
    have h2 := sigOn_sigInvOn m hm hS he
    have : sigInvOn m S d = sigInvOn m S e := h
    rw [← h1, ← h2, this]⟩

/-- (G0.2) the `σ_S`-orbit of a dart is the `σ`-orbit intersected with `S` (the vertices of the
sub-map).  Stated for arbitrary marks `tr c1 c2 v` (the orbit only sees `dom` and `sig`). -/
theorem orbit_sigOn (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z y : D}
    (hz : z ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    y ∈ (restrict m S tr c1 c2 v).orbit (sigOn m S) z ↔ y ∈ S ∧ y ∈ m.orbit m.sig z := by
  have hp := hm.permOn_sig
  rw [mem_orbit_iff_of_permOn (permOn_sigOn m hm hS tr c1 c2 v) (m := restrict m S tr c1 c2 v) hz,
    mem_orbit_iff_of_permOn hp (hS hz)]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨h1, j, hj⟩ := iterate_sigOn_spec hp hS hz k
    exact ⟨h1, j, hj.symm⟩
  · rintro ⟨hy, j, rfl⟩
    exact sigOn_reach hp hS j hz hy

/-! #### The restriction is a closed data -/

theorem restrict_rotLaws (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    ∀ d ∈ (restrict m S tr c1 c2 v).dom,
      (restrict m S tr c1 c2 v).alp d ∈ (restrict m S tr c1 c2 v).dom ∧
      (restrict m S tr c1 c2 v).sig d ∈ (restrict m S tr c1 c2 v).dom ∧
      (restrict m S tr c1 c2 v).sigInv d ∈ (restrict m S tr c1 c2 v).dom ∧
      (restrict m S tr c1 c2 v).alp ((restrict m S tr c1 c2 v).alp d) = d ∧
      (restrict m S tr c1 c2 v).sig ((restrict m S tr c1 c2 v).sigInv d) = d ∧
      (restrict m S tr c1 c2 v).sigInv ((restrict m S tr c1 c2 v).sig d) = d :=
  fun d hd => ⟨hα d hd, sigOn_mem m hm hS hd, sigInvOn_mem m hm hS hd, hm.alp_alp (hS hd),
    sigOn_sigInvOn m hm hS hd, sigInvOn_sigOn m hm hS hd⟩

/-- `Closed (restrict …)`: the restriction of a Mullin data to a duplicate-free, `α`-closed dart
set is a closed data (so the transport API applies to it). -/
theorem restrict_closed (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hnd : S.Nodup) (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    Closed (restrict m S tr c1 c2 v) :=
  ⟨hnd, fun d hd => let h := restrict_rotLaws m hm hS hα tr c1 c2 v d hd; ⟨h.1, h.2.1, h.2.2.1⟩⟩

theorem permOn_alp_restrict (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    PermOn (restrict m S tr c1 c2 v) m.alp :=
  ⟨fun d hd => hα d hd, fun d hd e he h => by
    have := congrArg m.alp h
    rwa [hm.alp_alp (hS hd), hm.alp_alp (hS he)] at this⟩

theorem permOn_phi_restrict (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    PermOn (restrict m S tr c1 c2 v) (restrict m S tr c1 c2 v).phi :=
  ⟨fun d hd => sigOn_mem m hm hS (hα d hd), fun d hd e he h => by
    have h' : sigOn m S (m.alp d) = sigOn m S (m.alp e) := h
    have := sigOn_inj hm.permOn_sig hS (hα d hd) (hα e he) h'
    have := congrArg m.alp this
    rwa [hm.alp_alp (hS hd), hm.alp_alp (hS he)] at this⟩

/-! #### `φ_S` as a chain of `φ`-faces (fan form) -/

/-- The restricted face permutation is `σ^k ∘ φ` for the least `k` with `σ^k (φ d) ∈ S`:
the first dart of `S` clockwise after `φ d` around its vertex. -/
theorem phi_restrict_fan (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) {d : D} (hd : d ∈ S) :
    ∃ k, (restrict m S tr c1 c2 v).phi d = m.sig^[k] (m.phi d) ∧ m.sig^[k] (m.phi d) ∈ S ∧
      ∀ j < k, m.sig^[j] (m.phi d) ∉ S := by
  have hp := hm.permOn_sig
  obtain ⟨k, hk, hkS, hmin⟩ :=
    sigOn_spec hp (hS (hα d hd)) (meets_of_mem hp (hS (hα d hd)) (hα d hd))
  refine ⟨k, ?_, ?_, fun j hj => ?_⟩
  · change sigOn m S (m.alp d) = _
    rw [hk, Function.iterate_succ_apply]; rfl
  · rw [Function.iterate_succ_apply] at hkS; exact hkS
  · have := hmin j hj
    rwa [Function.iterate_succ_apply] at this

/-- **Fan form of `φ_S`.**  The face of `d` and the face of `φ_S d` are joined by dual steps across
edges of `m` that are *deleted* in the restriction (neither dart in `S`): hence for every dart list
`C ⊆ S` (a cycle of the sub-map), `fc h (φ_S d)` is `FReach h C`-reachable from `fc h d`. -/
theorem phi_restrict_freach (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) {d : D} (hd : d ∈ S)
    {C : List D} (hC : ∀ x ∈ C, x ∈ S) :
    FReach hm C {fc hm d} (fc hm ((restrict m S tr c1 c2 v).phi d)) := by
  obtain ⟨k, hk, -, hmin⟩ := phi_restrict_fan m hm hS hα tr c1 c2 v hd
  have hpd : m.phi d ∈ m.dom := hm.permOn_phi.1 d (hS hd)
  have hchain : ∀ j ≤ k, FReach hm C {fc hm d} (fc hm (m.sig^[j] (m.phi d))) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact FReach.seed (by simp [fc_phi hm (hS hd)])
    | succ j ih =>
      intro hj
      have hjd : m.sig^[j] (m.phi d) ∈ m.dom := hm.permOn_sig.iterate_mem hpd j
      have hnS : m.sig^[j] (m.phi d) ∉ S := hmin j (by omega)
      have hnS' : m.alp (m.sig^[j] (m.phi d)) ∉ S := fun hmem => by
        apply hnS
        have := hα _ hmem
        rwa [hm.alp_alp hjd] at this
      have := FReach.step (m.sig^[j] (m.phi d)) (ih (by omega)) hjd rfl
        (fun hx => hnS (hC _ hx)) (fun hx => hnS' (hC _ hx))
      rw [Function.iterate_succ_apply', fc_sig hm hjd]
      exact this
  rw [hk]
  exact hchain k le_rfl

end Laws

end DirectedUST.Mullin
