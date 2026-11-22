module

public import DirectedUST.Infrastructure.Mullin.Generic.OrbCount
public import DirectedUST.Infrastructure.Mullin.Generic.EulerConn
public import DirectedUST.Infrastructure.Mullin.Geodesic.Restrict

/-!
# Euler additivity for the cut along the geodesic (packet LG5, idea (I2) of the Lemma 2.19 design)

The cut maps `m^L`, `m^R` of Definition 2.15 are the restrictions `restrict m SL ..`, `restrict m SR ..`
of one Mullin datum `m` to the dart sets `DL`, `DR`, which cover the darts and overlap exactly in the
`2 s` darts of the `s` edges of the geodesic `P`.  Counting orbits (vertices = `σ̂`-orbits that meet
the dart set, faces = orbits of the restricted `φ̂`) gives `V + (s + 1) = V_L + V_R`,
`E + s = E_L + E_R`, `F + 1 = F_L + F_R`, hence `χ(m^L) + χ(m^R) = χ(m) + 2`.

* `CutSplit m SL SR s e0`: the *sector structure* the count needs, as an explicit `Prop` package
  (bookkeeping, the `2 s` common darts, SEP-LR and the `s + 1` vertices of `P`, and the face
  structure: every face other than the external one lies on exactly one side, and the remaining darts
  of each side form one orbit of the restricted face permutation).  `cutSplit_of_tree` is its
  non-vacuity witness (the degenerate real cut where `P` is the whole map).  The numerical check on
  the real cut maps (`Lemma219`, all `A`-walks of length at most `7` with `P ≠ ∅`) is reported with the
  packet; the proof for the real cut maps is the remaining (face) part of LG14.
* `euler_add`: `V`, `E`, `F` are additive as above (generic form).
* `isMullin_euler_of_add`: if `m` is Mullin (`χ = 2`) and the two restrictions are connected rotation
  systems, then `χ(m^L) = χ(m^R) = 2`.  Connectedness enters through DLQG1's bound `χ ≤ 2`
  (`EulerConn`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D]

/-- `y` is reached from `x` by iterating `f`. -/
def OrbReach (f : D → D) (x y : D) : Prop := ∃ k, f^[k] x = y

theorem natCard_quot_eq_ncard {X : Type} (r : X → X → Prop) (g : X → ℕ)
    (hg : ∀ x y, r x y ↔ g x = g y) : Nat.card (Quot r) = (Set.range g).ncard := by
  let Φ : Quot r → ℕ := Quot.lift g (fun x y h => (hg x y).1 h)
  have hΦ : Function.Injective Φ := by
    intro a b
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y h => ?_))
    exact Quot.sound ((hg x y).2 h)
  have hrange : Set.range Φ = Set.range g := by
    ext n
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Quot.ind with
      | mk x => exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨Quot.mk _ x, rfl⟩
  rw [Nat.card_congr (Equiv.ofInjective Φ hΦ), Nat.card_coe_set_eq, hrange]

/-- The number of orbits of `f`, read off any complete invariant `g` of the orbits. -/
theorem orbCount_eq_ncard_key {m : MData D} {f : D → D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    (g : D → ℕ) (hg : ∀ x ∈ m.dom, ∀ y ∈ m.dom, OrbReach f x y ↔ g x = g y) :
    m.orbCount f = (g '' {d | d ∈ m.dom}).ncard := by
  rw [orbCount_eq_card hnd hf]
  have := natCard_quot_eq_ncard (fun x y : {d // d ∈ m.dom} => ∃ k, f^[k] x.1 = y.1)
    (fun x => g x.1) (fun x y => hg x.1 x.2 y.1 y.2)
  rw [this]
  congr 1
  ext n
  simp


section Vertices

variable {m : MData D} {S : List D}

/-- the vertex count of the restriction: the `σ`-orbits that meet `S`. -/
theorem orbCount_sigOn (hm : m.IsMullin) (hS : S ⊆ m.dom) (hnd : S.Nodup) (tr : D → Bool)
    (c1 c2 : D) (v : ℕ) :
    (restrict m S tr c1 c2 v).orbCount (restrict m S tr c1 c2 v).sig =
      ((m.orbKey m.sig) '' {d | d ∈ S}).ncard := by
  have h := orbCount_eq_ncard_key (m := restrict m S tr c1 c2 v) (f := sigOn m S) hnd
    (permOn_sigOn m hm hS tr c1 c2 v) (m.orbKey m.sig) (by
      intro x hx y hy
      have hx' : x ∈ S := hx
      have hy' : y ∈ S := hy
      rw [orbKey_eq_iff hm.nodup hm.permOn_sig (hS hx') (hS hy')]
      have h1 := orbit_sigOn m hm hS hx' tr c1 c2 v (y := y)
      rw [mem_orbit_iff_of_permOn (permOn_sigOn m hm hS tr c1 c2 v)
        (m := restrict m S tr c1 c2 v) hx', mem_orbit_iff_of_permOn hm.permOn_sig (hS hx')] at h1
      constructor
      · intro hr
        exact (h1.1 hr).2
      · intro hr
        exact h1.2 ⟨hy', hr⟩)
  exact h

end Vertices


/-! ### The sector package `CutSplit` -/

/-- A dart of the face of `e0` (the external face), or of a face that leaves `S`: such a dart is
"remaining" for the restriction to `S`; the faces of `m` that lie inside `S` and are not the face of
`e0` stay faces of the restriction. -/
def FaceRem (m : MData D) (e0 : D) (S : List D) (d : D) : Prop :=
  OrbReach m.phi e0 d ∨ ∃ y, OrbReach m.phi d y ∧ y ∉ S

/-- **The sector structure of a cut** of a Mullin datum `m` into two dart sets `SL`, `SR` glued
along `s` common edges (the edges of the geodesic `P`; `SL ∩ SR` is the set of the `2 s` darts of
`P` and its reverse).  Fields:
* the usual bookkeeping (`SL`, `SR` are duplicate-free `α̂`-closed subsets of `dom` covering `dom`);
* `inter_ne`, `inter_len`: the common darts are `2 s` darts moved by `α̂` (full edges);
* `vsplit`, `vcount`: a `σ̂`-orbit that meets both `SL` and `SR` contains a common dart (SEP-LR), and
  exactly `s + 1` orbits contain a common dart (the vertices of `P`);
* `e0` (a parameter) is a dart of the external face; `fdich`: every other face of `m` lies inside exactly one of
  `SL`, `SR`; `remL`, `remR`: the darts of `SL` (of `SR`) that are in the external face or in a face
  leaving `SL` (`SR`) form one orbit of the restricted face permutation.  (In the real cut, the
  external face contains the `ba`-part of `m^L` and the half edges of `m^R`, and the remaining
  orbit of `m^L` (`m^R`) is the face glued from the right (left) of `P` and the external face.) -/
structure CutSplit (m : MData D) (SL SR : List D) (s : ℕ) (e0 : D) : Prop where
  subL : SL ⊆ m.dom
  subR : SR ⊆ m.dom
  ndL : SL.Nodup
  ndR : SR.Nodup
  alpL : ∀ x ∈ SL, m.alp x ∈ SL
  alpR : ∀ x ∈ SR, m.alp x ∈ SR
  cover : ∀ d ∈ m.dom, d ∈ SL ∨ d ∈ SR
  s_pos : 1 ≤ s
  inter_ne : ∀ d ∈ SL, d ∈ SR → m.alp d ≠ d
  inter_len : (SL.filter fun d => decide (d ∈ SR)).length = 2 * s
  vsplit : ∀ x ∈ SL, ∀ y ∈ SR, OrbReach m.sig x y → x ∉ SR → y ∉ SL →
    ∃ z, z ∈ SL ∧ z ∈ SR ∧ OrbReach m.sig x z
  vcount : ((SL.filter fun d => decide (d ∈ SR)).map (m.orbKey m.sig)).toFinset.card = s + 1
  e0_mem : e0 ∈ m.dom
  fdich : ∀ d ∈ m.dom, ¬ OrbReach m.phi e0 d →
    ((∀ y, OrbReach m.phi d y → y ∈ SL) ↔ ¬ ∀ y, OrbReach m.phi d y → y ∈ SR)
  remL : ∃ r ∈ SL, FaceRem m e0 SL r ∧
    ∀ d ∈ SL, FaceRem m e0 SL d → OrbReach (fun z => sigOn m SL (m.alp z)) r d
  remR : ∃ r ∈ SR, FaceRem m e0 SR r ∧
    ∀ d ∈ SR, FaceRem m e0 SR d → OrbReach (fun z => sigOn m SR (m.alp z)) r d

/-- the common darts -/
abbrev cutB (SL SR : List D) : List D := SL.filter fun d => decide (d ∈ SR)

section Count

variable {m : MData D} {SL SR : List D} {s : ℕ} {e0 : D}

theorem CutSplit.mem_cutB (_ : CutSplit m SL SR s e0) {d : D} : d ∈ cutB SL SR ↔ d ∈ SL ∧ d ∈ SR := by
  simp [cutB]

/-- **Vertices:** `V(m) + (s + 1) = V(m^L) + V(m^R)`. -/
theorem CutSplit.vertex_add (hm : m.IsMullin) (hc : CutSplit m SL SR s e0) (trL trR : D → Bool)
    (c1L c2L c1R c2R : D) (vL vR : ℕ) :
    m.orbCount m.sig + (s + 1) =
      (restrict m SL trL c1L c2L vL).orbCount (restrict m SL trL c1L c2L vL).sig +
      (restrict m SR trR c1R c2R vR).orbCount (restrict m SR trR c1R c2R vR).sig := by
  rw [orbCount_sigOn hm hc.subL hc.ndL, orbCount_sigOn hm hc.subR hc.ndR]
  have hV : m.orbCount m.sig = ((m.orbKey m.sig) '' {d | d ∈ m.dom}).ncard :=
    orbCount_eq_ncard_key hm.nodup hm.permOn_sig _ (fun x hx y hy =>
      (orbKey_eq_iff hm.nodup hm.permOn_sig hx hy).symm)
  rw [hV]
  set k := m.orbKey m.sig with hk
  have hfinL : ((k '' {d | d ∈ SL})).Finite := (List.finite_toSet SL).image _
  have hfinR : ((k '' {d | d ∈ SR})).Finite := (List.finite_toSet SR).image _
  have hunion : k '' {d | d ∈ m.dom} = k '' {d | d ∈ SL} ∪ k '' {d | d ∈ SR} := by
    ext n
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rcases hc.cover d hd with h | h
      · exact Or.inl ⟨d, h, rfl⟩
      · exact Or.inr ⟨d, h, rfl⟩
    · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
      · exact ⟨d, hc.subL hd, rfl⟩
      · exact ⟨d, hc.subR hd, rfl⟩
  have hinter : k '' {d | d ∈ SL} ∩ k '' {d | d ∈ SR} = ↑((cutB SL SR).map k).toFinset := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe,
      List.mem_toFinset, List.mem_map, cutB, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
      have hr : OrbReach m.sig x y :=
        (orbKey_eq_iff hm.nodup hm.permOn_sig (hc.subL hx) (hc.subR hy)).1 hxy.symm
      by_cases hxR : x ∈ SR
      · exact ⟨x, ⟨hx, hxR⟩, rfl⟩
      by_cases hyL : y ∈ SL
      · exact ⟨y, ⟨hyL, hy⟩, hxy⟩
      obtain ⟨z, hzL, hzR, hz⟩ := hc.vsplit x hx y hy hr hxR hyL
      refine ⟨z, ⟨hzL, hzR⟩, ?_⟩
      exact ((orbKey_eq_iff hm.nodup hm.permOn_sig (hc.subL hx) (hc.subL hzL)).2 hz).symm
    · rintro ⟨z, ⟨hzL, hzR⟩, rfl⟩
      exact ⟨⟨z, hzL, rfl⟩, ⟨z, hzR, rfl⟩⟩
  have := Set.ncard_union_add_ncard_inter _ _ hfinL hfinR
  rw [← hunion, hinter, Set.ncard_coe_finset, hc.vcount] at this
  omega


/-- **Edges (darts moved by `α̂`):** the two restrictions have `2 s` more such darts than `m`. -/
theorem CutSplit.nfc_add (hnd : m.dom.Nodup) (hc : CutSplit m SL SR s e0) :
    (SL.filter fun d => m.alp d ≠ d).length + (SR.filter fun d => m.alp d ≠ d).length =
      (m.dom.filter fun d => m.alp d ≠ d).length + 2 * s := by
  classical
  rw [← List.toFinset_card_of_nodup (hc.ndL.filter _), ← List.toFinset_card_of_nodup (hc.ndR.filter _),
    ← List.toFinset_card_of_nodup (hnd.filter _)]
  have hndB : (cutB SL SR).Nodup := hc.ndL.filter _
  have h2 := Finset.card_union_add_card_inter (SL.filter fun d => m.alp d ≠ d).toFinset
    (SR.filter fun d => m.alp d ≠ d).toFinset
  have hU : (SL.filter fun d => m.alp d ≠ d).toFinset ∪ (SR.filter fun d => m.alp d ≠ d).toFinset =
      (m.dom.filter fun d => m.alp d ≠ d).toFinset := by
    ext d
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨hc.subL h, h'⟩
      · exact ⟨hc.subR h, h'⟩
    · rintro ⟨h, h'⟩
      rcases hc.cover d h with h1 | h1
      · exact Or.inl ⟨h1, h'⟩
      · exact Or.inr ⟨h1, h'⟩
  have hI : (SL.filter fun d => m.alp d ≠ d).toFinset ∩ (SR.filter fun d => m.alp d ≠ d).toFinset =
      (cutB SL SR).toFinset := by
    ext d
    simp only [Finset.mem_inter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, cutB]
    constructor
    · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, hc.inter_ne d h1 h2⟩, ⟨h2, hc.inter_ne d h1 h2⟩⟩
  rw [hU, hI, List.toFinset_card_of_nodup hndB, hc.inter_len] at h2
  omega


end Count

/-! ### Faces -/

section Faces

variable {m : MData D} {e0 : D}

/-- The darts whose whole face lies in `S` and which are not in the face of `e0`. -/
def faceInner (m : MData D) (e0 : D) (S : List D) : Set D :=
  {d | d ∈ m.dom ∧ ¬ FaceRem m e0 S d}

theorem not_faceRem_iff {S : List D} {d : D} :
    ¬ FaceRem m e0 S d ↔ ¬ OrbReach m.phi e0 d ∧ ∀ y, OrbReach m.phi d y → y ∈ S := by
  unfold FaceRem
  push_neg
  rfl

theorem orbReach_refl (f : D → D) (x : D) : OrbReach f x x := ⟨0, rfl⟩

theorem orbReach_trans {f : D → D} {x y z : D} (h1 : OrbReach f x y) (h2 : OrbReach f y z) :
    OrbReach f x z := reach_trans h1 h2

/-- the face of a non-remaining dart contains no remaining dart -/
theorem notFaceRem_of_reach (hm : m.IsMullin) {S : List D} {x y : D} (hxd : x ∈ m.dom)
    (hx : ¬ FaceRem m e0 S x) (hxy : OrbReach m.phi x y) : ¬ FaceRem m e0 S y := by
  have hyx : OrbReach m.phi y x := hm.permOn_phi.reach_symm hxd hxy
  rw [not_faceRem_iff] at hx ⊢
  refine ⟨fun h => hx.1 (orbReach_trans h hyx), fun z hz => hx.2 z (orbReach_trans hxy hz)⟩


section Side

variable (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) (hα : ∀ x ∈ S, m.alp x ∈ S)
  (tr : D → Bool) (c1 c2 : D) (v : ℕ)
include hm hS hα

/-- along a face of `m` that lies in `S`, the restricted face permutation is the face permutation -/
theorem phiOn_iterate_eq {x : D} (hx : ∀ y, OrbReach m.phi x y → y ∈ S) (k : ℕ) :
    (restrict m S tr c1 c2 v).phi^[k] x = m.phi^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hxd : x ∈ m.dom := by
      have := hx x (orbReach_refl _ _)
      exact hS this
    have hzd : m.phi^[k] x ∈ m.dom := hm.permOn_phi.iterate_mem hxd k
    have hzS : m.phi^[k + 1] x ∈ S := hx _ ⟨k + 1, rfl⟩
    rw [Function.iterate_succ_apply'] at hzS
    rw [restrict_phi]
    exact sigOn_eq_sig hm.permOn_sig (hm.alp_mem hzd) hzS

theorem orbReach_phiOn_iff {x y : D} (hx : ∀ y, OrbReach m.phi x y → y ∈ S) :
    OrbReach (restrict m S tr c1 c2 v).phi x y ↔ OrbReach m.phi x y := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (phiOn_iterate_eq hm hS hα tr c1 c2 v hx k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, phiOn_iterate_eq hm hS hα tr c1 c2 v hx k⟩

/-- **Faces of a restriction:** the faces of `m` inside `S` (other than the external one), plus the
single remaining orbit. -/
theorem orbCount_phi_restrict (hnd : S.Nodup) {r : D} (hrS : r ∈ S) (hr : FaceRem m e0 S r)
    (hrem : ∀ d ∈ S, FaceRem m e0 S d →
      OrbReach (restrict m S tr c1 c2 v).phi r d) :
    (restrict m S tr c1 c2 v).orbCount (restrict m S tr c1 c2 v).phi =
      1 + ((m.orbKey m.phi) '' faceInner m e0 S).ncard := by
  classical
  have hp := permOn_phi_restrict m hm hS hα tr c1 c2 v
  set κ := m.orbKey m.phi with hκ
  let g : D → ℕ := fun d => if FaceRem m e0 S d then 0 else κ d + 1
  have hsymmS : ∀ {x y : D}, x ∈ S → OrbReach (restrict m S tr c1 c2 v).phi x y →
      OrbReach (restrict m S tr c1 c2 v).phi y x := fun hx h => hp.reach_symm hx h
  have hg : ∀ x ∈ (restrict m S tr c1 c2 v).dom, ∀ y ∈ (restrict m S tr c1 c2 v).dom,
      OrbReach (restrict m S tr c1 c2 v).phi x y ↔ g x = g y := by
    intro x hx y hy
    have hx' : x ∈ S := hx
    have hy' : y ∈ S := hy
    by_cases hxr : FaceRem m e0 S x <;> by_cases hyr : FaceRem m e0 S y
    · simp only [g, hxr, hyr, ite_true, iff_true]
      exact orbReach_trans (hsymmS hrS (hrem x hx' hxr)) (hrem y hy' hyr)
    · simp only [g, hxr, hyr, ite_true, ite_false]
      constructor
      · intro h
        exfalso
        have h1 := (orbReach_phiOn_iff hm hS hα tr c1 c2 v (not_faceRem_iff.1 hyr).2).1
          (hsymmS hx' h)
        exact notFaceRem_of_reach hm (hS hy') hyr h1 hxr
      · intro h; omega
    · simp only [g, hxr, hyr, ite_true, ite_false]
      constructor
      · intro h
        exfalso
        have h1 := (orbReach_phiOn_iff hm hS hα tr c1 c2 v (not_faceRem_iff.1 hxr).2).1 h
        exact notFaceRem_of_reach hm (hS hx') hxr h1 hyr
      · intro h; omega
    · simp only [g, hxr, hyr, ite_false]
      have key : OrbReach m.phi x y ↔ κ x = κ y :=
        (orbKey_eq_iff hm.nodup hm.permOn_phi (hS hx') (hS hy')).symm
      rw [orbReach_phiOn_iff hm hS hα tr c1 c2 v (not_faceRem_iff.1 hxr).2, key]
      omega
  rw [orbCount_eq_ncard_key hnd hp g hg]
  have himg : g '' {d | d ∈ (restrict m S tr c1 c2 v).dom} =
      {0} ∪ (fun n => n + 1) '' (κ '' faceInner m e0 S) := by
    ext n
    simp only [Set.mem_image, Set.mem_ofPred_eq, restrict_dom, Set.mem_union, Set.mem_singleton_iff,
      faceInner]
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_cases hdr : FaceRem m e0 S d
      · left; simp [g, hdr]
      · right
        exact ⟨κ d, ⟨d, ⟨hS hd, hdr⟩, rfl⟩, by simp [g, hdr]⟩
    · rintro (rfl | ⟨_, ⟨u, ⟨hud, hur⟩, rfl⟩, rfl⟩)
      · exact ⟨r, hrS, by simp [g, hr]⟩
      · have huS : u ∈ S := (not_faceRem_iff.1 hur).2 u (orbReach_refl _ _)
        exact ⟨u, huS, by simp [g, hur]⟩
  have hfin : (κ '' faceInner m e0 S).Finite :=
    Set.Finite.image _ ((List.finite_toSet m.dom).subset (fun d hd => hd.1))
  have hdisj : Disjoint ({0} : Set ℕ) ((fun n => n + 1) '' (κ '' faceInner m e0 S)) := by
    simp only [Set.disjoint_singleton_left, Set.mem_image]
    rintro ⟨_, _, h⟩
    omega
  rw [himg, Set.ncard_union_eq hdisj (Set.finite_singleton 0) (hfin.image _), Set.ncard_singleton,
    Set.ncard_image_of_injective _ (fun a b h => by simpa using h)]

end Side


section Total

variable {SL SR : List D} {s : ℕ}

/-- **Faces of `m`:** the external face, plus the inner faces on the two sides. -/
theorem CutSplit.orbCount_phi (hm : m.IsMullin) (hc : CutSplit m SL SR s e0) :
    m.orbCount m.phi =
      1 + ((m.orbKey m.phi) '' faceInner m e0 SL).ncard +
        ((m.orbKey m.phi) '' faceInner m e0 SR).ncard := by
  classical
  set κ := m.orbKey m.phi with hκ
  have hF : m.orbCount m.phi = (κ '' {d | d ∈ m.dom}).ncard :=
    orbCount_eq_ncard_key hm.nodup hm.permOn_phi _ (fun x hx y hy =>
      (orbKey_eq_iff hm.nodup hm.permOn_phi hx hy).symm)
  have hfin : ∀ S : List D, (κ '' faceInner m e0 S).Finite := fun S =>
    Set.Finite.image _ ((List.finite_toSet m.dom).subset (fun d hd => hd.1))
  have hkey : ∀ {x y : D}, x ∈ m.dom → y ∈ m.dom → (κ x = κ y ↔ OrbReach m.phi x y) :=
    fun hx hy => orbKey_eq_iff hm.nodup hm.permOn_phi hx hy
  have hdisjLR : Disjoint (κ '' faceInner m e0 SL) (κ '' faceInner m e0 SR) := by
    rw [Set.disjoint_left]
    rintro n ⟨u, ⟨hud, hur⟩, rfl⟩ ⟨v, ⟨hvd, hvr⟩, huv⟩
    have hr : OrbReach m.phi v u := (hkey hvd hud).1 huv
    have hr' : OrbReach m.phi u v := hm.permOn_phi.reach_symm hvd hr
    have hu := not_faceRem_iff.1 hur
    have hv := not_faceRem_iff.1 hvr
    have hdu := hc.fdich u hud hu.1
    have hSL : ∀ y, OrbReach m.phi u y → y ∈ SL := hu.2
    have hSR : ∀ y, OrbReach m.phi u y → y ∈ SR := fun y hy => hv.2 y (orbReach_trans hr hy)
    exact (hdu.1 hSL) hSR
  have hdisj0 : Disjoint ({κ e0} : Set ℕ)
      (κ '' faceInner m e0 SL ∪ κ '' faceInner m e0 SR) := by
    rw [Set.disjoint_singleton_left]
    rintro (⟨u, ⟨hud, hur⟩, hu⟩ | ⟨u, ⟨hud, hur⟩, hu⟩) <;>
    · apply hur
      left
      exact (hkey hc.e0_mem hud).1 hu.symm
  have himg : κ '' {d | d ∈ m.dom} =
      {κ e0} ∪ (κ '' faceInner m e0 SL ∪ κ '' faceInner m e0 SR) := by
    ext n
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_cases h0 : OrbReach m.phi e0 d
      · left; exact ((hkey hc.e0_mem hd).2 h0).symm
      · right
        by_cases hL : ∀ y, OrbReach m.phi d y → y ∈ SL
        · left
          exact ⟨d, ⟨hd, not_faceRem_iff.2 ⟨h0, hL⟩⟩, rfl⟩
        · right
          have hR : ∀ y, OrbReach m.phi d y → y ∈ SR := by
            by_contra hR
            exact hL ((hc.fdich d hd h0).2 hR)
          exact ⟨d, ⟨hd, not_faceRem_iff.2 ⟨h0, hR⟩⟩, rfl⟩
    · rintro (rfl | ⟨u, ⟨hud, _⟩, rfl⟩ | ⟨u, ⟨hud, _⟩, rfl⟩)
      · exact ⟨e0, hc.e0_mem, rfl⟩
      · exact ⟨u, hud, rfl⟩
      · exact ⟨u, hud, rfl⟩
  rw [hF, himg, Set.ncard_union_eq hdisj0 (Set.finite_singleton _) ((hfin SL).union (hfin SR)),
    Set.ncard_union_eq hdisjLR (hfin SL) (hfin SR), Set.ncard_singleton]
  omega

end Total

end Faces


/-! ### Euler additivity -/

section EulerAdd

variable {m mL mR : MData D} {SL SR : List D} {s : ℕ} {e0 : D}

theorem rotSys_restrict (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) (hnd : S.Nodup)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    RotSys (restrict m S tr c1 c2 v) :=
  ⟨hnd, hα, fun d hd => hm.alp_alp (hS hd), permOn_sigOn m hm hS tr c1 c2 v⟩

theorem rotSys_of_isMullin (hm : m.IsMullin) : RotSys m :=
  ⟨hm.nodup, fun d hd => hm.alp_mem hd, fun d hd => hm.alp_alp hd, hm.permOn_sig⟩

/-- **Euler additivity** (generic form, under the sector package `CutSplit`): with
`V = #σ-orbits`, `E = #{darts moved by α̂} / 2`, `F = #φ-orbits`, the cut along `s` common edges
satisfies `V + (s + 1) = V_L + V_R`, `E + s = E_L + E_R`, `F + 1 = F_L + F_R`. -/
theorem euler_add {trL trR : D → Bool} {c1L c2L c1R c2R : D} {vL vR : ℕ} (hm : m.IsMullin)
    (hc : CutSplit m SL SR s e0)
    (hL : mL = restrict m SL trL c1L c2L vL) (hR : mR = restrict m SR trR c1R c2R vR) :
    m.orbCount m.sig + (s + 1) = mL.orbCount mL.sig + mR.orbCount mR.sig ∧
    ((m.dom.filter fun d => m.alp d ≠ d).length / 2 + s =
      (mL.dom.filter fun d => mL.alp d ≠ d).length / 2 +
        (mR.dom.filter fun d => mR.alp d ≠ d).length / 2) ∧
    m.orbCount m.phi + 1 = mL.orbCount mL.phi + mR.orbCount mR.phi := by
  subst hL hR
  refine ⟨hc.vertex_add hm trL trR c1L c2L c1R c2R vL vR, ?_, ?_⟩
  · have h1 := hc.nfc_add hm.nodup
    have hev := (rotSys_restrict hm hc.subL hc.ndL hc.alpL trL c1L c2L vL).two_dvd_nfcOf
    have hev' : 2 ∣ (SL.filter fun d => m.alp d ≠ d).length := hev
    show (m.dom.filter fun d => m.alp d ≠ d).length / 2 + s =
      (SL.filter fun d => m.alp d ≠ d).length / 2 + (SR.filter fun d => m.alp d ≠ d).length / 2
    omega
  · obtain ⟨rL, hrLS, hrL, hremL⟩ := hc.remL
    obtain ⟨rR, hrRS, hrR, hremR⟩ := hc.remR
    have h1 := orbCount_phi_restrict hm hc.subL hc.alpL trL c1L c2L vL hc.ndL hrLS hrL hremL
    have h2 := orbCount_phi_restrict hm hc.subR hc.alpR trR c1R c2R vR hc.ndR hrRS hrR hremR
    have h3 := hc.orbCount_phi hm
    omega

/-- **Euler characteristic of the cut maps.**  If `m` is a Mullin datum (`χ(m) = 2`) cut along a
`CutSplit` into two connected restrictions, then both pieces have `χ = 2` (conjunct 3 of
`IsMullin`): additivity (`euler_add`) gives `χ(m^L) + χ(m^R) = χ(m) + 2 = 4`, and DLQG1's bound
`χ ≤ 2` for connected rotation systems (`RotSys.orbCount_sig_add_phi_le`) forces equality. -/
theorem isMullin_euler_of_add {trL trR : D → Bool} {c1L c2L c1R c2R : D} {vL vR : ℕ}
    (hm : m.IsMullin) (hc : CutSplit m SL SR s e0)
    (hL : mL = restrict m SL trL c1L c2L vL) (hR : mR = restrict m SR trR c1R c2R vR)
    (hcL : RConn mL) (hcR : RConn mR) :
    ((mL.orbCount mL.sig : ℤ) - ((mL.dom.filter fun d => mL.alp d ≠ d).length / 2 : ℕ) +
        mL.orbCount mL.phi = 2) ∧
    ((mR.orbCount mR.sig : ℤ) - ((mR.dom.filter fun d => mR.alp d ≠ d).length / 2 : ℕ) +
        mR.orbCount mR.phi = 2) := by
  obtain ⟨hV, hE, hF⟩ := euler_add hm hc hL hR
  have hrL : RotSys mL := hL ▸ rotSys_restrict hm hc.subL hc.ndL hc.alpL trL c1L c2L vL
  have hrR : RotSys mR := hR ▸ rotSys_restrict hm hc.subR hc.ndR hc.alpR trR c1R c2R vR
  have hbL := orbCount_sig_add_phi_le hrL hcL
  have hbR := orbCount_sig_add_phi_le hrR hcR
  have hχ : (m.orbCount m.sig : ℤ) - ((m.dom.filter fun d => m.alp d ≠ d).length / 2 : ℕ) +
      m.orbCount m.phi = 2 := hm.2.2.1
  unfold nfcOf at hbL hbR
  omega

end EulerAdd


/-! ### Non-vacuity of `CutSplit` -/

section NonVacuity

variable {m : MData D}

/-- **Non-vacuity of `CutSplit`.**  The degenerate real cut in which the geodesic `P` is the whole
map (the Mullin map is a tree, e.g. of the walks `W^k`, `k ≥ 1`, where `ba = P` and `m^L = m^R = m`):
`SL = SR = dom`, `s = |dom| / 2`, `e0 = c¹`. -/
theorem cutSplit_of_tree (hm : m.IsMullin) (ht : ∀ d ∈ m.dom, m.tree d = true) :
    CutSplit m m.dom m.dom (m.dom.length / 2) m.c1 := by
  classical
  have hrs := rotSys_of_isMullin hm
  have hnf : ∀ d ∈ m.dom, m.alp d ≠ d := fun d hd => hm.alp_ne_of_tree hd (ht d hd)
  have hfilt : (m.dom.filter fun d => m.alp d ≠ d) = m.dom :=
    List.filter_eq_self.2 (fun d hd => by simpa using hnf d hd)
  have hev : 2 ∣ m.dom.length := by
    have := hrs.two_dvd_nfcOf
    unfold nfcOf at this
    rwa [hfilt] at this
  have hlen : m.dom.length = 2 * (m.dom.length / 2) := by omega
  have hV : m.orbCount m.sig = m.dom.length / 2 + 1 := by
    have := hm.card_tree
    rw [List.filter_eq_self.2 (fun d hd => by simpa using ht d hd)] at this
    omega
  have hF : m.orbCount m.phi = 1 := by
    have h3 : (m.orbCount m.sig : ℤ) - ((m.dom.filter fun d => m.alp d ≠ d).length / 2 : ℕ) +
        m.orbCount m.phi = 2 := hm.2.2.1
    rw [hfilt] at h3
    omega
  have hreach : ∀ d ∈ m.dom, OrbReach m.phi m.c1 d := by
    intro d hd
    have h1 : m.orbCount m.phi = ((m.orbKey m.phi) '' {d | d ∈ m.dom}).ncard :=
      orbCount_eq_ncard_key hm.nodup hm.permOn_phi _ (fun x hx y hy =>
        (orbKey_eq_iff hm.nodup hm.permOn_phi hx hy).symm)
    rw [hF] at h1
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h1.symm
    have hc1 : m.orbKey m.phi m.c1 = a := by
      have : m.orbKey m.phi m.c1 ∈ ((m.orbKey m.phi) '' {d | d ∈ m.dom}) := ⟨m.c1, hm.c1_mem, rfl⟩
      rw [ha] at this; exact this
    have hd' : m.orbKey m.phi d = a := by
      have : m.orbKey m.phi d ∈ ((m.orbKey m.phi) '' {d | d ∈ m.dom}) := ⟨d, hd, rfl⟩
      rw [ha] at this; exact this
    exact (orbKey_eq_iff hm.nodup hm.permOn_phi hm.c1_mem hd).1 (hc1.trans hd'.symm)
  have hrem : ∃ r ∈ m.dom, FaceRem m m.c1 m.dom r ∧ ∀ d ∈ m.dom, FaceRem m m.c1 m.dom d →
      OrbReach (fun z => sigOn m m.dom (m.alp z)) r d := by
    refine ⟨m.c1, hm.c1_mem, Or.inl (orbReach_refl _ _), fun d hd _ => ?_⟩
    exact (orbReach_phiOn_iff hm (fun x hx => hx) (fun x hx => hm.alp_mem hx) m.tree m.c1 m.c2
      m.vidx (fun y ⟨k, hk⟩ => hk ▸ hm.permOn_phi.iterate_mem hm.c1_mem k)).2 (hreach d hd)
  refine ⟨fun d hd => hd, fun d hd => hd, hm.nodup, hm.nodup, fun x hx => hm.alp_mem hx,
    fun x hx => hm.alp_mem hx, fun d hd => Or.inl hd, ?_, fun d hd _ => hnf d hd, ?_, ?_, ?_,
    hm.c1_mem, ?_, ?_, ?_⟩
  · have := List.length_pos_iff.2 (List.ne_nil_of_mem hm.c1_mem); omega
  · rw [List.filter_eq_self.2 (fun d hd => by simpa using hd)]; omega
  · intro x hx y hy _ hxR; exact absurd hx hxR
  · rw [List.filter_eq_self.2 (fun d hd => by simpa using hd), ← length_eraseDups_eq_card]
    exact hV.trans rfl
  · intro d hd h0; exact absurd (hreach d hd) h0
  · exact hrem
  · exact hrem

end NonVacuity

end DirectedUST.Mullin
