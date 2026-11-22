module

public import DirectedUST.Internal.Lemma219.CutMullinCut
public import DirectedUST.Infrastructure.Mullin.Geodesic.EulerAdd

/-!
# The weak sector package and the face count (packet LG14, part 2)

`CutSplit0` is `CutSplit` of `EulerAdd` without the two single-orbit fields `remL`, `remR`; for it the
vertex, edge and face counts of `EulerAdd` are re-proved verbatim.  `orbCount_phi_restrict_ge` is a
lower bound for the number of faces of a restriction that does not need the single-orbit property.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Weak

variable {D : Type} [DecidableEq D]

/-- the sector package of `CutSplit` without the two single-orbit fields `remL`, `remR` (these are
derived from the Euler bound in `IsCut.cutSplit`) -/
structure CutSplit0 (m : MData D) (SL SR : List D) (s : ℕ) (e0 : D) : Prop where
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

section Count0

variable {m : MData D} {SL SR : List D} {s : ℕ} {e0 : D}

theorem CutSplit0.mem_cutB (_ : CutSplit0 m SL SR s e0) {d : D} : d ∈ cutB SL SR ↔ d ∈ SL ∧ d ∈ SR := by
  simp [cutB]

/-- **Vertices:** `V(m) + (s + 1) = V(m^L) + V(m^R)`. -/
theorem CutSplit0.vertex_add (hm : m.IsMullin) (hc : CutSplit0 m SL SR s e0) (trL trR : D → Bool)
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
theorem CutSplit0.nfc_add (hnd : m.dom.Nodup) (hc : CutSplit0 m SL SR s e0) :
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

end Count0

section Faces0

variable {m : MData D} {e0 : D} {SL SR : List D} {s : ℕ}

/-- **Faces of `m`:** the external face, plus the inner faces on the two sides. -/
theorem CutSplit0.orbCount_phi (hm : m.IsMullin) (hc : CutSplit0 m SL SR s e0) :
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

end Faces0


section FaceGe

variable {m : MData D} {e0 : D}

/-- the number of orbits is at least the number of values of an orbit-invariant function -/
theorem orbCount_ge_of_inv {m' : MData D} {f : D → D} (hnd : m'.dom.Nodup) (hp : PermOn m' f)
    (g : D → ℕ) (hg : ∀ x ∈ m'.dom, ∀ y ∈ m'.dom, OrbReach f x y → g x = g y) :
    (g '' {d | d ∈ m'.dom}).ncard ≤ m'.orbCount f := by
  classical
  set κ := m'.orbKey f with hκ
  rw [orbCount_eq_ncard_key hnd hp κ (fun x hx y hy => (orbKey_eq_iff hnd hp hx hy).symm)]
  have hfin : (κ '' {d | d ∈ m'.dom}).Finite := (List.finite_toSet _).image _
  let F : ℕ → ℕ := fun v => if hv : ∃ d, d ∈ m'.dom ∧ g d = v then κ (Classical.choose hv) else 0
  have hF : ∀ v, (∃ d, d ∈ m'.dom ∧ g d = v) → ∃ hv : (∃ d, d ∈ m'.dom ∧ g d = v),
      F v = κ (Classical.choose hv) ∧ Classical.choose hv ∈ m'.dom ∧ g (Classical.choose hv) = v := by
    intro v hv
    exact ⟨hv, by simp [F, hv], (Classical.choose_spec hv).1, (Classical.choose_spec hv).2⟩
  refine Set.ncard_le_ncard_of_injOn F ?_ ?_ hfin
  · rintro v ⟨d, hd, rfl⟩
    obtain ⟨hv, hFv, hdm, -⟩ := hF (g d) ⟨d, hd, rfl⟩
    exact ⟨Classical.choose hv, hdm, hFv.symm⟩
  · rintro v ⟨d, hd, rfl⟩ v' ⟨d', hd', rfl⟩ heq
    obtain ⟨hv, hFv, hdm, hgv⟩ := hF (g d) ⟨d, hd, rfl⟩
    obtain ⟨hv', hFv', hdm', hgv'⟩ := hF (g d') ⟨d', hd', rfl⟩
    rw [hFv, hFv'] at heq
    have := (orbKey_eq_iff hnd hp hdm hdm').1 heq
    obtain ⟨k, hk⟩ := this
    have h1 := hg _ hdm _ hdm' ⟨k, hk⟩
    rw [← hgv, ← hgv', h1]

open Classical in
/-- **Faces of a restriction, lower bound:** the faces of `m` inside `S` (other than the external
one), one orbit for the remaining darts, and one more if the remaining darts are not all in one
orbit. -/
theorem orbCount_phi_restrict_ge (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) (hnd : S.Nodup) {r : D}
    (hrS : r ∈ S) (hr : FaceRem m e0 S r) :
    1 + ((m.orbKey m.phi) '' faceInner m e0 S).ncard +
        (if ∃ d ∈ S, FaceRem m e0 S d ∧ ¬ OrbReach (restrict m S tr c1 c2 v).phi r d then 1 else 0) ≤
      (restrict m S tr c1 c2 v).orbCount (restrict m S tr c1 c2 v).phi := by
  classical
  have hp := permOn_phi_restrict m hm hS hα tr c1 c2 v
  set κ := m.orbKey m.phi with hκ
  set m' := restrict m S tr c1 c2 v with hm'
  let g : D → ℕ := fun d => if FaceRem m e0 S d then (if OrbReach m'.phi r d then 0 else 1) else κ d + 2
  have hsymmS : ∀ {x y : D}, x ∈ S → OrbReach m'.phi x y → OrbReach m'.phi y x :=
    fun hx h => hp.reach_symm hx h
  have hg : ∀ x ∈ m'.dom, ∀ y ∈ m'.dom, OrbReach m'.phi x y → g x = g y := by
    intro x hx y hy hxy
    have hx' : x ∈ S := hx
    have hy' : y ∈ S := hy
    by_cases hxr : FaceRem m e0 S x
    · have hyr : FaceRem m e0 S y := by
        by_contra hyr
        have h1 := (orbReach_phiOn_iff hm hS hα tr c1 c2 v (not_faceRem_iff.1 hyr).2).1
          (hsymmS hx' hxy)
        exact notFaceRem_of_reach hm (hS hy') hyr h1 hxr
      simp only [g, hxr, hyr, ite_true]
      have : OrbReach m'.phi r x ↔ OrbReach m'.phi r y :=
        ⟨fun h => orbReach_trans h hxy, fun h => orbReach_trans h (hsymmS hx' hxy)⟩
      simp only [this]
    · have hyr : ¬ FaceRem m e0 S y := by
        intro hyr
        have h1 := (orbReach_phiOn_iff hm hS hα tr c1 c2 v (not_faceRem_iff.1 hxr).2).1 hxy
        exact notFaceRem_of_reach hm (hS hx') hxr h1 hyr
      simp only [g, hxr, hyr, ite_false]
      have key : OrbReach m.phi x y ↔ κ x = κ y :=
        (orbKey_eq_iff hm.nodup hm.permOn_phi (hS hx') (hS hy')).symm
      have := key.1 ((orbReach_phiOn_iff hm hS hα tr c1 c2 v (not_faceRem_iff.1 hxr).2).1 hxy)
      rw [this]
  have hle := orbCount_ge_of_inv hnd hp g hg
  refine le_trans ?_ hle
  have hfin : ((κ '' faceInner m e0 S)).Finite :=
    Set.Finite.image _ ((List.finite_toSet m.dom).subset (fun d hd => hd.1))
  have hfin2 : ((fun n => n + 2) '' (κ '' faceInner m e0 S)).Finite := hfin.image _
  have hgfin : (g '' {d | d ∈ m'.dom}).Finite := (List.finite_toSet _).image _
  set A : Set ℕ := {0} ∪ (fun n => n + 2) '' (κ '' faceInner m e0 S) with hA
  have hAsub : A ⊆ g '' {d | d ∈ m'.dom} := by
    intro n hn
    rcases hn with rfl | ⟨_, ⟨u, ⟨hud, hur⟩, rfl⟩, rfl⟩
    · exact ⟨r, hrS, by simp [g, hr, orbReach_refl]⟩
    · have huS : u ∈ S := (not_faceRem_iff.1 hur).2 u (orbReach_refl _ _)
      exact ⟨u, huS, by simp [g, hur]⟩
  have hdisj : Disjoint ({0} : Set ℕ) ((fun n => n + 2) '' (κ '' faceInner m e0 S)) := by
    simp only [Set.disjoint_singleton_left, Set.mem_image]
    rintro ⟨_, _, h⟩
    omega
  have hAcard : A.ncard = 1 + (κ '' faceInner m e0 S).ncard := by
    rw [hA, Set.ncard_union_eq hdisj (Set.finite_singleton 0) hfin2, Set.ncard_singleton,
      Set.ncard_image_of_injective _ (fun a b h => by simpa using h)]
  split_ifs with hex
  · obtain ⟨d, hdS, hdr, hdn⟩ := hex
    have h1 : (1 : ℕ) ∈ g '' {d | d ∈ m'.dom} := ⟨d, hdS, by simp [g, hdr, hdn]⟩
    have h1A : (1 : ℕ) ∉ A := by
      rintro (h | ⟨_, _, h⟩)
      · simp at h
      · simp at h
    have hsub : insert 1 A ⊆ g '' {d | d ∈ m'.dom} := Set.insert_subset h1 hAsub
    have := Set.ncard_le_ncard hsub hgfin
    rw [Set.ncard_insert_of_notMem h1A ((Set.finite_singleton 0).union hfin2)] at this
    omega
  · have := Set.ncard_le_ncard hAsub hgfin
    omega

end FaceGe

end Weak

end DirectedUST.Internal
