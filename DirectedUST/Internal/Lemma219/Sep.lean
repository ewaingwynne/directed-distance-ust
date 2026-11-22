module

public import DirectedUST.Internal.Lemma219.Sets
public import DirectedUST.Internal.Lemma219.Vertex
public import DirectedUST.Internal.Lemma219.Arc
public import DirectedUST.Internal.Lemma219.ArcSector
public import DirectedUST.Internal.Lemma219.Sector
public import DirectedUST.Frozen.Geodesic.LeftGeodesicMap
public import DirectedUST.Frozen.Geodesic.RightGeodesicMap

/-!
# The sector structure of the geodesic cut, the separation SEP-LR and the vertex correspondence
(packet LG12)

For `w ∈ A_{ℓ,r}` with leftmost geodesic `P`, the Mullin map `m = (ofWalk w).toData` and its cut
maps `m^L`, `m^R` (restrictions of the rotation `σ̂` to the dart sets `DL`, `DR`, Definition 2.15):

* `vertex_corr_left`, `vertex_corr_right` (**vertex correspondence**): two darts of `m^L` (`m^R`)
  are at one vertex of `m^L` (`m^R`) iff they have the same `tailM`, i.e. are at one vertex of `m`.
  The vertices of the cut maps are the `tailM`-classes, and distinct classes stay distinct.
* `sep_lr` (**SEP-LR**): a vertex that carries a left-only dart and a right-only dart is a vertex of
  `P` (the vertices of `P`: the tails of its darts and the head of the last one).  In fact only the
  hypotheses `x ∈ DL`, `y ∉ DL` are used: off `P`, `DL` is all or nothing at a vertex.
* `sig_glue` (**σ-glue**): the rotation of `m` is read off the two restricted rotations.

**Deviation from the design (Appendix A).**  `sig_glue` there says
`σ̂ x = if x ∈ mR.dom ∧ (x ∈ P ∨ x ∉ mL.dom) then mR.sig x else mL.sig x`.  This is false at the two
corners of the cut, where the rotation of `m` passes from one cut map to the other: at
`x²` for `x = α̂ b_ℓ` the rotation continues in the right block (`σ̂ x = mR.c2`, whereas `mL.sig x`
wraps around to `α̂ p_s`), and at `x¹` for the predecessor `x` of `b_1 = c¹` the rotation
continues in the left block (`σ̂ x = mL.c1`, whereas `mR.sig x` wraps around to `p_1`).
Smallest counterexample:
`w = [n1, n2]` (`P = ba = [inl 2]`, `x = inl 3`, `σ̂ x = inr 2 = mR.c2 ≠ mL.sig x = inl 3`).  The
corrected statement `sig_glue` has the two exceptional cases first (`mL.sigInv mL.c2 = α̂ b_ℓ` and
`mR.sigInv mR.c1 = σ̂⁻¹ c¹`).  Checked exhaustively on all `A`-walks of length ≤ 7 (nondegenerate
ones: 1 960 of length 7), with the BFS distance in place of `MullinVertex.dist`.

The proofs use the generic sector lemmas of `Sector.lean` (`BA`, `glue_left_step`,
`glue_right_step`, the two corners).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

/-- the cut maps are proper exactly in the nondegenerate branch of the definition -/
theorem cutMaps_proper_data (w : List Step) {mL : MData MDart}
    (hL : leftGeodesicMap w = .proper mL) :
    ∃ (P : List MDart) (b1 bl p1 pl : MDart), leftmostGeodesic w = some P ∧
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).head? = some b1 ∧
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).getLast? = some bl ∧
      P.head? = some p1 ∧ P.getLast? = some pl := by
  unfold leftGeodesicMap geodesicCutMaps at hL
  rcases hP : leftmostGeodesic w with _ | P
  · rw [hP] at hL
    simp at hL
  · rw [hP] at hL
    simp only at hL
    rcases hb1 :
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).head? with _ | b1
    · rw [hb1] at hL; simp at hL
    rcases hbl :
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).getLast? with _ | bl
    · rw [hbl] at hL; simp at hL
    rcases hp1 : P.head? with _ | p1
    · rw [hp1] at hL; simp at hL
    rcases hpl : P.getLast? with _ | pl
    · rw [hpl] at hL; simp at hL
    refine ⟨P, b1, bl, p1, pl, rfl, ?_, ?_, ?_, ?_⟩ <;> first | rfl | assumption


theorem ofWalk_ne_nil_of_leftProper (w : List Step) {mL : MData MDart}
    (hL : leftGeodesicMap w = .proper mL) : w ≠ [] := by
  rintro rfl
  obtain ⟨P, b1, bl, p1, pl, hP, -, -, hp1, -⟩ := cutMaps_proper_data [] hL
  have h0 : leftmostGeodesic ([] : List Step) = some [] :=
    leftmostGeodesic_unfold_zero (len := 0)
      (by rw [u_ofWalk_nil]; exact dist_self [] (Or.inl rfl)) rfl
  rw [h0] at hP
  obtain rfl := (Option.some.inj hP).symm
  simp at hp1

theorem leftCut_eq (w : List Step) {mL : MData MDart} (hL : leftGeodesicMap w = .proper mL) :
    ∃ (P : List MDart) (b1 bl : MDart), leftmostGeodesic w = some P ∧
      mL = restrict (MullinTriangulation.ofWalk w).toData
          (leftDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
          (MullinTriangulation.ofWalk w).inT b1
          (sigOn (MullinTriangulation.ofWalk w).toData
            (leftDarts (MullinTriangulation.ofWalk w)
              ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
            ((MullinTriangulation.ofWalk w).alp bl)) (MullinTriangulation.ofWalk w).lst.length := by
  obtain ⟨P, b1, bl, p1, pl, hP, hb1, hbl, hp1, hpl⟩ := cutMaps_proper_data w hL
  refine ⟨P, b1, bl, hP, ?_⟩
  have := geodesicCutMaps_eq w P hP hb1 hbl hp1 hpl
  unfold leftGeodesicMap at hL
  rw [this] at hL
  exact (MMap.proper.inj hL).symm


theorem sameVtx_restrict_iff (w : List Step) (hw : w ≠ []) {S : List MDart}
    (hS : S ⊆ (MullinTriangulation.ofWalk w).mdarts) (tr : MDart → Bool) (c1 c2 : MDart) (v : ℕ)
    {x y : MDart} (hx : x ∈ S) (hy : y ∈ S) :
    SameVtx (restrict (MullinTriangulation.ofWalk w).toData S tr c1 c2 v) x y ↔
      (MullinTriangulation.ofWalk w).tailM x = (MullinTriangulation.ofWalk w).tailM y := by
  have hm := ofWalk_isMullin w hw
  have h1 : SameVtx (restrict (MullinTriangulation.ofWalk w).toData S tr c1 c2 v) x y ↔
      y ∈ S ∧ y ∈ (MullinTriangulation.ofWalk w).toData.orbit
        (MullinTriangulation.ofWalk w).toData.sig x :=
    orbit_sigOn _ hm hS hx tr c1 c2 v
  rw [h1, ← sameVtx_iff_tailM hw (hS hx) (hS hy)]
  exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

/-- vertex correspondence for the left cut map -/
theorem vertex_corr_left (w : List Step) (ℓ r : ℕ) (_hw : IsA ℓ r w) {m : MData MDart}
    (hL : leftGeodesicMap w = .proper m) {x y : MDart} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    SameVtx m x y ↔
      (MullinTriangulation.ofWalk w).tailM x = (MullinTriangulation.ofWalk w).tailM y := by
  obtain ⟨P, b1, bl, hP, rfl⟩ := leftCut_eq w hL
  exact sameVtx_restrict_iff w (ofWalk_ne_nil_of_leftProper w hL) (leftDarts_subset _ _)
    _ _ _ _ hx hy

theorem rightCut_cases (w : List Step) {mR : MData MDart} (hR : rightGeodesicMap w = .proper mR) :
    (w ≠ [] ∧ mR = (MullinTriangulation.ofWalk w).toData) ∨
    ∃ (P : List MDart) (p1 pl : MDart), w ≠ [] ∧ leftmostGeodesic w = some P ∧
      mR = restrict (MullinTriangulation.ofWalk w).toData
          (rightDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
          (fun y => (MullinTriangulation.ofWalk w).inT y ||
            (P.map (MullinTriangulation.ofWalk w).edgeId).contains
              ((MullinTriangulation.ofWalk w).edgeId y)) p1
          (sigOn (MullinTriangulation.ofWalk w).toData
            (rightDarts (MullinTriangulation.ofWalk w)
              ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
            ((MullinTriangulation.ofWalk w).alp pl)) P.length := by
  have hmm : mullinMap w = .proper mR → w ≠ [] ∧ mR = (MullinTriangulation.ofWalk w).toData := by
    intro h
    unfold mullinMap at h
    by_cases hw : w.isEmpty = true
    · simp [hw] at h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨by simpa using hw, (MMap.proper.inj h).symm⟩
  by_cases hdeg : ∃ (P : List MDart) (b1 bl p1 pl : MDart), leftmostGeodesic w = some P ∧
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).head? = some b1 ∧
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).getLast? = some bl ∧
      P.head? = some p1 ∧ P.getLast? = some pl
  · obtain ⟨P, b1, bl, p1, pl, hP, hb1, hbl, hp1, hpl⟩ := hdeg
    right
    refine ⟨P, p1, pl, ?_, hP, ?_⟩
    · rintro rfl
      have h0 : leftmostGeodesic ([] : List Step) = some [] :=
        leftmostGeodesic_unfold_zero (len := 0)
          (by rw [u_ofWalk_nil]; exact dist_self [] (Or.inl rfl)) rfl
      rw [h0] at hP
      obtain rfl := (Option.some.inj hP).symm
      simp at hp1
    have := geodesicCutMaps_eq w P hP hb1 hbl hp1 hpl
    unfold rightGeodesicMap at hR
    rw [this] at hR
    exact (MMap.proper.inj hR).symm
  · left
    apply hmm
    unfold rightGeodesicMap geodesicCutMaps at hR
    rcases hP : leftmostGeodesic w with _ | P
    · rw [hP] at hR; simpa using hR
    · rw [hP] at hR
      simp only at hR
      rcases hb1 :
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).head? with _ | b1
      · rw [hb1] at hR; simpa using hR
      rcases hbl :
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).getLast? with _ | bl
      · rw [hbl] at hR; simpa using hR
      rcases hp1 : P.head? with _ | p1
      · rw [hp1] at hR; simpa using hR
      rcases hpl : P.getLast? with _ | pl
      · rw [hpl] at hR; simpa using hR
      exact absurd ⟨P, b1, bl, p1, pl, hP, hb1, hbl, hp1, hpl⟩ hdeg

/-- vertex correspondence for the right cut map -/
theorem vertex_corr_right (w : List Step) (ℓ r : ℕ) (_hw : IsA ℓ r w) {m : MData MDart}
    (hR : rightGeodesicMap w = .proper m) {x y : MDart} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    SameVtx m x y ↔
      (MullinTriangulation.ofWalk w).tailM x = (MullinTriangulation.ofWalk w).tailM y := by
  rcases rightCut_cases w hR with ⟨hw, rfl⟩ | ⟨P, p1, pl, hw, hP, rfl⟩
  · exact sameVtx_iff_tailM hw hx hy
  · exact sameVtx_restrict_iff w hw (rightDarts_subset _ _) _ _ _ _ hx hy


/-! ### The generic data of the real objects -/

theorem toData_geo (ℓ r : ℕ) {w : List Step} (hw : IsA ℓ r w) (hne : w ≠ []) {P : List MDart}
    (hP : leftmostGeodesic w = some P) :
    IsPath12 (MullinTriangulation.ofWalk w).toData P ∧
      PSimple (ofWalk_isMullin w hne) P ∧
      ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts := by
  obtain ⟨m, hm, hgeo⟩ := leftmostGeodesic_isGeo ℓ r w hw hne hP
  have hm' : m = (MullinTriangulation.ofWalk w).toData := by
    have : mullinMap w = .proper (MullinTriangulation.ofWalk w).toData := by
      simp [mullinMap, hne]
    rw [this] at hm
    exact (MMap.proper.inj hm).symm
  subst hm'
  refine ⟨hgeo.1, pSimple_of_isGeo12 _ hgeo, fun x hx => ?_⟩
  exact mem_dom_of_mem_orient (hgeo.1.1.1 x hx)


theorem baDarts_eq' (w : List Step) :
    ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart) =
      (MullinTriangulation.ofWalk w).toData.baSeg := baDarts_eq w

/-- **SEP-LR** (export to CM): a vertex that carries a left-only dart and a right-only dart lies on
`P`; the vertices are the `tailM`-classes.  (Only the hypotheses on `x` being in `DL` and `y` not
being in `DL` are used.) -/
theorem sep_lr (w : List Step) (P : List MDart) (ℓ r : ℕ) (hw : IsA ℓ r w)
    (hP : leftmostGeodesic w = some P) {x y : MDart}
    (hxL : x ∈ leftDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
    (_hxR : x ∉ rightDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
    (hyR : y ∈ rightDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
    (hyL : y ∉ leftDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
    (hv : (MullinTriangulation.ofWalk w).tailM x = (MullinTriangulation.ofWalk w).tailM y) :
    (MullinTriangulation.ofWalk w).tailM x ∈ P.map (MullinTriangulation.ofWalk w).tailM ++
      (P.getLast?.map (MullinTriangulation.ofWalk w).headM).toList := by
  by_cases hne : w = []
  · subst hne
    have h0 : (MullinTriangulation.ofWalk ([] : List Step)).mdarts = [] := rfl
    simp [leftDarts, h0] at hxL
  have hM := ofWalk_isMullin w hne
  obtain ⟨hPath, hS, hPm⟩ := toData_geo ℓ r hw hne hP
  have hxd : x ∈ (MullinTriangulation.ofWalk w).mdarts := leftDarts_subset _ _ x hxL
  have hyd : y ∈ (MullinTriangulation.ofWalk w).mdarts := rightDarts_subset _ _ y hyR
  have hba := baDarts_eq' w
  rw [hba] at hxL hyL
  rw [mem_leftDarts_iff_leftDartSet (ofWalk_wf w) hM hPm hxd] at hxL
  rw [mem_leftDarts_iff_leftDartSet (ofWalk_wf w) hM hPm hyd] at hyL
  rcases eq_or_ne P [] with hP0 | hPne
  · exfalso
    subst hP0
    -- `P = []`: then `ba = []` and `R̂ = ` everything
    have hsv := hPath.2.2.2 rfl
    have hL0 : (MullinTriangulation.ofWalk w).toData.baSeg.length = 0 := by
      have := (sameVtx_iff_vt hM hM.c1_mem hM.c2_mem).1 hsv
      have h2 : uv hM 0 = uv hM (MullinTriangulation.ofWalk w).toData.baSeg.length := by
        rw [uv_last hM]; exact this
      exact (uv_inj hM (Nat.zero_le _) le_rfl h2).symm
    have hb0 : (MullinTriangulation.ofWalk w).toData.baSeg = [] := List.length_eq_zero_iff.1 hL0
    have hall := Lens.freach_P_all hM hPath hS (fc hM x)
    unfold leftDartSet at hxL
    rw [hb0] at hxL
    simp only [List.nil_append, List.not_mem_nil, false_or] at hxL
    exact hxL (by unfold RFaces; simpa using hall)
  · obtain ⟨i, hi, hiv⟩ := sep_lr_gen hM hPath hPne hS hxd hyd hxL hyL
      ((sameVtx_iff_vt hM hxd hyd).1 ((sameVtx_iff_tailM hne hxd hyd).2 hv))
    have hn : 0 < P.length := List.length_pos_iff.2 hPne
    rcases hi.lt_or_eq with hlt | heq
    · rw [pv_lt hM hlt] at hiv
      have h1 := (sameVtx_iff_tailM hne (hPm _ (qd_mem _ hlt)) hxd).1
        ((sameVtx_iff_vt hM (hPm _ (qd_mem _ hlt)) hxd).2 hiv)
      rw [← h1, List.mem_append]
      left
      rw [List.mem_map]
      exact ⟨qd _ P i, qd_mem _ hlt, rfl⟩
    · rw [heq, pv_n hM hPne] at hiv
      have hld : qd (MullinTriangulation.ofWalk w).toData P (P.length - 1) ∈ P :=
        qd_mem _ (by omega)
      have h1 := (sameVtx_iff_tailM hne (alp_mem_ofWalk w hne (hPm _ hld)) hxd).1
        ((sameVtx_iff_vt hM (alp_qd_dom hM hPath (by omega)) hxd).2 hiv)
      rw [← h1, List.mem_append]
      right
      rw [tailM_alp_ofWalk]
      have hl : P.getLast? = some (qd (MullinTriangulation.ofWalk w).toData P (P.length - 1)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
          qd_eq_getElem _ (show P.length - 1 < P.length by omega)]
      rw [hl]
      simp


/-! ### The glue of the rotation -/

theorem cuts_eq (w : List Step) {mL mR : MData MDart} (hL : leftGeodesicMap w = .proper mL)
    (hR : rightGeodesicMap w = .proper mR) :
    ∃ (P : List MDart) (b1 bl p1 pl : MDart), leftmostGeodesic w = some P ∧
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).head? = some b1 ∧
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).getLast? = some bl ∧
      P.head? = some p1 ∧ P.getLast? = some pl ∧
      mL = restrict (MullinTriangulation.ofWalk w).toData
          (leftDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
          (MullinTriangulation.ofWalk w).inT b1
          (sigOn (MullinTriangulation.ofWalk w).toData
            (leftDarts (MullinTriangulation.ofWalk w)
              ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
            ((MullinTriangulation.ofWalk w).alp bl)) (MullinTriangulation.ofWalk w).lst.length ∧
      mR = restrict (MullinTriangulation.ofWalk w).toData
          (rightDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
          (fun y => (MullinTriangulation.ofWalk w).inT y ||
            (P.map (MullinTriangulation.ofWalk w).edgeId).contains
              ((MullinTriangulation.ofWalk w).edgeId y)) p1
          (sigOn (MullinTriangulation.ofWalk w).toData
            (rightDarts (MullinTriangulation.ofWalk w)
              ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
            ((MullinTriangulation.ofWalk w).alp pl)) P.length := by
  obtain ⟨P, b1, bl, p1, pl, hP, hb1, hbl, hp1, hpl⟩ := cutMaps_proper_data w hL
  refine ⟨P, b1, bl, p1, pl, hP, hb1, hbl, hp1, hpl, ?_, ?_⟩
  · have := geodesicCutMaps_eq w P hP hb1 hbl hp1 hpl
    unfold leftGeodesicMap at hL
    rw [this] at hL
    exact (MMap.proper.inj hL).symm
  · have := geodesicCutMaps_eq w P hP hb1 hbl hp1 hpl
    unfold rightGeodesicMap at hR
    rw [this] at hR
    exact (MMap.proper.inj hR).symm

/-- **σ-glue** (corrected, see the module docstring): the rotation of the Mullin map is the
interleaving of the two restricted rotations, with the two corner exceptions. -/
theorem sig_glue (w : List Step) (P : List MDart) (ℓ r : ℕ) (hw : IsA ℓ r w)
    (hP : leftmostGeodesic w = some P) {mL mR : MData MDart}
    (hL : leftGeodesicMap w = .proper mL) (hR : rightGeodesicMap w = .proper mR) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk w).mdarts) :
    (MullinTriangulation.ofWalk w).sig x =
      if x = mL.sigInv mL.c2 then mR.c2
      else if x = mR.sigInv mR.c1 then mL.c1
      else if x ∈ mR.dom ∧ (x ∈ P ∨ x ∉ mL.dom) then mR.sig x else mL.sig x := by
  obtain ⟨P', b1, bl, p1, pl, hP', hb1, hbl, hp1, hpl, hmL, hmR⟩ := cuts_eq w hL hR
  obtain rfl : P = P' := Option.some.inj (hP.symm.trans hP')
  have hne : w ≠ [] := ofWalk_ne_nil_of_leftProper w hL
  have hM := ofWalk_isMullin w hne
  obtain ⟨hPath, hS, hPm⟩ := toData_geo ℓ r hw hne hP
  have hPne : P ≠ [] := by rintro rfl; simp at hp1
  have hba := baDarts_eq' w
  rw [hba] at hb1 hbl hmL hmR
  have hL0 : 0 < (MullinTriangulation.ofWalk w).toData.baSeg.length := by
    apply List.length_pos_iff.2
    rintro h0
    rw [h0] at hb1
    simp at hb1
  have hb1' : b1 = bd (MullinTriangulation.ofWalk w).toData 0 := by
    have := baSeg_head? hM hL0
    rw [hb1] at this
    exact Option.some.inj this
  have hbl' : bl = bd (MullinTriangulation.ofWalk w).toData
      ((MullinTriangulation.ofWalk w).toData.baSeg.length - 1) := by
    have := baSeg_getLast? hM hL0
    rw [hbl] at this
    exact Option.some.inj this
  have hp1' : p1 = qd (MullinTriangulation.ofWalk w).toData P 0 := head?_eq_qd hp1
  have hpl' : pl = qd (MullinTriangulation.ofWalk w).toData P (P.length - 1) := getLast?_eq_qd hpl
  subst hb1' hbl' hp1' hpl' hmL hmR
  have hwf := ofWalk_wf w
  have hcover := darts_cover w P hP
  rw [hba] at hcover
  set t := MullinTriangulation.ofWalk w with htdef
  set m := t.toData with hmdef
  have hLd : ∀ z, z ∈ leftDarts t m.baSeg P ↔ z ∈ m.dom ∧ leftDartSet hM P z := fun z =>
    ⟨fun hz => ⟨leftDarts_subset _ _ z hz,
      (mem_leftDarts_iff_leftDartSet hwf hM hPm (leftDarts_subset _ _ z hz)).1 hz⟩,
     fun hz => (mem_leftDarts_iff_leftDartSet hwf hM hPm hz.1).2 hz.2⟩
  have hRd : ∀ z, z ∈ rightDarts t m.baSeg P ↔ z ∈ m.dom ∧ rightDartSet hM P z := fun z =>
    ⟨fun hz => ⟨rightDarts_subset _ _ z hz,
      (mem_rightDarts_iff_rightDartSet hwf hM hPm (rightDarts_subset _ _ z hz)).1 hz⟩,
     fun hz => (mem_rightDarts_iff_rightDartSet hwf hM hPm hz.1).2 hz.2⟩
  have hDLsub : leftDarts t m.baSeg P ⊆ m.dom := fun z hz => ((hLd z).1 hz).1
  have hDRsub : rightDarts t m.baSeg P ⊆ m.dom := fun z hz => ((hRd z).1 hz).1
  have hp := hM.permOn_sig
  simp only [restrict_dom, restrict_sig, restrict_sigInv, restrict_c1, restrict_c2]
  change m.sig x = _
  have hal : t.alp = m.alp := rfl
  rw [hal]
  set DL := leftDarts t m.baSeg P with hDLdef
  set DR := rightDarts t m.baSeg P with hDRdef
  have hxd : x ∈ m.dom := hx
  have hbld : bd m (m.baSeg.length - 1) ∈ m.dom := bd_mem_dom hM _
  have hpld : qd m P (P.length - 1) ∈ m.dom := qd_dom hPath (by
    have := List.length_pos_iff.2 hPne; omega)
  have hn : 0 < P.length := List.length_pos_iff.2 hPne
  -- the corner darts
  have hαbl : m.alp (bd m (m.baSeg.length - 1)) ∈ DL := by
    refine (hLd _).2 ⟨hM.alp_mem hbld, Or.inr (Or.inl ?_)⟩
    rw [hM.alp_alp hbld]
    exact List.mem_append.2 (Or.inl (bd_mem_baSeg hM (by omega)))
  have hq0 : qd m P 0 ∈ DR := (hRd _).2 ⟨qd_dom hPath hn, Or.inl (qd_mem m hn)⟩
  by_cases hE1 : x = sigInvOn m DL (sigOn m DL (m.alp (bd m (m.baSeg.length - 1))))
  · simp only [eq_true hE1, ite_true]
    have hx1 : x = m.alp (bd m (m.baSeg.length - 1)) := by
      rw [hE1]; exact sigInvOn_sigOn m hM hDLsub hαbl
    rw [hx1]
    unfold sigOn
    rw [firstOn_alp_last hM hPath hPne hS hRd]
    rfl
  simp only [eq_false hE1, ite_false]
  by_cases hE2 : x = sigInvOn m DR (qd m P 0)
  · simp only [eq_true hE2, ite_true]
    have hw0 := sigInv_bd_zero_right hM hPath hPne hS
    have hbd0 : bd m 0 ∈ m.dom := bd_mem_dom hM 0
    have hw0d : m.sigInv (bd m 0) ∈ m.dom := hM.sigInv_mem hbd0
    have hsw : m.sig (m.sigInv (bd m 0)) = bd m 0 := hM.sig_sigInv hbd0
    have hw0S : m.sigInv (bd m 0) ∈ DR := (hRd _).2 ⟨hw0d, hw0⟩
    have hs0 : sigOn m DR (m.sigInv (bd m 0)) = qd m P 0 := by
      unfold sigOn
      rw [hsw, firstOn_bd_zero hM hPath hPne hS hRd]
      rfl
    have : x = m.sigInv (bd m 0) := by
      rw [hE2, ← hs0]
      exact sigInvOn_sigOn m hM hDRsub hw0S
    rw [this, hsw]
  simp only [eq_false hE2, ite_false]
  by_cases hT : x ∈ DR ∧ (x ∈ P ∨ x ∉ DL)
  · simp only [eq_true hT, ite_true]
    have hxR : rightDartSet hM P x := ((hRd x).1 hT.1).2
    have hx' : x ∈ P ∨ (rightDartSet hM P x ∧ ¬ leftDartSet hM P x) := by
      rcases hT.2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨hxR, fun hL' => h1 ((hLd x).2 ⟨hxd, hL'⟩)⟩
    rcases glue_right_step hM hPath hPne hS hxd hx' with h1 | ⟨h1, -⟩
    · exact (sigOn_eq_sig hp hxd ((hRd _).2 ⟨hM.sig_mem hxd, h1⟩)).symm
    · exfalso
      apply hE2
      have : sigOn m DR x = qd m P 0 := by
        unfold sigOn
        rw [h1, firstOn_bd_zero hM hPath hPne hS hRd]; rfl
      rw [← this]
      exact (sigInvOn_sigOn m hM hDRsub hT.1).symm
  · simp only [eq_false hT, ite_false]
    have hxP : x ∉ P := fun hmem => hT ⟨(hRd x).2 ⟨hxd, Or.inl hmem⟩, Or.inl hmem⟩
    have hxDL : x ∈ DL := by
      rcases hcover x hx with h1 | h1
      · exact h1
      · by_contra hnot
        exact hT ⟨h1, Or.inr hnot⟩
    rcases glue_left_step hM hPath hPne hS hxd ((hLd x).1 hxDL).2 hxP with h1 | ⟨t', ht', e⟩
    · exact (sigOn_eq_sig hp hxd ((hLd _).2 ⟨hM.sig_mem hxd, h1⟩)).symm
    · exfalso
      apply hE1
      have : t' = m.baSeg.length - 1 := by omega
      subst this
      rw [e]
      exact (sigInvOn_sigOn m hM hDLsub hαbl).symm

end DirectedUST.Internal
