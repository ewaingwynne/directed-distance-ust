module

public import DirectedUST.Internal.Lemma219.CutClasses2b
public import DirectedUST.Internal.Lemma219.ArcSector

/-!
# Geometry of the left cut map of a real walk (packet LG16b, part 3)

* `geoArr_of_isGeo12`: every dart of a directed geodesic of the Mullin map of `w` is a geodesic
  arrow (`geoArr w`).
* `real_corner_mem_SR`: the corner `σ α̂ b_{L-1}` lies in the right set (it is `c²` of `m^R`, by
  `sig_glue`).
* `cut_left_geom`: for `w ∈ A_{ℓ,r}` with proper left cut map `m^L`, the counterclockwise boundary arc
  of `m^L` is the leftmost geodesic `P`, it is a directed geodesic of `m^L`, and the unique one
  (a second geodesic would be an earlier geodesic arrow in the left sector of `P`).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

theorem owalk_mem {xs : List Step} {a b : ℕ} {x : MDart} :
    ∀ {Q : List MDart}, OWalk xs a b Q → x ∈ Q → x ∈ orientation xs
  | [], _, hx => absurd hx (by simp)
  | y :: Q, h, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact owalk_mem h.2.2 hx

/-- every dart of a directed geodesic of the Mullin map of `w` is a geodesic arrow -/
theorem geoArr_of_isGeo12 {w : List Step} (hne : w ≠ []) {Q : List MDart}
    (hQ : IsGeo12 (MullinTriangulation.ofWalk w).toData Q) : ∀ a ∈ Q, a ∈ geoArr w := by
  obtain ⟨hO, hd⟩ := (isGeo12_iff_dist' hne).1 hQ
  obtain ⟨hv0, hvu, Q0, -, -, hmin⟩ := (dist_eq_some_iff w 0 (MullinTriangulation.ofWalk w).u
    Q.length).1 hd
  intro a ha
  obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem ha
  exact (mem_geodesicArrows_iff_geodesic w hv0 hvu).2 ⟨owalk_mem hO ha, Q₁, Q₂, hO, hmin⟩

/-- the corner `σ α̂ b_{L-1}` of the real cut lies in the right set (`sig_glue`) -/
theorem real_corner_mem_SR (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) (hne : w ≠ [])
    {P : List MDart} (hP : leftmostGeodesic w = some P) (hPne : P ≠ []) :
    (MullinTriangulation.ofWalk w).toData.sig ((MullinTriangulation.ofWalk w).toData.alp
      (bd (MullinTriangulation.ofWalk w).toData
        ((MullinTriangulation.ofWalk w).toData.baSeg.length - 1))) ∈
      rightDarts (MullinTriangulation.ofWalk w)
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P := by
  have hM := ofWalk_isMullin w hne
  obtain ⟨hic, hL', hR'⟩ := real_cut_pack ℓ r w hw hne hP hPne
  have hpos := baSeg_length_pos hM hic.path hic.simple hic.ne
  have hn : 0 < P.length := List.length_pos_iff.2 hPne
  have had : (MullinTriangulation.ofWalk w).toData.alp
      (bd (MullinTriangulation.ofWalk w).toData
        ((MullinTriangulation.ofWalk w).toData.baSeg.length - 1)) ∈
      (MullinTriangulation.ofWalk w).mdarts := hM.alp_mem (bd_mem_dom hM _)
  have hSL := hic.alpL (bd (MullinTriangulation.ofWalk w).toData
      ((MullinTriangulation.ofWalk w).toData.baSeg.length - 1)) ((hic.memL _).2
      ⟨bd_mem_dom hM ((MullinTriangulation.ofWalk w).toData.baSeg.length - 1),
        Or.inl (List.mem_append.2 (Or.inl (bd_mem_baSeg hM (by omega))))⟩)
  have hg := sig_glue w P ℓ r hw hP hL' hR' had
  have hcond := (sigInvOn_sigOn (MullinTriangulation.ofWalk w).toData hM hic.subL
    (z := (MullinTriangulation.ofWalk w).toData.alp (bd (MullinTriangulation.ofWalk w).toData
      ((MullinTriangulation.ofWalk w).toData.baSeg.length - 1))) hSL).symm
  have hg' := hg.trans (if_pos hcond)
  change (MullinTriangulation.ofWalk w).sig _ ∈ _
  rw [hg']
  exact sigOn_mem_aux hM.permOn_sig hic.subR (hic.alpR _ ((hic.memR _).2
    ⟨hic.P_sub_dom (qd_mem _ (by omega)), Or.inl (qd_mem _ (by omega))⟩))

/-- **Geometry of the left cut map** (real form of `IsCut.left_geometry`): the counterclockwise
boundary arc of `m^L` is the leftmost geodesic `P`; it is a directed geodesic of `m^L`, and the
unique one. -/
theorem cut_left_geom (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) {mL : MData MDart}
    (hL : leftGeodesicMap w = .proper mL) {P : List MDart} (hP : leftmostGeodesic w = some P) :
    ccwArc mL = P ∧ IsGeo12 mL P ∧ ∀ Q, IsGeo12 mL Q → Q = P := by
  obtain ⟨P', b1, bl, p1, pl, hP', -, -, hp1, -⟩ := cutMaps_proper_data w hL
  obtain rfl : P' = P := Option.some.inj (hP'.symm.trans hP)
  have hPne : P' ≠ [] := by rintro rfl; simp at hp1
  have hne := ofWalk_ne_nil_of_leftProper w hL
  have hM := ofWalk_isMullin w hne
  obtain ⟨hic, hL', -⟩ := real_cut_pack ℓ r w hw hne hP hPne
  rw [hL] at hL'
  have hmL := MMap.proper.inj hL'
  have hI : mL.IsMullin := by
    have h0 := cut_isMullin_left ℓ r w hw
    rw [hL] at h0
    exact h0
  have hgeo := real_isGeo12 ℓ r w hw hne hP
  obtain ⟨hsec1, hsec0, -⟩ := leftmostGeodesic_sector ℓ r w hw hne hP
  have hn : 0 < P'.length := List.length_pos_iff.2 hPne
  have hsg := real_corner_mem_SR ℓ r w hw hne hP hPne
  rw [hmL] at hI ⊢
  exact hic.left_geometry hgeo hsg hI (geoArr w)
    (fun a ha => geodesicArrows_alp_not_mem w ha)
    (fun i hi => by
      have := (hsec1 i hi (qd (MullinTriangulation.ofWalk w).toData P' i)
        (qd (MullinTriangulation.ofWalk w).toData P' (i + 1))
        (by rw [List.getElem?_eq_getElem (by omega), qd_eq_getElem (MullinTriangulation.ofWalk w).toData (by omega)])
        (by rw [List.getElem?_eq_getElem hi, qd_eq_getElem (MullinTriangulation.ofWalk w).toData hi])).2
      rw [firstOn_toData]
      exact this)
    (by
      rw [firstOn_toData]
      exact hsec0 (qd (MullinTriangulation.ofWalk w).toData P' 0) (by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn, qd_eq_getElem (MullinTriangulation.ofWalk w).toData hn]))
    (fun Q hQ => geoArr_of_isGeo12 hne hQ)

end DirectedUST.Internal
