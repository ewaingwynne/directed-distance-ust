module

public import DirectedUST.Internal.Lemma219.CutClasses2c
public import DirectedUST.Internal.Section4.StageBoundary
public import DirectedUST.Infrastructure.Mullin.Generic.EncodingCounts
public import DirectedUST.Infrastructure.Mullin.Generic.TransportGeo

/-!
# Membership of the cut maps in the classes `M^L_{ℓ,s}`, `M^R_{s,r}` (packet LG16b, part 4)

`cut_mem_classes` (Appendix A of the design, verbatim): for `w ∈ A_{ℓ,r}` whose leftmost geodesic has
length `s ≥ 1`, `IsLeftClass ℓ s (encL w)` and `IsRightClass s r (encR w)`.

The cut maps `m^L`, `m^R` are intrinsic Mullin data with `vidx = |ba|`, `ebar = none`, so their
encoding walks lie in `A_{|ba|, #halves}` (`isA_encodingWalk`); `|ba(m^L)| = ℓ` (`stageBoundary_left_of_isA`),
`m^L` has no half edge, `|ba(m^R)| = |P| = s` and `m^R` has the `r` half edges of `m`
(`real_halves_length`).  The geodesic clauses hold for `m^L`, `m^R` themselves
(`cut_left_geom`, `cut_right_isGeo12`) and are transported to the canonical Mullin map of the
encoding walk along the isomorphism of `prop_2_7` (`Transport.leftGeo_iff`, `Transport.rightGeo_iff`).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Halves

variable {D : Type} [DecidableEq D] {m : MData D}

/-- the number of half edges of an intrinsic Mullin datum is the number of fixed points of `α̂` -/
theorem halves_length_eq (h : m.IsMullin) :
    m.halves.length = (m.dom.filter fun x => m.alp x = x).length := by
  have hnd : (m.contour.filter fun x => decide (m.alp x = x)).Nodup :=
    (IsMullin.contour_nodup h).filter _
  have hnd' : (m.dom.filter fun x => decide (m.alp x = x)).Nodup := h.nodup.filter _
  have e : m.contour.filter (fun x => decide (m.alp x = x)) = m.halves.reverse :=
    contour_filter_half h
  have hperm : (m.contour.filter fun x => decide (m.alp x = x)).Perm
      (m.dom.filter fun x => decide (m.alp x = x)) := by
    rw [List.perm_ext_iff_of_nodup hnd hnd']
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨IsMullin.contour_subset_dom h hx, hp⟩
    · rintro ⟨hx, hp⟩
      refine ⟨(IsMullin.mem_contour_iff h hx).2 ?_, hp⟩
      intro hmem
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hmem
      have hbd : b ∈ m.dom := by
        have := h.baSeg_subset_dom hb
        exact this
      have haa := (h.alp_alp hbd)
      rw [hp] at haa
      exact (h.alp_ne_of_tree hbd (h.tree_baSeg b hb)) haa
  have := hperm.length_eq
  rw [e, List.length_reverse] at this
  exact this

end Halves

section Real

/-- for `w ∈ A_{ℓ,r}` the Mullin map of `w` has no marked half edge -/
theorem real_ebar_none {ℓ r : ℕ} {w : List Step} (hw : IsA ℓ r w) :
    (MullinTriangulation.ofWalk w).toData.ebar = none := by
  apply ebar_none_of_upperRight
  have h4 := (lemma_2_3 w).2.2.2
  have hm := (walkMin_of_isA hw).2
  have hfin : (listWalkAt w w.length).2 = -(r : ℤ) := by
    have := hw.1
    unfold listWalkAt
    rw [List.take_length, this]
  rw [hm, hfin] at h4
  exact List.length_eq_zero_iff.1 (by omega)

/-- for `w ∈ A_{ℓ,r}` the Mullin map of `w` has exactly `r` half edges -/
theorem real_halves_length {ℓ r : ℕ} {w : List Step} (hw : IsA ℓ r w) (hne : w ≠ []) :
    (MullinTriangulation.ofWalk w).toData.halves.length = r := by
  have h1 := lowerRight_length w hne
  rw [(walkMin_of_isA hw).2] at h1
  have hlr : (MullinTriangulation.ofWalk w).toData.lowerRight =
      (MullinTriangulation.ofWalk w).toData.halves := by
    unfold MData.lowerRight
    rw [real_ebar_none hw]
  rw [hlr] at h1
  omega

end Real

/-- **`cut_mem_classes`** (Appendix A of the design): for `w ∈ A_{ℓ,r}` with `|P| = s ≥ 1`, the
encoding walk of the left cut map lies in `M^L_{ℓ,s}` and that of the right cut map in `M^R_{s,r}`. -/
theorem cut_mem_classes (ℓ r s : ℕ) (w : List Step) (hw : IsA ℓ r w) (hs : GeoLen s w)
    (hs1 : 1 ≤ s) :
    IsLeftClass ℓ s (leftGeodesicMap w).encodingWalk ∧
      IsRightClass s r (rightGeodesicMap w).encodingWalk := by
  obtain ⟨P, hP⟩ := leftmostGeodesic_some ℓ r w hw
  have hsP : P.length = s := by
    unfold GeoLen at hs
    rw [hP] at hs
    exact Option.some.inj hs
  have hPne : P ≠ [] := by rintro rfl; simp at hsP; omega
  have hne : w ≠ [] := by
    rintro rfl
    rw [leftmostGeodesic_nil_eq] at hP
    exact hPne (Option.some.inj hP).symm
  have hM := ofWalk_isMullin w hne
  obtain ⟨hic, hL', hR'⟩ := real_cut_pack ℓ r w hw hne hP hPne
  obtain ⟨mL, hL⟩ : ∃ mL, leftGeodesicMap w = .proper mL := ⟨_, hL'⟩
  obtain ⟨mR, hR⟩ : ∃ mR, rightGeodesicMap w = .proper mR := ⟨_, hR'⟩
  rw [hL] at hL'
  rw [hR] at hR'
  have hmL := MMap.proper.inj hL'
  have hmR := MMap.proper.inj hR'
  have hIL : mL.IsMullin := by
    have := cut_isMullin_left ℓ r w hw
    rwa [hL] at this
  have hIR : mR.IsMullin := by
    have := cut_isMullin_right ℓ r w hw
    rwa [hR] at this
  have hbaLen : (MullinTriangulation.ofWalk w).toData.baSeg.length = ℓ :=
    (stageBoundary_left_of_isA hw).1
  -- the left cut map
  have hbaL : mL.baSeg = (MullinTriangulation.ofWalk w).toData.baSeg := by
    rw [hmL]; exact hic.left_baSeg _
  have hAL := isA_encodingWalk hIL (by rw [hbaL, hmL]; rfl) (by rw [hmL]; rfl)
  have hhL : mL.halves.length = 0 := by
    rw [halves_length_eq hIL, hmL]
    simp only [restrict_dom, restrict_alp]
    refine List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun d hd hh => ?_)
    exact hic.half_not_SL (hic.subL hd) (of_decide_eq_true hh) hd
  rw [hbaL, hbaLen, hhL] at hAL
  -- the right cut map
  have hbaR : mR.baSeg = P := by
    rw [hmR]; exact hic.right_baSeg _
  have hAR := isA_encodingWalk hIR (by rw [hbaR, hmR]; rfl) (by rw [hmR]; rfl)
  have hhR : mR.halves.length = r := by
    rw [halves_length_eq hIR, ← real_halves_length hw hne,
      halves_length_eq hM, hmR]
    simp only [restrict_dom, restrict_alp]
    refine le_antisymm (List.Nodup.length_le_of_subset (hic.ndR.filter _) ?_)
      (List.Nodup.length_le_of_subset (hM.nodup.filter _) ?_)
    · intro d hd
      rw [List.mem_filter] at hd ⊢
      exact ⟨hic.subR hd.1, hd.2⟩
    · intro d hd
      rw [List.mem_filter] at hd ⊢
      exact ⟨hic.half_mem_SR hd.1 (by simpa using hd.2), hd.2⟩
  rw [hbaR, hsP, hhR] at hAR
  have hp27 := DirectedUST.prop_2_7
  -- transport to the canonical Mullin map of the encoding walk
  have hcg := cut_left_geom ℓ r w hw hL hP
  have hcr := cut_right_isGeo12 ℓ r w hw hR hP hPne
  refine ⟨?_, ?_⟩
  · have hel : (leftGeodesicMap w).encodingWalk = mL.encodingWalk := by rw [hL]; rfl
    rw [hel]
    have hiso : MMap.Iso (.proper mL) (mullinMap mL.encodingWalk) := (hp27.2.1 MDart (.proper mL) hIL).2
    obtain ⟨m0, hm0, hiso0⟩ : ∃ m0, mullinMap mL.encodingWalk = .proper m0 ∧ mL.Iso m0 := by
      unfold mullinMap at hiso ⊢
      split_ifs at hiso ⊢
      · exact hiso.elim
      · exact ⟨_, rfl, hiso⟩
    have hm0I : m0.IsMullin := by
      have := (hp27.1 mL.encodingWalk).1
      rwa [hm0] at this
    obtain ⟨f, hf⟩ := hiso0
    have T := Transport.of_isUnmarkedIso hIL hm0I hf.1
    refine ⟨hs1, hAL, m0, hm0, (T.leftGeo_iff s).2 ?_⟩
    rw [hcg.1]
    exact ⟨hcg.2.1, hsP, fun Q hQ => hcg.2.2 Q hQ⟩
  · have her : (rightGeodesicMap w).encodingWalk = mR.encodingWalk := by rw [hR]; rfl
    rw [her]
    have hiso : MMap.Iso (.proper mR) (mullinMap mR.encodingWalk) := (hp27.2.1 MDart (.proper mR) hIR).2
    obtain ⟨m0, hm0, hiso0⟩ : ∃ m0, mullinMap mR.encodingWalk = .proper m0 ∧ mR.Iso m0 := by
      unfold mullinMap at hiso ⊢
      split_ifs at hiso ⊢
      · exact hiso.elim
      · exact ⟨_, rfl, hiso⟩
    have hm0I : m0.IsMullin := by
      have := (hp27.1 mR.encodingWalk).1
      rwa [hm0] at this
    obtain ⟨f, hf⟩ := hiso0
    have T := Transport.of_isUnmarkedIso hIR hm0I hf.1
    refine ⟨hs1, hAR, m0, hm0, (T.rightGeo_iff s).2 ?_⟩
    exact ⟨hcr.1, hcr.2.trans hsP⟩

end DirectedUST.Internal
