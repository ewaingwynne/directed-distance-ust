module

public import DirectedUST.Internal.Section4.CutLocalityFinalGen
public import DirectedUST.Internal.Section4.StageBoundary
public import DirectedUST.Internal.Section4.CondExp
public import DirectedUST.Internal.Lemma219.CutClasses
public import DirectedUST.Infrastructure.Mullin.Generic.EncodingCounts
public import DirectedUST.Infrastructure.Mullin.Generic.Transport

/-!
# Cut locality, left half (packet CM2)
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Left

variable {ℓ r : ℕ} {w : List Step}

theorem left_data (hw : IsA ℓ r w) (hne : w ≠ []) {P : List MDart} (hP : leftmostGeodesic w = some P)
    (hPne : P ≠ []) :
    ∃ mL : MData MDart, leftGeodesicMap w = .proper mL ∧ mL.dom = cutL w P ∧
      mL.alp = (MullinTriangulation.ofWalk w).alp ∧
      mL.baSeg = (MullinTriangulation.ofWalk w).toData.baSeg ∧
      mL.vidx = (MullinTriangulation.ofWalk w).toData.baSeg.length ∧ mL.ebar = none ∧
      0 < (MullinTriangulation.ofWalk w).toData.baSeg.length := by
  obtain ⟨hic, hL, -⟩ := real_cut_pack ℓ r w hw hne hP hPne
  obtain ⟨hPath, hS, -⟩ := toData_geo ℓ r hw hne hP
  exact ⟨_, hL, rfl, rfl, hic.left_baSeg _, rfl, rfl, baSeg_length_pos (ofWalk_isMullin w hne) hPath hS hPne⟩


/-- the transport data of the left cut map to the Mullin map of its encoding walk -/
theorem left_iso (hw : IsA ℓ r w) {mL : MData MDart} (hL : leftGeodesicMap w = .proper mL) :
    mL.encodingWalk ≠ [] ∧ ∃ f : MDart → MDart,
      MData.IsIso f mL (MullinTriangulation.ofWalk mL.encodingWalk).toData := by
  have hIL := cut_isMullin_left ℓ r w hw
  rw [hL] at hIL
  have h27 := (DirectedUST.prop_2_7.2.1 MDart (.proper mL) hIL).2
  have hE : mL.encodingWalk ≠ [] := by
    intro h0
    have : mullinMap mL.encodingWalk = .point := by rw [h0]; simp [mullinMap]
    change MMap.Iso (.proper mL) (mullinMap mL.encodingWalk) at h27
    rw [this] at h27
    exact h27
  refine ⟨hE, ?_⟩
  have hm : mullinMap mL.encodingWalk = .proper (MullinTriangulation.ofWalk mL.encodingWalk).toData := by
    simp [mullinMap, hE]
  change MMap.Iso (.proper mL) (mullinMap mL.encodingWalk) at h27
  rw [hm] at h27
  exact h27


theorem left_vertex_pair (hw : IsA ℓ r w) {mL : MData MDart}
    (hmL : mL.IsMullin) (halp : mL.alp = (MullinTriangulation.ofWalk w).alp)
    (hba : mL.baSeg = (MullinTriangulation.ofWalk w).toData.baSeg)
    (hbaLen : 0 < ℓ) {f : MDart → MDart} {E : List Step}
    (T : Transport f mL (MullinTriangulation.ofWalk E).toData)
    (hAE : IsA ℓ (mL.halves.length) E) {i : ℕ} (hi : i ≤ ℓ) :
    ∃ s ∈ mL.dom, xStage w (-(i : ℤ)) = (MullinTriangulation.ofWalk w).tailM s ∧
      xStage E (-(i : ℤ)) = (MullinTriangulation.ofWalk E).tailM (f s) := by
  obtain ⟨-, hbw1, hbw2, -, -⟩ := stageBoundary_left_of_isA hw
  obtain ⟨-, hbE1, hbE2, -, -⟩ := stageBoundary_left_of_isA hAE
  have hbaE : (MullinTriangulation.ofWalk E).toData.baSeg =
      (MullinTriangulation.ofWalk w).toData.baSeg.map f := by rw [T.baSeg, hba]
  have hmem : ∀ x ∈ (MullinTriangulation.ofWalk w).toData.baSeg, x ∈ mL.dom := fun x hx =>
    hmL.baSeg_subset_dom (hba ▸ hx)
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · obtain ⟨d, hd, hx⟩ := hbw2 0 hbaLen
    obtain ⟨d', hd', hx'⟩ := hbE2 0 hbaLen
    rw [hbaE, List.getElem?_map, hd] at hd'
    have hfd : f (Sum.inl d) = Sum.inl d' := Option.some.inj hd'
    refine ⟨Sum.inl d, hmem _ (List.mem_of_getElem? hd), hx, ?_⟩
    rw [hx', ← hfd]
  · obtain ⟨d, hd, hx⟩ := hbw1 i hi1 hi
    obtain ⟨d', hd', hx'⟩ := hbE1 i hi1 hi
    rw [hbaE, List.getElem?_map, hd] at hd'
    have hfd : f (Sum.inl d) = Sum.inl d' := Option.some.inj hd'
    have hdm : (Sum.inl d : MDart) ∈ mL.dom := hmem _ (List.mem_of_getElem? hd)
    refine ⟨(MullinTriangulation.ofWalk w).alp (Sum.inl d), ?_, ?_, ?_⟩
    · rw [← halp]; exact hmL.closed.alp_mem hdm
    · rw [hx]; rfl
    · rw [hx', ← hfd]
      have := T.alp _ hdm
      rw [halp] at this
      exact (congrArg (MullinTriangulation.ofWalk E).tailM this).symm


theorem same_iff_of_transport {f : MDart → MDart} {m m' : MData MDart}
    (T : Transport f m m') {x y : MDart} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    SameVtx m x y ↔ SameVtx m' (f x) (f y) := by
  unfold SameVtx
  rw [T.sigOrbit hx]
  constructor
  · intro h; exact List.mem_map_of_mem h
  · intro h
    obtain ⟨z, hz, hzy⟩ := List.mem_map.1 h
    have := (T.inj (T.orbit_mem_dom_sig hx hz) hy).1 hzy
    rwa [← this]

theorem cut_locality_left_ne (hw : IsA ℓ r w) (hne : w ≠ []) {P : List MDart}
    (hP : leftmostGeodesic w = some P) (hPne : P ≠ []) {i : ℕ} (hi : i ≤ ℓ) :
    dStage w (xStage w (-(i : ℤ))) =
      dStage (leftGeodesicMap w).encodingWalk (xStage (leftGeodesicMap w).encodingWalk (-(i : ℤ))) := by
  obtain ⟨mL, hL, hdom, halp, hba, hvidx, hebar, hbpos⟩ := left_data hw hne hP hPne
  obtain ⟨hEne, f, hf⟩ := left_iso hw hL
  have hEdef : (leftGeodesicMap w).encodingWalk = mL.encodingWalk := by rw [hL]; rfl
  rw [hEdef]
  have hmL : mL.IsMullin := by
    have := cut_isMullin_left ℓ r w hw
    rwa [hL] at this
  have hmE := ofWalk_isMullin mL.encodingWalk hEne
  have T := Transport.of_isUnmarkedIso hmL hmE hf.1
  have hbaLen := (stageBoundary_left_of_isA hw).1
  have hAE : IsA ℓ mL.halves.length mL.encodingWalk := by
    have := isA_encodingWalk hmL (by rw [hvidx, hba]) hebar
    rwa [hba, hbaLen] at this
  obtain ⟨-, -, -, hbw3, -⟩ := stageBoundary_left_of_isA hw
  obtain ⟨-, -, -, hbE3, -⟩ := stageBoundary_left_of_isA hAE
  obtain ⟨s, hs, hxw, hxE⟩ := left_vertex_pair hw hmL halp hba (hbaLen ▸ hbpos) T hAE hi
  obtain ⟨s', hs', huw, huE⟩ := left_vertex_pair hw hmL halp hba (hbaLen ▸ hbpos) T hAE
    (le_refl ℓ)
  rw [hbw3] at huw
  rw [hbE3] at huE
  have hor : ∀ d, d ∈ mL.orient ↔ d ∈ mL.dom ∧ d ∈ orientation w := by
    intro d
    have := (cut_orient ℓ r w hw).1 d
    rw [hL] at this
    simpa [MMap.orient, leftRestrictedOrient, hL] using this
  have hmd : ∀ d ∈ mL.dom, d ∈ (MullinTriangulation.ofWalk w).mdarts := fun d hd =>
    cutL_subset d (by rw [← hdom]; exact hd)
  have C : LabelCorr (fun d => d ∈ mL.dom) (leftArrows w P)
      (fun d => d ∈ orientation mL.encodingWalk) (MullinTriangulation.ofWalk w).tailM
      (MullinTriangulation.ofWalk w).headM (MullinTriangulation.ofWalk mL.encodingWalk).tailM
      (MullinTriangulation.ofWalk mL.encodingWalk).headM (MullinTriangulation.ofWalk w).alp f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd; rw [hdom]; exact hd.1
    · intro d' hd'
      exact T.surj (mem_dom_of_mem_orient hd')
    · intro d hd
      have h1 := T.mem_orient_iff hd
      have h2 := hor d
      change d ∈ cutL w P ∧ d ∈ orientation w ↔ f d ∈ (MullinTriangulation.ofWalk mL.encodingWalk).toData.orient
      rw [h1, h2, hdom]
    · intro d hd; rw [← halp]; exact hmL.closed.alp_mem hd
    · intro d _; exact (tailM_alp_ofWalk w d).symm
    · intro d hd
      have := T.alp d hd
      rw [halp] at this
      exact (congrArg (MullinTriangulation.ofWalk mL.encodingWalk).tailM this).symm
    · intro x y hx hy
      rw [← vertex_corr_left w ℓ r hw hL hx hy, same_iff_of_transport T hx hy,
        sameVtx_iff_tailM hEne (T.mem' hx) (T.mem' hy)]
  have hsc : s ∈ cutL w P := by rw [← hdom]; exact hs
  have hmdE : ∀ d ∈ mL.dom, f d ∈ (MullinTriangulation.ofWalk mL.encodingWalk).mdarts :=
    fun d hd => T.mem' hd
  unfold dStage
  rw [hxw, hxE]
  congr 1
  refine dist_eq_of_reach_iff w ?_ ?_ ?_ ?_ ?_
  · exact isVert_tailM_of_mem_mdarts w (hmd s hs)
  · rw [huw]; exact isVert_tailM_of_mem_mdarts w (hmd s' hs')
  · exact isVert_tailM_of_mem_mdarts _ (hmdE s hs)
  · rw [huE]; exact isVert_tailM_of_mem_mdarts _ (hmdE s' hs')
  · intro k
    unfold ReachLe
    rw [huw, huE]
    have h1 := cutLocality_left_reach ℓ r hw hne hP (x := (MullinTriangulation.ofWalk w).tailM s)
      (Or.inr ⟨s, hsc, rfl⟩) k
    rw [huw] at h1
    rw [h1]
    exact C.reach_iff hs hs' k


/-- **Cut locality, left half** (Appendix B `cut_locality`, first conjunct, for one `i`). -/
theorem cut_locality_left (hw : IsA ℓ r w) {i : ℕ} (hi : i ≤ ℓ) :
    dStage w (xStage w (-(i : ℤ))) =
      dStage (leftGeodesicMap w).encodingWalk (xStage (leftGeodesicMap w).encodingWalk (-(i : ℤ))) := by
  obtain ⟨P, hP⟩ := leftmostGeodesic_some ℓ r w hw
  by_cases hPne : P = []
  · subst hPne
    obtain ⟨hL, -⟩ := cutMaps_of_nil w hP
    have hu : (MullinTriangulation.ofWalk w).u = 0 := by
      by_cases hne : w = []
      · subst hne; exact u_ofWalk_nil
      · exact ((geo_data ℓ r hw hne hP).1).symm
    obtain ⟨-, -, -, hbw3, hinj⟩ := stageBoundary_left_of_isA hw
    have hℓ : ℓ = 0 := by
      refine hinj ℓ 0 le_rfl (Nat.zero_le _) ?_
      rw [hbw3, hu]
      simp [xStage_zero_eq]
    subst hℓ
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hL]
    simp [MMap.encodingWalk, xStage_zero_eq, dStage, hu, u_ofWalk_nil,
      dist_self _ (Or.inl rfl : IsVert _ 0)]
  · have hne : w ≠ [] := by
      rintro rfl
      rw [leftmostGeodesic_nil_eq] at hP
      exact hPne (Option.some.inj hP).symm
    exact cut_locality_left_ne hw hne hP hPne hi

end Left

end DirectedUST.Internal
