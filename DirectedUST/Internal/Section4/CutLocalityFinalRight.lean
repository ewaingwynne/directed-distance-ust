module

public import DirectedUST.Internal.Section4.CutLocalityFinalLeft

/-!
# Cut locality, right half, conditional on the order of the half edges (packet CM2)
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Right

variable {ℓ r : ℕ} {w : List Step} {P : List MDart}

theorem right_data (hw : IsA ℓ r w) (hne : w ≠ []) {P : List MDart} (hP : leftmostGeodesic w = some P)
    (hPne : P ≠ []) :
    ∃ mR : MData MDart, rightGeodesicMap w = .proper mR ∧ mR.dom = cutR w P ∧
      mR.alp = (MullinTriangulation.ofWalk w).alp ∧ mR.baSeg = P ∧ mR.vidx = P.length ∧
      mR.ebar = none := by
  obtain ⟨hic, -, hR⟩ := real_cut_pack ℓ r w hw hne hP hPne
  exact ⟨_, hR, rfl, rfl, hic.right_baSeg _, rfl, rfl⟩

theorem right_iso (hw : IsA ℓ r w) {mR : MData MDart} (hR : rightGeodesicMap w = .proper mR) :
    mR.encodingWalk ≠ [] ∧ ∃ f : MDart → MDart,
      MData.IsIso f mR (MullinTriangulation.ofWalk mR.encodingWalk).toData := by
  have hIR := cut_isMullin_right ℓ r w hw
  rw [hR] at hIR
  have h27 := (DirectedUST.prop_2_7.2.1 MDart (.proper mR) hIR).2
  have hE : mR.encodingWalk ≠ [] := by
    intro h0
    have : mullinMap mR.encodingWalk = .point := by rw [h0]; simp [mullinMap]
    change MMap.Iso (.proper mR) (mullinMap mR.encodingWalk) at h27
    rw [this] at h27
    exact h27
  refine ⟨hE, ?_⟩
  have hm : mullinMap mR.encodingWalk =
      .proper (MullinTriangulation.ofWalk mR.encodingWalk).toData := by
    simp [mullinMap, hE]
  change MMap.Iso (.proper mR) (mullinMap mR.encodingWalk) at h27
  rw [hm] at h27
  exact h27

theorem cutR_subset : ∀ d ∈ cutR w P, d ∈ (MullinTriangulation.ofWalk w).mdarts :=
  rightDarts_subset _ _

/-- the lower-right half edges of an `A`-walk are the last `r` half edges: the `j`-th from the end -/
theorem lowerRight_getElem (hw : IsA ℓ r w) (hne : w ≠ []) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ r)
    {x : MDart} (hx : (MullinTriangulation.ofWalk w).toData.lowerRight[r - j]? = some x) :
    r ≤ (MullinTriangulation.ofWalk w).toData.halves.length ∧
      (MullinTriangulation.ofWalk w).toData.halves[(MullinTriangulation.ofWalk w).toData.halves.length - j]?
        = some x := by
  have hl := lowerRight_length w hne
  rw [(walkMin_of_isA hw).2] at hl
  have hl' : (MullinTriangulation.ofWalk w).toData.lowerRight.length = r := by omega
  set M := (MullinTriangulation.ofWalk w).toData with hM
  have key : ∃ k, M.lowerRight = M.halves.drop k := by
    rcases hE : M.ebar with _ | e
    · exact ⟨0, by simp [MData.lowerRight, hE]⟩
    · exact ⟨_, by simp only [MData.lowerRight, hE]; exact rfl⟩
  obtain ⟨k, hk⟩ := key
  rw [hk, List.length_drop] at hl'
  rw [hk, List.getElem?_drop] at hx
  refine ⟨by omega, ?_⟩
  have : k + (r - j) = M.halves.length - j := by omega
  rwa [this] at hx


/-- **Right cut locality for one `j`, conditional on the order of the half edges**: if the half
edges of `m^R`, listed along its outer face, are those of `m` in the same order, the stage
distances agree.  The hypothesis `hord` is the one still missing (see the module doc). -/
theorem cut_locality_right_ne_of_halves (hw : IsA ℓ r w) (hne : w ≠ []) {P : List MDart}
    (hP : leftmostGeodesic w = some P) (hPne : P ≠ [])
    (hord : ∀ mR : MData MDart, rightGeodesicMap w = .proper mR →
      mR.halves = (MullinTriangulation.ofWalk w).toData.halves) {j : ℕ} (hj : j ≤ r) :
    dStage w (xStage w (j : ℤ)) =
      dStage (rightGeodesicMap w).encodingWalk (xStage (rightGeodesicMap w).encodingWalk (j : ℤ)) := by
  obtain ⟨mR, hR, hdom, halp, hba, hvidx, hebar⟩ := right_data hw hne hP hPne
  obtain ⟨hEne, f, hf⟩ := right_iso hw hR
  have hEdef : (rightGeodesicMap w).encodingWalk = mR.encodingWalk := by rw [hR]; rfl
  rw [hEdef]
  have hmR : mR.IsMullin := by
    have := cut_isMullin_right ℓ r w hw
    rwa [hR] at this
  have hmE := ofWalk_isMullin mR.encodingWalk hEne
  have T := Transport.of_isUnmarkedIso hmR hmE hf.1
  obtain ⟨hW, hmin, hPm⟩ := geo_data ℓ r hw hne hP
  have hPpos : 0 < P.length := List.length_pos_iff.2 hPne
  have hAE : IsA P.length mR.halves.length mR.encodingWalk := by
    have := isA_encodingWalk hmR (by rw [hvidx, hba]) hebar
    rwa [hba] at this
  have hbaE : (MullinTriangulation.ofWalk mR.encodingWalk).toData.baSeg = P.map f := by
    rw [T.baSeg, hba]
  have hPR : ∀ x ∈ P, x ∈ mR.dom := fun x hx => hmR.baSeg_subset_dom (hba ▸ hx)
  obtain ⟨-, hbE1, hbE2, hbE3, -⟩ := stageBoundary_left_of_isA hAE
  -- the end vertex `u`
  obtain ⟨pl, hpl⟩ : ∃ pl, P.getLast? = some pl :=
    ⟨_, List.getLast?_eq_some_getLast hPne⟩
  have huw : (MullinTriangulation.ofWalk w).u = (MullinTriangulation.ofWalk w).tailM
      ((MullinTriangulation.ofWalk w).alp pl) := (lwalk_last hW hpl).symm
  have hplm : pl ∈ mR.dom := hPR pl (List.mem_of_getLast? hpl)
  have hsu : (MullinTriangulation.ofWalk w).alp pl ∈ mR.dom := by
    rw [← halp]; exact hmR.closed.alp_mem hplm
  obtain ⟨d', hd', hxu⟩ := hbE1 P.length hPpos le_rfl
  have hu_getLast : P[P.length - 1]? = some pl := by
    rw [List.getLast?_eq_getElem?] at hpl; exact hpl
  rw [hbaE, List.getElem?_map, hu_getLast] at hd'
  have hfpl : f pl = Sum.inl d' := Option.some.inj hd'
  have huE : (MullinTriangulation.ofWalk mR.encodingWalk).u =
      (MullinTriangulation.ofWalk mR.encodingWalk).tailM
        (f ((MullinTriangulation.ofWalk w).alp pl)) := by
    rw [← hbE3, hxu, ← hfpl]
    have := T.alp pl hplm
    rw [halp] at this
    exact (congrArg (MullinTriangulation.ofWalk mR.encodingWalk).tailM this).symm
  have hvert : ∃ s ∈ mR.dom, xStage w (j : ℤ) = (MullinTriangulation.ofWalk w).tailM s ∧
      xStage mR.encodingWalk (j : ℤ) = (MullinTriangulation.ofWalk mR.encodingWalk).tailM (f s) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · obtain ⟨d0, hd0, hx0⟩ := hbE2 0 hPpos
      obtain ⟨p0, Pt, hPcons⟩ : ∃ p0 Pt, P = p0 :: Pt := by
        cases P with
        | nil => exact absurd rfl hPne
        | cons a l => exact ⟨a, l, rfl⟩
      subst hPcons
      rw [hbaE] at hd0
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hd0
      refine ⟨p0, hPR p0 List.mem_cons_self, ?_, ?_⟩
      · rw [Nat.cast_zero, xStage_zero_eq]
        exact ((lwalk_cons).1 hW).2.1.symm
      · have hx0' : xStage mR.encodingWalk 0 =
            (MullinTriangulation.ofWalk mR.encodingWalk).tailM (Sum.inl d0) := by
          simpa using hx0
        rw [Nat.cast_zero, hx0', hd0]
    · obtain ⟨x, hx, hxw⟩ := stageBoundary_right_of_isA hw j hj1 hj
      obtain ⟨hrH, hxh⟩ := lowerRight_getElem hw hne hj1 hj hx
      have hH : mR.halves = (MullinTriangulation.ofWalk w).toData.halves := hord mR hR
      have hjH : j ≤ mR.halves.length := by rw [hH]; omega
      obtain ⟨x', hx', hxE⟩ := stageBoundary_right_of_isA hAE j hj1 hjH
      have hebE : (MullinTriangulation.ofWalk mR.encodingWalk).toData.ebar = none := by
        have := hf.2.2
        rw [hebar] at this
        simpa using this.symm
      have hlowE : (MullinTriangulation.ofWalk mR.encodingWalk).toData.lowerRight =
          mR.halves.map f := by
        have h1 : (MullinTriangulation.ofWalk mR.encodingWalk).toData.lowerRight =
            (MullinTriangulation.ofWalk mR.encodingWalk).toData.halves := by
          simp only [MData.lowerRight, hebE]
        rw [h1]
        exact T.halves
      rw [hlowE, List.getElem?_map, hH, hxh] at hx'
      have hx'f : f x = x' := Option.some.inj hx'
      have hxdom : x ∈ mR.dom := by
        have : x ∈ mR.halves := by
          rw [hH]; exact List.mem_of_getElem? hxh
        exact T.restSeg_mem_dom (List.mem_of_mem_filter this)
      exact ⟨x, hxdom, hxw, by rw [hxE, hx'f]⟩
  obtain ⟨s, hs, hxw, hxE⟩ := hvert
  have hor : ∀ d, d ∈ mR.orient ↔ d ∈ mR.dom ∧
      (if d ∈ P ∨ (MullinTriangulation.ofWalk w).alp d ∈ P then d ∈ P else d ∈ orientation w) := by
    intro d
    have := (cut_orient ℓ r w hw).2 d
    rw [hR] at this
    simpa [MMap.orient, rightRestrictedOrient, hR, hP] using this
  have hmd : ∀ d ∈ mR.dom, d ∈ (MullinTriangulation.ofWalk w).mdarts := fun d hd =>
    cutR_subset d (by rw [← hdom]; exact hd)
  have C : LabelCorr (fun d => d ∈ mR.dom) (rightArrows w P)
      (fun d => d ∈ orientation mR.encodingWalk) (MullinTriangulation.ofWalk w).tailM
      (MullinTriangulation.ofWalk w).headM (MullinTriangulation.ofWalk mR.encodingWalk).tailM
      (MullinTriangulation.ofWalk mR.encodingWalk).headM (MullinTriangulation.ofWalk w).alp f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd; rw [hdom]; exact hd.1
    · intro d' hd'
      exact T.surj (mem_dom_of_mem_orient hd')
    · intro d hd
      have h1 := T.mem_orient_iff hd
      have h2 := hor d
      change d ∈ cutR w P ∧ _ ↔ f d ∈ (MullinTriangulation.ofWalk mR.encodingWalk).toData.orient
      rw [h1, h2, hdom]
    · intro d hd; rw [← halp]; exact hmR.closed.alp_mem hd
    · intro d _; exact (tailM_alp_ofWalk w d).symm
    · intro d hd
      have := T.alp d hd
      rw [halp] at this
      exact (congrArg (MullinTriangulation.ofWalk mR.encodingWalk).tailM this).symm
    · intro x y hx hy
      rw [← vertex_corr_right w ℓ r hw hR hx hy, same_iff_of_transport T hx hy,
        sameVtx_iff_tailM hEne (T.mem' hx) (T.mem' hy)]
  have hsc : s ∈ cutR w P := by rw [← hdom]; exact hs
  have hmdE : ∀ d ∈ mR.dom, f d ∈ (MullinTriangulation.ofWalk mR.encodingWalk).mdarts :=
    fun d hd => T.mem' hd
  unfold dStage
  rw [hxw, hxE]
  congr 1
  refine dist_eq_of_reach_iff w ?_ ?_ ?_ ?_ ?_
  · exact isVert_tailM_of_mem_mdarts w (hmd s hs)
  · rw [huw]; exact isVert_tailM_of_mem_mdarts w (hmd _ hsu)
  · exact isVert_tailM_of_mem_mdarts _ (hmdE s hs)
  · rw [huE]; exact isVert_tailM_of_mem_mdarts _ (hmdE _ hsu)
  · intro k
    unfold ReachLe
    rw [huw, huE]
    have h1 := cutLocality_right_reach ℓ r hw hne hP (x := (MullinTriangulation.ofWalk w).tailM s)
      (Or.inr ⟨s, hsc, rfl⟩) k
    rw [huw] at h1
    rw [h1]
    exact C.reach_iff hs hsu k


/-- **Right cut locality for one `j`, conditional on the order of the half edges** (all cases,
including the degenerate `P = []`). -/
theorem cut_locality_right_of_halves (hw : IsA ℓ r w)
    (hord : ∀ mR : MData MDart, rightGeodesicMap w = .proper mR →
      mR.halves = (MullinTriangulation.ofWalk w).toData.halves) {j : ℕ} (hj : j ≤ r) :
    dStage w (xStage w (j : ℤ)) =
      dStage (rightGeodesicMap w).encodingWalk (xStage (rightGeodesicMap w).encodingWalk (j : ℤ)) := by
  obtain ⟨P, hP⟩ := leftmostGeodesic_some ℓ r w hw
  by_cases hPne : P = []
  · subst hPne
    obtain ⟨-, hR⟩ := cutMaps_of_nil w hP
    have e : (rightGeodesicMap w).encodingWalk = w := by
      rw [hR]; exact (DirectedUST.prop_2_7.1 w).2.2
    rw [e]
  · have hne : w ≠ [] := by
      rintro rfl
      rw [leftmostGeodesic_nil_eq] at hP
      exact hPne (Option.some.inj hP).symm
    exact cut_locality_right_ne_of_halves hw hne hP hPne hord hj

/-- **Cut locality** (Appendix B statement), conditional on the order of the half edges of the right
cut map (`hord`).  The left conjunct is unconditional (`cut_locality_left`). -/
theorem cut_locality_of_halves_order (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w)
    (hord : ∀ mR : MData MDart, rightGeodesicMap w = .proper mR →
      mR.halves = (MullinTriangulation.ofWalk w).toData.halves) :
    (∀ i : ℕ, i ≤ ℓ → dStage w (xStage w (-(i : ℤ))) =
        dStage (leftGeodesicMap w).encodingWalk (xStage (leftGeodesicMap w).encodingWalk (-(i : ℤ)))) ∧
    (∀ j : ℕ, j ≤ r → dStage w (xStage w j) =
        dStage (rightGeodesicMap w).encodingWalk (xStage (rightGeodesicMap w).encodingWalk j)) :=
  ⟨fun _ hi => cut_locality_left hw hi, fun _ hj => cut_locality_right_of_halves hw hord hj⟩

end Right
