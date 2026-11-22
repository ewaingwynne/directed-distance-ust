module

public import DirectedUST.Internal.Lemma219.CutMullinGen
public import DirectedUST.Internal.Lemma219.Lemma216

/-!
# `cut_isMullin`: the geodesic cut maps are intrinsic Mullin maps (packet LG14)

For `w ∈ A_{ℓ,r}` both geodesic cut maps `m^L`, `m^R` (Definition 2.15) are Mullin maps in the intrinsic
sense (`MMap.IsMullin`): the point map, or proper data satisfying all 14 conjuncts of
`MData.IsMullin`.

* `real_cut_isMullin`: the real cut maps of a walk with nonempty leftmost geodesic are the generic
  restrictions of `CutMullinGen` (`IsCut`, with the dart lists `leftDarts`, `rightDarts`).
* `cut_isMullin_left`, `cut_isMullin_right`, `cut_isMullin`.

The proof does not use the numerical evaluation: the Euler conjunct is derived from the Euler bound
`χ ≤ 2` of the connected pieces (`IsCut.cutSplit`), the boundary conjuncts from the sector
structure (`sigOn_alp_qd_right`, `restrict_boundary`), the tree conjuncts from Lemma 2.16.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

/-- for `w ∈ A_{ℓ,r}` with a nonempty leftmost geodesic both cut maps are proper and are the
restrictions of the generic cut, which are Mullin data -/
theorem real_cut_isMullin (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) (hne : w ≠ [])
    {P : List MDart} (hP : leftmostGeodesic w = some P) (hPne : P ≠ []) :
    ∃ mL mR : MData MDart, leftGeodesicMap w = .proper mL ∧ rightGeodesicMap w = .proper mR ∧
      mL.IsMullin ∧ mR.IsMullin := by
  have hM := ofWalk_isMullin w hne
  obtain ⟨hPath, hS, hPm⟩ := toData_geo ℓ r hw hne hP
  have hba := baDarts_eq' w
  set t := MullinTriangulation.ofWalk w with htdef
  set m := t.toData with hmdef
  have hL0 : 0 < m.baSeg.length := baSeg_length_pos hM hPath hS hPne
  obtain ⟨b1, hb1⟩ : ∃ b1, (t.lst.reverse.map Sum.inl : List MDart).head? = some b1 := by
    rw [hba]; exact ⟨_, baSeg_head? hM hL0⟩
  obtain ⟨bl, hbl⟩ : ∃ bl, (t.lst.reverse.map Sum.inl : List MDart).getLast? = some bl := by
    rw [hba]; exact ⟨_, baSeg_getLast? hM hL0⟩
  obtain ⟨p1, hp1⟩ : ∃ p1, P.head? = some p1 := by
    cases P with
    | nil => exact absurd rfl hPne
    | cons a l => exact ⟨a, rfl⟩
  obtain ⟨pl, hpl⟩ : ∃ pl, P.getLast? = some pl :=
    ⟨_, List.getLast?_eq_some_getLast hPne⟩
  have heq := geodesicCutMaps_eq w P hP hb1 hbl hp1 hpl
  have hb1' : b1 = bd m 0 := by
    have := baSeg_head? hM hL0
    have h2 : (t.lst.reverse.map Sum.inl : List MDart).head? = m.baSeg.head? := by rw [hba]
    rw [← h2, hb1] at this
    exact Option.some.inj this
  have hbl' : bl = bd m (m.baSeg.length - 1) := by
    have := baSeg_getLast? hM hL0
    have h2 : (t.lst.reverse.map Sum.inl : List MDart).getLast? = m.baSeg.getLast? := by rw [hba]
    rw [← h2, hbl] at this
    exact Option.some.inj this
  have hp1' : p1 = qd m P 0 := head?_eq_qd hp1
  have hpl' : pl = qd m P (P.length - 1) := getLast?_eq_qd hpl
  have hlen : t.lst.length = m.baSeg.length := by
    rw [← hba]; simp
  have hLeq : leftGeodesicMap w = .proper (restrict m (leftDarts t (t.lst.reverse.map Sum.inl) P)
      t.inT b1 (sigOn m (leftDarts t (t.lst.reverse.map Sum.inl) P) (t.alp bl)) t.lst.length) := by
    unfold leftGeodesicMap; rw [heq]
  have hReq : rightGeodesicMap w = .proper (restrict m (rightDarts t (t.lst.reverse.map Sum.inl) P)
      (fun y => t.inT y || (P.map t.edgeId).contains (t.edgeId y)) p1
      (sigOn m (rightDarts t (t.lst.reverse.map Sum.inl) P) (t.alp pl)) P.length) := by
    unfold rightGeodesicMap; rw [heq]
  have hTL := lemma216Concl_left ℓ r w hw hLeq
  have hTR := lemma216Concl_right ℓ r w hw hReq
  refine ⟨_, _, hLeq, hReq, ?_⟩
  have hic : IsCut hM P (leftDarts t (t.lst.reverse.map Sum.inl) P)
      (rightDarts t (t.lst.reverse.map Sum.inl) P) :=
    { path := hPath, ne := hPne, simple := hS
      ndL := leftDarts_nodup hne P
      ndR := rightDarts_nodup hne P
      memL := leftDarts_mem_iff hne hPm
      memR := rightDarts_mem_iff hne hPm }
  subst hb1' hbl' hp1' hpl'
  rw [hlen] at hTL ⊢
  have hal : t.alp = m.alp := rfl
  rw [hal] at hTL hTR ⊢
  exact hic.cut_isMullin_gen t.inT _ (fun d _ => rfl)
    (fun d hd => rightTree_iff hPm (rightDarts_subset _ _ d hd)) hTL hTR

/-- **`cut_isMullin`, left cut map.**  For `w ∈ A_{ℓ,r}` the left geodesic map `m^L` is a Mullin map
(the point map, or proper data satisfying all 14 conjuncts of `MData.IsMullin`). -/
theorem cut_isMullin_left (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) :
    (leftGeodesicMap w).IsMullin := by
  rcases hL : leftGeodesicMap w with _ | mL
  · trivial
  · obtain ⟨P, b1, bl, p1, pl, hP, -, -, hp1, -⟩ := cutMaps_proper_data w hL
    have hPne : P ≠ [] := by rintro rfl; simp at hp1
    obtain ⟨mL', mR', hL', -, hmL, -⟩ :=
      real_cut_isMullin ℓ r w hw (ofWalk_ne_nil_of_leftProper w hL) hP hPne
    rw [hL] at hL'
    have := MMap.proper.inj hL'
    subst this
    exact hmL

/-- **`cut_isMullin`, right cut map.**  For `w ∈ A_{ℓ,r}` the right geodesic map `m^R` is a Mullin
map. -/
theorem cut_isMullin_right (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) :
    (rightGeodesicMap w).IsMullin := by
  rcases hR : rightGeodesicMap w with _ | mR
  · trivial
  · rcases rightCut_data w hR with ⟨hne, rfl⟩ | ⟨P, p1, pl, hne, hP, hp1, rfl⟩
    · exact ofWalk_isMullin w hne
    · have hPne : P ≠ [] := by rintro rfl; simp at hp1
      obtain ⟨mL', mR', -, hR', -, hmR⟩ := real_cut_isMullin ℓ r w hw hne hP hPne
      rw [hR] at hR'
      have := MMap.proper.inj hR'
      show MData.IsMullin _
      rw [this]
      exact hmR

/-- **`cut_isMullin`** (Appendix A of the design): both geodesic cut maps of `w ∈ A_{ℓ,r}` are
Mullin maps. -/
theorem cut_isMullin (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) :
    (leftGeodesicMap w).IsMullin ∧ (rightGeodesicMap w).IsMullin :=
  ⟨cut_isMullin_left ℓ r w hw, cut_isMullin_right ℓ r w hw⟩

end DirectedUST.Internal
