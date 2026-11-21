module

public import DirectedUST.Infrastructure.Mullin.Procedure.IsMullin
public import DirectedUST.Frozen.MullinMap.MullinMap
public import DirectedUST.Frozen.MullinMap.MMap_IsMullin
public import DirectedUST.Frozen.MullinMap.MMap_size
public import DirectedUST.Frozen.MullinMap.MData_size
public import DirectedUST.Frozen.MullinMap.MData_halves

/-!
# The size of the Mullin map of a walk, and the dictionary for the half edges (packet PR3)
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem step_dom_length {s : MullinTriangulation} (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ}
    (hj : j = s.tris.length + 1) (x : Step) :
    (s.step j x).toData.dom.length + s.lst.length =
      s.toData.dom.length + (s.step j x).lst.length + 1 := by
  rcases step_cases s j x with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, p, rest, hl, hp, h⟩ | ⟨-, hn, h⟩ |
    ⟨-, q, rest, hr, hq, h⟩ | ⟨-, hn, h⟩
  · rw [h]
    obtain ⟨hd0, hd1, -⟩ := pushL_toData hs hE hj (c := .red) (Or.inl rfl)
    rw [hd1, hd0]; simp [MullinTriangulation.pushL] <;> omega
  · rw [h]
    obtain ⟨hd0, hd1, -⟩ := pushR_toData hs hE hj (c := .blue) (Or.inl rfl)
    rw [hd1, hd0]; simp [MullinTriangulation.pushR] <;> omega
  · rw [h]
    obtain ⟨hd1, -⟩ := popL_toData hs hE hj hl hp
    rw [hd1]; simp [MullinTriangulation.popL, hl] <;> omega
  · rw [h]
    obtain ⟨hd0, hd1, -⟩ := pushL_toData hs hE hj (c := .yellow) (Or.inr ⟨rfl, hn⟩)
    rw [hd1, hd0]; simp [MullinTriangulation.pushL] <;> omega
  · rw [h]
    obtain ⟨hd0, hd1, -⟩ := popR_toData hs hE hj hr hq
    rw [hd1, hd0]; simp [MullinTriangulation.popR] <;> omega
  · rw [h]
    obtain ⟨hd0, hd1, -⟩ := pushR_toData hs hE hj (c := .purple) (Or.inr ⟨rfl, hn⟩)
    rw [hd1, hd0]; simp [MullinTriangulation.pushR] <;> omega

theorem ofWalk_dom_length (xs : List Step) (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk xs).toData.dom.length =
      xs.length + (MullinTriangulation.ofWalk xs).lst.length := by
  induction xs using List.reverseRecOn with
  | nil => exact absurd rfl hxs
  | append_singleton xs x ih =>
    by_cases h : xs = []
    · subst h; cases x <;> decide
    · rw [ofWalk_append_singleton]
      have hs := ofWalk_wf xs
      have hE := ofWalk_two_le_edges h
      have := step_dom_length hs hE (j := xs.length + 1) (by rw [tris_length_ofWalk]) x
      have := ih h
      simp only [List.length_append, List.length_singleton]
      omega

/-- **The size of the Mullin map of a walk is the length of the walk.** -/
theorem ofWalk_size (xs : List Step) (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk xs).toData.size = xs.length := by
  have hM := ofWalk_isMullin xs hxs
  rw [MData.IsMullin.size_eq hM, ofWalk_baSeg, ofWalk_dom_length xs hxs]
  simp

/-- The half edges of the Mullin map of a walk, read from `c2`, are those of the right stack. -/
theorem ofWalk_halves (xs : List Step) (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk xs).toData.halves =
      (MullinTriangulation.ofWalk xs).rst.map (hOf (MullinTriangulation.ofWalk xs)) := by
  obtain ⟨hs, hE, R, hM, hH⟩ := cinv_ofWalk xs hxs
  unfold MData.halves
  rw [restSeg_eq_of_cinv hs hE hM]
  exact hH

theorem ofWalk_restSeg_nonempty (xs : List Step) (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk xs).toData.restSeg ≠ [] := by
  obtain ⟨hs, hE, R, hM, hH⟩ := cinv_ofWalk xs hxs
  rw [restSeg_eq_of_cinv hs hE hM]
  intro h; have := hM.face.head; rw [h] at this; simp at this

/-- The Mullin map of every walk (the point map for the empty walk) is a Mullin map. -/
theorem mullinMap_isMullin (xs : List Step) : (mullinMap xs).IsMullin := by
  by_cases h : xs = []
  · subst h; simp [mullinMap, MMap.IsMullin]
  · have h' : xs.isEmpty = false := by simpa using h
    simp only [mullinMap, h', Bool.false_eq_true, ite_false, MMap.IsMullin]
    exact ofWalk_isMullin xs h

/-- The size of the Mullin map of a walk is the length of the walk. -/
theorem mullinMap_size (xs : List Step) : (mullinMap xs).size = xs.length := by
  by_cases h : xs = []
  · subst h; simp [mullinMap, MMap.size]
  · have h' : xs.isEmpty = false := by simpa using h
    simp only [mullinMap, h', Bool.false_eq_true, ite_false, MMap.size]
    exact ofWalk_size xs h

/-- The face-path invariant of the Mullin map of a walk, in terms of the frozen arcs: the external
face of `M̄` read from `c2` is `restSeg ++ baSeg`, all half edges lie in `restSeg`. -/
theorem ofWalk_faceInv (xs : List Step) (hxs : xs ≠ []) :
    FaceInv (MullinTriangulation.ofWalk xs).toData (MullinTriangulation.ofWalk xs).toData.restSeg
      (MullinTriangulation.ofWalk xs).toData.baSeg := by
  obtain ⟨hs, hE, R, hM, hH⟩ := cinv_ofWalk xs hxs
  rw [restSeg_eq_of_cinv hs hE hM, toData_baSeg hs hE]
  exact hM.face

/-- The dictionary entry of a stack dart whose reverse lies in a triangle. -/
theorem hOf_of_triOf {s : MullinTriangulation} {q : ℕ} {t : TTri} (h : s.triOf (dartRev q) = some t) :
    hOf s q = Sum.inr t.birth := by
  unfold hOf; rw [h]

end DirectedUST.Mullin
