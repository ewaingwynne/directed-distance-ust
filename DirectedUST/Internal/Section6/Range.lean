module

public import DirectedUST.Internal.Section4.StageBoundary
public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingPath
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerVertices

/-!
# The range of the lower boundary vertices (packet S6-G)

For a nonempty walk `w` with `σ_0 = -min L` and `σ^R_0 = -min R`, the frozen set
`lowerVertices (ofWalk w)` is exactly `{x_k : -σ_0 ≤ k ≤ σ^R_0}`, where `x_k = xStage w k`
(`StageBoundary`: `xStage w (-i) = headM ba[i-1]`, `xStage w j = tailM lowerRight.reverse[j-1]`):

* `lowerVertices_subset_xStage`: every vertex of `lowerVertices` is `x_k` for such a `k`;
* `xStage_mem_lowerVertices`: conversely every such `x_k` is in `lowerVertices`
  (in particular `x_{-j} ∈ lowerVertices` for `0 ≤ j ≤ σ_0`, used by Thm 6.4 (2));
* `mem_lowerVertices_iff_exists_xStage`: the equivalence.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

theorem walkMinL_le_zero (w : List Step) : walkMinL w ≤ 0 := by
  have := Finset.inf'_le (fun j => (listWalkAt w j).1) (s := Finset.range (w.length + 1))
    (Finset.mem_range.2 (Nat.succ_pos _) : 0 ∈ Finset.range (w.length + 1))
  simpa [walkMinL, listWalkAt_eq_foldl] using this

theorem walkMinR_le_zero (w : List Step) : walkMinR w ≤ 0 := by
  have := Finset.inf'_le (fun j => (listWalkAt w j).2) (s := Finset.range (w.length + 1))
    (Finset.mem_range.2 (Nat.succ_pos _) : 0 ∈ Finset.range (w.length + 1))
  simpa [walkMinR, listWalkAt_eq_foldl] using this

/-- **Range of `lowerVertices`.**  Every vertex of the frozen `lowerVertices` of `m_n` is a stage
vertex `x_k` with `min L ≤ k ≤ -min R`. -/
theorem lowerVertices_subset_xStage {w : List Step} (hw : w ≠ []) {v : ℕ}
    (hv : v ∈ (MullinTriangulation.ofWalk w).lowerVertices) :
    ∃ k : ℤ, walkMinL w ≤ k ∧ k ≤ -walkMinR w ∧ xStage w k = v := by
  have hvidx := ofWalk_vidx w
  have hR := walkMinR_le_zero w
  have hL := walkMinL_le_zero w
  unfold MullinTriangulation.lowerVertices at hv
  simp only [List.mem_eraseDups, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (hv | ⟨x, hx, hv⟩) | ⟨x, hx, rfl⟩
  · refine ⟨0, by omega, by omega, ?_⟩
    rw [xStage_zero_eq, hv]
    exact (tailM_c1_ofWalk hw).symm
  · have hx' : x ∈ (MullinTriangulation.ofWalk w).toData.baSeg.take
        (MullinTriangulation.ofWalk w).toData.vidx := hx
    obtain ⟨i, hi, hix⟩ := List.mem_take_iff_getElem.1 hx'
    have hiv : i < (MullinTriangulation.ofWalk w).toData.vidx := by omega
    have hbl : i < (MullinTriangulation.ofWalk w).toData.baSeg.length := by omega
    have hiw : (i : ℤ) ≤ -walkMinL w := by omega
    rcases hv with rfl | rfl
    · obtain ⟨d, hd, e⟩ := xStage_neg_eq_tailM w hiw hbl
      rw [List.getElem?_eq_getElem hbl, hix] at hd
      obtain rfl := Option.some.inj hd
      exact ⟨-(i : ℤ), by omega, by omega, e⟩
    · have hiw' : ((i + 1 : ℕ) : ℤ) ≤ -walkMinL w := by push_cast; omega
      obtain ⟨d, hd, e⟩ := xStage_neg_eq_headM w (by omega : 1 ≤ i + 1) hiw'
      rw [show i + 1 - 1 = i by omega, List.getElem?_eq_getElem hbl, hix] at hd
      obtain rfl := Option.some.inj hd
      exact ⟨-((i + 1 : ℕ) : ℤ), by push_cast; omega, by push_cast; omega, e⟩
  · have hlen := lowerRight_length w hw
    have hx' : x ∈ (MullinTriangulation.ofWalk w).toData.lowerRight.reverse := List.mem_reverse.2 hx
    obtain ⟨m, hm, hmx⟩ := List.mem_iff_getElem.1 hx'
    simp only [List.length_reverse] at hm
    have hj : ((m + 1 : ℕ) : ℤ) ≤ -walkMinR w := by push_cast; omega
    obtain ⟨y, hy, e⟩ := xStage_pos_eq_tailM w (by omega : 1 ≤ m + 1) hj
    rw [show m + 1 - 1 = m by omega, List.getElem?_eq_getElem (by simpa using hm), hmx] at hy
    obtain rfl := Option.some.inj hy
    exact ⟨((m + 1 : ℕ) : ℤ), by push_cast; omega, hj, e⟩

/-- Every stage vertex `x_k`, `min L ≤ k ≤ -min R`, is a vertex of the frozen `lowerVertices`. -/
theorem xStage_mem_lowerVertices {w : List Step} (hw : w ≠ []) {k : ℤ}
    (hk1 : walkMinL w ≤ k) (hk2 : k ≤ -walkMinR w) :
    xStage w k ∈ (MullinTriangulation.ofWalk w).lowerVertices := by
  have hvidx := ofWalk_vidx w
  unfold MullinTriangulation.lowerVertices
  simp only [List.mem_eraseDups, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  rcases lt_trichotomy k 0 with hk | hk | hk
  · -- left part
    obtain ⟨i, hi⟩ : ∃ i : ℕ, k = -((i + 1 : ℕ) : ℤ) := ⟨(-k).toNat - 1, by omega⟩
    subst hi
    have hiw : ((i + 1 : ℕ) : ℤ) ≤ -walkMinL w := by omega
    obtain ⟨d, hd, e⟩ := xStage_neg_eq_headM w (by omega : 1 ≤ i + 1) hiw
    rw [show i + 1 - 1 = i by omega] at hd
    have hbl : i < (MullinTriangulation.ofWalk w).toData.baSeg.length :=
      (List.getElem?_eq_some_iff.1 hd).1
    left; right
    refine ⟨Sum.inl d, ?_, Or.inr e⟩
    have : (Sum.inl d : MDart) ∈ (MullinTriangulation.ofWalk w).toData.baSeg.take
        (MullinTriangulation.ofWalk w).toData.vidx := by
      refine List.mem_take_iff_getElem.2 ⟨i, by omega, ?_⟩
      have := (List.getElem?_eq_some_iff.1 hd).2
      exact this
    exact this
  · subst hk
    rw [xStage_zero_eq]
    left; left
    exact (tailM_c1_ofWalk hw).symm
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, k = ((j + 1 : ℕ) : ℤ) := ⟨k.toNat - 1, by omega⟩
    subst hj
    have hlen := lowerRight_length w hw
    obtain ⟨y, hy, e⟩ := xStage_pos_eq_tailM w (by omega : 1 ≤ j + 1) hk2
    rw [show j + 1 - 1 = j by omega] at hy
    right
    refine ⟨y, ?_, e.symm⟩
    have : y ∈ (MullinTriangulation.ofWalk w).toData.lowerRight.reverse := List.mem_of_getElem? hy
    exact List.mem_reverse.1 this

/-- **`lowerVertices = {x_k : -σ_0 ≤ k ≤ σ^R_0}`** for a nonempty walk. -/
theorem mem_lowerVertices_iff_exists_xStage {w : List Step} (hw : w ≠ []) {v : ℕ} :
    v ∈ (MullinTriangulation.ofWalk w).lowerVertices ↔
      ∃ k : ℤ, walkMinL w ≤ k ∧ k ≤ -walkMinR w ∧ xStage w k = v := by
  refine ⟨lowerVertices_subset_xStage hw, ?_⟩
  rintro ⟨k, h1, h2, rfl⟩
  exact xStage_mem_lowerVertices hw h1 h2

end DirectedUST.Internal
