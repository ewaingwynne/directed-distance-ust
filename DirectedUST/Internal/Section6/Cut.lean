module

public import DirectedUST.Internal.Lemma210.Marks
public import DirectedUST.Infrastructure.Mullin.Infinite.CutVertex
public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingDict
public import DirectedUST.Frozen.Walk.IsSimultaneousRunningMin

/-!
# Cut marks of the Mullin map are the simultaneous running minimum times (packet S6-A, eq. (6.2)-(6.7))

For a nonempty walk `xs`, the marks of `mullinMap xs` satisfy `v̄ = x²` (`vIdx = arcLen`) and `ē = ∅`
(`eIdx = 0`) iff the last stage is critical, i.e. iff `|xs|` is a simultaneous running minimum time
(`cut_iff_srm`).  Also the size bounds `|ba| ≤ n`, `#halves ≤ n` used by the class counting.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

section Size

private theorem step_vec_bounds (x : Step) :
    -1 ≤ x.vec.1 ∧ x.vec.1 ≤ 1 ∧ -1 ≤ x.vec.2 ∧ x.vec.2 ≤ 1 := by
  cases x <;> simp [Step.vec]

/-- `L(n) - 2 min L ≤ n`. -/
theorem walkL_sub_two_min_le (xs : List Step) :
    (listWalkAt xs xs.length).1 - 2 * walkMinL xs ≤ (xs.length : ℤ) := by
  induction xs using List.reverseRecOn with
  | nil =>
    have h := listWalkAt_nil_length
    simp only [List.length_nil] at h
    simp [walkMinL_nil, h]
  | append_singleton xs x ih =>
    have hle : walkMinL xs ≤ (listWalkAt xs xs.length).1 := (ofWalk_lst_inv xs).le
    have hb := step_vec_bounds x
    rw [walkMinL_snoc, listWalkAt_snoc_length_fst]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    rcases le_total (walkMinL xs) ((listWalkAt xs xs.length).1 + x.vec.1) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega

/-- `R(n) - 2 min R ≤ n`. -/
theorem walkR_sub_two_min_le (xs : List Step) :
    (listWalkAt xs xs.length).2 - 2 * walkMinR xs ≤ (xs.length : ℤ) := by
  induction xs using List.reverseRecOn with
  | nil =>
    have h := listWalkAt_nil_length
    simp only [List.length_nil] at h
    simp [walkMinR_nil, h]
  | append_singleton xs x ih =>
    have hle : walkMinR xs ≤ (listWalkAt xs xs.length).2 := (ofWalk_rst_inv xs).le
    have hb := step_vec_bounds x
    rw [walkMinR_snoc, listWalkAt_snoc_length_snd]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    rcases le_total (walkMinR xs) ((listWalkAt xs xs.length).2 + x.vec.2) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega

theorem lst_length_le (xs : List Step) : (MullinTriangulation.ofWalk xs).lst.length ≤ xs.length := by
  obtain ⟨c, d, h, h1, h2⟩ := ofWalk_lst_inv xs
  have hl := congrArg List.length h
  simp only [List.length_map, List.length_append, List.length_replicate] at hl
  have := walkL_sub_two_min_le xs
  omega

theorem rst_length_le (xs : List Step) : (MullinTriangulation.ofWalk xs).rst.length ≤ xs.length := by
  obtain ⟨c, d, h, h1, h2⟩ := ofWalk_rst_inv xs
  have hl := congrArg List.length h
  simp only [List.length_map, List.length_append, List.length_replicate] at hl
  have := walkR_sub_two_min_le xs
  omega

/-- `|ba| ≤ n` for the Mullin map of a walk of length `n`. -/
theorem arcLen_le (xs : List Step) : (mullinMap xs).arcLen ≤ xs.length := by
  by_cases h : xs = []
  · subst h; simp [mullinMap_nil, MMap.arcLen]
  · rw [mullinMap_ne_nil h]
    simp only [MMap.arcLen, ofWalk_baSeg, List.length_map, List.length_reverse]
    exact lst_length_le xs

/-- The number of half edges is at most `n`. -/
theorem halfCount_le (xs : List Step) : (mullinMap xs).halfCount ≤ xs.length := by
  by_cases h : xs = []
  · subst h; simp [mullinMap_nil, MMap.halfCount]
  · rw [mullinMap_ne_nil h]
    simp only [MMap.halfCount, ofWalk_halves xs h, List.length_map]
    exact rst_length_le xs

end Size

section Cut

theorem vIdx_eq_arcLen_iff (xs : List Step) (hxs : xs ≠ []) :
    (mullinMap xs).vIdx = (mullinMap xs).arcLen ↔
      ∀ d ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).dcol d = .yellow := by
  rw [mullinMap_ne_nil hxs]
  simp only [MMap.vIdx, MMap.arcLen, ofWalk_baSeg, List.length_map, List.length_reverse,
    toData_vidx]
  unfold MullinTriangulation.lowerLeft
  rw [List.filter_reverse, List.length_reverse, List.length_filter_eq_length_iff]
  simp

theorem eIdx_eq_zero_iff (xs : List Step) (hxs : xs ≠ []) :
    (mullinMap xs).eIdx = 0 ↔
      ∀ d ∈ (MullinTriangulation.ofWalk xs).rst, (MullinTriangulation.ofWalk xs).dcol d = .purple := by
  have hs := ofWalk_wf xs
  have hE : (mullinMap xs).eIdx = 0 ↔ (MullinTriangulation.ofWalk xs).toData.ebar = none := by
    rw [mullinMap_ne_nil hxs]
    simp only [MMap.eIdx]
    cases hb : (MullinTriangulation.ofWalk xs).toData.ebar <;> simp
  rw [hE]
  obtain ⟨B, P, hBP, hB, hP⟩ := rst_decomp xs
  constructor
  · intro h d hd
    by_contra hne
    have hmem : d ∈ B := by
      rw [hBP, List.mem_append] at hd
      rcases hd with h1 | h1
      · exact h1
      · exact absurd (hP d h1) hne
    have hUR : d ∈ (MullinTriangulation.ofWalk xs).upperRight := by
      unfold MullinTriangulation.upperRight
      exact List.mem_filter.2 ⟨hBP ▸ List.mem_append_left _ hmem, by simpa using hB d hmem⟩
    obtain ⟨e, he⟩ := ebar_some_of_upperRight hs (List.ne_nil_of_mem hUR)
    rw [h] at he; exact absurd he (by simp)
  · intro h
    exact ebar_none_of_upperRight (upperRight_eq_nil fun q hq => by rw [h q hq]; decide)

/-- For a nonempty walk the cut marks are exactly criticality of the last stage. -/
theorem cut_iff_critical (xs : List Step) (hxs : xs ≠ []) :
    ((mullinMap xs).vIdx = (mullinMap xs).arcLen ∧ (mullinMap xs).eIdx = 0) ↔ IsCriticalAt xs := by
  rw [vIdx_eq_arcLen_iff xs hxs, eIdx_eq_zero_iff xs hxs]; rfl

/-- **`cut_iff_srm`** (eq. (6.2)-(6.7), counting step): for `k ≥ 1`, the Mullin map of the first `k`
steps has its marks at the cut position (`v̄ = x²`, `ē = ∅`) iff `k` is a simultaneous running minimum
time of the walk. -/
theorem cut_iff_srm (Z : ℕ → Step) {k : ℕ} (hk : 1 ≤ k) :
    ((mullinMap (prefixList Z k)).vIdx = (mullinMap (prefixList Z k)).arcLen ∧
      (mullinMap (prefixList Z k)).eIdx = 0) ↔ IsSimultaneousRunningMin Z k := by
  have hne : prefixList Z k ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [prefixList_length] at this
    simp at this; omega
  rw [cut_iff_critical _ hne]
  exact isCriticalAt_iff Z hk

/-- The point map (`k = 0`) always carries the cut marks (it is *not* a simultaneous running
minimum time, since `IsSimultaneousRunningMin` requires `1 ≤ n`). -/
theorem cut_marks_zero (Z : ℕ → Step) :
    (mullinMap (prefixList Z 0)).vIdx = (mullinMap (prefixList Z 0)).arcLen ∧
      (mullinMap (prefixList Z 0)).eIdx = 0 := by
  have : prefixList Z 0 = [] := rfl
  rw [this, mullinMap_nil]
  simp [MMap.vIdx, MMap.arcLen, MMap.eIdx]

end Cut

end DirectedUST.Internal
