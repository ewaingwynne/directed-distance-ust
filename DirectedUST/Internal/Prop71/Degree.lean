module

public import DirectedUST.Internal.Prop71.ResultA

/-!
# The degree bound (packet P71b/P71d, AUTO-9 sharpened)

`triDeg_le_two_visits`: `triDeg v ≤ 2 · #{t ≤ n | u_t = v}` for a red vertex `v` (every `Δ_j` has red
vertices only among `u_{j-1}, u_j`).  `exists_visits_of_lt_maxTriDeg`: if `2k < maxTriDeg` then some
`t₀ ≤ n` has `k + 1 ≤ visits xs t₀` (take `t₀` the first time at the maximal vertex; `u_eq_level`).
`maxTriDeg_tail`: `P[2k < maxTriDeg] ≤ (n + 1) (3/4)^k`, by a union bound over `t₀ ∈ [0, n]`.
-/

@[expose] public section

namespace DirectedUST.Internal

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk
open scoped ENNReal

/-- The times `t ≤ n` at which `u_t = v`. -/
def uTimes (xs : List Step) (v : ℕ) : Finset ℕ :=
  (Finset.range (xs.length + 1)).filter fun t => uIdx xs t = v

/-- **`triDeg_le_two_visits`**: a red vertex has at most twice as many triangles as visits. -/
theorem triDeg_le_two_visits (xs : List Step) {v : ℕ}
    (hv : (MullinTriangulation.ofWalk xs).vred[v]? = some true) :
    triDeg xs v ≤ 2 * (uTimes xs v).card := by
  have hsub : (Finset.Icc 1 xs.length).filter (fun j => v ∈ triVerts xs j) ⊆
      (uTimes xs v).image (· + 1) ∪ uTimes xs v := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨h1, h2⟩, h3⟩ := hj
    rw [triVerts_red_iff xs h1 h2 hv] at h3
    rw [Finset.mem_union, Finset.mem_image]
    rcases h3 with h | h
    · left
      exact ⟨j - 1, by simp [uTimes]; omega, by omega⟩
    · right
      simp [uTimes]; omega
  calc triDeg xs v ≤ ((uTimes xs v).image (· + 1) ∪ uTimes xs v).card := Finset.card_le_card hsub
    _ ≤ ((uTimes xs v).image (· + 1)).card + (uTimes xs v).card := Finset.card_union_le _ _
    _ ≤ (uTimes xs v).card + (uTimes xs v).card :=
        Nat.add_le_add_right Finset.card_image_le _
    _ = 2 * (uTimes xs v).card := by ring

/-- All times at `v` are visits from the first one. -/
theorem uTimes_card_le_visits (xs : List Step) {v : ℕ} (hne : (uTimes xs v).Nonempty) :
    (uTimes xs v).card ≤ visits xs ((uTimes xs v).min' hne) := by
  set t₀ := (uTimes xs v).min' hne with ht₀
  have h0 : t₀ ∈ uTimes xs v := Finset.min'_mem _ hne
  have h0' : t₀ < xs.length + 1 ∧ uIdx xs t₀ = v := by simpa [uTimes] using h0
  unfold visits
  apply Finset.card_le_card
  intro t ht
  have ht' : t < xs.length + 1 ∧ uIdx xs t = v := by simpa [uTimes] using ht
  have hle : t₀ ≤ t := Finset.min'_le _ _ ht
  obtain ⟨h1, h2⟩ := u_eq_level xs hle (by omega) (h0'.2.trans ht'.2.symm)
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hle, by omega⟩, h1.symm, fun r hr => h2 r hr.1 hr.2⟩

theorem exists_visits_of_lt_maxTriDeg (xs : List Step) {k : ℕ} (hk : 2 * k < maxTriDeg xs) :
    ∃ t₀ ≤ xs.length, k + 1 ≤ visits xs t₀ := by
  unfold maxTriDeg at hk
  obtain ⟨v, hv, hlt⟩ := Finset.lt_sup_iff.1 hk
  simp only [Finset.mem_filter, Finset.mem_range] at hv
  have h1 := triDeg_le_two_visits xs hv.2
  have hne : (uTimes xs v).Nonempty := by
    apply Finset.card_pos.1
    omega
  refine ⟨(uTimes xs v).min' hne, ?_, ?_⟩
  · have := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.min'_mem (uTimes xs v) hne)).1
    omega
  · have := uTimes_card_le_visits xs hne
    omega

/-- **`maxTriDeg_tail`**: `P[2k < maxTriDeg] ≤ (n + 1) (3/4)^k`. -/
theorem maxTriDeg_tail (n k : ℕ) :
    walkLaw.real {ω : ℕ → Step | 2 * k < maxTriDeg (prefixList ω n)} ≤
      ((n : ℝ) + 1) * (3 / 4 : ℝ) ^ k := by
  have hsub : {ω : ℕ → Step | 2 * k < maxTriDeg (prefixList ω n)} ⊆
      ⋃ t₀ ∈ Finset.range (n + 1), {ω : ℕ → Step | k + 1 ≤ visits (prefixList ω n) t₀} := by
    intro ω hω
    obtain ⟨t₀, ht₀, hvis⟩ := exists_visits_of_lt_maxTriDeg (prefixList ω n) hω
    rw [prefixList_length'] at ht₀
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨t₀, by omega, hvis⟩
  calc walkLaw.real {ω : ℕ → Step | 2 * k < maxTriDeg (prefixList ω n)}
      ≤ walkLaw.real (⋃ t₀ ∈ Finset.range (n + 1),
          {ω : ℕ → Step | k + 1 ≤ visits (prefixList ω n) t₀}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ t₀ ∈ Finset.range (n + 1),
          walkLaw.real {ω : ℕ → Step | k + 1 ≤ visits (prefixList ω n) t₀} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t₀ ∈ Finset.range (n + 1), (3 / 4 : ℝ) ^ k :=
        Finset.sum_le_sum fun t₀ _ => visits_tail n t₀ k
    _ = ((n : ℝ) + 1) * (3 / 4 : ℝ) ^ k := by simp

end DirectedUST.Internal
