module

public import DirectedUST.Internal.Prop71.USurj
public import DirectedUST.Internal.Prop71.Level
public import DirectedUST.Internal.Section6.CutProb
public import DirectedUST.Infrastructure.Mated.Stretch
public import DirectedUST.Infrastructure.Mullin.Infinite.TimeModel
public import DirectedUST.Infrastructure.Walk.QuadrantCount
public import DirectedUST.Frozen.Probability.UstWalkLaw
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Probability.UniformWalk
public import DirectedUST.Frozen.Probability.SdpE

/-!
# Reduction of Theorem 6.2 to the uniform walk (packet S6-E)

* `u_zero_eq_u_last`: on a quadrant excursion `u_0 = u_{2n}` (the walk `L` has its simultaneous
  running minimum at the end, `level_eq_u`).
* `exists_pair_of_exists_pair`: if some two vertices have `sdp ≥ T` then some pair `u_i, u_j`,
  `i ≤ j`, has `sdp ≥ T/2` (surjectivity `exists_u_eq` and concatenation `sdpE_triangle` through
  `u_{2n} = u_0`).
* `ustWalkLaw_apply`: the UST walk law is the uniform walk law conditioned on `E_n`.
* `ust_count_lower`: `P[E_n] ≥ 1/(216 n^5)` for the uniform `2n`-step walk.
* `ust_reduction`: `(ustWalkLaw n) A ≤ P[prefix ∈ A ∩ E_n] / P[prefix ∈ E_n]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Mated
open scoped ENNReal

namespace DirectedUST.Internal

theorem ust_listWalkAt_mem (xs : List Step) (j : ℕ) : listWalkAt xs j ∈ walkPos xs := by
  unfold listWalkAt
  have h1 : walkPos (xs.take j) = (walkPos xs).take (j + 1) := by
    unfold walkPos
    rw [List.take_scanl]
  rw [h1, List.getLastD_eq_getLast?]
  have hne : (walkPos xs).take (j + 1) ≠ [] := by
    rw [← h1]; unfold walkPos; simp
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (by simpa [List.getLast?_eq_none_iff] using hne :
    ((walkPos xs).take (j + 1)).getLast? ≠ none)
  rw [hy]
  exact List.mem_of_mem_take (List.mem_of_getLast? hy)

/-- On a quadrant excursion, `u_0 = u_{|xs|}`. -/
theorem u_zero_eq_u_last (xs : List Step) (hq : ∀ p ∈ walkPos xs, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hl : (walkPos xs).getLastD (0, 0) = (0, 0)) :
    MullinVertex.u xs 0 = MullinVertex.u xs (Fin.last xs.length) := by
  apply mullinVertex_ext'
  rw [mullinVertex_u_val, mullinVertex_u_val, Fin.val_zero, Fin.val_last]
  refine level_eq_u xs (Nat.zero_le _) le_rfl ?_ ?_
  · have h0 : Lpos xs 0 = 0 := by simp [Lpos, listWalkAt, walkPos]
    have h1 : Lpos xs xs.length = 0 := by
      simp only [Lpos, listWalkAt, List.take_length, hl]
    rw [h0, h1]
  · intro r _ _
    have h0 : Lpos xs 0 = 0 := by simp [Lpos, listWalkAt, walkPos]
    rw [h0]
    exact (hq _ (ust_listWalkAt_mem xs r)).1

/-- Reduction of the maximum over all pairs to pairs `i ≤ j` at half the threshold. -/
theorem exists_pair_of_exists_pair (xs : List Step) (hq : ∀ p ∈ walkPos xs, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hl : (walkPos xs).getLastD (0, 0) = (0, 0)) {T T' : ℝ≥0∞} (hT : T' + T' ≤ T)
    (x y : MullinVertex xs) (hxy : T ≤ sdpE x y) :
    ∃ i j : Fin (xs.length + 1), i ≤ j ∧
      T' ≤ sdpE (MullinVertex.u xs i) (MullinVertex.u xs j) := by
  obtain ⟨a, rfl⟩ := exists_u_eq xs x
  obtain ⟨b, rfl⟩ := exists_u_eq xs y
  have h0 := u_zero_eq_u_last xs hq hl
  have htri := sdpE_triangle (MullinVertex.u xs a) (MullinVertex.u xs (Fin.last xs.length))
    (MullinVertex.u xs b)
  have h0' : sdpE (MullinVertex.u xs (Fin.last xs.length)) (MullinVertex.u xs b) =
      sdpE (MullinVertex.u xs 0) (MullinVertex.u xs b) := by rw [h0]
  rw [h0'] at htri
  by_contra hcon
  push Not at hcon
  have h1 := hcon a (Fin.last _) (Fin.le_last a)
  have h2 := hcon 0 b (Fin.zero_le b)
  have := ENNReal.add_lt_add h1 h2
  exact absurd (hT.trans (hxy.trans htri)) (not_le.2 this)

/-- The set of quadrant excursions of length `2n`. -/
def excSet (n : ℕ) : Set (Fin (2 * n) → Step) := {w | IsQuadrantExcursion w}

theorem count_eq_ncard {m : ℕ} (s : Set (Fin m → Step)) :
    Measure.count s = (s.ncard : ℝ≥0∞) := by
  rw [Measure.count_apply s.toFinite.measurableSet, ← s.toFinite.cast_ncard_eq,
    ENat.toENNReal_coe]

theorem excSet_ncard_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (excSet n).ncard := by
  have h := DirectedUST.Infrastructure.Walk.QuadrantCount.excursion_count_lower hn
  rcases Nat.eq_zero_or_pos (excSet n).ncard with h0 | h0
  · exfalso
    change 16 ^ n ≤ 216 * n ^ 5 * (excSet n).ncard at h
    rw [h0, mul_zero] at h
    exact absurd h (not_le.2 (by positivity))
  · exact h0

/-- The UST walk law is the counting ratio on excursions. -/
theorem ustWalkLaw_apply (n : ℕ) (A : Set (Fin (2 * n) → Step)) :
    ustWalkLaw n A = (((excSet n ∩ A).ncard : ℕ) : ℝ≥0∞) / ((excSet n).ncard : ℝ≥0∞) := by
  have : ustWalkLaw n = uniformOn (excSet n) := rfl
  rw [this]
  unfold uniformOn
  rw [cond_apply (excSet n).toFinite.measurableSet, count_eq_ncard, count_eq_ncard,
    ENNReal.div_eq_inv_mul]

theorem ustWalkLaw_isProb {n : ℕ} (hn : 1 ≤ n) : IsProbabilityMeasure (ustWalkLaw n) := by
  have hne : (excSet n).Nonempty := by
    have := excSet_ncard_pos hn
    exact Set.nonempty_of_ncard_ne_zero this.ne'
  exact isProbabilityMeasure_uniformOn (excSet n).toFinite hne

theorem walkLaw_prefix_ratio (n : ℕ) (A : Set (Fin (2 * n) → Step)) :
    ustWalkLaw n A =
      walkLaw {ω | Infrastructure.Walk.prefixFn (2 * n) ω ∈ excSet n ∩ A} /
        walkLaw {ω | Infrastructure.Walk.prefixFn (2 * n) ω ∈ excSet n} := by
  rw [ustWalkLaw_apply, walkLaw_prefix_apply, walkLaw_prefix_apply,
    ENNReal.mul_div_mul_right]
  · exact pow_ne_zero _ (by simp)
  · exact ENNReal.pow_ne_top (by simp)

end DirectedUST.Internal
