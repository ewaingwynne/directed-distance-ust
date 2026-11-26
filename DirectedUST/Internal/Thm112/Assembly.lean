module

public import DirectedUST.Internal.Thm112.AssemblyUpper
public import DirectedUST.Internal.Thm112.AssemblyLower

/-!
# Theorem 1.12 from the two scale statements (packet T8)

`thm_1_12_of_scales` is the statement of the frozen `thm_1_12` with the two Section 6 inputs
`Thm61Stmt`, `Thm64Stmt` (the exact types of `thm_6_1`, `thm_6_4`) as hypotheses (AUTO-26).  The
event `¬(lower ∧ upper)` is contained in the union of the upper-failure event (`upper_prob`) and the
lower-failure event (`lower_prob`).  Once `thm_6_1` and `thm_6_4` are sealed, the provider of the
frozen `thm_1_12` is `thm_1_12_of_scales thm_6_1 thm_6_4`.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm112

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal NNReal Topology
open DirectedUST.Internal.Thm110

/-- **Theorem 1.12 from the scale statements.** The statement of the frozen `thm_1_12`, for the
hypotheses `Thm61Stmt` (the type of `thm_6_1`) and `Thm64Stmt` (the type of `thm_6_4`). -/
theorem thm_1_12_of_scales (h61 : Thm61Stmt) (h64 : Thm64Stmt) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (L R : ℝ → Ω → ℝ) (hB : IsTwoSidedPlanarBM L R P) (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => P.real {ω | ¬ (
        (∃ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val →
          sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := by
  have hU := upper_prob h61 P L R hB p hp
  have hL := lower_prob h64 P L R hB p
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) (hU.add hL)
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg
    (add_nonneg measureReal_nonneg measureReal_nonneg)]
  refine (measureReal_mono (s₂ := {ω | ∃ a b : MatedCRTVertex (L · ω) (R · ω) 0 n,
      a.val ≤ b.val ∧ ¬ sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)} ∪
    {ω | ∀ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val →
        sdpE a b < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)}) ?_
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  rw [Set.mem_ofPred_eq, not_and_or] at hω
  rcases hω with h | h
  · right
    intro a b hab
    by_contra hlt
    exact h ⟨a, b, hab, not_lt.1 hlt⟩
  · left
    obtain ⟨a, ha⟩ := not_forall.1 h
    obtain ⟨b, hb⟩ := not_forall.1 ha
    obtain ⟨hab, hn⟩ := not_imp.1 hb
    exact ⟨a, b, hab, hn⟩

end DirectedUST.Internal.Thm112

end
