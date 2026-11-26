module

public import DirectedUST.Internal.Thm110.AssemblyUpper
public import DirectedUST.Internal.Thm110.AssemblyLower

/-!
# Theorem 1.10 from the two scale statements (packet T11)

`thm_1_10_of_scales` is the statement of the frozen `thm_1_10` with the two Section 6 inputs
`Thm61Stmt`, `Thm64Stmt` (the exact types of `thm_6_1`, `thm_6_4`) as hypotheses (AUTO-26).  The
uniform meandric system is the law of the arc diagrams of a pair of Dyck sign vectors, i.e. the
uniform sign pair of length `2n` conditioned on `DyckPair n` (`uniformMeandricSystem_eq`), an event
of probability at least `((2n+1)(n+1))^{-2}` (`dyckPair_prob_lower`); on it the directed distances
of `MS_n` are those of `IMS_{0,2n}` (`exists_point_iff`, `forall_point_iff`).  The bad event is
contained in the union of the upper-failure event (`ims_upper_prob`) and the lower-failure event
(`ims_lower_prob`), at the exponent `p + 4` to absorb the conditioning.  Once `thm_6_1` and
`thm_6_4` are sealed, the provider of the frozen `thm_1_10` is
`thm_1_10_of_scales thm_6_1 thm_6_4`.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory Set Filter Asymptotics DirectedUST DirectedUST.Mated
open scoped ENNReal NNReal Topology

/-- **Theorem 1.10 from the scale statements.** The statement of the frozen `thm_1_10`, for the
hypotheses `Thm61Stmt` (the type of `thm_6_1`) and `Thm64Stmt` (the type of `thm_6_4`). -/
theorem thm_1_10_of_scales (h61 : Thm61Stmt) (h64 : Thm64Stmt) (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => (uniformMeandricSystem n).real {M | ¬ (
        (∃ a b : MeandricPoint M, a.pt ≤ b.pt ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MeandricPoint M, a.pt ≤ b.pt →
          sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := by
  have hU := ims_upper_prob h61 (p + 4) (by positivity)
  have hL := ims_lower_prob h64 (p + 4)
  obtain ⟨C, hC0, hCb⟩ := (hU.add hL).exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hCb.bound
  refine IsBigO.of_bound (36 * C) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set U : Set (SignPair (2 * n)) := {s | ∃ a b : SignIMS s 0 (2 * n), a.val ≤ b.val ∧
    ¬ sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)} with hUdef
  set Lw : Set (SignPair (2 * n)) := {s | ∀ a b : SignIMS s 0 (2 * n), a.val ≤ b.val →
    sdpE a b < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)} with hLdef
  set c : ℝ := (1 / (((2 * n + 1) * (n + 1) : ℕ) : ℝ)) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hDlow : c ≤ (signMeasure (2 * n)).real (DyckPair n) := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (dyckPair_prob_lower n)
    rwa [ENNReal.toReal_ofReal hc0.le] at this
  have hsub : meandricOfSigns n ⁻¹' {M | ¬ (
        (∃ a b : MeandricPoint M, a.pt ≤ b.pt ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MeandricPoint M, a.pt ≤ b.pt →
          sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))} ≤ᵐ[
        (signMeasure (2 * n))[| DyckPair n]] (U ∪ Lw) := by
    filter_upwards [ae_cond_mem (measurableSet_dyckPair n)] with s hs h
    rw [mem_preimage, mem_ofPred_eq, not_and_or] at h
    rcases h with h | h
    · right
      have h' : ∀ a b : MeandricPoint (meandricOfSigns n s), a.pt ≤ b.pt →
          sdpE a b < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) := by
        intro a b hab
        by_contra hlt
        exact h ⟨a, b, hab, not_lt.1 hlt⟩
      exact (forall_point_iff hs (fun x => x < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) /
        (Real.log n) ^ 5))).1 h'
    · left
      have h' : ∃ a b : MeandricPoint (meandricOfSigns n s), a.pt ≤ b.pt ∧
          ¬ sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) := by
        obtain ⟨a, ha⟩ := not_forall.1 h
        obtain ⟨b, hb⟩ := not_forall.1 ha
        obtain ⟨hab, hn⟩ := not_imp.1 hb
        exact ⟨a, b, hab, hn⟩
      exact (exists_point_iff hs (fun x => ¬ x ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) *
        (Real.log n) ^ 8))).1 h'
  have h1 : (uniformMeandricSystem n).real {M | ¬ (
        (∃ a b : MeandricPoint M, a.pt ≤ b.pt ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MeandricPoint M, a.pt ≤ b.pt →
          sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))} ≤
      (signMeasure (2 * n)).real (U ∪ Lw) / c := by
    rw [Measure.real, uniformMeandricSystem_eq, ← Measure.real]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)) ?_
    exact cond_bound _ _ _ (measurableSet_dyckPair n) hc0 hDlow
  have h2 : (signMeasure (2 * n)).real (U ∪ Lw) ≤
      (signMeasure (2 * n)).real U + (signMeasure (2 * n)).real Lw := measureReal_union_le _ _
  have h3 := hN n hnN
  rw [Real.norm_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at h3
  have hcinv : c⁻¹ ≤ 36 * (n : ℝ) ^ 4 := by
    rw [hc, one_div, inv_pow, inv_inv]
    push_cast
    have : ((2 * (n : ℝ) + 1) * (n + 1)) ≤ 6 * (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    calc ((2 * (n : ℝ) + 1) * (n + 1)) ^ 2 ≤ (6 * (n : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
      _ = 36 * (n : ℝ) ^ 4 := by ring
  have h4 : (n : ℝ) ^ (-(p + 4)) * (n : ℝ) ^ 4 = (n : ℝ) ^ (-p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0]; congr 1; push_cast; ring
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]
  calc _ ≤ (signMeasure (2 * n)).real (U ∪ Lw) / c := h1
    _ = (signMeasure (2 * n)).real (U ∪ Lw) * c⁻¹ := div_eq_mul_inv _ _
    _ ≤ (C * (n : ℝ) ^ (-(p + 4))) * (36 * (n : ℝ) ^ 4) :=
        mul_le_mul (h2.trans h3) hcinv (inv_nonneg.2 hc0.le)
          (mul_nonneg hC0.le (Real.rpow_nonneg hn0.le _))
    _ = 36 * C * (n : ℝ) ^ (-p) := by rw [← h4]; ring

end DirectedUST.Internal.Thm110

end
