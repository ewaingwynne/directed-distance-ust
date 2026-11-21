module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.HalfPathFdd

/-!
# Partition characteristic function of the half-line limit (packet F5, pair)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F5; AUTO-14).  `partition_of_window`: if the window
law has the partition characteristic function at all monotone times starting at `0`, then the
half-line law `ν` has it at all monotone times `t` with `0 ≤ t 0` (prepend the time `0` with the
coefficient `0`).
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

theorem evalLocal_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : CadlagLocal) :
    evalLocal t x = x.1 ⟨t, ht⟩ := by
  unfold evalLocal
  simp only [max_eq_left ht]

/-- The time sequence `0, t 0, t 1, …, t n, t n, …`. -/
def prependZero {n : ℕ} (t : Fin (n + 1) → ℝ) : ℕ → ℝ :=
  fun i => if i = 0 then 0 else t ⟨min (i - 1) n, by omega⟩

theorem prependZero_succ {n : ℕ} (t : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    prependZero t (i.val + 1) = t i := by
  simp only [prependZero, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  congr 1
  ext
  change min i.val n = i.val
  have := i.isLt
  omega

theorem prependZero_zero {n : ℕ} (t : Fin (n + 1) → ℝ) : prependZero t 0 = 0 := by
  simp [prependZero]

theorem prependZero_monotone {n : ℕ} {t : Fin (n + 1) → ℝ} (h0 : 0 ≤ t 0) (ht : Monotone t) :
    Monotone (prependZero t) := by
  intro i j hij
  by_cases hi : i = 0
  · subst hi
    rw [prependZero_zero]
    by_cases hj : j = 0
    · subst hj; rw [prependZero_zero]
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have : prependZero t (j' + 1) = t ⟨min j' n, by omega⟩ := by
        simp [prependZero]
      rw [this]
      exact h0.trans (ht (Fin.zero_le _))
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have e1 : prependZero t (i' + 1) = t ⟨min i' n, by omega⟩ := by simp [prependZero]
    have e2 : prependZero t (j' + 1) = t ⟨min j' n, by omega⟩ := by simp [prependZero]
    rw [e1, e2]
    apply ht
    change min i' n ≤ min j' n
    omega

theorem prependZero_nonneg {n : ℕ} {t : Fin (n + 1) → ℝ} (h0 : 0 ≤ t 0) (ht : Monotone t)
    (i : ℕ) : 0 ≤ prependZero t i := by
  have := prependZero_monotone h0 ht (Nat.zero_le i)
  rwa [prependZero_zero] at this

theorem prependZero_le {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t) {B : ℝ}
    (hB : t (Fin.last n) ≤ B) (hB0 : 0 ≤ B) (i : ℕ) : prependZero t i ≤ B := by
  by_cases hi : i = 0
  · subst hi; rw [prependZero_zero]; exact hB0
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have e1 : prependZero t (i' + 1) = t ⟨min i' n, by omega⟩ := by simp [prependZero]
    rw [e1]
    exact (ht (Fin.le_last _)).trans hB

/-- The partition characteristic function transfers from a window law to the half-line law. -/
theorem partition_of_window {N : ℕ} {T : ℝ} (hT : (N : ℝ) + 1 < T) (c : ℝ)
    (ν : ProbabilityMeasure CadlagLocal)
    (νW : ProbabilityMeasure (J1WindowD T (pos_of_cutoff_lt hT)))
    (h : ν.map (finiteCutoffWindows N) = νW.map (cutoffFactor N hT))
    (hpart : ∀ (m : ℕ) (t : ℕ → J1Window T), (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin m → ℝ,
      ∫ x, Complex.exp (Complex.I * ((∑ j : Fin m,
          u j * (x.path.1 (t (j.val + 1)) - x.path.1 (t j.val)) : ℝ) : ℂ))
          ∂(νW : Measure (J1WindowD T (pos_of_cutoff_lt hT))) =
        ∏ j : Fin m, Complex.exp
          (-((((t (j.val + 1) : ℝ) - (t j.val : ℝ) : ℝ) : ℂ) *
            psiKappa (tailKappa c) (u j))))
    (n : ℕ) (t : Fin (n + 1) → ℝ) (h0 : 0 ≤ t 0) (ht : Monotone t)
    (hN : t (Fin.last n) ≤ N) (u : Fin n → ℝ) :
    ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
        u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ))
        ∂(ν : Measure CadlagLocal) =
      ∏ j : Fin n, Complex.exp
        (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * psiKappa (tailKappa c) (u j))) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ht0 : ∀ i, 0 ≤ t i := fun i => h0.trans (ht (Fin.zero_le _))
  have htN : ∀ i, t i ≤ N := fun i => (ht (Fin.le_last i)).trans hN
  let G : (Fin (n + 1) → ℝ) → ℂ := fun v => Complex.exp (Complex.I * ((∑ j : Fin n,
      u j * (v j.succ - v j.castSucc) : ℝ) : ℂ))
  have hG : Measurable G := by
    apply Complex.measurable_exp.comp
    apply (measurable_const.mul _)
    apply Complex.measurable_ofReal.comp
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.mul
      (((measurable_pi_apply _).comp measurable_id).sub ((measurable_pi_apply _).comp measurable_id))
  have hmap := map_eval_eq_of_marginal hT ν νW h t ht0 htN
  have hV : Measurable (fun x : CadlagLocal => fun i : Fin (n + 1) => x.1 ⟨t i, ht0 i⟩) :=
    measurable_pi_iff.mpr fun i => measurable_cadlagLocal_eval _
  have hW : Measurable (fun ξ : J1WindowD T (pos_of_cutoff_lt hT) =>
      fun i : Fin (n + 1) => ξ.path.1 ⟨t i, ht0 i, by linarith [htN i]⟩) :=
    measurable_pi_iff.mpr fun i =>
      measurable_j1WindowD_eval (pos_of_cutoff_lt hT) ⟨t i, ht0 i, by linarith [htN i]⟩
  have hl : ∫ x, G (fun i => x.1 ⟨t i, ht0 i⟩) ∂(ν : Measure CadlagLocal) =
      ∫ ξ, G (fun i => ξ.path.1 ⟨t i, ht0 i, by linarith [htN i]⟩)
        ∂(νW : Measure (J1WindowD T (pos_of_cutoff_lt hT))) := by
    rw [← integral_map hV.aemeasurable hG.aestronglyMeasurable, hmap,
      integral_map hW.aemeasurable hG.aestronglyMeasurable]
  have hlhs : ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
        u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ))
        ∂(ν : Measure CadlagLocal) =
      ∫ x, G (fun i => x.1 ⟨t i, ht0 i⟩) ∂(ν : Measure CadlagLocal) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G, evalLocal_of_nonneg (ht0 _)]
  rw [hlhs, hl]
  -- the window side, with the time sequence `0, t 0, …, t n`
  set tt : ℕ → J1Window T := fun i =>
    ⟨prependZero t i, prependZero_nonneg h0 ht i,
      (prependZero_le ht hN hN0 i).trans (by linarith)⟩ with htt
  have htt0 : ((tt 0 : J1Window T) : ℝ) = 0 := prependZero_zero t
  have httm : Monotone tt := fun i j hij => prependZero_monotone h0 ht hij
  have key := hpart (n + 1) tt htt0 httm (Fin.cons 0 u)
  have hsum : ∀ ξ : J1WindowD T (pos_of_cutoff_lt hT),
      ∑ j : Fin (n + 1), (Fin.cons 0 u : Fin (n + 1) → ℝ) j *
        (ξ.path.1 (tt (j.val + 1)) - ξ.path.1 (tt j.val)) =
      ∑ j : Fin n, u j * (ξ.path.1 ⟨t j.succ, ht0 _, by linarith [htN j.succ]⟩ -
        ξ.path.1 ⟨t j.castSucc, ht0 _, by linarith [htN j.castSucc]⟩) := by
    intro ξ
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : tt (j.val + 1 + 1) = ⟨t j.succ, ht0 _, by linarith [htN j.succ]⟩ :=
      Subtype.ext (prependZero_succ t j.succ)
    have e2 : tt (j.val + 1) = ⟨t j.castSucc, ht0 _, by linarith [htN j.castSucc]⟩ :=
      Subtype.ext (prependZero_succ t j.castSucc)
    rw [e1, e2]
  have hprod : ∏ j : Fin (n + 1), Complex.exp
      (-((((tt (j.val + 1) : ℝ) - (tt j.val : ℝ) : ℝ) : ℂ) *
        psiKappa (tailKappa c) ((Fin.cons 0 u : Fin (n + 1) → ℝ) j))) =
      ∏ j : Fin n, Complex.exp
        (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * psiKappa (tailKappa c) (u j))) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, psiKappa_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
      Fin.cons_succ, Fin.val_succ]
    refine Finset.prod_congr rfl fun j _ => ?_
    have e1 : ((tt (j.val + 1 + 1) : J1Window T) : ℝ) = t j.succ := prependZero_succ t j.succ
    have e2 : ((tt (j.val + 1) : J1Window T) : ℝ) = t j.castSucc := prependZero_succ t j.castSucc
    rw [e1, e2]
  rw [← hprod, ← key]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [G]
  rw [hsum ξ]

end

end

end DirectedUST.Infrastructure.HeavyTail
