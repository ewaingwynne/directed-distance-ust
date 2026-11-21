/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Frozen.Probability.KMTMoment
public import DirectedUST.Frozen.Probability.GoodEvent
public import DirectedUST.Frozen.Probability.IsCouplingSeq
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Internal.Lemma73.Extension

/-!
# Condition (7.9) of `E^n(c)` by the exponential Chebyshev inequality (Lemma 7.3)

`cond1_prob`: from `KMTMoment b₀ b₁` and `c ≥ 10 (b₁ + p) / b₀`, the probability that Condition (1)
of `GoodEvent` fails is `O(n^{-p})` (both couplings `√2 Z` vs `B` and `Z̃` vs `B`).  `Cond1`, `Cond2`
are the first two conjuncts of `GoodEvent` (`goodEvent_iff`).
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

@[expose] public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Exponential Chebyshev inequality in `ℝ≥0∞`-moment form. -/
lemma real_le_exp_moment [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P)
    {b₀ : ℝ} (hb₀ : 0 < b₀) {K : ℝ}
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * f ω)) ∂P ≤ ENNReal.ofReal K) (a : ℝ) :
    P.real {ω | a ≤ f ω} ≤ max K 0 * Real.exp (-(b₀ * a)) := by
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (b₀ * f ω))) P :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_exp.comp_aemeasurable (hf.const_mul b₀)))
  have h1 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (Real.exp (b₀ * a)))
  have hsub : {ω | a ≤ f ω} ⊆
      {ω | ENNReal.ofReal (Real.exp (b₀ * a)) ≤ ENNReal.ofReal (Real.exp (b₀ * f ω))} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hb₀.le))
  have h2 : ENNReal.ofReal (Real.exp (b₀ * a)) * P {ω | a ≤ f ω} ≤ ENNReal.ofReal K :=
    (mul_le_mul_right (measure_mono hsub) _).trans (h1.trans h)
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal'] at h3
  rw [Measure.real, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith


/-- Every function on `Fin n → Step` is measurable (`Step` carries the discrete σ-algebra). -/
lemma measurable_of_finStep (n : ℕ) {β : Type} [MeasurableSpace β] (g : (Fin n → Step) → β) :
    Measurable g := by
  have h1 : DiscreteMeasurableSpace Step := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have h2 : Finite Step := by
    refine Finite.of_surjective
      (fun i : Fin 4 => match i with | 0 => Step.e1 | 1 => Step.e2 | 2 => Step.n1 | 3 => Step.n2) ?_
    intro s; cases s
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have : DiscreteMeasurableSpace (Fin n → Step) := inferInstance
  exact Measurable.of_discrete

lemma aemeasurable_L {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {L : ∀ n, ℝ≥0 → Ω n → ℝ} (hL : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (L n) (P n))
    [∀ n, IsProbabilityMeasure (P n)] (n j : ℕ) (hj : j ≤ n) :
    AEMeasurable (L n (j : ℝ≥0)) (P n) :=
  (hasLaw_eval_of_le (hL n) (by exact_mod_cast hj)).aemeasurable

lemma measurable_eucl : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => eucl p.1 p.2) := by
  unfold eucl; fun_prop


lemma sup_tail [IsProbabilityMeasure P] {n : ℕ} (d : Fin (n + 1) → Ω → ℝ)
    (hd : ∀ j, AEMeasurable (d j) P) {b₀ : ℝ} (hb₀ : 0 < b₀) {K : ℝ}
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j, d j ω)) ∂P ≤ ENNReal.ofReal K) (a : ℝ) :
    P.real {ω | ∃ j, a < d j ω} ≤ max K 0 * Real.exp (-(b₀ * a)) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (real_le_exp_moment (f := fun ω => ⨆ j, d j ω) (AEMeasurable.iSup hd) hb₀ h a)
  rintro ω ⟨j, hj⟩
  exact hj.le.trans (le_ciSup (f := fun j => d j ω) (Set.finite_range _).bddAbove j)

lemma rpow_exp_le {n : ℕ} (hn : 1 ≤ n) {e p : ℝ} (hep : e ≤ -p) :
    (n : ℝ) ^ e ≤ (n : ℝ) ^ (-p) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hep


/-- Condition (1) of `GoodEvent`. -/
def Cond1 (n : ℕ) (c : ℝ) (z : Fin n → Step) (s : Fin n → Bool × Bool) (bl br : ℝ≥0 → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ n →
      eucl (Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).1 : ℝ), Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).2 : ℝ))
          (bl j, br j) ≤ c / 10 * Real.log n ∧
      eucl ((signWalk (fun i => (s i).1) j : ℝ), (signWalk (fun i => (s i).2) j : ℝ)) (bl j, br j) ≤
        c / 10 * Real.log n

/-- Condition (2) of `GoodEvent`. -/
def Cond2 (n : ℕ) (bl br : ℝ≥0 → ℝ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i → (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i →
      eucl (bl u, br u) (bl v, br v) ≤ Real.log n

lemma goodEvent_iff (n : ℕ) (c : ℝ) (z : Fin n → Step) (s : Fin n → Bool × Bool) (bl br : ℝ≥0 → ℝ) :
    GoodEvent n c z s bl br ↔ Cond1 n c z s bl br ∧ Cond2 n bl br ∧ Cond3 n c bl ∧ Cond3 n c br :=
  Iff.rfl

theorem cond1_prob (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (p : ℝ)
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {Z : ∀ n, Ω n → Fin n → Step} {S : ∀ n, Ω n → Fin n → Bool × Bool} {L R : ∀ n, ℝ≥0 → Ω n → ℝ}
    (hC : IsCouplingSeq P Z S L R) (hK : KMTMoment P Z S L R b₀ b₁) (c : ℝ)
    (hc : 10 * (b₁ + p) / b₀ ≤ c) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (P n).real {ω | ¬ Cond1 n c (Z n ω) (S n ω) (L n · ω) (R n · ω)} ≤ C * (n : ℝ) ^ (-p) := by
  haveI : ∀ n, IsProbabilityMeasure (P n) := hC.prob
  obtain ⟨C₁, h₁⟩ := hK.1
  obtain ⟨C₂, h₂⟩ := hK.2
  refine ⟨max C₁ 0 + max C₂ 0, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with n hn₁ hn₂ hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set a : ℝ := c / 10 * Real.log n with ha
  have hexp : ∀ C : ℝ, max (C * (n : ℝ) ^ b₁) 0 * Real.exp (-(b₀ * a)) ≤ max C 0 * (n : ℝ) ^ (-p) := by
    intro C
    have h1 : max (C * (n : ℝ) ^ b₁) 0 = max C 0 * (n : ℝ) ^ b₁ := by
      rw [max_mul_of_nonneg _ _ (Real.rpow_nonneg hnpos.le _), zero_mul]
    rw [h1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
    rw [Real.rpow_def_of_pos hnpos, ← Real.exp_add]
    rw [Real.rpow_def_of_pos hnpos]
    refine Real.exp_le_exp.2 ?_
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hcb : 10 * (b₁ + p) ≤ b₀ * c := by
      rwa [div_le_iff₀ hb₀, mul_comm c] at hc
    rw [ha]
    nlinarith
  have hZ := hC.hZ n
  have hS := hC.hS n
  have mZ : ∀ j : Fin (n + 1), AEMeasurable (fun ω => eucl (Real.sqrt 2 * ((listWalkAt (List.ofFn (Z n ω)) j).1 : ℝ),
          Real.sqrt 2 * ((listWalkAt (List.ofFn (Z n ω)) j).2 : ℝ))
        (L n ((j : ℕ) : ℝ≥0) ω, R n ((j : ℕ) : ℝ≥0) ω)) (P n) := by
    intro j
    have hg : Measurable (fun z : Fin n → Step => ((Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).1 : ℝ),
          Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).2 : ℝ)) : ℝ × ℝ)) := measurable_of_finStep _ _
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.2
    exact measurable_eucl.comp_aemeasurable
      ((hg.comp_aemeasurable hZ.aemeasurable).prodMk
        ((aemeasurable_L hC.hL n j hj).prodMk (aemeasurable_L hC.hR n j hj)))
  have mS : ∀ j : Fin (n + 1), AEMeasurable (fun ω => eucl ((signWalk (fun i => (S n ω i).1) j : ℝ),
          (signWalk (fun i => (S n ω i).2) j : ℝ))
        (L n ((j : ℕ) : ℝ≥0) ω, R n ((j : ℕ) : ℝ≥0) ω)) (P n) := by
    intro j
    have hg : Measurable (fun z : Fin n → Bool × Bool => (((signWalk (fun i => (z i).1) j : ℝ),
          (signWalk (fun i => (z i).2) j : ℝ)) : ℝ × ℝ)) := Measurable.of_discrete
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.2
    exact measurable_eucl.comp_aemeasurable
      ((hg.comp_aemeasurable hS.aemeasurable).prodMk
        ((aemeasurable_L hC.hL n j hj).prodMk (aemeasurable_L hC.hR n j hj)))
  have tZ := sup_tail _ mZ hb₀ hn₁ a
  have tS := sup_tail _ mS hb₀ hn₂ a
  have hsub : {ω | ¬ Cond1 n c (Z n ω) (S n ω) (L n · ω) (R n · ω)} ⊆
      {ω | ∃ j : Fin (n + 1), a < eucl (Real.sqrt 2 * ((listWalkAt (List.ofFn (Z n ω)) j).1 : ℝ),
          Real.sqrt 2 * ((listWalkAt (List.ofFn (Z n ω)) j).2 : ℝ))
        (L n ((j : ℕ) : ℝ≥0) ω, R n ((j : ℕ) : ℝ≥0) ω)} ∪
      {ω | ∃ j : Fin (n + 1), a < eucl ((signWalk (fun i => (S n ω i).1) j : ℝ),
          (signWalk (fun i => (S n ω i).2) j : ℝ))
        (L n ((j : ℕ) : ℝ≥0) ω, R n ((j : ℕ) : ℝ≥0) ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Cond1, not_forall, not_and_or, not_le] at hω
    obtain ⟨j, hj, h | h⟩ := hω
    · exact Or.inl ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩
    · exact Or.inr ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩
  calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ max (C₁ * (n : ℝ) ^ b₁) 0 * Real.exp (-(b₀ * a)) + max (C₂ * (n : ℝ) ^ b₁) 0 * Real.exp (-(b₀ * a)) :=
        add_le_add tZ tS
    _ ≤ max C₁ 0 * (n : ℝ) ^ (-p) + max C₂ 0 * (n : ℝ) ^ (-p) := add_le_add (hexp _) (hexp _)
    _ = _ := by ring

end

end DirectedUST.Internal
