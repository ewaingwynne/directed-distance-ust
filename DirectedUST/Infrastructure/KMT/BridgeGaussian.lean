module

public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Brownian-bridge law and the gluing of two bridges (KM3, Gaussian side)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, §4 (proof of
Thm 4.1, steps 2 and the covariance formula `\eqref{covform}`).

* `bridgeCov n i j = (i ∧ j)(n - (i ∨ j))/n` and `IsBridgeLaw n ν`: `ν` is the law of a centered
  Gaussian vector `(Z_0, …, Z_n)` with covariance `bridgeCov n`.
* `IsBridgeLaw.unique`: a Gaussian law on `Fin (n+1) → ℝ` is determined by its mean and covariance.
* `glueVec`, `isBridgeLaw_glue`: if `Z ~ N(0, k(n-k)/n)`, `Z' ~ bridge_k`, `Z'' ~ bridge_{n-k}` are
  independent, then `Y_i = Z'_i + (i/k) Z` (`i ≤ k`), `Y_i = Z''_{i-k} + ((n-i)/(n-k)) Z`
  (`i ≥ k`) is a bridge of length `n` (the three covariance cases).
* `isBridgeLaw_one`, `isBridgeLaw_two`: the bridges of length `1` and `2` (base cases).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- The Brownian-bridge covariance `(i ∧ j)(n - (i ∨ j))/n`. -/
noncomputable def bridgeCov (n i j : ℕ) : ℝ := (min i j : ℕ) * ((n : ℝ) - (max i j : ℕ)) / n

/-- `ν` is the law of a centered Gaussian vector `(Z_0, …, Z_n)` with covariance `bridgeCov n`. -/
def IsBridgeLaw (n : ℕ) (ν : Measure (Fin (n + 1) → ℝ)) : Prop :=
  IsGaussian ν ∧ (∀ i : Fin (n + 1), ∫ x, x i ∂ν = 0) ∧
    ∀ i j : Fin (n + 1), cov[fun x => x i, fun x => x j; ν] = bridgeCov n i j

theorem IsBridgeLaw.memLp_eval {n : ℕ} {ν : Measure (Fin (n + 1) → ℝ)} (h : IsBridgeLaw n ν)
    (i : Fin (n + 1)) : MemLp (fun x : Fin (n + 1) → ℝ => x i) 2 ν := by
  have := h.1
  exact (IsGaussian.hasGaussianLaw_id (μ := ν)).eval i |>.memLp_two

theorem IsBridgeLaw.covarianceBilinDual_eq {n : ℕ} {ν : Measure (Fin (n + 1) → ℝ)}
    (h : IsBridgeLaw n ν) (L₁ L₂ : StrongDual ℝ (Fin (n + 1) → ℝ)) :
    covarianceBilinDual ν L₁ L₂ =
      ∑ i, ∑ j, L₁ (Pi.single i 1) * L₂ (Pi.single j 1) * bridgeCov n i j := by
  have := h.1
  rw [covarianceBilinDual_eq_covariance (IsGaussian.hasGaussianLaw_id (μ := ν)).memLp_two]
  have hL : ∀ L : StrongDual ℝ (Fin (n + 1) → ℝ), ∀ x : Fin (n + 1) → ℝ,
      L x = ∑ i, L (Pi.single i 1) * x i := by
    intro L x
    have := LinearMap.pi_apply_eq_sum_univ (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) x
    have e : ∀ i : Fin (n + 1), (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      intro i; funext j; simp [Pi.single_apply, eq_comm]
    simpa [mul_comm, e] using this
  have e1 : (fun x => L₁ x) = fun x => ∑ i, (fun x : Fin (n + 1) → ℝ => L₁ (Pi.single i 1) * x i) x := by
    funext x; simp only; rw [hL L₁ x]
  have e2 : (fun x => L₂ x) = fun x => ∑ i, (fun x : Fin (n + 1) → ℝ => L₂ (Pi.single i 1) * x i) x := by
    funext x; simp only; rw [hL L₂ x]
  have := covariance_fun_sum_fun_sum (μ := ν) (X := fun i (x : Fin (n + 1) → ℝ) => L₁ (Pi.single i 1) * x i)
    (Y := fun j (x : Fin (n + 1) → ℝ) => L₂ (Pi.single j 1) * x j)
    (fun i => (h.memLp_eval i).const_mul _) (fun j => (h.memLp_eval j).const_mul _)
  show cov[fun x => L₁ x, fun x => L₂ x; ν] = _
  rw [e1, e2, this]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, h.2.2 i j]
  ring

theorem IsBridgeLaw.unique {n : ℕ} {ν ν' : Measure (Fin (n + 1) → ℝ)} (h : IsBridgeLaw n ν)
    (h' : IsBridgeLaw n ν') : ν = ν' := by
  have := h.1
  have := h'.1
  apply IsGaussian.ext_covarianceBilinDual
  · ext i
    have e1 := eval_integral (μ := ν) (f := fun x : Fin (n + 1) → ℝ => x)
      (fun j => (h.memLp_eval j).integrable (by simp)) i
    have e2 := eval_integral (μ := ν') (f := fun x : Fin (n + 1) → ℝ => x)
      (fun j => (h'.memLp_eval j).integrable (by simp)) i
    simp only [id_eq]
    rw [e1, e2, h.2.1 i, h'.2.1 i]
  · ext L₁ L₂
    rw [h.covarianceBilinDual_eq, h'.covarianceBilinDual_eq]

section CovProd

variable {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]

omit [IsProbabilityMeasure μ₁] in
theorem covariance_prod_fst {f g : Ω₁ → ℝ} (hf : AEStronglyMeasurable f μ₁)
    (hg : AEStronglyMeasurable g μ₁) :
    cov[fun p : Ω₁ × Ω₂ => f p.1, fun p : Ω₁ × Ω₂ => g p.1; μ₁.prod μ₂] = cov[f, g; μ₁] := by
  have h := covariance_map (μ := μ₁.prod μ₂) (Z := Prod.fst) (X := f) (Y := g)
    (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact hf)
    (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact hg) measurable_fst.aemeasurable
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h.symm

theorem covariance_prod_snd {f g : Ω₂ → ℝ} (hf : AEStronglyMeasurable f μ₂)
    (hg : AEStronglyMeasurable g μ₂) :
    cov[fun p : Ω₁ × Ω₂ => f p.2, fun p : Ω₁ × Ω₂ => g p.2; μ₁.prod μ₂] = cov[f, g; μ₂] := by
  have h := covariance_map (μ := μ₁.prod μ₂) (Z := Prod.snd) (X := f) (Y := g)
    (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact hf)
    (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact hg) measurable_snd.aemeasurable
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h.symm

/-- Covariance of sums of functions of independent coordinates. -/
theorem covariance_prod_add {f₁ f₂ : Ω₁ → ℝ} {g₁ g₂ : Ω₂ → ℝ}
    (hf₁ : MemLp f₁ 2 μ₁) (hf₂ : MemLp f₂ 2 μ₁) (hg₁ : MemLp g₁ 2 μ₂) (hg₂ : MemLp g₂ 2 μ₂) :
    cov[fun p : Ω₁ × Ω₂ => f₁ p.1 + g₁ p.2, fun p : Ω₁ × Ω₂ => f₂ p.1 + g₂ p.2; μ₁.prod μ₂] =
      cov[f₁, f₂; μ₁] + cov[g₁, g₂; μ₂] := by
  have a1 : MemLp (fun p : Ω₁ × Ω₂ => f₁ p.1) 2 (μ₁.prod μ₂) := hf₁.comp_fst μ₂
  have a2 : MemLp (fun p : Ω₁ × Ω₂ => f₂ p.1) 2 (μ₁.prod μ₂) := hf₂.comp_fst μ₂
  have b1 : MemLp (fun p : Ω₁ × Ω₂ => g₁ p.2) 2 (μ₁.prod μ₂) := hg₁.comp_snd μ₁
  have b2 : MemLp (fun p : Ω₁ × Ω₂ => g₂ p.2) 2 (μ₁.prod μ₂) := hg₂.comp_snd μ₁
  have e1 : (fun p : Ω₁ × Ω₂ => f₁ p.1 + g₁ p.2) =
      (fun p : Ω₁ × Ω₂ => f₁ p.1) + (fun p : Ω₁ × Ω₂ => g₁ p.2) := rfl
  have e2 : (fun p : Ω₁ × Ω₂ => f₂ p.1 + g₂ p.2) =
      (fun p : Ω₁ × Ω₂ => f₂ p.1) + (fun p : Ω₁ × Ω₂ => g₂ p.2) := rfl
  rw [e1, e2, covariance_add_left a1 b1 (a2.add b2), covariance_add_right a1 a2 b2,
    covariance_add_right b1 a2 b2, covariance_fst_snd_prod hf₁ hg₂,
    covariance_comm (fun p : Ω₁ × Ω₂ => g₁ p.2), covariance_fst_snd_prod hf₂ hg₁,
    covariance_prod_fst hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable,
    covariance_prod_snd hg₁.aestronglyMeasurable hg₂.aestronglyMeasurable]
  ring

end CovProd

section GlueLaw

/-- The coefficient of the middle Gaussian `Z` in the glued bridge at position `i`. -/
noncomputable def glueCoeff (n k i : ℕ) : ℝ :=
  if i ≤ k then (i : ℝ) / k else ((n : ℝ) - i) / ((n : ℝ) - k)

/-- The left-bridge contribution at position `i`. -/
noncomputable def glueLeft (n k : ℕ) (i : Fin (n + 1)) (l : Fin (k + 1) → ℝ) : ℝ :=
  if h : i.val ≤ k then l ⟨i.val, by omega⟩ else 0

/-- The right-bridge contribution at position `i`. -/
noncomputable def glueRight (n k : ℕ) (i : Fin (n + 1)) (r : Fin (n - k + 1) → ℝ) : ℝ :=
  if h : i.val ≤ k then 0 else r ⟨i.val - k, by omega⟩

/-- The glued bridge vector `Y_i = Z_i + (i/k) Z` for `i ≤ k`, `Y_i = Z'_{i-k} + ((n-i)/(n-k)) Z`
for `i ≥ k`. -/
noncomputable def glueVec (n k : ℕ) (p : ℝ × ((Fin (k + 1) → ℝ) × (Fin (n - k + 1) → ℝ))) :
    Fin (n + 1) → ℝ :=
  fun i => glueCoeff n k i * p.1 + (glueLeft n k i p.2.1 + glueRight n k i p.2.2)

theorem glueVec_linear (n k : ℕ) :
    ∃ A : (ℝ × ((Fin (k + 1) → ℝ) × (Fin (n - k + 1) → ℝ))) →L[ℝ] (Fin (n + 1) → ℝ),
      ∀ p, A p = glueVec n k p := by
  let f : (ℝ × ((Fin (k + 1) → ℝ) × (Fin (n - k + 1) → ℝ))) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := glueVec n k
      map_add' := by
        intro p q
        funext i
        by_cases h : i.val ≤ k <;> simp [glueVec, glueLeft, glueRight, h] <;> ring
      map_smul' := by
        intro c p
        funext i
        by_cases h : i.val ≤ k <;> simp [glueVec, glueLeft, glueRight, h] <;> ring }
  exact ⟨LinearMap.toContinuousLinearMap f, fun p => rfl⟩

theorem integral_prod_fst' {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₁ → ℝ} (hf : AEStronglyMeasurable f μ₁) :
    ∫ p : Ω₁ × Ω₂, f p.1 ∂(μ₁.prod μ₂) = ∫ x, f x ∂μ₁ := by
  have h := integral_map (μ := μ₁.prod μ₂) (φ := Prod.fst) (f := f) measurable_fst.aemeasurable
    (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact hf)
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h.symm

theorem integral_prod_snd' {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₂ → ℝ} (hf : AEStronglyMeasurable f μ₂) :
    ∫ p : Ω₁ × Ω₂, f p.2 ∂(μ₁.prod μ₂) = ∫ x, f x ∂μ₂ := by
  have h := integral_map (μ := μ₁.prod μ₂) (φ := Prod.snd) (f := f) measurable_snd.aemeasurable
    (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact hf)
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h.symm

theorem glueCoeff_cov {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (i j : Fin (n + 1))
    (c : ℝ) (hc : c = (k : ℝ) * (n - k) / n)
    (a b : ℝ) (ha : a = glueCoeff n k i) (hb : b = glueCoeff n k j)
    (X Y : ℝ) (hX : X = if i.val ≤ k then (if j.val ≤ k then bridgeCov k i j else 0) else 0)
    (hY : Y = if i.val ≤ k then 0 else (if j.val ≤ k then 0 else
      bridgeCov (n - k) (i.val - k) (j.val - k))) :
    a * b * c + X + Y = bridgeCov n i j := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hnk0 : (0 : ℝ) < (n : ℝ) - k := by linarith
  subst hc ha hb hX hY
  unfold glueCoeff bridgeCov
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
  · simp only [hi, hj, ite_true]
    rcases le_total i.val j.val with hij | hij
    · simp only [min_eq_left hij, max_eq_right hij]
      field_simp
      ring
    · simp only [min_eq_right hij, max_eq_left hij]
      field_simp
      ring
  · simp only [hi, hj, ite_true, ite_false]
    have hij : i.val ≤ j.val := by omega
    simp only [min_eq_left hij, max_eq_right hij]
    field_simp
    ring
  · simp only [hi, hj, ite_true, ite_false]
    have hij : j.val ≤ i.val := by omega
    simp only [min_eq_right hij, max_eq_left hij]
    field_simp
    ring
  · simp only [hi, hj, ite_false]
    have hik : k ≤ i.val := by omega
    have hjk : k ≤ j.val := by omega
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hkn.le]
    rcases le_total i.val j.val with hij | hij
    · rw [min_eq_left hij, max_eq_right hij, min_eq_left (by omega : i.val - k ≤ j.val - k),
        max_eq_right (by omega : i.val - k ≤ j.val - k), hnk, Nat.cast_sub hik, Nat.cast_sub hjk]
      field_simp
      ring
    · rw [min_eq_right hij, max_eq_left hij, min_eq_right (by omega : j.val - k ≤ i.val - k),
        max_eq_left (by omega : j.val - k ≤ i.val - k), hnk, Nat.cast_sub hik, Nat.cast_sub hjk]
      field_simp
      ring

theorem memLp_glueLeft {n k : ℕ} {νL : Measure (Fin (k + 1) → ℝ)} (hL : IsBridgeLaw k νL)
    (i : Fin (n + 1)) : MemLp (glueLeft n k i) 2 νL := by
  have := hL.1
  by_cases h : i.val ≤ k
  · have := hL.memLp_eval ⟨i.val, by omega⟩
    rw [show glueLeft n k i = fun l : Fin (k + 1) → ℝ => l ⟨i.val, by omega⟩ from by
      funext l; simp [glueLeft, h]]
    exact this
  · rw [show glueLeft n k i = fun _ : Fin (k + 1) → ℝ => (0 : ℝ) from by
      funext l; simp [glueLeft, h]]
    exact memLp_const 0

theorem memLp_glueRight {n k : ℕ} {νR : Measure (Fin (n - k + 1) → ℝ)}
    (hR : IsBridgeLaw (n - k) νR) (i : Fin (n + 1)) : MemLp (glueRight n k i) 2 νR := by
  have := hR.1
  by_cases h : i.val ≤ k
  · rw [show glueRight n k i = fun _ : Fin (n - k + 1) → ℝ => (0 : ℝ) from by
      funext l; simp [glueRight, h]]
    exact memLp_const 0
  · have := hR.memLp_eval ⟨i.val - k, by omega⟩
    rw [show glueRight n k i = fun r : Fin (n - k + 1) → ℝ => r ⟨i.val - k, by omega⟩ from by
      funext l; simp [glueRight, h]]
    exact this

theorem integral_glueLeft {n k : ℕ} {νL : Measure (Fin (k + 1) → ℝ)} (hL : IsBridgeLaw k νL)
    (i : Fin (n + 1)) : ∫ l, glueLeft n k i l ∂νL = 0 := by
  by_cases h : i.val ≤ k
  · rw [show glueLeft n k i = fun l : Fin (k + 1) → ℝ => l ⟨i.val, by omega⟩ from by
      funext l; simp [glueLeft, h]]
    exact hL.2.1 _
  · rw [show glueLeft n k i = fun _ : Fin (k + 1) → ℝ => (0 : ℝ) from by
      funext l; simp [glueLeft, h]]
    simp

theorem integral_glueRight {n k : ℕ} {νR : Measure (Fin (n - k + 1) → ℝ)}
    (hR : IsBridgeLaw (n - k) νR) (i : Fin (n + 1)) : ∫ r, glueRight n k i r ∂νR = 0 := by
  by_cases h : i.val ≤ k
  · rw [show glueRight n k i = fun _ : Fin (n - k + 1) → ℝ => (0 : ℝ) from by
      funext l; simp [glueRight, h]]
    simp
  · rw [show glueRight n k i = fun r : Fin (n - k + 1) → ℝ => r ⟨i.val - k, by omega⟩ from by
      funext l; simp [glueRight, h]]
    exact hR.2.1 _

theorem covariance_glueLeft {n k : ℕ} {νL : Measure (Fin (k + 1) → ℝ)} (hL : IsBridgeLaw k νL)
    (i j : Fin (n + 1)) : cov[glueLeft n k i, glueLeft n k j; νL] =
      if i.val ≤ k then (if j.val ≤ k then bridgeCov k i j else 0) else 0 := by
  have := hL.1
  by_cases hi : i.val ≤ k
  · by_cases hj : j.val ≤ k
    · rw [show glueLeft n k i = fun l : Fin (k + 1) → ℝ => l ⟨i.val, by omega⟩ from by
        funext l; simp [glueLeft, hi],
        show glueLeft n k j = fun l : Fin (k + 1) → ℝ => l ⟨j.val, by omega⟩ from by
        funext l; simp [glueLeft, hj]]
      simp only [hi, hj, ite_true]
      exact hL.2.2 _ _
    · rw [show glueLeft n k j = fun _ : Fin (k + 1) → ℝ => (0 : ℝ) from by
        funext l; simp [glueLeft, hj]]
      simp only [hi, hj, ite_true, ite_false]
      exact covariance_const_right 0
  · rw [show glueLeft n k i = fun _ : Fin (k + 1) → ℝ => (0 : ℝ) from by
      funext l; simp [glueLeft, hi]]
    simp only [hi, ite_false]
    exact covariance_const_left 0

theorem covariance_glueRight {n k : ℕ} {νR : Measure (Fin (n - k + 1) → ℝ)}
    (hR : IsBridgeLaw (n - k) νR) (i j : Fin (n + 1)) :
    cov[glueRight n k i, glueRight n k j; νR] =
      if i.val ≤ k then 0 else (if j.val ≤ k then 0 else bridgeCov (n - k) (i.val - k) (j.val - k)) := by
  have := hR.1
  by_cases hi : i.val ≤ k
  · rw [show glueRight n k i = fun _ : Fin (n - k + 1) → ℝ => (0 : ℝ) from by
      funext l; simp [glueRight, hi]]
    simp only [hi, ite_true]
    exact covariance_const_left 0
  · by_cases hj : j.val ≤ k
    · rw [show glueRight n k j = fun _ : Fin (n - k + 1) → ℝ => (0 : ℝ) from by
        funext l; simp [glueRight, hj]]
      simp only [hi, hj, ite_true, ite_false]
      exact covariance_const_right 0
    · rw [show glueRight n k i = fun r : Fin (n - k + 1) → ℝ => r ⟨i.val - k, by omega⟩ from by
        funext l; simp [glueRight, hi],
        show glueRight n k j = fun r : Fin (n - k + 1) → ℝ => r ⟨j.val - k, by omega⟩ from by
        funext l; simp [glueRight, hj]]
      simp only [hi, hj, ite_false]
      exact hR.2.2 _ _

/-- The glued bridge: the product of the middle Gaussian and two independent bridges, mapped by
`glueVec`, is a bridge law (the three covariance cases of Chatterjee §4, step 2). -/
theorem isBridgeLaw_glue {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {νL : Measure (Fin (k + 1) → ℝ)} {νR : Measure (Fin (n - k + 1) → ℝ)}
    (hL : IsBridgeLaw k νL) (hR : IsBridgeLaw (n - k) νR) :
    IsBridgeLaw n (((gaussianReal 0 (((k : ℝ) * (n - k) / n).toNNReal)).prod (νL.prod νR)).map
      (glueVec n k)) := by
  obtain ⟨A, hA⟩ := glueVec_linear n k
  have hAf : glueVec n k = ⇑A := (funext hA).symm
  have hmeas : Measurable (glueVec n k) := by rw [hAf]; exact A.measurable
  have := hL.1
  have := hR.1
  set νZ : Measure ℝ := gaussianReal 0 (((k : ℝ) * (n - k) / n).toNNReal) with hνZ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hc0 : 0 ≤ (k : ℝ) * (n - k) / n := by
    have : (0 : ℝ) ≤ (n : ℝ) - k := by linarith
    positivity
  have hcoe : ((((k : ℝ) * (n - k) / n).toNNReal : ℝ≥0) : ℝ) = (k : ℝ) * (n - k) / n :=
    Real.coe_toNNReal _ hc0
  have hfZ : ∀ c : ℝ, MemLp (fun z : ℝ => c * z) 2 νZ := fun c =>
    (memLp_id_gaussianReal (μ := 0) (v := ((k : ℝ) * (n - k) / n).toNNReal) 2).const_mul c
  have hG : ∀ i : Fin (n + 1), MemLp (fun q : (Fin (k + 1) → ℝ) × (Fin (n - k + 1) → ℝ) =>
      glueLeft n k i q.1 + glueRight n k i q.2) 2 (νL.prod νR) := fun i =>
    ((memLp_glueLeft hL i).comp_fst νR).add ((memLp_glueRight hR i).comp_snd νL)
  refine ⟨by rw [hAf]; infer_instance, ?_, ?_⟩
  · intro i
    rw [integral_map hmeas.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    have e : (fun p : ℝ × ((Fin (k + 1) → ℝ) × (Fin (n - k + 1) → ℝ)) => glueVec n k p i) =
        fun p => (fun z : ℝ => glueCoeff n k i * z) p.1 +
          (fun q : (Fin (k + 1) → ℝ) × (Fin (n - k + 1) → ℝ) =>
            glueLeft n k i q.1 + glueRight n k i q.2) p.2 := rfl
    change ∫ p : ℝ × ((Fin (k + 1) → ℝ) × (Fin (n - k + 1) → ℝ)), (fun z : ℝ => glueCoeff n k i * z) p.1 +
          (fun q : (Fin (k + 1) → ℝ) × (Fin (n - k + 1) → ℝ) =>
            glueLeft n k i q.1 + glueRight n k i q.2) p.2 ∂(νZ.prod (νL.prod νR)) = 0
    rw [integral_add (((hfZ _).comp_fst _).integrable (by norm_num))
      (((hG i).comp_snd _).integrable (by norm_num)),
      integral_prod_fst' (hfZ _).aestronglyMeasurable,
      integral_prod_snd' (hG i).aestronglyMeasurable,
      integral_add ((memLp_glueLeft hL i).comp_fst νR |>.integrable (by norm_num))
        ((memLp_glueRight hR i).comp_snd νL |>.integrable (by norm_num)),
      integral_prod_fst' (memLp_glueLeft hL i).aestronglyMeasurable,
      integral_prod_snd' (memLp_glueRight hR i).aestronglyMeasurable,
      integral_glueLeft hL, integral_glueRight hR, integral_const_mul, integral_id_gaussianReal]
    simp
  · intro i j
    rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hmeas.aemeasurable]
    have e : ∀ i : Fin (n + 1), (fun x : Fin (n + 1) → ℝ => x i) ∘ glueVec n k =
        fun p : ℝ × ((Fin (k + 1) → ℝ) × (Fin (n - k + 1) → ℝ)) =>
          (fun z : ℝ => glueCoeff n k i * z) p.1 +
          (fun q : (Fin (k + 1) → ℝ) × (Fin (n - k + 1) → ℝ) =>
            glueLeft n k i q.1 + glueRight n k i q.2) p.2 := fun i => rfl
    rw [e i, e j, covariance_prod_add (hfZ _) (hfZ _) (hG i) (hG j),
      covariance_prod_add (memLp_glueLeft hL i) (memLp_glueLeft hL j) (memLp_glueRight hR i)
        (memLp_glueRight hR j), covariance_glueLeft hL, covariance_glueRight hR,
      covariance_const_mul_left, covariance_const_mul_right]
    have hv : cov[fun x : ℝ => x, fun x : ℝ => x; νZ] = ((k : ℝ) * (n - k) / n) := by
      rw [covariance_self (X := fun x : ℝ => x) (by fun_prop), hνZ, variance_fun_id_gaussianReal,
        hcoe]
    rw [hv]
    have := glueCoeff_cov hk1 hkn i j ((k : ℝ) * (n - k) / n) rfl (glueCoeff n k i) (glueCoeff n k j)
      rfl rfl _ _ rfl rfl
    rw [← this]
    ring

end GlueLaw

section Base

theorem isBridgeLaw_one : IsBridgeLaw 1 (Measure.dirac (0 : Fin 2 → ℝ)) := by
  refine ⟨inferInstance, fun i => by simp, fun i j => ?_⟩
  have : IsProbabilityMeasure (Measure.dirac (0 : Fin 2 → ℝ)) := inferInstance
  simp only [covariance, integral_dirac, Pi.zero_apply, sub_self, mul_zero]
  fin_cases i <;> fin_cases j <;> simp [bridgeCov]

/-- The explicit bridge law for `n = 2`: `(0, Z, 0)` with `Z ~ N(0, 1/2)`. -/
noncomputable def bridgeLawTwo : Measure (Fin 3 → ℝ) :=
  (gaussianReal 0 (1 / 2 : ℝ≥0)).map (fun z : ℝ => z • (![0, 1, 0] : Fin 3 → ℝ))

theorem isBridgeLaw_two : IsBridgeLaw 2 bridgeLawTwo := by
  have hmeas : Measurable (fun z : ℝ => z • (![0, 1, 0] : Fin 3 → ℝ)) := by fun_prop
  have hCLM : (fun z : ℝ => z • (![0, 1, 0] : Fin 3 → ℝ)) =
      ⇑(ContinuousLinearMap.toSpanSingleton ℝ (![0, 1, 0] : Fin 3 → ℝ)) := by
    funext z; simp
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · unfold bridgeLawTwo
    rw [hCLM]; infer_instance
  · unfold bridgeLawTwo
    rw [integral_map hmeas.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_mul_const, integral_id_gaussianReal]
    simp
  · unfold bridgeLawTwo
    rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hmeas.aemeasurable]
    have e : ∀ i : Fin 3, (fun x : Fin 3 → ℝ => x i) ∘ (fun z : ℝ => z • (![0, 1, 0] : Fin 3 → ℝ)) =
        fun z => (![0, 1, 0] : Fin 3 → ℝ) i * z := by
      intro i; funext z; fin_cases i <;> simp
    rw [e i, e j, covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (X := fun x : ℝ => x) (by fun_prop), variance_fun_id_gaussianReal]
    fin_cases i <;> fin_cases j <;> simp [bridgeCov]; all_goals norm_num

end Base

end

end DirectedUST.Infrastructure.KMT
