module

public import DirectedUST.Infrastructure.KMT.BridgeCoupling
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Gaussian skeletons of Brownian motion (KM4, part 1)

Source: S. Chatterjee, arXiv:0711.0501v3, §5 (proof of Lemma 5.1, `\label{mainlmm}`).

* `IsSkelLaw n ν`: `ν` is the law of a centered Gaussian vector `(Y_0, …, Y_n)` with
  `cov(Y_i, Y_j) = i ∧ j` (the skeleton of Brownian motion at the integer times).
* `IsSkelLaw.unique`: such a law is determined by its mean and covariance.
* `IsBridgeLaw.ae_last`: a bridge vanishes at its last coordinate almost surely.
* `isSkelLaw_skelVec`: a Brownian-bridge skeleton plus `(i/n)` times an independent `N(0, n)`
  is a Brownian-motion skeleton (`Y_i = Z_i + (i/n) Z`).
* `IsBrownianReal.isSkelLaw`: the integer-time skeleton of a Brownian motion has law `IsSkelLaw`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- `ν` is the law of a centered Gaussian vector `(Y_0, …, Y_n)` with `cov(Y_i, Y_j) = i ∧ j`. -/
def IsSkelLaw (n : ℕ) (ν : Measure (Fin (n + 1) → ℝ)) : Prop :=
  IsGaussian ν ∧ (∀ i : Fin (n + 1), ∫ x, x i ∂ν = 0) ∧
    ∀ i j : Fin (n + 1), cov[fun x => x i, fun x => x j; ν] = ((min (i : ℕ) (j : ℕ) : ℕ) : ℝ)

theorem IsSkelLaw.memLp_eval {n : ℕ} {ν : Measure (Fin (n + 1) → ℝ)} (h : IsSkelLaw n ν)
    (i : Fin (n + 1)) : MemLp (fun x : Fin (n + 1) → ℝ => x i) 2 ν := by
  have := h.1
  exact (IsGaussian.hasGaussianLaw_id (μ := ν)).eval i |>.memLp_two

theorem IsSkelLaw.covarianceBilinDual_eq {n : ℕ} {ν : Measure (Fin (n + 1) → ℝ)}
    (h : IsSkelLaw n ν) (L₁ L₂ : StrongDual ℝ (Fin (n + 1) → ℝ)) :
    covarianceBilinDual ν L₁ L₂ =
      ∑ i, ∑ j, L₁ (Pi.single i 1) * L₂ (Pi.single j 1) * ((min (i : ℕ) (j : ℕ) : ℕ) : ℝ) := by
  have := h.1
  rw [covarianceBilinDual_eq_covariance (IsGaussian.hasGaussianLaw_id (μ := ν)).memLp_two]
  have hL : ∀ L : StrongDual ℝ (Fin (n + 1) → ℝ), ∀ x : Fin (n + 1) → ℝ,
      L x = ∑ i, L (Pi.single i 1) * x i := by
    intro L x
    have := LinearMap.pi_apply_eq_sum_univ (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) x
    have e : ∀ i : Fin (n + 1), (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      intro i; funext j; simp [Pi.single_apply, eq_comm]
    simpa [mul_comm, e] using this
  have e1 : (fun x => L₁ x) =
      fun x => ∑ i, (fun x : Fin (n + 1) → ℝ => L₁ (Pi.single i 1) * x i) x := by
    funext x; simp only; rw [hL L₁ x]
  have e2 : (fun x => L₂ x) =
      fun x => ∑ i, (fun x : Fin (n + 1) → ℝ => L₂ (Pi.single i 1) * x i) x := by
    funext x; simp only; rw [hL L₂ x]
  have := covariance_fun_sum_fun_sum (μ := ν)
    (X := fun i (x : Fin (n + 1) → ℝ) => L₁ (Pi.single i 1) * x i)
    (Y := fun j (x : Fin (n + 1) → ℝ) => L₂ (Pi.single j 1) * x j)
    (fun i => (h.memLp_eval i).const_mul _) (fun j => (h.memLp_eval j).const_mul _)
  change cov[fun x => L₁ x, fun x => L₂ x; ν] = _
  rw [e1, e2, this]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, h.2.2 i j]
  ring

/-- A skeleton law is determined by its mean and covariance. -/
theorem IsSkelLaw.unique {n : ℕ} {ν ν' : Measure (Fin (n + 1) → ℝ)} (h : IsSkelLaw n ν)
    (h' : IsSkelLaw n ν') : ν = ν' := by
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

/-- A bridge vanishes at its last coordinate almost surely. -/
theorem IsBridgeLaw.ae_last {n : ℕ} {ν : Measure (Fin (n + 1) → ℝ)} (h : IsBridgeLaw n ν) :
    ∀ᵐ x ∂ν, x (Fin.last n) = 0 := by
  have := h.1
  have hP : IsProbabilityMeasure ν := (IsGaussian.hasGaussianLaw_id (μ := ν)).isProbabilityMeasure
  have hm := h.memLp_eval (Fin.last n)
  have hvar : Var[fun x : Fin (n + 1) → ℝ => x (Fin.last n); ν] = 0 := by
    rw [← covariance_self (measurable_pi_apply (Fin.last n)).aemeasurable, h.2.2]
    simp [bridgeCov]
  have := ae_eq_integral_of_variance_eq_zero hm hvar
  filter_upwards [this] with x hx
  rw [hx, h.2.1]

/-- The skeleton vector `Y_i = (i/n) Z + Z_i` built from a Gaussian `Z` and a bridge vector. -/
noncomputable def skelVec (n : ℕ) (p : ℝ × (Fin (n + 1) → ℝ)) : Fin (n + 1) → ℝ :=
  fun i => ((i : ℕ) : ℝ) / n * p.1 + p.2 i

theorem skelVec_linear (n : ℕ) :
    ∃ A : (ℝ × (Fin (n + 1) → ℝ)) →L[ℝ] (Fin (n + 1) → ℝ), ∀ p, A p = skelVec n p := by
  let f : (ℝ × (Fin (n + 1) → ℝ)) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := skelVec n
      map_add' := by
        intro p q
        funext i
        simp only [skelVec, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
      map_smul' := by
        intro c p
        funext i
        simp only [skelVec, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  exact ⟨LinearMap.toContinuousLinearMap f, fun p => rfl⟩

theorem measurable_skelVec (n : ℕ) : Measurable (skelVec n) := by
  obtain ⟨A, hA⟩ := skelVec_linear n
  have : skelVec n = ⇑A := (funext hA).symm
  rw [this]; exact A.measurable

theorem skelCov_aux {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n + 1)) :
    ((i : ℕ) : ℝ) / n * (((j : ℕ) : ℝ) / n) * (n : ℝ) + bridgeCov n i j =
      ((min (i : ℕ) (j : ℕ) : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold bridgeCov
  rcases le_total (i : ℕ) (j : ℕ) with hij | hij
  · rw [min_eq_left hij, max_eq_right hij]
    field_simp
    ring
  · rw [min_eq_right hij, max_eq_left hij]
    field_simp
    ring

/-- **Skeleton identification** (proof of Chatterjee's Lemma 5.1): a Brownian-bridge skeleton plus
`(i/n)` times an independent `N(0, n)` variable is a Brownian-motion skeleton. -/
theorem isSkelLaw_skelVec {n : ℕ} (hn : 1 ≤ n) {νB : Measure (Fin (n + 1) → ℝ)}
    (hB : IsBridgeLaw n νB) :
    IsSkelLaw n (((gaussianReal 0 (n : ℝ≥0)).prod νB).map (skelVec n)) := by
  obtain ⟨A, hA⟩ := skelVec_linear n
  have hAf : skelVec n = ⇑A := (funext hA).symm
  have hmeas : Measurable (skelVec n) := measurable_skelVec n
  have := hB.1
  have hPB : IsProbabilityMeasure νB :=
    (IsGaussian.hasGaussianLaw_id (μ := νB)).isProbabilityMeasure
  set νZ : Measure ℝ := gaussianReal 0 (n : ℝ≥0) with hνZ
  have hfZ : ∀ c : ℝ, MemLp (fun z : ℝ => c * z) 2 νZ := fun c =>
    (memLp_id_gaussianReal (μ := 0) (v := (n : ℝ≥0)) 2).const_mul c
  have hG : ∀ i : Fin (n + 1), MemLp (fun x : Fin (n + 1) → ℝ => x i) 2 νB := hB.memLp_eval
  refine ⟨by rw [hAf]; infer_instance, ?_, ?_⟩
  · intro i
    rw [integral_map hmeas.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    change ∫ p : ℝ × (Fin (n + 1) → ℝ), (fun z : ℝ => ((i : ℕ) : ℝ) / n * z) p.1 +
      (fun x : Fin (n + 1) → ℝ => x i) p.2 ∂(νZ.prod νB) = 0
    rw [integral_add (((hfZ _).comp_fst _).integrable (by norm_num))
      (((hG i).comp_snd _).integrable (by norm_num)),
      integral_prod_fst' (hfZ _).aestronglyMeasurable,
      integral_prod_snd' (hG i).aestronglyMeasurable, integral_const_mul, integral_id_gaussianReal,
      hB.2.1 i]
    simp
  · intro i j
    rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hmeas.aemeasurable]
    have e : ∀ i : Fin (n + 1), (fun x : Fin (n + 1) → ℝ => x i) ∘ skelVec n =
        fun p : ℝ × (Fin (n + 1) → ℝ) => (fun z : ℝ => ((i : ℕ) : ℝ) / n * z) p.1 +
          (fun x : Fin (n + 1) → ℝ => x i) p.2 := fun i => rfl
    rw [e i, e j, covariance_prod_add (hfZ _) (hfZ _) (hG i) (hG j), covariance_const_mul_left,
      covariance_const_mul_right, hB.2.2 i j,
      covariance_self (X := fun x : ℝ => x) (by fun_prop), hνZ, variance_fun_id_gaussianReal]
    simp only [NNReal.coe_natCast]
    rw [← skelCov_aux hn i j]
    ring

/-- The integer-time skeleton of a Brownian motion has the law `IsSkelLaw`. -/
theorem isSkelLaw_of_isBrownianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (n : ℕ) :
    IsSkelLaw n (μ.map fun ω (i : Fin (n + 1)) => B ((i : ℕ) : ℝ≥0) ω) := by
  classical
  have hGP := hB.toIsPreBrownianReal.isGaussianProcess
  let I : Finset ℝ≥0 := Finset.univ.image fun i : Fin (n + 1) => ((i : ℕ) : ℝ≥0)
  let L : (I → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun x i := x ⟨((i : ℕ) : ℝ≥0), by simp [I]⟩
      map_add' x y := by ext; simp
      map_smul' m x := by ext; simp }
  have hG : HasGaussianLaw (fun ω (i : Fin (n + 1)) => B ((i : ℕ) : ℝ≥0) ω) μ :=
    (hGP.hasGaussianLaw I).map L
  have hae : AEMeasurable (fun ω (i : Fin (n + 1)) => B ((i : ℕ) : ℝ≥0) ω) μ := hG.aemeasurable
  have hP : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  refine ⟨hG.isGaussian_map, fun i => ?_, fun i j => ?_⟩
  · rw [integral_map hae (measurable_pi_apply i).aestronglyMeasurable]
    exact hB.integral_eval _
  · rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hae]
    have := hB.covariance_fun_eval ((i : ℕ) : ℝ≥0) ((j : ℕ) : ℝ≥0)
    simp only [Function.comp_def]
    rw [this]
    simp


end

end DirectedUST.Infrastructure.KMT
