module

public import DirectedUST.Infrastructure.Brownian.GaussianLimit
public import DirectedUST.Infrastructure.Brownian.GaussianMax
public import DirectedUST.Infrastructure.Brownian.SchauderCovariance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The Lévy–Ciesielski process is a Brownian motion on `[0,1]`

On `LCSpace = (ℕ × ℕ ⊕ Unit → ℝ)` with the product measure `lcMeasure = ⊗ N(0,1)` we define the
process `lcB t ω = lim_m (ξ₋₁ t + ∑_{n<m} ∑_{k<2^n} ξ_{n,k} s_{n,k}(t))` on the measurable
good event `lcGood` (where `|ξ_{n,k}| ≤ 2√(n+1)` eventually, which has probability one) and
`lcB t ω = 0` off it.  We prove:

* `measurable_lcB`, `measurable_lcPath`: each `lcB t` and the path map `ω ↦ (t ↦ lcB t ω)` are measurable;
* `continuous_lcB`: every path is continuous;
* `hasLaw_lcComb`: every finite linear combination `∑ a_i lcB(τ_i)` with `τ_i ∈ [0,1]` is centered
  Gaussian with variance `∑∑ a_i a_j min(τ_i, τ_j)`;
* `hasLaw_lcProcess_projectiveFamily`: for `lcProcess t = lcB (min t 1)` indexed by `ℝ≥0` and a finite
  `I ⊆ [0,1]`, the law of `(lcProcess t)_{t∈I}` is `BrownianReal.projectiveFamily I`;
* `lcProcess_brownianOn_one`: the fields of `IsBrownianRealOn 1` of the design (finite-dimensional
  laws on `[0,1]` plus a.s. continuity on `[0,1]`).
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Finset
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.Brownian

@[expose] public section

/-- Index set of the Lévy–Ciesielski Gaussian coordinates: `ℕ × ℕ ⊕ Unit`. -/
abbrev LCIndex : Type := ℕ × ℕ ⊕ Unit

/-- The coefficient space. -/
abbrev LCSpace : Type := LCIndex → ℝ

/-- Product Gaussian measure. -/
noncomputable def lcMeasure : Measure LCSpace := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure lcMeasure := by unfold lcMeasure; infer_instance

def lcXi (n k : ℕ) (ω : LCSpace) : ℝ := ω (Sum.inl (n, k))
def lcXi0 (ω : LCSpace) : ℝ := ω (Sum.inr ())

lemma measurable_lcXi (n k : ℕ) : Measurable (lcXi n k) := measurable_pi_apply _
lemma measurable_lcXi0 : Measurable lcXi0 := measurable_pi_apply _

lemma hasLaw_coord (j : LCIndex) : HasLaw (fun ω : LCSpace => ω j) (gaussianReal 0 1) lcMeasure :=
  (measurePreserving_eval_infinitePi (fun _ : LCIndex => gaussianReal 0 1) j).hasLaw

lemma iIndepFun_coord : iIndepFun (fun (j : LCIndex) (ω : LCSpace) => ω j) lcMeasure :=
  iIndepFun_infinitePi (P := fun _ : LCIndex => gaussianReal 0 1) (X := fun _ x => x) (fun _ => measurable_id)

/-- partial sums as functions of ω -/
noncomputable def lcSum (m : ℕ) (t : ℝ) (ω : LCSpace) : ℝ :=
  lcPartialSum (lcXi0 ω) (fun n k => lcXi n k ω) m t

lemma measurable_lcSum (m : ℕ) (t : ℝ) : Measurable (lcSum m t) := by
  unfold lcSum lcPartialSum
  have := measurable_lcXi0
  have h2 := measurable_lcXi
  fun_prop

/-- The good event. -/
def lcGood : Set LCSpace := {ω | ∀ᶠ n in atTop, ∀ k < 2 ^ n, |lcXi n k ω| ≤ 2 * Real.sqrt ((n : ℝ) + 1)}

lemma measurableSet_lcGood : MeasurableSet lcGood := by
  have : lcGood = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), ⋂ k : ℕ, ⋂ (_ : k < 2 ^ n),
      {ω | |lcXi n k ω| ≤ 2 * Real.sqrt ((n : ℝ) + 1)} := by
    ext ω
    simp only [lcGood, eventually_atTop, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
  rw [this]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  have := measurable_lcXi n k
  exact measurableSet_le (by fun_prop) measurable_const

lemma ae_mem_lcGood : ∀ᵐ ω ∂lcMeasure, ω ∈ lcGood :=
  ae_eventually_forall_abs_le (fun n k (ω : LCSpace) => lcXi n k ω) (fun _ _ => hasLaw_coord _)

/-- The Lévy–Ciesielski process. -/
noncomputable def lcB (t : ℝ) (ω : LCSpace) : ℝ :=
  lcGood.indicator (fun ω => limUnder atTop (fun m => lcSum m t ω)) ω

lemma exists_F {ω : LCSpace} (hω : ω ∈ lcGood) :
    ∃ F : ℝ → ℝ, Continuous F ∧ TendstoUniformly (fun m t => lcSum m t ω) F atTop :=
  exists_continuous_tendstoUniformly_of_bound _ _ hω

lemma tendsto_lcSum {ω : LCSpace} (hω : ω ∈ lcGood) (t : ℝ) :
    Tendsto (fun m => lcSum m t ω) atTop (𝓝 (lcB t ω)) := by
  obtain ⟨F, hF, hU⟩ := exists_F hω
  have h1 : Tendsto (fun m => lcSum m t ω) atTop (𝓝 (F t)) := hU.tendsto_at t
  have : lcB t ω = F t := by
    simp only [lcB, Set.indicator_of_mem hω]
    exact h1.limUnder_eq
  rwa [this]

lemma continuous_lcB (ω : LCSpace) : Continuous (fun t => lcB t ω) := by
  by_cases hω : ω ∈ lcGood
  · obtain ⟨F, hF, hU⟩ := exists_F hω
    have : (fun t => lcB t ω) = F := by
      funext t
      exact tendsto_nhds_unique (tendsto_lcSum hω t) (hU.tendsto_at t)
    rwa [this]
  · have : (fun t => lcB t ω) = fun _ => 0 := by
      funext t; simp [lcB, Set.indicator_of_notMem hω]
    rw [this]; exact continuous_const

lemma measurable_lcB (t : ℝ) : Measurable (lcB t) := by
  have h : ∀ ω, Tendsto (fun m => lcGood.indicator (lcSum m t) ω) atTop (𝓝 (lcB t ω)) := by
    intro ω
    by_cases hω : ω ∈ lcGood
    · simpa [Set.indicator_of_mem hω] using tendsto_lcSum hω t
    · simp [lcB, Set.indicator_of_notMem hω]
  exact measurable_of_tendsto_metrizable (fun m => (measurable_lcSum m t).indicator measurableSet_lcGood)
    (tendsto_pi_nhds.2 h)

lemma measurable_lcPath : Measurable (fun (ω : LCSpace) (t : ℝ) => lcB t ω) :=
  measurable_pi_iff.2 measurable_lcB


section Comb

variable {ι : Type*}

/-- coefficient of the level-`m` partial sum of a finite linear combination -/
noncomputable def lcCoef (T : Finset ι) (τ : ι → ℝ) (a : ι → ℝ) : LCIndex → ℝ
  | Sum.inl (n, k) => ∑ i ∈ T, a i * schauder n k (τ i)
  | Sum.inr () => ∑ i ∈ T, a i * τ i

/-- finite index set of the level-`m` partial sum -/
def lcIdx (m : ℕ) : Finset LCIndex :=
  insert (Sum.inr ()) (((range m).sigma fun n => range (2 ^ n)).map
    ⟨fun p => Sum.inl (p.1, p.2), fun p q h => by
      obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl⟩)

lemma lcSum_comb (T : Finset ι) (τ : ι → ℝ) (a : ι → ℝ) (m : ℕ) (ω : LCSpace) :
    ∑ i ∈ T, a i * lcSum m (τ i) ω = ∑ j ∈ lcIdx m, lcCoef T τ a j * ω j := by
  unfold lcIdx
  rw [Finset.sum_insert (by simp), Finset.sum_map, Finset.sum_sigma]
  simp only [lcSum, lcPartialSum, lcCoef, lcXi0, lcXi, 
    Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = (∑ i ∈ T, a i * schauder n k (τ i)) * ω (Sum.inl (n, k))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- variance of the level-`m` partial sum -/
noncomputable def lcVar (T : Finset ι) (τ a : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, a i * a j *
    (τ i * τ j + ∑ n ∈ range m, ∑ k ∈ range (2 ^ n), schauder n k (τ i) * schauder n k (τ j))

lemma sum_lcCoef_sq (T : Finset ι) (τ a : ι → ℝ) (m : ℕ) :
    ∑ j ∈ lcIdx m, lcCoef T τ a j ^ 2 = lcVar T τ a m := by
  unfold lcIdx lcVar
  rw [Finset.sum_insert (by simp), Finset.sum_map, Finset.sum_sigma]
  simp only [lcCoef, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · have : ∀ n k, (∑ i ∈ T, a i * schauder n k (τ i)) ^ 2 =
        ∑ i ∈ T, ∑ j ∈ T, a i * a j * (schauder n k (τ i) * schauder n k (τ j)) := by
      intro n k
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change ∑ n ∈ range m, ∑ k ∈ range (2 ^ n), (∑ i ∈ T, a i * schauder n k (τ i)) ^ 2 = _
    simp_rw [this]
    simp_rw [Finset.sum_comm (s := range (2 ^ _)) (t := T)]
    rw [Finset.sum_comm (s := range m)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := range m) ]

lemma tendsto_lcVar (T : Finset ι) (τ a : ι → ℝ) (hτ : ∀ i ∈ T, τ i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (lcVar T τ a) atTop (𝓝 (∑ i ∈ T, ∑ j ∈ T, a i * a j * min (τ i) (τ j))) := by
  unfold lcVar
  refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
  exact (schauder_covariance_tendsto (hτ i hi) (hτ j hj)).const_mul _

lemma hasLaw_lcSum_comb (T : Finset ι) (τ a : ι → ℝ) (m : ℕ) :
    HasLaw (fun ω => ∑ i ∈ T, a i * lcSum m (τ i) ω) (gaussianReal 0 (lcVar T τ a m).toNNReal)
      lcMeasure := by
  have h := hasLaw_sum_mul_gaussian (P := lcMeasure) (ζ := fun (j : LCIndex) (ω : LCSpace) => ω j)
    (fun j => measurable_pi_apply j) iIndepFun_coord hasLaw_coord (lcCoef T τ a) (lcIdx m)
  rw [sum_lcCoef_sq] at h
  simpa only [lcSum_comb] using h

/-- **Finite linear combinations of the process are centered Gaussian**, with the Brownian
covariance. -/
theorem hasLaw_lcComb (T : Finset ι) (τ a : ι → ℝ) (hτ : ∀ i ∈ T, τ i ∈ Set.Icc (0 : ℝ) 1) :
    HasLaw (fun ω => ∑ i ∈ T, a i * lcB (τ i) ω)
      (gaussianReal 0 (∑ i ∈ T, ∑ j ∈ T, a i * a j * min (τ i) (τ j)).toNNReal) lcMeasure := by
  refine hasLaw_of_ae_tendsto (Y := fun m ω => ∑ i ∈ T, a i * lcSum m (τ i) ω)
    (v := fun m => (lcVar T τ a m).toNNReal) (fun m => hasLaw_lcSum_comb T τ a m)
    ((continuous_real_toNNReal.tendsto _).comp (tendsto_lcVar T τ a hτ)) ?_ ?_
  · exact (Finset.measurable_sum _ fun i _ => (measurable_lcB (τ i)).const_mul (a i)).aemeasurable
  · filter_upwards [ae_mem_lcGood] with ω hω
    exact tendsto_finsetSum _ fun i _ => (tendsto_lcSum hω (τ i)).const_mul (a i)

end Comb




/-- The Lévy–Ciesielski process on `[0,1]`, indexed by `ℝ≥0` and frozen at time `1`. -/
noncomputable def lcProcess (t : ℝ≥0) (ω : LCSpace) : ℝ := lcB (min (t : ℝ) 1) ω

lemma measurable_lcProcess (t : ℝ≥0) : Measurable (lcProcess t) := measurable_lcB _

lemma continuous_lcProcess (ω : LCSpace) : Continuous (fun t : ℝ≥0 => lcProcess t ω) :=
  (continuous_lcB ω).comp (by fun_prop)

lemma lcProcess_of_le {t : ℝ≥0} (ht : t ≤ 1) (ω : LCSpace) : lcProcess t ω = lcB t ω := by
  unfold lcProcess
  rw [min_eq_left (by exact_mod_cast ht)]

lemma lcProcess_mem {t : ℝ≥0} (ht : t ≤ 1) : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨t.2, by exact_mod_cast ht⟩

lemma hasGaussianLaw_lcProcess_restrict (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≤ 1) :
    HasGaussianLaw (fun ω => I.restrict (lcProcess · ω)) lcMeasure := by
  refine ⟨(measurable_pi_iff.2 fun t => measurable_lcProcess _).aemeasurable, ?_⟩
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  have hL : ∀ ω, L (I.restrict (lcProcess · ω)) =
      ∑ i : I, (L (fun j => if i = j then 1 else 0)) * lcB (i : ℝ≥0) ω := by
    intro ω
    have := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) (I.restrict (lcProcess · ω))
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    simp only [Finset.restrict]
    rw [lcProcess_of_le (hI i i.2)]
  have hlaw := hasLaw_lcComb (Finset.univ : Finset I) (fun i => ((i : ℝ≥0) : ℝ))
    (fun i => L (fun j => if i = j then 1 else 0)) (fun i _ => lcProcess_mem (hI i i.2))
  refine ⟨0, (∑ i : I, ∑ j : I, (L (fun k => if i = k then 1 else 0)) * (L (fun k => if j = k then 1 else 0)) * min ((i : ℝ≥0) : ℝ) ((j : ℝ≥0) : ℝ)).toNNReal, ?_⟩
  have hvec : Measurable (fun ω => I.restrict (lcProcess · ω)) :=
    measurable_pi_iff.2 fun t => measurable_lcProcess t.1
  rw [Measure.map_map L.continuous.measurable hvec]
  have : (L ∘ fun ω => I.restrict (lcProcess · ω)) = fun ω =>
      ∑ i : I, (L (fun j => if i = j then 1 else 0)) * lcB ((i : ℝ≥0) : ℝ) ω := by
    funext ω; exact hL ω
  rw [this]
  exact hlaw.map_eq



lemma hasLaw_lcProcess {t : ℝ≥0} (ht : t ≤ 1) :
    HasLaw (lcProcess t) (gaussianReal 0 t) lcMeasure := by
  have h := hasLaw_lcComb (Finset.univ : Finset Unit) (fun _ => (t : ℝ)) (fun _ => 1)
    (fun _ _ => lcProcess_mem ht)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, min_self, mul_one,
    Real.toNNReal_coe] at h
  have e : lcProcess t = fun ω => lcB (t : ℝ) ω := funext (lcProcess_of_le ht)
  rw [e]; exact h

lemma covariance_lcProcess {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ 1) :
    cov[lcProcess s, lcProcess t; lcMeasure] = s := by
  have hs : s ≤ 1 := hst.trans ht
  have h := hasLaw_lcComb (Finset.univ : Finset (Fin 2)) ![(s : ℝ), (t : ℝ)] (fun _ => 1)
    (by intro i _; fin_cases i
        · exact lcProcess_mem hs
        · exact lcProcess_mem ht)
  simp only [Fin.sum_univ_two, one_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    min_self] at h
  have hst' : min (s : ℝ) t = s := min_eq_left (by exact_mod_cast hst)
  rw [min_comm (t : ℝ) s, hst'] at h
  have hv := h.variance_eq
  have e : (fun ω => lcB (s : ℝ) ω + lcB (t : ℝ) ω) = lcProcess s + lcProcess t := by
    funext ω; simp [lcProcess_of_le hs, lcProcess_of_le ht]
  rw [e] at hv
  have m2s := (hasLaw_lcProcess hs).hasGaussianLaw.memLp_two
  have m2t := (hasLaw_lcProcess ht).hasGaussianLaw.memLp_two
  rw [variance_add m2s m2t, (hasLaw_lcProcess hs).variance_eq, (hasLaw_lcProcess ht).variance_eq,
    variance_id_gaussianReal, variance_id_gaussianReal] at hv
  rw [variance_id_gaussianReal] at hv
  rw [Real.coe_toNNReal _ (by positivity)] at hv
  linarith



/-- The finite-dimensional laws of the Lévy–Ciesielski process on `[0,1]` are those of Brownian
motion. -/
theorem hasLaw_lcProcess_projectiveFamily (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≤ 1) :
    HasLaw (fun ω => I.restrict (lcProcess · ω)) (projectiveFamily I) lcMeasure := by
  refine hasLaw_projectiveFamily_of_covariance I measurable_lcProcess
    (hasGaussianLaw_lcProcess_restrict I hI) (fun t ht => ?_) (fun s hs t ht hst => ?_)
  · rw [(hasLaw_lcProcess (hI t ht)).integral_eq, integral_id_gaussianReal]
  · exact covariance_lcProcess hst (hI t ht)

/-- **Lévy–Ciesielski: Brownian motion on `[0,1]`.** The process `t ↦ B (min t 1)` indexed by `ℝ≥0`
has Brownian finite-dimensional laws on `[0,1]` and continuous paths (everywhere). -/
theorem lcProcess_isBrownianRealOn :
    (∀ I : Finset ℝ≥0, (∀ t ∈ I, t ≤ 1) →
      HasLaw (fun ω => I.restrict (lcProcess · ω)) (projectiveFamily I) lcMeasure) ∧
    (∀ ω, Continuous (fun t : ℝ≥0 => lcProcess t ω)) ∧
    (∀ t, Measurable (lcProcess t)) ∧
    Measurable (fun (ω : LCSpace) (t : ℝ≥0) => lcProcess t ω) :=
  ⟨hasLaw_lcProcess_projectiveFamily, continuous_lcProcess, measurable_lcProcess,
    measurable_pi_iff.2 measurable_lcProcess⟩

/-- The Lévy–Ciesielski process on `[0,1]` in the form of the fields of `IsBrownianRealOn 1`:
Brownian finite-dimensional laws for `I ⊆ [0,1]` and almost surely continuous paths on `[0,1]`. -/
theorem lcProcess_brownianOn_one :
    (∀ I : Finset ℝ≥0, (∀ t ∈ I, t ≤ 1) →
      HasLaw (fun ω => I.restrict (lcProcess · ω)) (projectiveFamily I) lcMeasure) ∧
    ∀ᵐ ω ∂lcMeasure, ContinuousOn (lcProcess · ω) {t : ℝ≥0 | t ≤ 1} :=
  ⟨hasLaw_lcProcess_projectiveFamily, Filter.Eventually.of_forall fun ω =>
    (continuous_lcProcess ω).continuousOn⟩

end

end DirectedUST.Infrastructure.Brownian
