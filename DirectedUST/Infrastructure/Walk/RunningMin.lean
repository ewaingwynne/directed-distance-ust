module

public import DirectedUST.Internal.Prop35.Reversal
public import DirectedUST.Infrastructure.LimitTheory.Concentration
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-!
# Maximal Hoeffding and a Donsker-free hitting bound for one-dimensional walk coordinates

(Packet S6-H, gaps (6.30) and (6.42) of the source.)  For `c : Step → ℝ` centred (`∑ c = 0`) with
values in `[-1, 1]`, let `S_j(ω) = ∑_{i<j} c (ω i)` under `walkLaw`.

* `walkLaw_exists_coordSum_ge`: **maximal Hoeffding**,
  `P[∃ j ≤ m, a ≤ S_j] ≤ exp (-a² / (2 m))`, by Doob's maximal inequality for `exp (θ S_j)`.
* `walkLaw_forall_coordSum_lt_le`: **lower bound for the running maximum**, a Donsker-free
  gambler's-ruin estimate: for `0 < t ≤ s`, `n ≥ 1` and `∑ c² > 0`,
  `P[max_{j ≤ n} S_j < t] ≤ (t + 1)/(s + t + 1) + 4 (s + 1)² / ((∑ c²) n)`.
  It is proved with the walk stopped on leaving `(-s, t)`, written as the explicit sum
  `stopSum = ∑_{k<n} 1_{Alive k} c (ω k)` whose first two moments are computed by independence of
  the step `ω k` from the first `k` steps (`Dep.integral_mul_coord`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Infrastructure.LimitTheory

namespace DirectedUST.Infrastructure.Walk.RunningMin

/-- The partial sum `∑_{i<k} c (ω i)` of a function of the steps. -/
noncomputable def coordSum (c : Step → ℝ) (ω : ℕ → Step) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, c (ω i)

theorem measurable_coord (c : Step → ℝ) (i : ℕ) : Measurable (fun ω : ℕ → Step => c (ω i)) :=
  (measurable_of_countable c).comp (measurable_pi_apply i)

theorem iIndepFun_coord (c : Step → ℝ) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → Step) => c (ω i)) walkLaw := by
  unfold walkLaw
  exact iIndepFun_infinitePi (P := fun _ : ℕ => uniformStep) (X := fun _ s => c s)
    (fun _ => measurable_of_countable _)

theorem map_eval_walkLaw (i : ℕ) : walkLaw.map (fun ω : ℕ → Step => ω i) = uniformStep := by
  unfold walkLaw; exact Measure.infinitePi_map_eval _ i

theorem integral_coord (c : Step → ℝ) (i : ℕ) :
    ∫ ω, c (ω i) ∂walkLaw = (∑ s : Step, c s) / 4 := by
  have : ∫ ω, c (ω i) ∂walkLaw = ∫ s, c s ∂uniformStep := by
    rw [← map_eval_walkLaw i, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable c).aestronglyMeasurable]
  rw [this, integral_fintype]
  swap; exact Integrable.of_finite
  have h4 : ∀ s : Step, uniformStep.real {s} = 4⁻¹ := fun s => by
    rw [measureReal_def, Internal.Prop35.uniformStep_singleton]; simp
  simp only [h4, smul_eq_mul]
  rw [← Finset.mul_sum]; ring

theorem integral_coord_sq (c : Step → ℝ) (i : ℕ) :
    ∫ ω, c (ω i) ^ 2 ∂walkLaw = (∑ s : Step, c s ^ 2) / 4 := by
  simpa using integral_coord (fun s => c s ^ 2) i

theorem hasSubgaussianMGF_coord (c : Step → ℝ) (hb : ∀ s, |c s| ≤ 1) (hm : ∑ s : Step, c s = 0)
    (i : ℕ) : HasSubgaussianMGF (fun ω : ℕ → Step => c (ω i)) 1 walkLaw := by
  have : IsProbabilityMeasure walkLaw := inferInstance
  have := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := walkLaw)
    (X := fun ω : ℕ → Step => c (ω i)) (a := -1) (b := 1) (measurable_coord c i).aemeasurable
    (ae_of_all _ (fun ω => abs_le.1 (hb _))) (by rw [integral_coord, hm]; simp)
  convert this using 1
  ext; simp; norm_num

/-- **Maximal Hoeffding inequality** for the walk `∑_{i<j} c (ω i)` with `c` centred and in
`[-1, 1]`. -/
theorem walkLaw_exists_coordSum_ge (c : Step → ℝ) (hb : ∀ s, |c s| ≤ 1)
    (hm : ∑ s : Step, c s = 0) (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    walkLaw.real {ω | ∃ j ≤ m, a ≤ coordSum c ω j} ≤ Real.exp (-(a ^ 2) / (2 * m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  set θ : ℝ := a / m with hθ
  have hθ0 : 0 ≤ θ := div_nonneg ha hmr.le
  have hsg := hasSubgaussianMGF_coord c hb hm
  have hint : ∀ i, Integrable (fun ω : ℕ → Step => Real.exp (θ * c (ω i))) walkLaw := by
    intro i
    have h1 : Integrable (fun s : Step => Real.exp (θ * c s)) uniformStep := Integrable.of_finite
    rw [← map_eval_walkLaw i] at h1
    exact h1.comp_measurable (measurable_pi_apply i)
  have hint0 : ∀ i, Integrable (fun ω : ℕ → Step => c (ω i)) walkLaw := by
    intro i
    have h1 : Integrable c uniformStep := Integrable.of_finite
    rw [← map_eval_walkLaw i] at h1
    exact h1.comp_measurable (measurable_pi_apply i)
  have hM : ∀ i, 1 ≤ mgf (fun ω : ℕ → Step => c (ω i)) walkLaw θ := by
    intro i
    apply one_le_mgf walkLaw (hint0 i) (by rw [integral_coord, hm]; simp) (hint i)
  have key := max_exp_partialSum_le walkLaw (D := fun i ω => c (ω i)) (fun i => measurable_coord c i)
    (iIndepFun_coord c) hint hM hθ0 m a
  have hmg : ∀ i, mgf (fun ω : ℕ → Step => c (ω i)) walkLaw θ ≤ Real.exp (θ ^ 2 / 2) := by
    intro i
    have := (hsg i).mgf_le θ
    simpa using this
  have hprod : ∏ i ∈ Finset.range m, mgf (fun ω : ℕ → Step => c (ω i)) walkLaw θ ≤
      Real.exp (m * (θ ^ 2 / 2)) := by
    calc _ ≤ ∏ i ∈ Finset.range m, Real.exp (θ ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg (μ := walkLaw)) (fun i _ => hmg i)
      _ = _ := by rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
  have h2 := key.trans hprod
  have hexp : θ * a = a ^ 2 / m := by rw [hθ]; ring
  have hexp2 : (m : ℝ) * (θ ^ 2 / 2) = a ^ 2 / (2 * m) := by rw [hθ]; field_simp
  rw [hexp, hexp2] at h2
  have : walkLaw.real {ω | ∃ j ≤ m, a ≤ coordSum c ω j} ≤
      Real.exp (a ^ 2 / (2 * m)) / Real.exp (a ^ 2 / m) := by
    rw [le_div_iff₀ (Real.exp_pos _)]; exact h2
  refine this.trans (le_of_eq ?_)
  rw [← Real.exp_sub]; congr 1; field_simp; ring


/-! ### Functions of the first `m` steps -/

theorem measurable_restr (S : Finset ℕ) :
    Measurable (fun (ω : ℕ → Step) (i : S) => (ω i : Step)) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply _

/-- `F` depends only on the first `m` steps. -/
def Dep (m : ℕ) (F : (ℕ → Step) → ℝ) : Prop :=
  ∀ ω ω' : ℕ → Step, (∀ i < m, ω i = ω' i) → F ω = F ω'

/-- Monotonicity of `Dep`. -/
theorem Dep.mono {m n : ℕ} {F : (ℕ → Step) → ℝ} (h : Dep m F) (hmn : m ≤ n) : Dep n F :=
  fun ω ω' hh => h ω ω' (fun i hi => hh i (lt_of_lt_of_le hi hmn))

theorem Dep.mul {m : ℕ} {F G : (ℕ → Step) → ℝ} (hF : Dep m F) (hG : Dep m G) :
    Dep m (fun ω => F ω * G ω) :=
  fun ω ω' hh => by simp only [hF ω ω' hh, hG ω ω' hh]

theorem Dep.add {m : ℕ} {F G : (ℕ → Step) → ℝ} (hF : Dep m F) (hG : Dep m G) :
    Dep m (fun ω => F ω + G ω) :=
  fun ω ω' hh => by simp only [hF ω ω' hh, hG ω ω' hh]

theorem Dep.factor {m : ℕ} {F : (ℕ → Step) → ℝ} (h : Dep m F) :
    ∃ Φ : (Finset.range m → Step) → ℝ, ∀ ω, F ω = Φ (fun i => ω i) := by
  refine ⟨fun x => F (fun i => if hi : i < m then x ⟨i, Finset.mem_range.2 hi⟩ else Step.e1),
    fun ω => h _ _ (fun i hi => ?_)⟩
  simp [hi]

theorem Dep.measurable {m : ℕ} {F : (ℕ → Step) → ℝ} (h : Dep m F) : Measurable F := by
  obtain ⟨Φ, hΦ⟩ := h.factor
  have : F = Φ ∘ (fun ω (i : Finset.range m) => ω i) := funext hΦ
  rw [this]
  exact (measurable_of_finite Φ).comp (measurable_restr _)

theorem Dep.integrable {m : ℕ} {F : (ℕ → Step) → ℝ} (h : Dep m F) : Integrable F walkLaw := by
  obtain ⟨Φ, hΦ⟩ := h.factor
  have hR := measurable_restr (Finset.range m)
  have h1 : Integrable Φ (walkLaw.map (fun (ω : ℕ → Step) (i : Finset.range m) => (ω i : Step))) :=
    Integrable.of_finite
  have := h1.comp_measurable hR
  have e : F = Φ ∘ (fun ω (i : Finset.range m) => ω i) := funext hΦ
  rw [e]; exact this

theorem Dep.integral_mul_coord {k : ℕ} {F : (ℕ → Step) → ℝ} (h : Dep k F) (g : Step → ℝ) :
    ∫ ω, F ω * g (ω k) ∂walkLaw = (∫ ω, F ω ∂walkLaw) * ((∑ s : Step, g s) / 4) := by
  obtain ⟨Φ, hΦ⟩ := h.factor
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → Step) => ω i) walkLaw := by
    unfold walkLaw
    exact iIndepFun_infinitePi (P := fun _ : ℕ => uniformStep) (X := fun _ s => s)
      (fun _ => measurable_id)
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by simp
  have hI := hind.indepFun_finset (Finset.range k) {k} hdisj (fun i => measurable_pi_apply i)
  have hψ : Measurable (fun y : ({k} : Finset ℕ) → Step => g (y ⟨k, by simp⟩)) :=
    (measurable_of_countable g).comp (measurable_pi_apply _)
  have hI2 := hI.comp (measurable_of_finite Φ) hψ
  have e1 : F = Φ ∘ (fun ω (i : Finset.range k) => ω i) := funext hΦ
  have hm1 : AEStronglyMeasurable (Φ ∘ (fun (ω : ℕ → Step) (i : Finset.range k) => (ω i : Step))) walkLaw :=
    ((measurable_of_finite Φ).comp (measurable_restr _)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable ((fun y : ({k} : Finset ℕ) → Step => g (y ⟨k, by simp⟩)) ∘
        (fun (ω : ℕ → Step) (i : ({k} : Finset ℕ)) => (ω i : Step))) walkLaw :=
    (hψ.comp (measurable_restr _)).aestronglyMeasurable
  have h2 : ∫ ω, g (ω k) ∂walkLaw = (∑ s : Step, g s) / 4 := integral_coord g k
  have key := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hI2 hm1 hm2
  have eL : ∫ ω, F ω * g (ω k) ∂walkLaw = ∫ x, ((Φ ∘ (fun (ω : ℕ → Step) (i : Finset.range k) => (ω i : Step))) *
      ((fun y : ({k} : Finset ℕ) → Step => g (y ⟨k, by simp⟩)) ∘
        (fun (ω : ℕ → Step) (i : ({k} : Finset ℕ)) => (ω i : Step)))) x ∂walkLaw := by
    refine integral_congr_ae (ae_of_all _ (fun ω => ?_))
    simp only [Pi.mul_apply, Function.comp]; rw [hΦ ω]
  have eR : ∫ x, (Φ ∘ (fun (ω : ℕ → Step) (i : Finset.range k) => (ω i : Step))) x ∂walkLaw =
      ∫ ω, F ω ∂walkLaw :=
    integral_congr_ae (ae_of_all _ (fun ω => by simp only [Function.comp]; rw [hΦ ω]))
  rw [eL, key, eR]
  congr 1

/-! ### The stopped sum -/

section Lower

variable (c : Step → ℝ) (s t : ℝ)

/-- The walk `∑_{i<j} c (ω i)` has stayed in `(-s, t)` up to time `k`. -/
def Alive (k : ℕ) (ω : ℕ → Step) : Prop :=
  ∀ j ≤ k, -s < coordSum c ω j ∧ coordSum c ω j < t

/-- Indicator of `Alive`. -/
noncomputable def aliveInd (k : ℕ) : (ℕ → Step) → ℝ :=
  Set.indicator {ω | Alive c s t k ω} (fun _ => (1 : ℝ))

/-- The walk stopped on leaving `(-s, t)`: `∑_{k<n} 1_{Alive k} c (ω k)`. -/
noncomputable def stopSum (n : ℕ) (ω : ℕ → Step) : ℝ :=
  ∑ k ∈ Finset.range n, aliveInd c s t k ω * c (ω k)

variable {c s t}

theorem coordSum_succ (ω : ℕ → Step) (k : ℕ) :
    coordSum c ω (k + 1) = coordSum c ω k + c (ω k) := Finset.sum_range_succ _ _

theorem coordSum_zero (ω : ℕ → Step) : coordSum c ω 0 = 0 := by simp [coordSum]

theorem coordSum_congr {j : ℕ} {ω ω' : ℕ → Step} (h : ∀ i < j, ω i = ω' i) :
    coordSum c ω j = coordSum c ω' j :=
  Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.1 hi)])

theorem alive_succ (k : ℕ) (ω : ℕ → Step) :
    Alive c s t (k + 1) ω ↔ Alive c s t k ω ∧ (-s < coordSum c ω (k + 1) ∧ coordSum c ω (k + 1) < t) := by
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h _ le_rfl⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact h1 j (by omega)
    · have : j = k + 1 := by omega
      subst this; exact h2

theorem Alive.mono {k l : ℕ} (hkl : k ≤ l) {ω : ℕ → Step} (h : Alive c s t l ω) :
    Alive c s t k ω := fun j hj => h j (hj.trans hkl)

theorem alive_zero (hs : 0 < s) (ht : 0 < t) (ω : ℕ → Step) : Alive c s t 0 ω := by
  intro j hj
  have : j = 0 := by omega
  subst this; rw [coordSum_zero]; exact ⟨by linarith, ht⟩

theorem dep_coordSum (j : ℕ) : Dep j (fun ω => coordSum c ω j) :=
  fun _ _ h => coordSum_congr h

theorem dep_aliveInd (k : ℕ) : Dep k (aliveInd c s t k) := by
  intro ω ω' h
  have : Alive c s t k ω ↔ Alive c s t k ω' := by
    unfold Alive
    refine forall₂_congr (fun j hj => ?_)
    rw [coordSum_congr (c := c) (j := j) (ω := ω) (ω' := ω') (fun i hi => h i (by omega))]
  unfold aliveInd
  simp only [Set.indicator, Set.mem_ofPred_eq]
  classical
  exact if_congr this rfl rfl

theorem dep_coord (k : ℕ) : Dep (k + 1) (fun ω => c (ω k)) :=
  fun _ _ h => by change c _ = c _; rw [h k (by omega)]

theorem dep_stopSum (n : ℕ) : Dep n (stopSum c s t n) := by
  intro ω ω' h
  unfold stopSum
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk := Finset.mem_range.1 hk
  rw [dep_aliveInd k ω ω' (fun i hi => h i (by omega)), h k hk]

theorem stopSum_succ (n : ℕ) (ω : ℕ → Step) :
    stopSum c s t (n + 1) ω = stopSum c s t n ω + aliveInd c s t n ω * c (ω n) :=
  Finset.sum_range_succ _ _

theorem aliveInd_of (k : ℕ) {ω : ℕ → Step} (h : Alive c s t k ω) : aliveInd c s t k ω = 1 := by
  simp [aliveInd, Set.indicator, h]

theorem aliveInd_of_not (k : ℕ) {ω : ℕ → Step} (h : ¬ Alive c s t k ω) :
    aliveInd c s t k ω = 0 := by
  simp [aliveInd, Set.indicator, h]

theorem stopSum_inv (hb : ∀ x, |c x| ≤ 1) (hs : 0 < s) (ht : 0 < t) (ω : ℕ → Step) (n : ℕ) :
    (Alive c s t n ω → stopSum c s t n ω = coordSum c ω n) ∧
    (¬ Alive c s t n ω → t ≤ stopSum c s t n ω ∨ stopSum c s t n ω ≤ -s) ∧
    (∃ j ≤ n, stopSum c s t n ω = coordSum c ω j) ∧
    (-s - 1 < stopSum c s t n ω ∧ stopSum c s t n ω < t + 1) := by
  induction n with
  | zero =>
    refine ⟨fun _ => by simp [stopSum, coordSum_zero], fun h => absurd (alive_zero hs ht ω) h,
      ⟨0, le_rfl, by simp [stopSum, coordSum_zero]⟩, by simp [stopSum]; constructor <;> linarith⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    by_cases hA : Alive c s t n ω
    · have hY := i1 hA
      have hv : stopSum c s t (n + 1) ω = coordSum c ω (n + 1) := by
        rw [stopSum_succ, aliveInd_of n hA, hY, coordSum_succ]; ring
      have hSn := hA n le_rfl
      have hcb := abs_le.1 (hb (ω n))
      refine ⟨fun _ => hv, fun hn => ?_, ⟨n + 1, le_rfl, hv⟩, ?_⟩
      · rw [hv]
        rw [alive_succ] at hn
        by_contra hcon
        rw [not_or, not_le, not_le] at hcon
        exact hn ⟨hA, ⟨by linarith [hcon.2], hcon.1⟩⟩
      · rw [hv, coordSum_succ]; constructor <;> linarith [hSn.1, hSn.2, hcb.1, hcb.2]
    · have hv : stopSum c s t (n + 1) ω = stopSum c s t n ω := by
        rw [stopSum_succ, aliveInd_of_not n hA]; ring
      have hn : ¬ Alive c s t (n + 1) ω := fun h => hA ((alive_succ n ω).1 h).1
      rw [hv]
      exact ⟨fun h => absurd h hn, fun _ => i2 hA, ⟨i3.choose, i3.choose_spec.1.trans (Nat.le_succ n),
        i3.choose_spec.2⟩, i4⟩

theorem measurableSet_alive (k : ℕ) : MeasurableSet {ω | Alive c s t k ω} :=
  (measurable_indicator_const_iff (1 : ℝ)).1 (dep_aliveInd (c := c) (s := s) (t := t) k).measurable

theorem integral_aliveInd (k : ℕ) :
    ∫ ω, aliveInd c s t k ω ∂walkLaw = walkLaw.real {ω | Alive c s t k ω} :=
  integral_indicator_one (measurableSet_alive k)

theorem dep_aliveInd_mul_coord (n : ℕ) :
    Dep (n + 1) (fun ω => aliveInd c s t n ω * c (ω n)) :=
  ((dep_aliveInd n).mono (Nat.le_succ n)).mul (dep_coord n)

theorem integral_stopSum (hm : ∑ x : Step, c x = 0) (n : ℕ) :
    ∫ ω, stopSum c s t n ω ∂walkLaw = 0 := by
  induction n with
  | zero => simp [stopSum]
  | succ n ih =>
    have e : (fun ω => stopSum c s t (n + 1) ω) =
        fun ω => stopSum c s t n ω + aliveInd c s t n ω * c (ω n) := funext (stopSum_succ n)
    rw [e, integral_add ((dep_stopSum n).integrable)
      (((dep_aliveInd_mul_coord n)).integrable), ih,
      (dep_aliveInd n).integral_mul_coord c, hm]
    simp

theorem integral_stopSum_sq_succ (hm : ∑ x : Step, c x = 0) (n : ℕ) :
    ∫ ω, stopSum c s t (n + 1) ω ^ 2 ∂walkLaw =
      ∫ ω, stopSum c s t n ω ^ 2 ∂walkLaw +
        ((∑ x : Step, c x ^ 2) / 4) * walkLaw.real {ω | Alive c s t n ω} := by
  have hY : Dep n (stopSum c s t n) := dep_stopSum n
  have hYι : Dep n (fun ω => stopSum c s t n ω * aliveInd c s t n ω) := hY.mul (dep_aliveInd n)
  have e : (fun ω => stopSum c s t (n + 1) ω ^ 2) = fun ω =>
      stopSum c s t n ω ^ 2 + 2 * ((stopSum c s t n ω * aliveInd c s t n ω) * c (ω n)) +
        aliveInd c s t n ω * c (ω n) ^ 2 := by
    funext ω
    rw [stopSum_succ]
    by_cases hA : Alive c s t n ω
    · rw [aliveInd_of n hA]; ring
    · rw [aliveInd_of_not n hA]; ring
  have hY2 : Dep n (fun ω => stopSum c s t n ω ^ 2) := fun ω ω' h => by
    change stopSum c s t n ω ^ 2 = stopSum c s t n ω' ^ 2
    rw [hY ω ω' h]
  have hc2 : Dep (n + 1) (fun ω => c (ω n) ^ 2) := fun ω ω' h => by
    change c (ω n) ^ 2 = c (ω' n) ^ 2
    rw [h n (by omega)]
  have i1 : Integrable (fun ω => stopSum c s t n ω ^ 2) walkLaw := hY2.integrable
  have i2 : Integrable (fun ω => (stopSum c s t n ω * aliveInd c s t n ω) * c (ω n)) walkLaw :=
    ((hYι.mono (Nat.le_succ n)).mul (dep_coord n)).integrable
  have i3 : Integrable (fun ω => aliveInd c s t n ω * c (ω n) ^ 2) walkLaw :=
    (((dep_aliveInd n).mono (Nat.le_succ n)).mul hc2).integrable
  have i2' : Integrable (fun ω => 2 * ((stopSum c s t n ω * aliveInd c s t n ω) * c (ω n)))
      walkLaw := i2.const_mul 2
  have h12 : Integrable (fun ω => stopSum c s t n ω ^ 2 +
      2 * ((stopSum c s t n ω * aliveInd c s t n ω) * c (ω n))) walkLaw := i1.add i2'
  rw [e, integral_add h12 i3, integral_add i1 i2',
    integral_const_mul, hYι.integral_mul_coord c, hm]
  have := (dep_aliveInd (c := c) (s := s) (t := t) n).integral_mul_coord (fun x => c x ^ 2)
  rw [this, integral_aliveInd]
  simp; ring

theorem integral_stopSum_sq (hm : ∑ x : Step, c x = 0) (n : ℕ) :
    ∫ ω, stopSum c s t n ω ^ 2 ∂walkLaw =
      ((∑ x : Step, c x ^ 2) / 4) * ∑ k ∈ Finset.range n, walkLaw.real {ω | Alive c s t k ω} := by
  induction n with
  | zero => simp [stopSum]
  | succ n ih => rw [integral_stopSum_sq_succ hm, ih, Finset.sum_range_succ]; ring

theorem dep_stopSum_sq (n : ℕ) : Dep n (fun ω => stopSum c s t n ω ^ 2) :=
  fun ω ω' h => by
    change stopSum c s t n ω ^ 2 = stopSum c s t n ω' ^ 2
    rw [dep_stopSum n ω ω' h]

theorem stopSum_sq_le (hb : ∀ x, |c x| ≤ 1) (hs : 0 < s) (ht : 0 < t) (hts : t ≤ s)
    (ω : ℕ → Step) (n : ℕ) : stopSum c s t n ω ^ 2 ≤ (s + 1) ^ 2 := by
  obtain ⟨-, -, -, h1, h2⟩ := stopSum_inv hb hs ht ω n
  nlinarith

theorem alive_prob_le (hb : ∀ x, |c x| ≤ 1) (hm : ∑ x : Step, c x = 0) (hs : 0 < s) (ht : 0 < t)
    (hts : t ≤ s) (n : ℕ) :
    ((∑ x : Step, c x ^ 2) / 4) * (n * walkLaw.real {ω | Alive c s t n ω}) ≤ (s + 1) ^ 2 := by
  have hv : 0 ≤ (∑ x : Step, c x ^ 2) / 4 := by positivity
  have h1 : ∫ ω, stopSum c s t n ω ^ 2 ∂walkLaw ≤ (s + 1) ^ 2 := by
    have := integral_mono (dep_stopSum_sq (c := c) (s := s) (t := t) n).integrable
      (integrable_const ((s + 1) ^ 2)) (fun ω => stopSum_sq_le hb hs ht hts ω n)
    simpa using this
  rw [integral_stopSum_sq hm] at h1
  refine le_trans ?_ h1
  refine mul_le_mul_of_nonneg_left ?_ hv
  have : ∑ k ∈ Finset.range n, walkLaw.real {ω | Alive c s t n ω} ≤
      ∑ k ∈ Finset.range n, walkLaw.real {ω | Alive c s t k ω} := by
    refine Finset.sum_le_sum (fun k hk => measureReal_mono (fun ω hω => ?_))
    exact Alive.mono (Finset.mem_range.1 hk).le hω
  simpa using this

theorem down_prob_le (hb : ∀ x, |c x| ≤ 1) (hm : ∑ x : Step, c x = 0) (hs : 0 < s) (ht : 0 < t)
    (n : ℕ) :
    (s + t + 1) * walkLaw.real {ω | stopSum c s t n ω ≤ -s} ≤ t + 1 := by
  have hD : MeasurableSet {ω | stopSum c s t n ω ≤ -s} :=
    measurableSet_le (dep_stopSum n).measurable measurable_const
  have hint : Integrable (fun ω => (t + 1) - (s + t + 1) *
      Set.indicator {ω | stopSum c s t n ω ≤ -s} (fun _ => (1 : ℝ)) ω) walkLaw :=
    (integrable_const _).sub (((integrable_const (1 : ℝ)).indicator hD).const_mul _)
  have hle := integral_mono ((dep_stopSum n).integrable) hint (fun ω => by
    obtain ⟨-, -, -, -, h2⟩ := stopSum_inv hb hs ht ω n
    by_cases hω : stopSum c s t n ω ≤ -s
    · simp [Set.indicator, hω]; linarith
    · simp [Set.indicator, hω]; linarith)
  rw [integral_stopSum hm, integral_sub (integrable_const _) (((integrable_const (1 : ℝ)).indicator hD).const_mul _),
    integral_const_mul] at hle
  have hI : ∫ a, Set.indicator {ω | stopSum c s t n ω ≤ -s} (fun _ => (1 : ℝ)) a ∂walkLaw =
      walkLaw.real {ω | stopSum c s t n ω ≤ -s} := integral_indicator_one hD
  rw [hI] at hle
  simp at hle
  linarith

/-- **Lower bound for the running maximum** (Donsker-free): for a centred step function
`c ∈ [-1,1]` with `∑ c² > 0`, `0 < t ≤ s` and `n ≥ 1`,
`P[max_{j ≤ n} ∑_{i<j} c(ω i) < t] ≤ (t + 1)/(s + t + 1) + 4 (s + 1)² / ((∑ c²) n)`. -/
theorem walkLaw_forall_coordSum_lt_le (hb : ∀ x, |c x| ≤ 1) (hm : ∑ x : Step, c x = 0)
    (hv : 0 < ∑ x : Step, c x ^ 2) (hs : 0 < s) (ht : 0 < t) (hts : t ≤ s) {n : ℕ} (hn : 1 ≤ n) :
    walkLaw.real {ω | ∀ j ≤ n, coordSum c ω j < t} ≤
      (t + 1) / (s + t + 1) + 4 * (s + 1) ^ 2 / ((∑ x : Step, c x ^ 2) * n) := by
  have hsub : {ω : ℕ → Step | ∀ j ≤ n, coordSum c ω j < t} ⊆
      {ω | stopSum c s t n ω ≤ -s} ∪ {ω | Alive c s t n ω} := by
    intro ω hω
    by_cases hA : Alive c s t n ω
    · exact Or.inr hA
    · left
      obtain ⟨-, h2, h3, -⟩ := stopSum_inv hb hs ht ω n
      obtain ⟨j, hj, hjv⟩ := h3
      have := hω j hj
      rcases h2 hA with h | h
      · linarith
      · exact h
  have h1 := (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le (μ := walkLaw) _ _)
  have h2 := down_prob_le hb hm hs ht (n := n)
  have h3 := alive_prob_le hb hm hs ht hts n
  have hpos : (0 : ℝ) < s + t + 1 := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : walkLaw.real {ω | stopSum c s t n ω ≤ -s} ≤ (t + 1) / (s + t + 1) := by
    rw [le_div_iff₀ hpos]; linarith
  have hA : walkLaw.real {ω | Alive c s t n ω} ≤ 4 * (s + 1) ^ 2 / ((∑ x : Step, c x ^ 2) * n) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

end Lower

end DirectedUST.Infrastructure.Walk.RunningMin
