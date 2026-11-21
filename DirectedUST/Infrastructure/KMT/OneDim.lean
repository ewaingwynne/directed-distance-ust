module

public import DirectedUST.Infrastructure.KMT.Skeleton

/-!
# Chatterjee's Lemma 5.1 (KM4, part 2)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, §5, Lemma 5.1
(`\label{mainlmm}`) and its proof.

Route as in the source: couple `S_n` with `Z ~ N(0, n)` (`tusnady_top`, Thm 3.1), then, given
`S_n = s`, glue the bridge coupling of Thm 4.1 (`bridge_coupling`): the glued measure is
`ψ ⊗ₘ skelKernel ρ`, with `ψ` the law of `(S_n, Z)` and `ρ s` the pinned-walk/bridge coupling.  The
vector `Y_i = Z_i + (i/n) Z` (`skelVec`) is a Brownian-motion skeleton (`isSkelLaw_skelVec`), and
`max_i |S_i - Y_i| ≤ max_i |W_i - Z_i| + |S_n - Z|` (`skelDev_stepsOf_le`); the product of the two
exponential moments is bounded by `a b ≤ a² + b²` instead of Cauchy–Schwarz.

* `lintegral_uniform_pinned`: conditionally on `S_n`, uniform signs give a uniform pinned walk.
* `map_walk_compProd`, `map_snd_compProd`: the marginals of the glued measure.
* `lemma51_core`: Lemma 5.1 for explicit admissible constants.
* `chatterjee_lemma_5_1`: Lemma 5.1 with universal constants (`B > 1`, `λ > 0`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

section Count

variable {n : ℕ}

theorem signLaw_eq_uniformOn : signLaw n = uniformOn (Set.univ : Set (Fin n → Bool)) := by
  apply Measure.ext_of_singleton
  intro a
  have h1 := pi_uniformBool_real_singleton (n := n) a
  have h2 := uniformOn_univ_real_singleton (Ω := Fin n → Bool) a
  have hfin1 : signLaw n {a} ≠ ⊤ := measure_ne_top _ _
  have hfin2 : uniformOn (Set.univ : Set (Fin n → Bool)) {a} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2]
  exact h1.trans h2.symm

/-- Conditionally on `S_n = s`, the walk of uniform signs is uniform on the pinned walks. -/
theorem lintegral_uniform_pinned (w : Fin (n + 1) → ℤ) :
    ∫⁻ e, uniformOn (pinnedWalks n (walkSum e n)) {w} ∂(signLaw n) =
      ((signLaw n).map walkOf) {w} := by
  classical
  have hm : Measurable (walkOf (n := n)) := Measurable.of_discrete
  rw [signLaw_eq_uniformOn, Measure.map_apply hm (measurableSet_singleton w), ← Finset.coe_univ,
    uniformOn_finset_apply, lintegral_uniformOn_finset]
  simp only [pinnedWalks_eq_coe, uniformOn_finset_singleton]
  by_cases hw : ∃ e₁ : Fin n → Bool, walkOf e₁ = w
  · obtain ⟨e₁, rfl⟩ := hw
    have hiff : ∀ e : Fin n → Bool, walkOf e₁ ∈ pinnedFinset n (walkSum e n) ↔
        walkSum e n = walkSum e₁ n := by
      intro e
      rw [mem_pinnedFinset]
      constructor
      · intro h
        have := h.2.1
        rw [walkOf_last] at this
        exact this.symm
      · intro h; rw [h]; exact walkOf_isPinned e₁
    have e1 : (Finset.univ.filter fun e : Fin n → Bool => e ∈ walkOf ⁻¹' {walkOf e₁}) = {e₁} := by
      ext e; simp [walkOf_injective.eq_iff]
    have e2 : ∀ e : Fin n → Bool, (if walkOf e₁ ∈ pinnedFinset n (walkSum e n) then
        ((pinnedFinset n (walkSum e n)).card : ℝ≥0∞)⁻¹ else 0) =
        if walkSum e n = walkSum e₁ n then ((pinnedFinset n (walkSum e₁ n)).card : ℝ≥0∞)⁻¹
          else 0 := by
      intro e
      by_cases h : walkSum e n = walkSum e₁ n
      · simp [h, mem_pinnedFinset.2 (walkOf_isPinned e₁)]
      · simp only [(hiff e).not.2 h, h, ite_false]
    rw [Finset.sum_congr rfl fun e _ => by convert e2 e using 2]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, e1]
    have hc : (pinnedFinset n (walkSum e₁ n)).card =
        (Finset.univ.filter fun e : Fin n → Bool => walkSum e n = walkSum e₁ n).card :=
      card_pinnedFinset n _
    have hpos : 0 < (pinnedFinset n (walkSum e₁ n)).card :=
      Finset.card_pos.2 ⟨walkOf e₁, mem_pinnedFinset.2 (walkOf_isPinned e₁)⟩
    simp only [Finset.card_singleton, Nat.cast_one, ENNReal.div_eq_inv_mul, mul_one]
    rw [hc] at hpos ⊢
    rw [ENNReal.mul_inv_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _), mul_one]
  · push Not at hw
    have e1 : (Finset.univ.filter fun e : Fin n → Bool => e ∈ walkOf ⁻¹' {w}) = ∅ := by
      ext e; simp [hw e]
    have e2 : ∀ e : Fin n → Bool, w ∉ pinnedFinset n (walkSum e n) := by
      intro e h
      obtain ⟨e', _, he'⟩ := isPinnedWalk_iff.1 (mem_pinnedFinset.1 h)
      exact hw e' he'
    rw [e1]
    simp [e2]

end Count

section Dev

variable {n : ℕ}

/-- The maximal deviation `max_{i ≤ n} |S_i - y_i|` of the walk with steps `e` from a vector `y`. -/
noncomputable def skelDev (n : ℕ) (e : Fin n → Bool) (y : Fin (n + 1) → ℝ) : ℝ :=
  ⨆ i : Fin (n + 1), |(walkSum e i : ℝ) - y i|

theorem abs_le_skelDev (e : Fin n → Bool) (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    |(walkSum e i : ℝ) - y i| ≤ skelDev n e y :=
  le_ciSup (f := fun i : Fin (n + 1) => |(walkSum e i : ℝ) - y i|) (Set.finite_range _).bddAbove i

theorem skelDev_nonneg (e : Fin n → Bool) (y : Fin (n + 1) → ℝ) : 0 ≤ skelDev n e y :=
  (abs_nonneg _).trans (abs_le_skelDev e y 0)

theorem skelDev_le_iff (e : Fin n → Bool) (y : Fin (n + 1) → ℝ) {M : ℝ} :
    skelDev n e y ≤ M ↔ ∀ i : Fin (n + 1), |(walkSum e i : ℝ) - y i| ≤ M :=
  ciSup_le_iff (Set.finite_range _).bddAbove

theorem measurable_skelDev (n : ℕ) :
    Measurable (fun p : (Fin n → Bool) × (Fin (n + 1) → ℝ) => skelDev n p.1 p.2) := by
  have e : (fun p : (Fin n → Bool) × (Fin (n + 1) → ℝ) => skelDev n p.1 p.2) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun (i : Fin (n + 1)) (p : (Fin n → Bool) × (Fin (n + 1) → ℝ)) =>
          |(walkSum p.1 i : ℝ) - p.2 i|) := by
    funext p
    rw [Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]
    rfl
  rw [e]
  refine Finset.measurable_sup' _ fun i _ => ?_
  have h1 : Measurable fun p : (Fin n → Bool) × (Fin (n + 1) → ℝ) => ((walkSum p.1 i : ℤ) : ℝ) :=
    (measurable_of_countable (fun e : Fin n → Bool => ((walkSum e i : ℤ) : ℝ))).comp measurable_fst
  have h2 : Measurable fun p : (Fin n → Bool) × (Fin (n + 1) → ℝ) => p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact continuous_abs.measurable.comp (h1.sub h2)

theorem stepsOf_walkOf (e : Fin n → Bool) : stepsOf (walkOf e) = e := by
  funext i
  unfold stepsOf
  rw [walkOf_succ_sub]
  cases e i <;> simp [sgn]

theorem walkSum_stepsOf_of_pinned {s : ℤ} {w : Fin (n + 1) → ℤ} (hw : IsPinnedWalk n s w)
    (i : Fin (n + 1)) : walkSum (stepsOf w) (i : ℕ) = w i := by
  have := walkSum_stepsOf hw.1 hw.2.2 (i : ℕ) (by omega)
  rw [this]

theorem skelDev_stepsOf_le (hn : 1 ≤ n) {s : ℤ} {w : Fin (n + 1) → ℤ} (hw : IsPinnedWalk n s w)
    (z : ℝ) (b : Fin (n + 1) → ℝ) :
    skelDev n (stepsOf w) (skelVec n (z, b)) ≤ walkDev n s (w, b) + |(s : ℝ) - z| := by
  rw [skelDev_le_iff]
  intro i
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := abs_le_walkDev (a := s) (w, b) i
  have h2 : ((i : ℕ) : ℝ) / n ≤ 1 := by
    rw [div_le_one hn0]; exact_mod_cast Nat.lt_succ_iff.1 i.2
  have h3 : 0 ≤ ((i : ℕ) : ℝ) / n := by positivity
  rw [walkSum_stepsOf_of_pinned hw]
  simp only [skelVec] at *
  calc |(w i : ℝ) - (((i : ℕ) : ℝ) / n * z + b i)|
      = |((w i : ℝ) - (i.val : ℝ) * (s : ℝ) / n - b i) + ((i : ℕ) : ℝ) / n * ((s : ℝ) - z)| := by
        congr 1; ring
    _ ≤ |(w i : ℝ) - (i.val : ℝ) * (s : ℝ) / n - b i| + |((i : ℕ) : ℝ) / n * ((s : ℝ) - z)| :=
        abs_add_le _ _
    _ ≤ walkDev n s (w, b) + |(s : ℝ) - z| := by
        refine add_le_add h1 ?_
        rw [abs_mul, abs_of_nonneg h3]
        exact mul_le_of_le_one_left (abs_nonneg _) h2

end Dev

section GlueKernel

variable {n : ℕ}

/-- The kernel `(s, z) ↦ ρ s` (depending only on the first coordinate). -/
noncomputable def skelKernel (ρ : ℤ → Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)))
    [∀ s, IsProbabilityMeasure (ρ s)] :
    Kernel (ℤ × ℝ) ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) :=
  (Kernel.ofFunOfCountable ρ).comap Prod.fst measurable_fst

@[simp] theorem skelKernel_apply (ρ : ℤ → Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)))
    [∀ s, IsProbabilityMeasure (ρ s)] (x : ℤ × ℝ) : skelKernel ρ x = ρ x.1 := rfl

instance (ρ : ℤ → Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)))
    [∀ s, IsProbabilityMeasure (ρ s)] : IsMarkovKernel (skelKernel ρ) :=
  ⟨fun x => by rw [skelKernel_apply]; infer_instance⟩

variable (ρ : ℤ → Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)))
  [∀ s, IsProbabilityMeasure (ρ s)] (ψ : Measure (ℤ × ℝ)) [IsProbabilityMeasure ψ]

/-- The walk marginal of the glued measure is the law of the walk of uniform signs. -/
theorem map_walk_compProd
    (hρ1 : ∀ᵐ x ∂ψ, (ρ x.1).map Prod.fst = uniformOn (pinnedWalks n x.1))
    (hψ1 : ψ.map Prod.fst = (signLaw n).map (fun e => walkSum e n)) :
    (ψ ⊗ₘ skelKernel ρ).map (fun q => q.2.1) = (signLaw n).map walkOf := by
  apply Measure.ext_of_singleton
  intro w
  have hm : Measurable fun q : (ℤ × ℝ) × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) => q.2.1 := by
    fun_prop
  rw [Measure.map_apply hm (measurableSet_singleton w),
    Measure.compProd_apply (hm (measurableSet_singleton w))]
  have h1 : ∀ᵐ x ∂ψ, skelKernel ρ x (Prod.mk x ⁻¹' ((fun q : (ℤ × ℝ) ×
      ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) => q.2.1) ⁻¹' {w})) =
      uniformOn (pinnedWalks n x.1) {w} := by
    filter_upwards [hρ1] with x hx
    rw [skelKernel_apply, ← hx, Measure.map_apply measurable_fst (measurableSet_singleton w)]
    rfl
  rw [lintegral_congr_ae h1]
  have hg : Measurable fun s : ℤ => uniformOn (pinnedWalks n s) {w} := measurable_of_countable _
  have e2 : ∫⁻ x, uniformOn (pinnedWalks n x.1) {w} ∂ψ =
      ∫⁻ s, uniformOn (pinnedWalks n s) {w} ∂(ψ.map Prod.fst) :=
    (lintegral_map hg measurable_fst).symm
  rw [e2, hψ1, lintegral_map hg (measurable_of_countable _)]
  exact lintegral_uniform_pinned w

/-- The `(Z, bridge)` marginal of the glued measure. -/
theorem map_snd_compProd (νB : Measure (Fin (n + 1) → ℝ)) [IsProbabilityMeasure νB]
    (hρ2 : ∀ᵐ x ∂ψ, (ρ x.1).map Prod.snd = νB) :
    (ψ ⊗ₘ skelKernel ρ).map (fun q => (q.1.2, q.2.2)) = (ψ.map Prod.snd).prod νB := by
  have e1 : (fun q : (ℤ × ℝ) × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) => (q.1.2, q.2.2)) =
      Prod.map Prod.snd id ∘ Prod.map id Prod.snd := by
    ext q <;> rfl
  rw [e1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.compProd_map measurable_snd]
  have hk : (skelKernel ρ).map Prod.snd =ᵐ[ψ] Kernel.const (ℤ × ℝ) νB := by
    filter_upwards [hρ2] with x hx
    rw [Kernel.map_apply _ measurable_snd, skelKernel_apply, hx, Kernel.const_apply]
  rw [Measure.compProd_congr hk, Measure.compProd_const]
  have := Measure.map_prod_map ψ νB measurable_snd measurable_id
  rw [Measure.map_id] at this
  exact this.symm

end GlueKernel

section Moments

variable {n : ℕ}

theorem measurable_intCast_fst : Measurable fun x : ℤ × ℝ => ((x.1 : ℤ) : ℝ) :=
  (measurable_of_countable (fun s : ℤ => (s : ℝ))).comp measurable_fst

theorem lintegral_exp_sq_fst_le (ψ : Measure (ℤ × ℝ))
    (hψ1 : ψ.map Prod.fst = (signLaw n).map (fun e => walkSum e n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hnc : (n : ℝ) * c ≤ 1 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * ((x.1 : ℤ) : ℝ) ^ 2)) ∂ψ ≤ ENNReal.ofReal 2 := by
  have hSm : Measurable (fun e : Fin n → Bool => walkSum e n) := Measurable.of_discrete
  have hg : Measurable fun s : ℤ => ENNReal.ofReal (Real.exp (c * (s : ℝ) ^ 2)) :=
    measurable_of_countable _
  have e2 : ∫⁻ x, ENNReal.ofReal (Real.exp (c * ((x.1 : ℤ) : ℝ) ^ 2)) ∂ψ =
      ∫⁻ s, ENNReal.ofReal (Real.exp (c * (s : ℝ) ^ 2)) ∂(ψ.map Prod.fst) :=
    (lintegral_map hg measurable_fst).symm
  rw [e2, hψ1, lintegral_map hg hSm]
  have hwalk : ∀ b : Fin n → Bool, ((walkSum b n : ℤ) : ℝ) = ∑ j, ((sgn (b j) : ℤ) : ℝ) :=
    fun b => by rw [walkSum_univ]; push_cast; rfl
  simp only [hwalk]
  refine (lintegral_exp_sq_walk_le hc0 (by linarith)).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) / 2 ≤ √(1 - 2 * (n * c)) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hpos : (0 : ℝ) < √(1 - 2 * (n * c)) := lt_of_lt_of_le (by norm_num) h1
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

theorem lintegral_last_le {ρ : ℤ → Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ))}
    [∀ s, IsProbabilityMeasure (ρ s)] {ψ : Measure (ℤ × ℝ)} [IsProbabilityMeasure ψ] (hn : 1 ≤ n)
    (hρ1 : ∀ᵐ x ∂ψ, (ρ x.1).map Prod.fst = uniformOn (pinnedWalks n x.1))
    (hρ3 : ∀ᵐ x ∂ψ, ∀ᵐ v ∂((ρ x.1).map Prod.snd), v (Fin.last n) = 0) (lam : ℝ) :
    ∫⁻ q, ENNReal.ofReal (Real.exp (lam * |(walkSum (stepsOf (n := n) q.2.1) n : ℝ) -
        skelVec n (q.1.2, q.2.2) (Fin.last n)|)) ∂(ψ ⊗ₘ skelKernel ρ) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam * |((x.1 : ℤ) : ℝ) - x.2|)) ∂ψ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hΦ : Measurable fun q : (ℤ × ℝ) × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) =>
      ENNReal.ofReal (Real.exp (lam * |(walkSum (stepsOf (n := n) q.2.1) n : ℝ) -
        skelVec n (q.1.2, q.2.2) (Fin.last n)|)) := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (continuous_abs.measurable.comp (Measurable.sub ?_ ?_))))
    · exact (measurable_of_countable (fun w : Fin (n + 1) → ℤ =>
        ((walkSum (stepsOf (n := n) w) n : ℤ) : ℝ))).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply (Fin.last n)).comp ((measurable_skelVec n).comp (by fun_prop))
  rw [Measure.lintegral_compProd hΦ]
  refine lintegral_mono_ae ?_
  filter_upwards [hρ1, hρ3] with x h1 h3
  rw [skelKernel_apply]
  have hpin : ∀ᵐ u ∂(ρ x.1), IsPinnedWalk n x.1 u.1 := by
    have := ae_mem_uniformOn_finset (pinnedFinset n x.1)
    rw [← pinnedWalks_eq_coe, ← h1] at this
    have := ae_of_ae_map measurable_fst.aemeasurable this
    filter_upwards [this] with u hu
    exact mem_pinnedFinset.1 hu
  have hz : ∀ᵐ u ∂(ρ x.1), u.2 (Fin.last n) = 0 := ae_of_ae_map measurable_snd.aemeasurable h3
  have : ∀ᵐ u ∂(ρ x.1), ENNReal.ofReal (Real.exp (lam * |(walkSum (stepsOf (n := n) u.1) n : ℝ) -
        skelVec n (x.2, u.2) (Fin.last n)|)) =
        ENNReal.ofReal (Real.exp (lam * |((x.1 : ℤ) : ℝ) - x.2|)) := by
    filter_upwards [hpin, hz] with u hu hz'
    have h1 := walkSum_stepsOf_of_pinned hu (Fin.last n)
    simp only [Fin.val_last] at h1
    rw [h1, hu.2.1]
    simp only [skelVec, Fin.val_last, hz', add_zero]
    rw [div_self hn0.ne', one_mul]
  rw [lintegral_congr_ae this]
  simp

end Moments

section MomentsDev

variable {n : ℕ}

/-- The inner bound: `walkDev` of the bridge coupling plus the `|S_n - Z|` error. -/
theorem lintegral_dev_le_aux {ρ : ℤ → Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ))}
    [∀ s, IsProbabilityMeasure (ρ s)] {ψ : Measure (ℤ × ℝ)} [IsProbabilityMeasure ψ]
    (hn : 1 ≤ n) {C K lam : ℝ} (hlam : 0 < lam)
    (hρ1 : ∀ᵐ x ∂ψ, (ρ x.1).map Prod.fst = uniformOn (pinnedWalks n x.1))
    (hρ4 : ∀ᵐ x ∂ψ, ∫⁻ u, ENNReal.ofReal (Real.exp (lam * walkDev n x.1 u)) ∂(ρ x.1) ≤
      ENNReal.ofReal (Real.exp (C * Real.log n + K * lam ^ 2 * ((x.1 : ℤ) : ℝ) ^ 2 / n))) :
    ∫⁻ q, ENNReal.ofReal (Real.exp (lam * skelDev n (stepsOf (n := n) q.2.1)
        (skelVec n (q.1.2, q.2.2)))) ∂(ψ ⊗ₘ skelKernel ρ) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (C * Real.log n + K * lam ^ 2 * ((x.1 : ℤ) : ℝ) ^ 2 / n) *
        Real.exp (lam * |((x.1 : ℤ) : ℝ) - x.2|)) ∂ψ := by
  have hΦ : Measurable fun q : (ℤ × ℝ) × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) =>
      ENNReal.ofReal (Real.exp (lam * skelDev n (stepsOf (n := n) q.2.1)
        (skelVec n (q.1.2, q.2.2)))) := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
    have h1 : Measurable fun q : (ℤ × ℝ) × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) =>
        (stepsOf (n := n) q.2.1, skelVec n (q.1.2, q.2.2)) :=
      ((measurable_of_countable (stepsOf (n := n))).comp
        (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_skelVec n).comp (by fun_prop))
    have h2 := (measurable_skelDev n).comp h1
    exact h2
  rw [Measure.lintegral_compProd hΦ]
  refine lintegral_mono_ae ?_
  filter_upwards [hρ1, hρ4] with x h1 h4
  rw [skelKernel_apply]
  have hpin : ∀ᵐ u ∂(ρ x.1), IsPinnedWalk n x.1 u.1 := by
    have := ae_mem_uniformOn_finset (pinnedFinset n x.1)
    rw [← pinnedWalks_eq_coe, ← h1] at this
    have := ae_of_ae_map measurable_fst.aemeasurable this
    filter_upwards [this] with u hu
    exact mem_pinnedFinset.1 hu
  have hpt : ∀ᵐ u ∂(ρ x.1), ENNReal.ofReal (Real.exp (lam * skelDev n (stepsOf (n := n) u.1)
      (skelVec n (x.2, u.2)))) ≤ ENNReal.ofReal (Real.exp (lam * walkDev n x.1 u)) *
        ENNReal.ofReal (Real.exp (lam * |((x.1 : ℤ) : ℝ) - x.2|)) := by
    filter_upwards [hpin] with u hu
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (skelDev_stepsOf_le hn hu x.2 u.2) hlam.le
  calc ∫⁻ u, ENNReal.ofReal (Real.exp (lam * skelDev n (stepsOf (n := n) u.1)
      (skelVec n (x.2, u.2)))) ∂(ρ x.1)
      ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (lam * walkDev n x.1 u)) *
        ENNReal.ofReal (Real.exp (lam * |((x.1 : ℤ) : ℝ) - x.2|)) ∂(ρ x.1) := lintegral_mono_ae hpt
    _ = (∫⁻ u, ENNReal.ofReal (Real.exp (lam * walkDev n x.1 u)) ∂(ρ x.1)) *
        ENNReal.ofReal (Real.exp (lam * |((x.1 : ℤ) : ℝ) - x.2|)) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_left h4 _

end MomentsDev

section Core

theorem BridgeCouplingAt.mono {C K l0 C' K' l0' : ℝ} {n : ℕ} {a : ℤ} (hn : 1 ≤ n)
    (h : BridgeCouplingAt C K l0 n a) (hC : C ≤ C') (hK : K ≤ K') (hl : l0' ≤ l0) :
    BridgeCouplingAt C' K' l0' n a := by
  obtain ⟨ρ, hρ, h1, h2, h3⟩ := h
  refine ⟨ρ, hρ, h1, h2, fun lam h0 hl' => (h3 lam h0 (hl'.trans_le hl)).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 ≤ lam ^ 2 * (a : ℝ) ^ 2 / n := by positivity
  have e : ∀ K : ℝ, K * lam ^ 2 * (a : ℝ) ^ 2 / n = K * (lam ^ 2 * (a : ℝ) ^ 2 / n) := by
    intro K; ring
  rw [e K, e K']
  nlinarith [mul_le_mul_of_nonneg_right hC hlog, mul_le_mul_of_nonneg_right hK this]

theorem lemma51_core {n : ℕ} (hn : 1 ≤ n) {C K l0 lam θ₀ κ₁ : ℝ}
    (hK : 0 ≤ K) (hlam : 0 < lam) (hll : lam < l0) (hlθ : 2 * lam ≤ θ₀)
    (hKl : K * lam ^ 2 ≤ 1 / 8)
    (hκ : 0 ≤ κ₁)
    (hbr : ∀ a : ℤ, IsAllowed n a → BridgeCouplingAt C K l0 n a)
    {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {ε₁ : Ω₁ → Fin n → Bool} {Z₁ : Ω₁ → ℝ}
    (hP₁ : IsProbabilityMeasure P₁) (hε₁ : HasLaw ε₁ (signLaw n) P₁)
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 (n : ℝ≥0)) P₁)
    (hbd : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ₀ * |(walkSum (ε₁ ω) n : ℝ) - Z₁ ω|)) ∂P₁ ≤
      ENNReal.ofReal κ₁) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin n → Bool)
      (Z : Ω → Fin (n + 1) → ℝ),
      IsProbabilityMeasure P ∧ HasLaw ε (signLaw n) P ∧ Measurable Z ∧ IsSkelLaw n (P.map Z) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * |(walkSum (ε ω) n : ℝ) - Z ω (Fin.last n)|)) ∂P ≤
        ENNReal.ofReal κ₁ ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * skelDev n (ε ω) (Z ω))) ∂P ≤
        ENNReal.ofReal (2 * Real.exp (2 * C * Real.log n) + κ₁) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := hP₁
  set f : Ω₁ → ℤ × ℝ := fun ω => (walkSum (ε₁ ω) n, Z₁ ω) with hf
  have hSm : Measurable (fun e : Fin n → Bool => walkSum e n) := Measurable.of_discrete
  have hfm : AEMeasurable f P₁ := (hSm.comp_aemeasurable hε₁.aemeasurable).prodMk hZ₁.aemeasurable
  set ψ := P₁.map f with hψ
  have : IsProbabilityMeasure ψ := inferInstance
  have hψ1 : ψ.map Prod.fst = (signLaw n).map (fun e => walkSum e n) := by
    rw [hψ, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hfm]
    have : (Prod.fst ∘ f) = (fun e => walkSum e n) ∘ ε₁ := rfl
    rw [this, ← AEMeasurable.map_map_of_aemeasurable hSm.aemeasurable hε₁.aemeasurable,
      hε₁.map_eq]
  have hψ2 : ψ.map Prod.snd = gaussianReal 0 (n : ℝ≥0) := by
    rw [hψ, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hfm]
    have : (Prod.snd ∘ f) = Z₁ := rfl
    rw [this, hZ₁.map_eq]
  have hψae : ∀ᵐ x ∂ψ, IsAllowed n x.1 := by
    refine ae_of_ae_map (p := fun s : ℤ => IsAllowed n s) measurable_fst.aemeasurable ?_
    rw [hψ1]
    exact (ae_map_iff hSm.aemeasurable MeasurableSet.of_discrete).2
      (ae_of_all _ fun e => isAllowed_walkSum e)
  have hbr' : ∀ a : ℤ, IsAllowed n a →
      ∃ ρ : Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)), IsProbabilityMeasure ρ ∧
        ρ.map Prod.fst = uniformOn (pinnedWalks n a) ∧ IsBridgeLaw n (ρ.map Prod.snd) ∧
        ∀ lam : ℝ, 0 < lam → lam < l0 →
          ∫⁻ p, ENNReal.ofReal (Real.exp (lam * walkDev n a p)) ∂ρ ≤
            ENNReal.ofReal (Real.exp (C * Real.log n + K * lam ^ 2 * (a : ℝ) ^ 2 / n)) := hbr
  choose! ρ0 hρ0 using hbr'
  set ρ : ℤ → Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) := fun s =>
    if IsAllowed n s then ρ0 s else Measure.dirac (0, 0) with hρdef
  have hρ_eq : ∀ s, IsAllowed n s → ρ s = ρ0 s := fun s h => by simp [hρdef, h]
  have hρP : ∀ s, IsProbabilityMeasure (ρ s) := by
    intro s
    by_cases h : IsAllowed n s
    · rw [hρ_eq s h]; exact (hρ0 s h).1
    · simp only [hρdef, h, ↓reduceIte]; infer_instance
  have := hρP
  have hs₀ : IsAllowed n (walkSum (fun _ : Fin n => true) n) := isAllowed_walkSum _
  set νB : Measure (Fin (n + 1) → ℝ) := (ρ0 (walkSum (fun _ : Fin n => true) n)).map Prod.snd
    with hνB
  have hνB' : IsBridgeLaw n νB := (hρ0 _ hs₀).2.2.1
  have : IsProbabilityMeasure νB := by
    have := (hρ0 _ hs₀).1
    infer_instance
  have hρ1 : ∀ᵐ x ∂ψ, (ρ x.1).map Prod.fst = uniformOn (pinnedWalks n x.1) := by
    filter_upwards [hψae] with x hx
    rw [hρ_eq _ hx]; exact (hρ0 _ hx).2.1
  have hρ2 : ∀ᵐ x ∂ψ, (ρ x.1).map Prod.snd = νB := by
    filter_upwards [hψae] with x hx
    rw [hρ_eq _ hx]; exact IsBridgeLaw.unique (hρ0 _ hx).2.2.1 hνB'
  set Γ := ψ ⊗ₘ skelKernel ρ with hΓ
  have hΓP : IsProbabilityMeasure Γ := by rw [hΓ]; infer_instance
  have hWalk := map_walk_compProd ρ ψ hρ1 hψ1
  have hBr := map_snd_compProd ρ ψ νB hρ2
  have hεm : Measurable fun q : (ℤ × ℝ) × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) =>
      stepsOf (n := n) q.2.1 :=
    (measurable_of_countable (stepsOf (n := n))).comp (measurable_fst.comp measurable_snd)
  have hZm : Measurable fun q : (ℤ × ℝ) × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) =>
      skelVec n (q.1.2, q.2.2) := (measurable_skelVec n).comp (by fun_prop)
  have hGθ : Measurable fun x : ℤ × ℝ =>
      ENNReal.ofReal (Real.exp (θ₀ * |((x.1 : ℤ) : ℝ) - x.2|)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (continuous_abs.measurable.comp (measurable_intCast_fst.sub measurable_snd))))
  have hψθ : ∫⁻ x, ENNReal.ofReal (Real.exp (θ₀ * |((x.1 : ℤ) : ℝ) - x.2|)) ∂ψ ≤
      ENNReal.ofReal κ₁ := by
    rw [hψ, lintegral_map' hGθ.aemeasurable hfm]
    exact hbd
  refine ⟨_, inferInstance, Γ, fun q => stepsOf (n := n) q.2.1, fun q => skelVec n (q.1.2, q.2.2),
    hΓP, ⟨hεm.aemeasurable, ?_⟩, hZm, ?_, ?_, ?_⟩
  · have e : (fun q : (ℤ × ℝ) × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) => stepsOf (n := n) q.2.1) =
        stepsOf ∘ (fun q => q.2.1) := rfl
    rw [e, ← Measure.map_map (measurable_of_countable _) (by fun_prop), hWalk,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have : (stepsOf ∘ walkOf : (Fin n → Bool) → (Fin n → Bool)) = id := by
      funext e; exact stepsOf_walkOf e
    rw [this, Measure.map_id]
  · have e : (fun q : (ℤ × ℝ) × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) =>
        skelVec n (q.1.2, q.2.2)) = skelVec n ∘ (fun q => (q.1.2, q.2.2)) := rfl
    rw [e, ← Measure.map_map (measurable_skelVec n) (by fun_prop), hBr, hψ2]
    exact isSkelLaw_skelVec hn hνB'
  · have hρ3 : ∀ᵐ x ∂ψ, ∀ᵐ v ∂((ρ x.1).map Prod.snd), v (Fin.last n) = 0 := by
      filter_upwards [hψae] with x hx
      rw [hρ_eq _ hx]; exact (hρ0 _ hx).2.2.1.ae_last
    refine (lintegral_last_le hn hρ1 hρ3 lam).trans ?_
    refine le_trans (lintegral_mono fun x => ?_) hψθ
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · have hρ4 : ∀ᵐ x ∂ψ, ∫⁻ u, ENNReal.ofReal (Real.exp (lam * walkDev n x.1 u)) ∂(ρ x.1) ≤
        ENNReal.ofReal (Real.exp (C * Real.log n + K * lam ^ 2 * ((x.1 : ℤ) : ℝ) ^ 2 / n)) := by
      filter_upwards [hψae] with x hx
      rw [hρ_eq _ hx]; exact (hρ0 _ hx).2.2.2 lam hlam hll
    refine (lintegral_dev_le_aux hn hlam hρ1 hρ4).trans ?_
    set c : ℝ := 2 * K * lam ^ 2 / n with hc
    have hc0 : 0 ≤ c := by positivity
    have hnc : (n : ℝ) * c ≤ 1 / 4 := by
      rw [hc]; field_simp; nlinarith
    have hpt : ∀ x : ℤ × ℝ, ENNReal.ofReal (Real.exp (C * Real.log n + K * lam ^ 2 *
        ((x.1 : ℤ) : ℝ) ^ 2 / n) * Real.exp (lam * |((x.1 : ℤ) : ℝ) - x.2|)) ≤
        ENNReal.ofReal (Real.exp (2 * C * Real.log n) * Real.exp (c * ((x.1 : ℤ) : ℝ) ^ 2)) +
        ENNReal.ofReal (Real.exp (θ₀ * |((x.1 : ℤ) : ℝ) - x.2|)) := by
      intro x
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set a := Real.exp (C * Real.log n + K * lam ^ 2 * ((x.1 : ℤ) : ℝ) ^ 2 / n) with ha
      set b := Real.exp (lam * |((x.1 : ℤ) : ℝ) - x.2|) with hb
      have ha2 : a ^ 2 = Real.exp (2 * C * Real.log n) * Real.exp (c * ((x.1 : ℤ) : ℝ) ^ 2) := by
        rw [ha, ← Real.exp_nat_mul, ← Real.exp_add, hc]
        congr 1; push_cast; ring
      have hb2 : b ^ 2 ≤ Real.exp (θ₀ * |((x.1 : ℤ) : ℝ) - x.2|) := by
        rw [hb, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        push_cast
        nlinarith [abs_nonneg (((x.1 : ℤ) : ℝ) - x.2)]
      have ha0 : 0 ≤ a := (Real.exp_pos _).le
      have hb0 : 0 ≤ b := (Real.exp_pos _).le
      nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
    have hm1 : Measurable fun x : ℤ × ℝ => ENNReal.ofReal (Real.exp (2 * C * Real.log n) *
        Real.exp (c * ((x.1 : ℤ) : ℝ) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_intCast_fst.pow_const 2))))
    calc _ ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (2 * C * Real.log n) *
            Real.exp (c * ((x.1 : ℤ) : ℝ) ^ 2)) +
          ENNReal.ofReal (Real.exp (θ₀ * |((x.1 : ℤ) : ℝ) - x.2|))) ∂ψ := lintegral_mono hpt
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (2 * C * Real.log n) *
            Real.exp (c * ((x.1 : ℤ) : ℝ) ^ 2)) ∂ψ +
          ∫⁻ x, ENNReal.ofReal (Real.exp (θ₀ * |((x.1 : ℤ) : ℝ) - x.2|)) ∂ψ :=
          lintegral_add_left hm1 _
      _ ≤ ENNReal.ofReal (Real.exp (2 * C * Real.log n)) * ENNReal.ofReal 2 +
          ENNReal.ofReal κ₁ := by
          refine add_le_add ?_ hψθ
          simp only [ENNReal.ofReal_mul (Real.exp_pos _).le]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact lintegral_exp_sq_fst_le ψ hψ1 hc0 hnc
      _ = ENNReal.ofReal (2 * Real.exp (2 * C * Real.log n) + κ₁) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) hκ]
          congr 1; ring

end Core


section Lemma51

/-- **Chatterjee, Lemma 5.1** (`\label{mainlmm}`; skeleton form).  There are universal constants
`B > 1`, `λ > 0` such that for every `n ≥ 1` there is a probability space carrying i.i.d. symmetric
`±1` steps `ε` and a centered Gaussian vector `(Z_0, …, Z_n)` with `cov(Z_i, Z_j) = i ∧ j`
(`IsSkelLaw`), with `E exp(λ |S_n - Z_n|) ≤ B` and
`E exp(λ max_{k ≤ n} |S_k - Z_k|) ≤ B exp(B log n)`. -/
theorem chatterjee_lemma_5_1 : ∃ B lam : ℝ, 1 < B ∧ 0 < lam ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin n → Bool)
      (Z : Ω → Fin (n + 1) → ℝ),
      IsProbabilityMeasure P ∧ HasLaw ε (Measure.pi fun _ : Fin n => uniformBool) P ∧
      Measurable Z ∧ IsSkelLaw n (P.map Z) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * |(walkSum (ε ω) n : ℝ) - Z ω (Fin.last n)|)) ∂P ≤
        ENNReal.ofReal B ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ⨆ k : Fin (n + 1),
        |(walkSum (ε ω) k : ℝ) - Z ω k|)) ∂P ≤ ENNReal.ofReal (B * Real.exp (B * Real.log n)) := by
  obtain ⟨κ, θ₀, hθ, htus⟩ := tusnady_top
  obtain ⟨C, K, l0, hl0, hbc⟩ := bridge_coupling
  set C' := max C 0 with hC'
  set K' := max K 0 with hK'
  set κ₁ := max κ 1 with hκ₁
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hκ₁1 : 1 ≤ κ₁ := le_max_right _ _
  set lam : ℝ := min (min (θ₀ / 2) (l0 / 2)) (1 / (8 * K' + 8)) with hlam
  have hlam0 : 0 < lam := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hlam1 : lam ≤ 1 / (8 * K' + 8) := min_le_right _ _
  have hlamθ : 2 * lam ≤ θ₀ := by
    have : lam ≤ θ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hlaml : lam < l0 := by
    have : lam ≤ l0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hlamK : K' * lam ^ 2 ≤ 1 / 8 := by
    have h8 : lam * (8 * K' + 8) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * K' + 8)).1 hlam1
      linarith
    have hl1 : lam ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hK'0 hlam0.le, mul_nonneg (mul_nonneg hK'0 hlam0.le) (sub_nonneg.2 hl1)]
  set Bc : ℝ := max (2 + κ₁) (2 * C') with hBc
  have hBc1 : 2 + κ₁ ≤ Bc := le_max_left _ _
  have hBc2 : 2 * C' ≤ Bc := le_max_right _ _
  refine ⟨Bc, lam, by linarith, hlam0, fun n hn => ?_⟩
  have hbr : ∀ a : ℤ, IsAllowed n a → BridgeCouplingAt C' K' l0 n a := by
    intro a ha
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have : n = 1 := by omega
      subst this
      exact bridgeCoupling_one hK'0 ha
    · exact BridgeCouplingAt.mono hn (hbc n h2 a ha) (le_max_left _ _) (le_max_left _ _) le_rfl
  obtain ⟨Ω₁, mΩ₁, P₁, ε₁, Z₁, hP₁, hε₁, hZ₁, hbd⟩ := htus n hn
  have hbd' : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ₀ * |(walkSum (ε₁ ω) n : ℝ) - Z₁ ω|)) ∂P₁ ≤
      ENNReal.ofReal κ₁ := hbd.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨Ω, mΩ, P, ε, Z, hP, hε, hZm, hZ, h1, h2⟩ := lemma51_core hn hK'0 hlam0 hlaml hlamθ hlamK
    (by linarith) hbr hP₁ hε₁ hZ₁ hbd'
  refine ⟨Ω, mΩ, P, ε, Z, hP, hε, hZm, hZ, h1.trans (ENNReal.ofReal_le_ofReal (by linarith)),
    h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn0
  have hE : 1 ≤ Real.exp (2 * C' * Real.log n) := Real.one_le_exp (by positivity)
  have hE2 : Real.exp (2 * C' * Real.log n) ≤ Real.exp (Bc * Real.log n) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc 2 * Real.exp (2 * C' * Real.log n) + κ₁ ≤ (2 + κ₁) * Real.exp (2 * C' * Real.log n) := by
        nlinarith
    _ ≤ Bc * Real.exp (Bc * Real.log n) := by
        refine mul_le_mul hBc1 hE2 (Real.exp_pos _).le (by linarith)

end Lemma51

end

end DirectedUST.Infrastructure.KMT
