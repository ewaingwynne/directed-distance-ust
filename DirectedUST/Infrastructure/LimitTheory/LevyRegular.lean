module

public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Finset.Sort

/-!
# A germ zero-one law for processes with independent increments (packet S6-I2)

Source-independent probability: if `Y : ℝ → Ω → ℝ` has independent increments, `Y 0 = 0`, and
`Y (1/(N+1)) → 0` pointwise, then the event "`Y q < 0` for some rational `q ∈ (0, ε)`, for every `ε`" has
probability `0` or `1`, and, when `P[Y (1/(N+1)) < 0] ≥ c > 0` for all `N`, probability `1`.
The independence of the past `σ(Y_s : 0 ≤ s ≤ t)` from the future increments
`σ(Y_u - Y_t : u ≥ t)` is derived from `HasIndepIncrements` by merging the finitely many times involved
into one monotone sequence.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DirectedUST.Infrastructure.LevyRegular

@[expose] public section

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A finite set of nonnegative reals is covered by a monotone sequence starting at `0`. -/
theorem exists_monotone_seq (S : Finset ℝ) (hS : ∀ s ∈ S, 0 ≤ s) :
    ∃ p : ℕ → ℝ, Monotone p ∧ p 0 = 0 ∧ ∀ s ∈ S, ∃ i, p i = s := by
  classical
  set S₀ : Finset ℝ := insert 0 S with hS₀
  have hcard : 0 < S₀.card := Finset.card_pos.mpr ⟨0, by simp [S₀]⟩
  let f := S₀.orderEmbOfFin (rfl : S₀.card = S₀.card)
  have hrange : Set.range f = (S₀ : Set ℝ) := Finset.range_orderEmbOfFin S₀ rfl
  let p : ℕ → ℝ := fun i => f ⟨min i (S₀.card - 1), by omega⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i j hij
    exact f.monotone (Fin.mk_le_mk.mpr (min_le_min hij le_rfl))
  · have h1 : p 0 ∈ S₀ := Finset.orderEmbOfFin_mem S₀ rfl _
    have h2 : (0 : ℝ) ∈ Set.range f := by rw [hrange]; simp [S₀]
    obtain ⟨j, hj⟩ := h2
    have h3 : p 0 ≤ 0 := by
      rw [← hj]
      exact f.monotone (Fin.mk_le_mk.mpr (by simp))
    have h4 : 0 ≤ p 0 := by
      rcases Finset.mem_insert.mp h1 with h | h
      · exact h.ge
      · exact hS _ h
    exact le_antisymm h3 h4
  · intro s hs
    have : s ∈ Set.range f := by rw [hrange]; simp [S₀, hs]
    obtain ⟨j, hj⟩ := this
    refine ⟨j.val, ?_⟩
    have : min j.val (S₀.card - 1) = j.val := by
      have := j.2
      omega
    simp only [p, this]
    exact hj

/-- Telescoping of a sequence of increments. -/
theorem sub_eq_sum_Ico (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    g b - g a = ∑ i ∈ Finset.Ico a b, (g (i + 1) - g i) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ← ih]
    ring

/-- The past `σ(Y_s : s ∈ I)` and the future increments `σ(Y_u - Y_t : u ∈ J)` of a process with
independent increments, started at `0`, are independent for finitely many times. -/
theorem indep_finite (Y : ℝ → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hmeas : ∀ t, Measurable (Y t)) (hind : HasIndepIncrements Y μ) (h0 : ∀ ω, Y 0 ω = 0)
    {t : ℝ} (ht : 0 ≤ t) (I J : Finset ℝ) (hI : ∀ s ∈ I, 0 ≤ s ∧ s ≤ t) (hJ : ∀ u ∈ J, t ≤ u) :
    Indep (⨆ s ∈ I, MeasurableSpace.comap (Y s) inferInstance)
      (⨆ u ∈ J, MeasurableSpace.comap (fun ω => Y u ω - Y t ω) inferInstance) μ := by
  classical
  obtain ⟨p, hpm, hp0, hpS⟩ := exists_monotone_seq (insert t (I ∪ J)) (by
    intro s hs
    rcases Finset.mem_insert.mp hs with h | h
    · exact h ▸ ht
    · rcases Finset.mem_union.mp h with h | h
      · exact (hI s h).1
      · exact ht.trans (hJ s h))
  obtain ⟨a, ha⟩ := hpS t (by simp)
  set ξ : ℕ → Ω → ℝ := fun i ω => Y (p (i + 1)) ω - Y (p i) ω with hξ
  have hind' : iIndepFun ξ μ := hind.nat hpm
  have hξm : ∀ i, Measurable (ξ i) := fun i => (hmeas _).sub (hmeas _)
  have hm : iIndep (fun i => MeasurableSpace.comap (ξ i) inferInstance) μ :=
    (iIndepFun_iff_iIndep (fun _ => inferInstance) ξ μ).1 hind'
  have hdis : Disjoint {i : ℕ | i < a} {i : ℕ | a ≤ i} := by
    rw [Set.disjoint_left]
    intro i hi hi'
    simp only [Set.mem_ofPred_eq] at hi hi'
    omega
  have hbase := indep_iSup_of_disjoint (fun i => (hξm i).comap_le) hm hdis
  have htele : ∀ ω, ∀ {i j : ℕ}, i ≤ j → Y (p j) ω - Y (p i) ω = ∑ l ∈ Finset.Ico i j, ξ l ω := by
    intro ω i j hij
    exact sub_eq_sum_Ico (fun k => Y (p k) ω) hij
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hbase ?_) ?_
  · -- left
    refine iSup₂_le fun s hs => ?_
    obtain ⟨i, hia, hi⟩ : ∃ i, i ≤ a ∧ p i = s := by
      by_cases hst : s = t
      · exact ⟨a, le_rfl, by rw [ha, hst]⟩
      · obtain ⟨i, hi⟩ := hpS s (by simp [hs])
        refine ⟨i, ?_, hi⟩
        by_contra hlt
        have : p a ≤ p i := hpm (by omega)
        have hs' := (hI s hs).2
        rw [ha, hi] at this
        exact hst (le_antisymm hs' this)
    have hsm : Measurable[⨆ i ∈ {i : ℕ | i < a}, MeasurableSpace.comap (ξ i) inferInstance]
        (Y s) := by
      have hYs : Y s = fun ω => ∑ l ∈ Finset.range i, ξ l ω := by
        funext ω
        have := htele ω (Nat.zero_le i)
        rw [hp0, h0 ω, sub_zero, hi] at this
        rw [this]
        simp
      rw [hYs]
      refine Finset.measurable_sum _ fun l hl => ?_
      refine measurable_iff_comap_le.2 ?_
      refine le_iSup₂_of_le l (by have := Finset.mem_range.mp hl; show l < a; omega) le_rfl
    exact measurable_iff_comap_le.1 hsm
  · refine iSup₂_le fun u hu => ?_
    by_cases hut : u = t
    · have : (fun ω => Y u ω - Y t ω) = fun _ => (0 : ℝ) := by
        funext ω; rw [hut]; simp
      rw [this]
      exact (measurable_const.comap_le : MeasurableSpace.comap (fun _ : Ω => (0:ℝ)) _ ≤ _) |>.trans bot_le
    · obtain ⟨j, hj⟩ := hpS u (by simp [hu])
      have hja : a ≤ j := by
        by_contra hlt
        have : p j ≤ p a := hpm (by omega)
        rw [ha, hj] at this
        exact hut (le_antisymm this (hJ u hu))
      have hum : Measurable[⨆ i ∈ {i : ℕ | a ≤ i}, MeasurableSpace.comap (ξ i) inferInstance]
          (fun ω => Y u ω - Y t ω) := by
        have hYu : (fun ω => Y u ω - Y t ω) = fun ω => ∑ l ∈ Finset.Ico a j, ξ l ω := by
          funext ω
          have := htele ω hja
          rw [ha, hj] at this
          exact this
        rw [hYu]
        refine Finset.measurable_sum _ fun l hl => ?_
        refine measurable_iff_comap_le.2 ?_
        refine le_iSup₂_of_le l (by have := (Finset.mem_Ico.mp hl).1; show a ≤ l; omega) le_rfl
      exact measurable_iff_comap_le.1 hum

/-- The past `σ`-algebra up to time `t`, as a directed supremum over finite sets of times. -/
@[instance_reducible] def pastSub (Y : ℝ → Ω → ℝ) (t : ℝ) (I : Finset ℝ) : MeasurableSpace Ω :=
  ⨆ s ∈ I.filter (fun s => 0 ≤ s ∧ s ≤ t), MeasurableSpace.comap (Y s) inferInstance

/-- The `σ`-algebra of increments after time `t` over finite sets of times. -/
@[instance_reducible] def futSub (Y : ℝ → Ω → ℝ) (t : ℝ) (J : Finset ℝ) : MeasurableSpace Ω :=
  ⨆ u ∈ J.filter (fun u => t ≤ u), MeasurableSpace.comap (fun ω => Y u ω - Y t ω) inferInstance

/-- Past `σ`-algebra up to time `t`. -/
@[instance_reducible] def pastSigma (Y : ℝ → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω := ⨆ I : Finset ℝ, pastSub Y t I

/-- Future-increment `σ`-algebra after time `t`. -/
@[instance_reducible] def futSigma (Y : ℝ → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω := ⨆ J : Finset ℝ, futSub Y t J

omit mΩ in
theorem pastSub_mono (Y : ℝ → Ω → ℝ) (t : ℝ) : Monotone (pastSub Y t) := by
  intro I I' h
  refine iSup₂_le fun s hs => ?_
  have hs' : s ∈ I'.filter (fun s => 0 ≤ s ∧ s ≤ t) := by
    simp only [Finset.mem_filter] at hs ⊢
    exact ⟨h hs.1, hs.2⟩
  exact le_iSup₂_of_le s hs' le_rfl

omit mΩ in
theorem futSub_mono (Y : ℝ → Ω → ℝ) (t : ℝ) : Monotone (futSub Y t) := by
  intro I I' h
  refine iSup₂_le fun s hs => ?_
  have hs' : s ∈ I'.filter (fun s => t ≤ s) := by
    simp only [Finset.mem_filter] at hs ⊢
    exact ⟨h hs.1, hs.2⟩
  exact le_iSup₂_of_le s hs' le_rfl

theorem pastSub_le (Y : ℝ → Ω → ℝ) (hmeas : ∀ t, Measurable (Y t)) (t : ℝ) (I : Finset ℝ) :
    pastSub Y t I ≤ mΩ :=
  iSup₂_le fun s _ => (hmeas s).comap_le

theorem futSub_le (Y : ℝ → Ω → ℝ) (hmeas : ∀ t, Measurable (Y t)) (t : ℝ) (I : Finset ℝ) :
    futSub Y t I ≤ mΩ :=
  iSup₂_le fun s _ => ((hmeas s).sub (hmeas t)).comap_le

/-- The past up to `t` is independent of the increments after `t`. -/
theorem indep_past_future (Y : ℝ → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hmeas : ∀ t, Measurable (Y t)) (hind : HasIndepIncrements Y μ) (h0 : ∀ ω, Y 0 ω = 0)
    {t : ℝ} (ht : 0 ≤ t) : Indep (pastSigma Y t) (futSigma Y t) μ := by
  classical
  have h1 : ∀ I : Finset ℝ, Indep (futSigma Y t) (pastSub Y t I) μ := by
    intro I
    refine indep_iSup_of_directed_le (fun J => ?_) (fun J => futSub_le Y hmeas t J)
      (pastSub_le Y hmeas t I) (futSub_mono Y t).directed_le
    refine (indep_finite Y μ hmeas hind h0 ht (I.filter (fun s => 0 ≤ s ∧ s ≤ t))
      (J.filter (fun u => t ≤ u)) ?_ ?_).symm
    · intro s hs
      exact (Finset.mem_filter.mp hs).2
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
  exact indep_iSup_of_directed_le (fun I => (h1 I).symm) (fun I => pastSub_le Y hmeas t I)
    (iSup_le fun J => futSub_le Y hmeas t J) (pastSub_mono Y t).directed_le

omit mΩ in
/-- The generator `Y u - Y t` lies in the future `σ`-algebra after `t`. -/
theorem measurable_fut (Y : ℝ → Ω → ℝ) {t u : ℝ} (h : t ≤ u) :
    Measurable[futSigma Y t] (fun ω => Y u ω - Y t ω) := by
  refine measurable_iff_comap_le.2 ?_
  refine le_iSup_of_le {u} ?_
  refine le_iSup₂_of_le u (by simp [h]) le_rfl

omit mΩ in
/-- Later times give smaller future `σ`-algebras. -/
theorem futSigma_anti (Y : ℝ → Ω → ℝ) {t t' : ℝ} (h : t ≤ t') :
    futSigma Y t' ≤ futSigma Y t := by
  refine iSup_le fun J => iSup₂_le fun u hu => ?_
  have hu' : t' ≤ u := (Finset.mem_filter.mp hu).2
  have : (fun ω => Y u ω - Y t' ω) =
      fun ω => (Y u ω - Y t ω) - (Y t' ω - Y t ω) := by
    funext ω; ring
  have hm : Measurable[futSigma Y t] (fun ω => Y u ω - Y t' ω) := by
    rw [this]
    exact (measurable_fut Y (h.trans hu')).sub (measurable_fut Y h)
  exact measurable_iff_comap_le.1 hm

omit mΩ in
/-- The value `Y s` is measurable for the past `σ`-algebra at times `t ≥ s`. -/
theorem measurable_past (Y : ℝ → Ω → ℝ) {t s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    Measurable[pastSigma Y t] (Y s) := by
  refine measurable_iff_comap_le.2 ?_
  refine le_iSup_of_le {s} ?_
  refine le_iSup₂_of_le s (by simp [hs0, hst]) le_rfl

omit mΩ in
/-- `Y s`, `s > 0`, is measurable for the `σ`-algebra generated by all future increments. -/
theorem measurable_germ (Y : ℝ → Ω → ℝ)
    (hlim : ∀ ω, Tendsto (fun N : ℕ => Y (1 / ((N : ℝ) + 1)) ω) atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    Measurable[⨆ N : ℕ, futSigma Y (1 / ((N : ℝ) + 1))] (Y s) := by
  let Hinf : MeasurableSpace Ω := ⨆ N : ℕ, futSigma Y (1 / ((N : ℝ) + 1))
  let Z : ℕ → Ω → ℝ := fun N ω => Y s ω - Y (min s (1 / ((N : ℝ) + 1))) ω
  have hZm : ∀ N, Measurable[Hinf] (Z N) := by
    intro N
    by_cases h : 1 / ((N : ℝ) + 1) ≤ s
    · have : Z N = fun ω => Y s ω - Y (1 / ((N : ℝ) + 1)) ω := by
        funext ω; simp only [Z, min_eq_right h]
      rw [this]
      exact (measurable_fut Y h).mono (le_iSup (fun N : ℕ => futSigma Y (1 / ((N : ℝ) + 1))) N) le_rfl
    · have : Z N = fun _ => (0 : ℝ) := by
        funext ω; have hh := (not_le.mp h).le
        simp only [Z, min_eq_left hh, sub_self]
      rw [this]
      exact @measurable_const _ _ _ Hinf _
  have hev : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) ≤ s := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iic_mem_nhds hs)
    simpa using this
  have hlim' : Tendsto Z atTop (𝓝 (Y s)) := by
    refine tendsto_pi_nhds.2 fun ω => ?_
    have h1 : Tendsto (fun N : ℕ => Y (min s (1 / ((N : ℝ) + 1))) ω) atTop (𝓝 0) := by
      refine (hlim ω).congr' ?_
      filter_upwards [hev] with N hN using by rw [min_eq_right hN]
    have := (tendsto_const_nhds (x := Y s ω)).sub h1
    rw [sub_zero] at this
    exact this
  exact @measurable_of_tendsto_metrizable Ω ℝ Hinf _ _ _ _ Z (Y s) hZm hlim'

/-- The germ event: `Y q < 0` for some rational `q ∈ (0, 1/(N+1))`. -/
def germEvent (Y : ℝ → Ω → ℝ) (N : ℕ) : Set Ω :=
  {ω | ∃ q : ℚ, 0 < q ∧ (q : ℝ) < 1 / ((N : ℝ) + 1) ∧ Y q ω < 0}

omit mΩ in
theorem germEvent_eq (Y : ℝ → Ω → ℝ) (N : ℕ) :
    germEvent Y N = ⋃ q : ℚ, {ω | 0 < q ∧ (q : ℝ) < 1 / ((N : ℝ) + 1) ∧ Y q ω < 0} := by
  ext ω; simp [germEvent]

omit mΩ in
theorem germEvent_antitone (Y : ℝ → Ω → ℝ) : Antitone (germEvent Y) := by
  intro M N hMN ω ⟨q, hq0, hq, hY⟩
  refine ⟨q, hq0, lt_of_lt_of_le hq ?_, hY⟩
  have : (M : ℝ) ≤ N := by exact_mod_cast hMN
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

omit mΩ in
/-- Each germ event is measurable for any `σ`-algebra making `Y q`, `q > 0`, measurable. -/
theorem measurableSet_germEvent {m : MeasurableSpace Ω} (Y : ℝ → Ω → ℝ) (N : ℕ)
    (hY : ∀ q : ℚ, 0 < q → (q : ℝ) < 1 / ((N : ℝ) + 1) → Measurable[m] (Y q)) :
    MeasurableSet[m] (germEvent Y N) := by
  rw [germEvent_eq]
  refine @MeasurableSet.iUnion Ω ℚ m _ _ fun q => ?_
  by_cases hq : 0 < q ∧ (q : ℝ) < 1 / ((N : ℝ) + 1)
  · have : {ω | 0 < q ∧ (q : ℝ) < 1 / ((N : ℝ) + 1) ∧ Y q ω < 0} = {ω | Y q ω < 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => h.2.2, fun h => ⟨hq.1, hq.2, h⟩⟩
    rw [this]
    exact (hY q hq.1 hq.2) (measurableSet_Iio (a := (0 : ℝ)))
  · have : {ω | 0 < q ∧ (q : ℝ) < 1 / ((N : ℝ) + 1) ∧ Y q ω < 0} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hq ⟨h.1, h.2.1⟩
    rw [this]
    exact @MeasurableSet.empty Ω m

/-- **Germ zero-one law.** -/
theorem germ_prob_one (Y : ℝ → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hmeas : ∀ t, Measurable (Y t)) (hind : HasIndepIncrements Y μ) (h0 : ∀ ω, Y 0 ω = 0)
    (hlim : ∀ ω, Tendsto (fun N : ℕ => Y (1 / ((N : ℝ) + 1)) ω) atTop (𝓝 0))
    (c : ℝ≥0∞) (hc : 0 < c) (hδ : ∀ N : ℕ, c ≤ μ {ω | Y (1 / ((N : ℝ) + 1)) ω < 0}) (N : ℕ) :
    μ (germEvent Y N) = 1 := by
  classical
  set G : Set Ω := ⋂ N, germEvent Y N with hG
  have hAmeas : ∀ N, MeasurableSet (germEvent Y N) := fun N =>
    measurableSet_germEvent (m := mΩ) Y N (fun q _ _ => hmeas q)
  have hmem : ∀ N, c ≤ μ (germEvent Y N) := by
    intro N
    refine (hδ (N + 1)).trans (measure_mono ?_)
    intro ω hω
    refine ⟨((1 : ℚ) / ((N : ℚ) + 2)), by positivity, ?_, ?_⟩
    · push_cast
      apply one_div_lt_one_div_of_lt (by positivity)
      linarith
    · have : (((1 : ℚ) / ((N : ℚ) + 2) : ℚ) : ℝ) = 1 / (((N + 1 : ℕ) : ℝ) + 1) := by
        push_cast; ring
      rw [this]
      exact hω
  have hGc : c ≤ μ G := by
    have := tendsto_measure_iInter_atTop (μ := μ) (s := germEvent Y)
      (fun N => (hAmeas N).nullMeasurableSet) (germEvent_antitone Y) ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto' this fun N => hmem N
  -- G is independent of itself
  have hGH : MeasurableSet[⨆ N : ℕ, futSigma Y (1 / ((N : ℝ) + 1))] G := by
    refine @MeasurableSet.iInter Ω ℕ (⨆ N : ℕ, futSigma Y (1 / ((N : ℝ) + 1))) _ _ fun N => ?_
    refine measurableSet_germEvent (m := ⨆ N : ℕ, futSigma Y (1 / ((N : ℝ) + 1))) Y N fun q hq _ => ?_
    exact measurable_germ Y hlim (by exact_mod_cast hq)
  have hGpast : ∀ N : ℕ, MeasurableSet[pastSigma Y (1 / ((N : ℝ) + 1))] G := by
    intro N
    have : G = ⋂ k, germEvent Y (k + N) := (germEvent_antitone Y).iInter_nat_add N |>.symm
    rw [this]
    refine @MeasurableSet.iInter Ω ℕ (pastSigma Y (1 / ((N : ℝ) + 1))) _ _ fun k => ?_
    refine measurableSet_germEvent (m := pastSigma Y (1 / ((N : ℝ) + 1))) Y (k + N) fun q hq hq' => ?_
    refine measurable_past Y (by exact_mod_cast hq.le) ?_
    refine hq'.le.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
    linarith
  have hGle : MeasurableSet G := MeasurableSet.iInter hAmeas
  have hind1 : Indep (⨆ N : ℕ, futSigma Y (1 / ((N : ℝ) + 1))) (MeasurableSpace.generateFrom {G}) μ := by
    refine indep_iSup_of_directed_le (fun N => ?_) (fun N => iSup_le fun J => futSub_le Y hmeas _ J)
      (MeasurableSpace.generateFrom_le (by rintro _ rfl; exact hGle)) ?_
    · refine indep_of_indep_of_le_right
        (indep_past_future Y μ hmeas hind h0 (t := 1 / ((N : ℝ) + 1)) (by positivity)).symm ?_
      exact MeasurableSpace.generateFrom_le (by rintro _ rfl; exact hGpast N)
    · refine Monotone.directed_le fun N M hNM => futSigma_anti Y ?_
      have : (N : ℝ) ≤ M := by exact_mod_cast hNM
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hself : IndepSet G G μ :=
    indep_of_indep_of_le_left hind1 (MeasurableSpace.generateFrom_le (by rintro _ rfl; exact hGH))
  have hG1 : μ G = 1 := by
    rcases measure_eq_zero_or_one_of_indepSet_self hself with h | h
    · exact absurd (hGc.trans_eq h) (not_le.mpr hc)
    · exact h
  refine le_antisymm prob_le_one ?_
  rw [← hG1]
  exact measure_mono (Set.iInter_subset _ N)

end

end

end DirectedUST.Infrastructure.LevyRegular
