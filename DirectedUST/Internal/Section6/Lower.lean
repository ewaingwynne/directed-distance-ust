module

public import DirectedUST.Internal.Section6.TailIncr
public import DirectedUST.Frozen.Anchors.Thm_1_6
public import DirectedUST.Infrastructure.LimitTheory.LevyRegularStable
public import DirectedUST.Infrastructure.LimitTheory.LevyRegularJ1

/-!
# The lower bound for the walk `S_j = -X(-j)` (packet S6-I2)
-/

open MeasureTheory ProbabilityTheory Filter DirectedUST DirectedDistances.Probability
open scoped ENNReal Topology

namespace DirectedUST.Internal

@[expose] public section

noncomputable section

open DirectedUST.Infrastructure.LevyRegular

/-- The open set of whole-line paths that dip below `-ε` somewhere in `(-1, 0)`. -/
def lowerOpen (ε : ℝ) : Set WholeLineCadlag :=
  {f | ∃ t : ℝ, -1 < t ∧ t < 0 ∧ f.1 t < -ε}

theorem isOpen_lowerOpen (ε : ℝ) : IsOpen (lowerOpen ε) := isOpen_exists_lt ε

theorem glue_negative_eval (p : CadlagLocalZero × CadlagLocalZero) {t : ℝ} (ht : t < 0) :
    (wholeLineGlueZero p).1 t = p.2.1.1.leftLim ⟨-t, neg_nonneg.mpr ht.le⟩ :=
  wholeLineGlue_negative p.1.1 p.2.1 p.1.2 p.2.2 ht

theorem limit_lower {μ : Measure CadlagLocalZero}
    (h : IsStrictStableUpwardLevyLaw (3 / 2) μ) (ε : ℝ) :
    μ {y | ∃ q : ℚ, 0 < q ∧ (q : ℝ) < 1 ∧ evalAt q y < -ε} ≤
      ((μ.prod μ).map wholeLineGlueZero) (lowerOpen ε) := by
  have := h.isProb
  rw [Measure.map_apply measurable_wholeLineGlueZero (isOpen_lowerOpen ε).measurableSet]
  have h1 : (μ.prod μ) (Set.univ ×ˢ {y | ∃ q : ℚ, 0 < q ∧ (q : ℝ) < 1 ∧ evalAt q y < -ε}) =
      μ {y | ∃ q : ℚ, 0 < q ∧ (q : ℝ) < 1 ∧ evalAt q y < -ε} := by
    rw [Measure.prod_prod]; simp
  rw [← h1]
  refine measure_mono_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h.upwardJumps] with p hp hmem
  obtain ⟨q, hq0, hq1, hqv⟩ := hmem.2
  refine ⟨-(q : ℝ), by linarith, by linarith [show (0 : ℝ) < q from by exact_mod_cast hq0], ?_⟩
  rw [glue_negative_eval p (by linarith [show (0 : ℝ) < q from by exact_mod_cast hq0])]
  have hq : (0 : ℝ) ≤ q := by exact_mod_cast hq0.le
  have := hp ⟨(q : ℝ), hq⟩
  have hev : evalAt (q : ℝ) p.2 = p.2.1.1 ⟨(q : ℝ), hq⟩ := by
    simp [evalAt, max_eq_left hq]
  rw [hev] at hqv
  have hneg : (⟨-(-(q : ℝ)), neg_nonneg.mpr (by linarith [show (0 : ℝ) < q from by exact_mod_cast hq0])⟩ : Set.Ici (0 : ℝ)) = ⟨(q : ℝ), hq⟩ :=
    Subtype.ext (by simp)
  rw [hneg]
  linarith

/-- The levels `ε` with `μ[∃ q ∈ (0,1) ∩ ℚ, x(q) < -ε]` arbitrarily close to `1`. -/
theorem limit_eps {μ : Measure CadlagLocalZero}
    (h : IsStrictStableUpwardLevyLaw (3 / 2) μ) {r : ℝ≥0∞} (hr : r < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      r < μ {y | ∃ q : ℚ, 0 < q ∧ (q : ℝ) < 1 ∧ evalAt q y < -ε} := by
  have := h.isProb
  let B : ℕ → Set CadlagLocalZero := fun N =>
    {y | ∃ q : ℚ, 0 < q ∧ (q : ℝ) < 1 ∧ evalAt q y < -(1 / ((N : ℝ) + 1))}
  have hmono : Monotone B := by
    intro M N hMN y ⟨q, hq0, hq1, hv⟩
    refine ⟨q, hq0, hq1, lt_of_lt_of_le hv ?_⟩
    have : (M : ℝ) ≤ N := by exact_mod_cast hMN
    have : 1 / ((N : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hBm : ∀ N, MeasurableSet (B N) := by
    intro N
    have : B N = ⋃ q : ℚ, {y | 0 < q ∧ (q : ℝ) < 1 ∧ evalAt q y < -(1 / ((N : ℝ) + 1))} := by
      ext y; simp [B]
    rw [this]
    refine MeasurableSet.iUnion fun q => ?_
    by_cases hq : 0 < q ∧ (q : ℝ) < 1
    · have : {y : CadlagLocalZero | 0 < q ∧ (q : ℝ) < 1 ∧ evalAt q y < -(1 / ((N : ℝ) + 1))} =
          {y | evalAt q y < -(1 / ((N : ℝ) + 1))} := by
        ext y
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => h.2.2, fun h => ⟨hq.1, hq.2, h⟩⟩
      rw [this]
      exact (Infrastructure.HeavyTail.measurable_evalAt q) measurableSet_Iio
    · have : {y : CadlagLocalZero | 0 < q ∧ (q : ℝ) < 1 ∧ evalAt q y < -(1 / ((N : ℝ) + 1))} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hq ⟨h.1, h.2.1⟩
      rw [this]
      exact MeasurableSet.empty
  have hU : (⋃ N, B N) = {y | ∃ q : ℚ, 0 < q ∧ (q : ℝ) < 1 ∧ evalAt q y < 0} := by
    ext y
    simp only [Set.mem_iUnion, B, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨N, q, hq0, hq1, hv⟩
      exact ⟨q, hq0, hq1, lt_trans hv (by simp; positivity)⟩
    · rintro ⟨q, hq0, hq1, hv⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (neg_pos.2 hv)
      exact ⟨N, q, hq0, hq1, by linarith⟩
  have h1 : μ (⋃ N, B N) = 1 := by
    rw [hU]
    exact levy_exists_neg_rational h one_pos
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [h1] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds hr)).exists
  exact ⟨1 / ((N : ℝ) + 1), by positivity, hN⟩

/-- Deterministic step: a scaled path value below `-ε` at some `t ∈ (-1,0)` gives a lattice time
`-j`, `j ≤ k + 1`, with `-X(-j) ≥ ε (k+1)^{2/3}`. -/
theorem scaling_dip {X : ℤ → ℤ} {k : ℕ} {ε : ℝ}
    (h : scalingPath X k ∈ lowerOpen ε) :
    ∃ j : ℕ, j ≤ k + 1 ∧ ε * (((k + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) ≤ -((X (-(j : ℤ)) : ℤ) : ℝ) := by
  obtain ⟨t, ht1, ht0, hlt⟩ := h
  set m : ℝ := ((k + 1 : ℕ) : ℝ) with hm
  have hmpos : 0 < m := by positivity
  have hm1 : (1 : ℝ) ≤ m := by rw [hm]; exact_mod_cast Nat.succ_pos k
  have hfl1 : -(k + 1 : ℤ) ≤ ⌊m * t⌋ := by
    rw [Int.le_floor]
    push_cast
    rw [hm]
    push_cast
    nlinarith
  have hfl2 : ⌊m * t⌋ ≤ -1 := by
    rw [← Int.lt_add_one_iff]
    rw [Int.floor_lt]
    push_cast
    nlinarith
  refine ⟨(-⌊m * t⌋).toNat, by omega, ?_⟩
  have hj : (-((-⌊m * t⌋).toNat : ℤ)) = ⌊m * t⌋ := by omega
  rw [hj]
  have hv : m ^ (-(2 / 3 : ℝ)) * ((X ⌊m * t⌋ : ℤ) : ℝ) < -ε := hlt
  rw [Real.rpow_neg hmpos.le] at hv
  have hp : 0 < m ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hmpos _
  have := (inv_mul_lt_iff₀ hp).1 hv
  have h23 : (2 : ℝ) / 3 = 2 / 3 := rfl
  linarith

/-- **Lower bound.** With `X = busemannFn`, the walk `S_j = -X(-j)` reaches `ε m^{2/3}` within
`m` steps with probability at least `1 - η`, for `m` large. -/
theorem sec6_walk_lower_bound :
    ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      walkLaw.real {ω | ∀ j : ℕ, j ≤ m →
        -((busemannFn ω (-(j : ℤ)) : ℤ) : ℝ) < ε * (m : ℝ) ^ ((2 : ℝ) / 3)} ≤ η := by
  intro η hη
  by_cases hη1 : 1 ≤ η
  · exact ⟨1, one_pos, 0, fun m _ => (measureReal_le_one).trans hη1⟩
  rw [not_le] at hη1
  obtain ⟨μ, hμ, hT⟩ := DirectedUST.thm_1_6 busemannFn measurable_busemannFn sec6_ae_isBusemann
  have hr : ENNReal.ofReal (1 - η) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  obtain ⟨ε, hε, hεμ⟩ := limit_eps hμ hr
  have h1 := (hεμ.trans_le (limit_lower hμ ε))
  have h2 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT.tendsto (isOpen_lowerOpen ε)
  have h3 : ENNReal.ofReal (1 - η) < Filter.liminf (fun k : ℕ =>
      ((⟨walkLaw.map (fun ω => scalingPath (busemannFn ω) k), inferInstance⟩ :
        ProbabilityMeasure WholeLineCadlag) : Measure WholeLineCadlag) (lowerOpen ε)) atTop :=
    lt_of_lt_of_le h1 h2
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf h3)
  refine ⟨ε, hε, k₀ + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : k₀ ≤ k := by omega
  have hpre := hk₀ k hk
  have hmeasU := (isOpen_lowerOpen ε).measurableSet
  have hAE := hT.forall_aemeasurable k
  have hmap : (walkLaw.map (fun ω => scalingPath (busemannFn ω) k)) (lowerOpen ε) =
      walkLaw ((fun ω => scalingPath (busemannFn ω) k) ⁻¹' lowerOpen ε) :=
    Measure.map_apply_of_aemeasurable hAE hmeasU
  have hpre' : ENNReal.ofReal (1 - η) <
      walkLaw ((fun ω => scalingPath (busemannFn ω) k) ⁻¹' lowerOpen ε) := by
    rw [← hmap]; exact hpre
  set A : Set (ℕ → Step) := {ω | ∀ j : ℕ, j ≤ k + 1 →
        -((busemannFn ω (-(j : ℤ)) : ℤ) : ℝ) < ε * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)} with hA
  set P : Set (ℕ → Step) := (fun ω => scalingPath (busemannFn ω) k) ⁻¹' lowerOpen ε with hP
  have hdisj : Disjoint A P := by
    rw [Set.disjoint_left]
    intro ω hωA hωP
    obtain ⟨j, hj, hjv⟩ := scaling_dip hωP
    have := hωA j hj
    linarith
  have hPnull : NullMeasurableSet P walkLaw := hAE.nullMeasurableSet_preimage hmeasU
  have hunion : walkLaw (A ∪ P) = walkLaw A + walkLaw P :=
    measure_union₀ hPnull hdisj.aedisjoint
  have hsum : walkLaw A + walkLaw P ≤ 1 := by
    rw [← hunion]; exact prob_le_one
  have hsumr : (walkLaw A).toReal + (walkLaw P).toReal ≤ 1 := by
    have := ENNReal.toReal_mono (by simp) hsum
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  have hb : 1 - η < (walkLaw P).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).1 hpre'
  show (walkLaw A).toReal ≤ η
  linarith

end

end

end DirectedUST.Internal
