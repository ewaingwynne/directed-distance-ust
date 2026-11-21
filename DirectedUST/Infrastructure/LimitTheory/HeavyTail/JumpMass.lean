module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.JumpClosed
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Basic

/-!
# Prelimit mass of large negative jumps (packet F6d, item 2b)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F6d; AUTO-14).

* `halfPath_leftLim_ici`: the left limit of the half-line rescaled partial-sum path;
* `halfPath_not_jumpBounded_subset`: if some jump before time `T` of `halfPath ζ k ω` is below
  `-ε`, then some increment `ζ i ω`, `i < ⌈(k+1) T⌉₊`, is `≤ -ε (k+1)^{2/3}`;
* `measure_halfPath_jump_tendsto_zero`: with an exponential lower tail the prelimit mass of the
  complement of the closed jump set tends to `0`.
-/

open Filter Set Topology MeasureTheory ProbabilityTheory
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- The set of local paths all of whose jumps before time `T` are `≥ -ε`. -/
def jumpLowerBoundSet (ε T : ℝ) : Set CadlagLocal :=
  {x : CadlagLocal | ∀ t : Set.Ici (0 : ℝ), (t : ℝ) < T → -ε ≤ x.1 t - Function.leftLim x.1 t}

theorem isClosed_jumpLowerBoundSet (ε T : ℝ) : IsClosed (jumpLowerBoundSet ε T) :=
  isClosed_jumpLowerBound ε T

/-- Left limits of the half-line rescaled partial-sum path at positive times. -/
theorem halfPath_leftLim_ici {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) (t : Set.Ici (0 : ℝ))
    (ht : 0 < (t : ℝ)) :
    Function.leftLim (halfPath ζ k ω).1 t =
      (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) *
        partialSumZ ζ ω (⌈((k + 1 : ℕ) : ℝ) * (t : ℝ)⌉ - 1) := by
  have hne : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨⟨0, le_rfl⟩, ht⟩
  apply leftLim_eq_of_tendsto
  have h := floorStep_left_limit (partialSumZ ζ ω) ((((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)))
    ((k + 1 : ℕ) : ℝ) (by positivity) (t : ℝ)
  have hcoe : Tendsto (fun s : Set.Ici (0 : ℝ) => (s : ℝ)) (𝓝[<] t) (𝓝[<] (t : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_subtype_val.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
    exact eventually_nhdsWithin_of_forall fun s hs => hs
  exact h.comp hcoe

/-- A large negative jump of the rescaled path forces a large negative summand. -/
theorem halfPath_not_jumpBounded_subset {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) (T : ℝ) :
    {ω | halfPath ζ k ω ∉ jumpLowerBoundSet ε T} ⊆
      ⋃ i ∈ Finset.range ⌈((k + 1 : ℕ) : ℝ) * T⌉₊,
        {ω | ζ i ω ≤ -(ε * (((k + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ))} := by
  intro ω hω
  simp only [mem_setOf_eq, jumpLowerBoundSet, not_forall, not_le] at hω
  obtain ⟨t, htT, hlt⟩ := hω
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  have hKpos : 0 < K := by positivity
  by_cases ht0 : (t : ℝ) = 0
  · exfalso
    rw [leftLim_zero_eq _ t ht0, sub_self] at hlt
    linarith
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht0)
  rw [halfPath_leftLim_ici ζ k ω t htpos] at hlt
  change K ^ (-(2 / 3 : ℝ)) * partialSumZ ζ ω ⌊K * (t : ℝ)⌋ -
    K ^ (-(2 / 3 : ℝ)) * partialSumZ ζ ω (⌈K * (t : ℝ)⌉ - 1) < -ε at hlt
  have hfc := Int.ceil_le_floor_add_one (K * (t : ℝ))
  have hfc' := Int.floor_le_ceil (K * (t : ℝ))
  by_cases heq : ⌈K * (t : ℝ)⌉ - 1 = ⌊K * (t : ℝ)⌋
  · rw [heq, sub_self] at hlt; linarith
  have hj : ⌊K * (t : ℝ)⌋ = ⌈K * (t : ℝ)⌉ := by omega
  set j : ℤ := ⌈K * (t : ℝ)⌉ with hjdef
  have hjpos : 1 ≤ j := by
    have : 0 < K * (t : ℝ) := mul_pos hKpos htpos
    have := Int.ceil_pos.mpr this
    omega
  rw [hj] at hlt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
  have hS1 : partialSumZ ζ ω j = ∑ i ∈ Finset.range (n + 1), ζ i ω := by
    unfold partialSumZ
    rw [if_pos (by omega)]
    congr 2
    omega
  have hS2 : partialSumZ ζ ω (j - 1) = ∑ i ∈ Finset.range n, ζ i ω := by
    unfold partialSumZ
    by_cases hn0 : n = 0
    · subst hn0
      rw [if_neg (by omega)]; simp
    · rw [if_pos (by omega)]
      congr 2
      omega
  rw [hS1, hS2, Finset.sum_range_succ, mul_add] at hlt
  have hz : K ^ (-(2 / 3 : ℝ)) * ζ n ω < -ε := by linarith
  have hp : 0 < K ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hKpos _
  have hinv : K ^ (-(2 / 3 : ℝ)) = (K ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hKpos.le _
  rw [hinv] at hz
  have hz2 : ζ n ω < -(ε * K ^ (2 / 3 : ℝ)) := by
    have := mul_lt_mul_of_pos_left hz hp
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at this
    linarith
  have hnlt : n < ⌈K * T⌉₊ := by
    apply Nat.lt_ceil.mpr
    have h1 : (j : ℝ) < K * (t : ℝ) + 1 := Int.ceil_lt_add_one _
    have h2 : (j : ℝ) = n + 1 := by rw [hn]; push_cast; ring
    have h3 : K * (t : ℝ) < K * T := mul_lt_mul_of_pos_left htT hKpos
    linarith
  simp only [mem_iUnion, Finset.mem_range, mem_setOf_eq]
  exact ⟨n, hnlt, hz2.le⟩

/-- `K e^{-a K^{2/3}} → 0` along `K = k + 1`. -/
theorem tendsto_nat_mul_exp_neg_rpow (a : ℝ) (ha : 0 < a) :
    Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * Real.exp (-(a * ((k + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))))
      atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2 : ℝ) a ha
  have hK : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hK
  refine (h1.comp hu).congr fun k => ?_
  have hKpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  simp only [Function.comp]
  rw [← Real.rpow_mul hKpos]
  norm_num

/-- **F6d (b)**: the prelimit mass of the complement of the closed jump set tends to `0` for an
exponential lower tail. -/
theorem measure_halfPath_jump_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | ζ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    Tendsto (fun k : ℕ => P {ω | halfPath ζ k ω ∉ jumpLowerBoundSet ε T}) atTop (𝓝 0) := by
  obtain ⟨C, c₁, hC, hc₁, h⟩ := hlow
  set b : ℕ → ℝ := fun k => (max T 0 + 1) * C * (((k + 1 : ℕ) : ℝ) *
    Real.exp (-((c₁ * ε) * ((k + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))) with hb
  have hbt : Tendsto b atTop (𝓝 0) := by
    have := (tendsto_nat_mul_exp_neg_rpow (c₁ * ε) (by positivity)).const_mul
      ((max T 0 + 1) * C)
    simpa [hb, mul_assoc] using this
  have hmain : ∀ k : ℕ, P.real {ω | halfPath ζ k ω ∉ jumpLowerBoundSet ε T} ≤ b k := by
    intro k
    set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
    have hKge : (1 : ℝ) ≤ K := by rw [hK]; exact_mod_cast Nat.succ_pos k
    have hx0 : 0 ≤ ε * K ^ (2 / 3 : ℝ) := by positivity
    have hsub := halfPath_not_jumpBounded_subset ζ k hε T
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ i : ℕ, P.real {ω | ζ i ω ≤ -(ε * K ^ (2 / 3 : ℝ))} ≤
        C * Real.exp (-(c₁ * (ε * K ^ (2 / 3 : ℝ)))) := by
      intro i
      have e : P.real {ω | ζ i ω ≤ -(ε * K ^ (2 / 3 : ℝ))} =
          P.real {ω | ζ 0 ω ≤ -(ε * K ^ (2 / 3 : ℝ))} := by
        simp only [measureReal_def]
        congr 1
        exact (hd i).measure_mem_eq (measurableSet_Iic (a := -(ε * K ^ (2 / 3 : ℝ))))
      rw [e]; exact h _ hx0
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hterm i)).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have hcl : (⌈K * T⌉₊ : ℝ) ≤ (max T 0 + 1) * K := by
      have h1 := Nat.ceil_lt_add_one (a := K * max T 0) (by positivity)
      have h2 : (⌈K * T⌉₊ : ℝ) ≤ ⌈K * max T 0⌉₊ := by
        exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      nlinarith
    have hE : 0 ≤ C * Real.exp (-(c₁ * (ε * K ^ (2 / 3 : ℝ)))) := by positivity
    calc (⌈K * T⌉₊ : ℝ) * (C * Real.exp (-(c₁ * (ε * K ^ (2 / 3 : ℝ)))))
        ≤ ((max T 0 + 1) * K) * (C * Real.exp (-(c₁ * (ε * K ^ (2 / 3 : ℝ))))) :=
          mul_le_mul_of_nonneg_right hcl hE
      _ = b k := by
          simp only [hb, hK]
          rw [show c₁ * ε * ((k + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = c₁ * (ε * ((k + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) by ring]
          ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_ofReal hbt |>.congr' (Eventually.of_forall fun _ => rfl) |>.trans_eq
      (by simp)) (fun _ => bot_le) (fun k => ?_)
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hmain k)

end

end

end DirectedUST.Infrastructure.HeavyTail
