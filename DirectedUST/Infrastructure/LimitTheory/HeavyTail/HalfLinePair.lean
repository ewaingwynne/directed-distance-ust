module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.HalfPathPartition
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LocalContinuity
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.WindowLimit

/-!
# The pair theorem on the local carrier (packet F5, item 3)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F5 and the pair theorem; AUTO-14).

* `halfLine_local_pair`, `halfLine_local_pair_of_tails`: two i.i.d. sequences with the same
  constant `c` have half-line paths converging to one law `ν` on `CadlagLocal`; `ν` vanishes at
  `0`, has no fixed discontinuity, and has the partition characteristic function with exponent
  `ψ_κ`, `κ = tailKappa c`, at all monotone times (the form `StablePartitionChar` consumes after
  transfer to `CadlagLocalZero`, see `tendstoInDistribution_zero_of_local`).
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics Set Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- Increments of the limit: `n = 1` instance of the partition formula. -/
theorem increments_of_partition (c : ℝ) (ν : Measure CadlagLocal)
    (hpart : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
      ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
          u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ)) ∂ν =
        ∏ j : Fin n, Complex.exp
          (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * psiKappa (tailKappa c) (u j))))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (u : ℝ) :
    ∫ x, Complex.exp (Complex.I * ((u * (x.1 ⟨b, ha.trans hab⟩ - x.1 ⟨a, ha⟩) : ℝ) : ℂ)) ∂ν =
      Complex.exp (-(((b - a : ℝ) : ℂ) * psiKappa (tailKappa c) u)) := by
  have := hpart 1 ![a, b] (by simpa using ha) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all) ![u]
  simpa [evalLocal_of_nonneg ha, evalLocal_of_nonneg (ha.trans hab)] using this

section Pair

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- **F5, pair form** (`hexp`/tightness form).  Two i.i.d. sequences with the same constant `c`
have half-line paths converging to **one** law `ν` on `CadlagLocal`; `ν` vanishes at `0`, has no
fixed discontinuity, and has the partition characteristic function
`∏ j, exp (-(t (j+1) - t j) ψ_κ(u j))`, `κ = tailKappa c`, at all monotone times `t`. -/
theorem halfLine_local_pair
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ζ₁ : ℕ → Ω₁ → ℝ) (ζ₂ : ℕ → Ω₂ → ℝ) (c : ℝ)
    (hm₁ : ∀ j, Measurable (ζ₁ j)) (hi₁ : iIndepFun ζ₁ P₁)
    (hd₁ : ∀ j, IdentDistrib (ζ₁ j) (ζ₁ 0) P₁ P₁)
    (hexp₁ : (fun t : ℝ => charFun (P₁.map (ζ₁ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    (hm₂ : ∀ j, Measurable (ζ₂ j)) (hi₂ : iIndepFun ζ₂ P₂)
    (hd₂ : ∀ j, IdentDistrib (ζ₂ j) (ζ₂ 0) P₂ P₂)
    (hexp₂ : (fun t : ℝ => charFun (P₂.map (ζ₂ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    (htight₁ : ∀ {T : ℝ} (hT : 0 < T), IsTightMeasureSet (Set.range fun n : ℕ =>
      P₁.map (scaledPartialSumWindow ζ₁ (3 / 2) n hT)))
    (htight₂ : ∀ {T : ℝ} (hT : 0 < T), IsTightMeasureSet (Set.range fun n : ℕ =>
      P₂.map (scaledPartialSumWindow ζ₂ (3 / 2) n hT))) :
    ∃ ν : ProbabilityMeasure CadlagLocal,
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₁) => halfPath ζ₁ k ω) atTop
        (id : CadlagLocal → CadlagLocal) (fun _ => P₁) (ν : Measure CadlagLocal) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₂) => halfPath ζ₂ k ω) atTop
        (id : CadlagLocal → CadlagLocal) (fun _ => P₂) (ν : Measure CadlagLocal) ∧
      (ν : Measure CadlagLocal) {x | x.1 ⟨0, le_rfl⟩ = 0} = 1 ∧
      (∀ t : Set.Ici (0 : ℝ), ∀ᵐ x ∂(ν : Measure CadlagLocal), ContinuousAt x.1 t) ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
        ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
            u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ))
            ∂(ν : Measure CadlagLocal) =
          ∏ j : Fin n, Complex.exp
            (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * psiKappa (tailKappa c) (u j))) := by
  have hT : ∀ N : ℕ, (N : ℝ) + 1 < (N : ℝ) + 2 := fun N => by linarith
  have hpair := fun N : ℕ => halfWindow_tendsto_pair P₁ P₂ ζ₁ ζ₂ c hm₁ hi₁ hd₁ hexp₁ hm₂ hi₂ hd₂
    hexp₂ (T := (N : ℝ) + 2) (pos_of_cutoff_lt (hT N)) (htight₁ _) (htight₂ _)
  choose νW hW₁ hW₂ hW0 hWc hWp using hpair
  let L : (N : ℕ) → ProbabilityMeasure (LocalCutoffTuple N) :=
    fun N => (νW N).map (cutoffFactor N (hT N))
  have hL₁ : ∀ N, TendstoInDistribution
      (fun (k : ℕ) (ω : Ω₁) => finiteCutoffWindows N (halfPath ζ₁ k ω)) atTop
      (id : LocalCutoffTuple N → LocalCutoffTuple N) (fun _ => P₁) (L N : Measure _) :=
    fun N => tendstoInDistribution_cutoff_halfPath P₁ ζ₁ hm₁ N (hT N) (νW N) (hW₁ N) (hWc N)
  have hL₂ : ∀ N, TendstoInDistribution
      (fun (k : ℕ) (ω : Ω₂) => finiteCutoffWindows N (halfPath ζ₂ k ω)) atTop
      (id : LocalCutoffTuple N → LocalCutoffTuple N) (fun _ => P₂) (L N : Measure _) :=
    fun N => tendstoInDistribution_cutoff_halfPath P₂ ζ₂ hm₂ N (hT N) (νW N) (hW₂ N) (hWc N)
  obtain ⟨ν, hν, hconv₁⟩ := halfLine_local_fclt P₁ ζ₁ hm₁ L hL₁
  have hconv₂ := tendstoInDistribution_halfPath_of_marginals P₂ ζ₂ hm₂ L hL₂ ν hν
  have hpart : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
      ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
          u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ))
          ∂(ν : Measure CadlagLocal) =
        ∏ j : Fin n, Complex.exp
          (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * psiKappa (tailKappa c) (u j))) := by
    intro n t h0 ht u
    obtain ⟨N, hN⟩ := exists_nat_ge (t (Fin.last n))
    exact partition_of_window (hT N) c ν (νW N) (hν N) (hWp N) n t h0 ht hN u
  refine ⟨ν, hconv₁, hconv₂, ?_, ?_, hpart⟩
  · -- vanishing at `0`
    have hs0 : ∀ i : Fin 1, 0 ≤ (fun _ => (0 : ℝ)) i := fun _ => le_rfl
    have hsN : ∀ i : Fin 1, (fun _ => (0 : ℝ)) i ≤ ((0 : ℕ) : ℝ) := fun _ => by simp
    have hmap := map_eval_eq_of_marginal (hT 0) ν (νW 0) (hν 0) _ hs0 hsN
    have hA : MeasurableSet {v : Fin 1 → ℝ | v 0 = 0} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have hV : Measurable (fun x : CadlagLocal => fun i : Fin 1 => x.1 ⟨(0 : ℝ), le_rfl⟩) :=
      measurable_pi_iff.mpr fun i => measurable_cadlagLocal_eval _
    have hW : Measurable (fun ξ : J1WindowD ((0 : ℕ) + 2) (pos_of_cutoff_lt (hT 0)) =>
        fun i : Fin 1 => ξ.path.1 ⟨(0 : ℝ), le_rfl, by norm_num⟩) :=
      measurable_pi_iff.mpr fun i => measurable_j1WindowD_eval _ _
    have hset : MeasurableSet {ξ : J1WindowD ((0 : ℕ) + 2) (pos_of_cutoff_lt (hT 0)) |
        ξ.path.1 ⟨(0 : ℝ), le_rfl, by norm_num⟩ = 0} :=
      measurableSet_eq_fun (measurable_j1WindowD_eval _ _) measurable_const
    have h1 : (ν : Measure CadlagLocal) {x | x.1 ⟨0, le_rfl⟩ = 0} =
        (νW 0 : Measure (J1WindowD ((0 : ℕ) + 2) (pos_of_cutoff_lt (hT 0))))
          {ξ | ξ.path.1 ⟨(0 : ℝ), le_rfl, by norm_num⟩ = 0} := by
      have e1 := Measure.map_apply hV hA (μ := (ν : Measure CadlagLocal))
      have e2 := Measure.map_apply hW hA
        (μ := (νW 0 : Measure (J1WindowD ((0 : ℕ) + 2) (pos_of_cutoff_lt (hT 0)))))
      rw [hmap] at e1
      exact e1.symm.trans e2
    rw [h1]
    exact (prob_compl_eq_zero_iff hset).mp (by
      have := hW0 0
      rw [ae_iff] at this
      exact this)
  · intro t
    exact ae_continuousAt_of_increments (ν : Measure CadlagLocal) (psiKappa (tailKappa c))
      (increments_of_partition c ν hpart) t

/-- **F5, pair form from the tail hypotheses** (`c x^{-3/2}` upper tail, exponential lower tail,
mean zero, i.i.d.): `hexp` and tightness at every window length are derived from
`charFun_expansion_of_tails` and `halfWindow_tight`. -/
theorem halfLine_local_pair_of_tails
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ζ₁ : ℕ → Ω₁ → ℝ) (ζ₂ : ℕ → Ω₂ → ℝ) (c : ℝ) (hc : 0 < c)
    (hm₁ : ∀ j, Measurable (ζ₁ j)) (hi₁ : iIndepFun ζ₁ P₁)
    (hd₁ : ∀ j, IdentDistrib (ζ₁ j) (ζ₁ 0) P₁ P₁)
    (hint₁ : Integrable (ζ₁ 0) P₁) (hmean₁ : ∫ ω, ζ₁ 0 ω ∂P₁ = 0)
    (hup₁ : (fun x : ℝ => P₁.real {ω | x ≤ ζ₁ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow₁ : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P₁.real {ω | ζ₁ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    (hm₂ : ∀ j, Measurable (ζ₂ j)) (hi₂ : iIndepFun ζ₂ P₂)
    (hd₂ : ∀ j, IdentDistrib (ζ₂ j) (ζ₂ 0) P₂ P₂)
    (hint₂ : Integrable (ζ₂ 0) P₂) (hmean₂ : ∫ ω, ζ₂ 0 ω ∂P₂ = 0)
    (hup₂ : (fun x : ℝ => P₂.real {ω | x ≤ ζ₂ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow₂ : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P₂.real {ω | ζ₂ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    ∃ ν : ProbabilityMeasure CadlagLocal,
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₁) => halfPath ζ₁ k ω) atTop
        (id : CadlagLocal → CadlagLocal) (fun _ => P₁) (ν : Measure CadlagLocal) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₂) => halfPath ζ₂ k ω) atTop
        (id : CadlagLocal → CadlagLocal) (fun _ => P₂) (ν : Measure CadlagLocal) ∧
      (ν : Measure CadlagLocal) {x | x.1 ⟨0, le_rfl⟩ = 0} = 1 ∧
      (∀ t : Set.Ici (0 : ℝ), ∀ᵐ x ∂(ν : Measure CadlagLocal), ContinuousAt x.1 t) ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
        ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
            u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ))
            ∂(ν : Measure CadlagLocal) =
          ∏ j : Fin n, Complex.exp
            (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * psiKappa (tailKappa c) (u j))) :=
  halfLine_local_pair P₁ P₂ ζ₁ ζ₂ c hm₁ hi₁ hd₁
    (charFun_expansion_of_tails P₁ (ζ₁ 0) (hm₁ 0) hint₁ hmean₁ c hc hup₁ hlow₁)
    hm₂ hi₂ hd₂
    (charFun_expansion_of_tails P₂ (ζ₂ 0) (hm₂ 0) hint₂ hmean₂ c hc hup₂ hlow₂)
    (fun hT => halfWindow_tight P₁ ζ₁ c hm₁ hi₁ hd₁ hint₁ hmean₁ hup₁ hlow₁ hT)
    (fun hT => halfWindow_tight P₂ ζ₂ c hm₂ hi₂ hd₂ hint₂ hmean₂ hup₂ hlow₂ hT)

end Pair

end

end

end DirectedUST.Infrastructure.HeavyTail
