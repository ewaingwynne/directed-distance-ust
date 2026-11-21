module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.HalfLinePair
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LocalZero
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LevyFields
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.ImproperIntegral
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.HalfPathFdd
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.JumpMass

/-!
# The limit law of the half-line pair: Lévy fields and upward jumps (packets F6a, F6d)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F6a, F6d and the pair theorem; AUTO-14).

* `stablePartitionChar_of_local`: the partition formula for `ν` on `CadlagLocal` transfers to
  `StablePartitionChar (tailKappa c) μ` for the law `μ` on `CadlagLocalZero` with
  `μ.map Subtype.val = ν` (F6a);
* `ae_upwardJumps_of_tendsto`: a weak limit of half paths whose negative jumps have an
  exponential lower tail has almost surely no negative jump (F6d);
* `LevyFieldsNoMean`: the fields of `IsStrictStableUpwardLevyLaw (3/2)` except `meanZero`, with
  `LevyFieldsNoMean.toLaw` adding `meanZero` (packet F6c);
* `halfLine_fclt_pair_levy`: the assembly for the half-line pair.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics Set Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- F6a: from the partition formula for `ν` on `CadlagLocal`, the law `μ` on `CadlagLocalZero`
with `μ.map Subtype.val = ν` satisfies `StablePartitionChar`. -/
theorem stablePartitionChar_of_local (κ : ℂ) (μ : Measure CadlagLocalZero)
    (ν : Measure CadlagLocal) (hmap : μ.map Subtype.val = ν)
    (hpart : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
      ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
          u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ)) ∂ν =
        ∏ j : Fin n, Complex.exp
          (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * psiKappa κ (u j)))) :
    StablePartitionChar κ μ := by
  intro n t ht0 hmono u
  have hmeas : Measurable (fun y : CadlagLocal => Complex.exp (Complex.I * ((∑ j : Fin n,
      u j * (evalLocal (t j.succ) y - evalLocal (t j.castSucc) y) : ℝ) : ℂ))) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (Finset.measurable_sum _ fun j _ => measurable_const.mul
        ((measurable_evalLocal _).sub (measurable_evalLocal _)))))
  rw [← hpart n t ht0 hmono u, ← hmap,
    integral_map measurable_subtype_coe.aemeasurable hmeas.aestronglyMeasurable]
  rfl

/-- **F6d**: a weak limit of the half paths has almost surely no negative jump. -/
theorem ae_upwardJumps_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | ζ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    (ν : ProbabilityMeasure CadlagLocal)
    (hconv : TendstoInDistribution (fun (k : ℕ) (ω : Ω) => halfPath ζ k ω) atTop
      (id : CadlagLocal → CadlagLocal) (fun _ => P) (ν : Measure CadlagLocal)) :
    ∀ᵐ x ∂(ν : Measure CadlagLocal), ∀ t : Set.Ici (0 : ℝ),
      Function.leftLim x.1 t ≤ x.1 t := by
  have hT := hconv.tendsto
  have hid' : (⟨(ν : Measure CadlagLocal).map id, inferInstance⟩ :
      ProbabilityMeasure CadlagLocal) = ν := Subtype.ext Measure.map_id
  rw [hid'] at hT
  have key : ∀ (a b : ℕ), ∀ᵐ x ∂(ν : Measure CadlagLocal),
      x ∈ jumpLowerBoundSet (1 / ((a : ℝ) + 1)) b := by
    intro a b
    have hε : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
    have hG : IsOpen (jumpLowerBoundSet (1 / ((a : ℝ) + 1)) b)ᶜ :=
      (isClosed_jumpLowerBoundSet _ _).isOpen_compl
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT hG
    have h2 : ∀ k, ((P.map (halfPath ζ k) : Measure CadlagLocal)) (jumpLowerBoundSet
        (1 / ((a : ℝ) + 1)) b)ᶜ =
        P {ω | halfPath ζ k ω ∉ jumpLowerBoundSet (1 / ((a : ℝ) + 1)) b} := fun k => by
      rw [Measure.map_apply_of_aemeasurable (hconv.forall_aemeasurable k) hG.measurableSet]
      rfl
    have h3 := measure_halfPath_jump_tendsto_zero P ζ hd hlow hε (b : ℝ)
    simp only [ProbabilityMeasure.coe_mk, h2] at h1
    rw [h3.liminf_eq] at h1
    have hS : jumpLowerBoundSet (1 / ((a : ℝ) + 1)) b ∈ ae (ν : Measure CadlagLocal) :=
      mem_ae_iff.mpr (le_antisymm h1 bot_le)
    exact hS
  have hall := ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => key a b
  filter_upwards [hall] with x hx t
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  obtain ⟨b, hb⟩ := exists_nat_gt (t : ℝ)
  have := hx a b t hb
  linarith

/-- The fields of `DirectedUST.IsStrictStableUpwardLevyLaw (3 / 2)` except `meanZero`
(packet F6c proves `meanZero` separately). -/
structure LevyFieldsNoMean (μ : Measure CadlagLocalZero) : Prop where
  isProb : IsProbabilityMeasure μ
  indepIncr : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t →
    iIndepFun (fun (j : Fin n) (x : CadlagLocalZero) =>
      DirectedUST.evalAt (t j.succ) x - DirectedUST.evalAt (t j.castSucc) x) μ
  stationaryIncr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h →
    μ.map (fun x => DirectedUST.evalAt (s + h) x - DirectedUST.evalAt s x) =
      μ.map (DirectedUST.evalAt h)
  strictlyStable : ∀ t : ℝ, 0 < t →
    μ.map (DirectedUST.evalAt t) =
      μ.map (fun x => t ^ (1 / (3 / 2 : ℝ)) * DirectedUST.evalAt 1 x)
  nondegenerate : μ {x | DirectedUST.evalAt 1 x ≠ 0} ≠ 0
  upwardJumps : ∀ᵐ x ∂μ, ∀ t : Set.Ici (0 : ℝ), Function.leftLim x.1.1 t ≤ x.1.1 t

/-- Adding `meanZero` to `LevyFieldsNoMean` gives the frozen predicate. -/
theorem LevyFieldsNoMean.toLaw {μ : Measure CadlagLocalZero} (h : LevyFieldsNoMean μ)
    (hmean : Integrable (DirectedUST.evalAt 1) μ ∧ ∫ x, DirectedUST.evalAt 1 x ∂μ = 0) :
    DirectedUST.IsStrictStableUpwardLevyLaw (3 / 2) μ :=
  ⟨h.isProb, h.indepIncr, h.stationaryIncr, h.strictlyStable, h.nondegenerate, hmean,
    h.upwardJumps⟩

section Pair

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- **Pair theorem with Lévy fields** (F6a + F6d + assembly).  Under the hypotheses of
`halfLine_local_pair_of_tails`, both half-line paths converge in distribution on the
zero-at-zero carrier to one law `μ`, and `μ` has every field of
`IsStrictStableUpwardLevyLaw (3/2)` except `meanZero`. -/
theorem halfLine_fclt_pair_levy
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
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₁) => halfPathZero ζ₁ k ω) atTop
        (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P₁) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₂) => halfPathZero ζ₂ k ω) atTop
        (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P₂) (μ : Measure CadlagLocalZero) ∧
      LevyFieldsNoMean (μ : Measure CadlagLocalZero) := by
  obtain ⟨ν, h₁, h₂, h0, -, hpart⟩ := halfLine_local_pair_of_tails P₁ P₂ ζ₁ ζ₂ c hc hm₁ hi₁ hd₁
    hint₁ hmean₁ hup₁ hlow₁ hm₂ hi₂ hd₂ hint₂ hmean₂ hup₂ hlow₂
  obtain ⟨μ, hmap, hμ₁⟩ := tendstoInDistribution_zero_of_local P₁ (halfPathZero ζ₁) ν h0 h₁
  obtain ⟨μ', hmap', hμ₂⟩ := tendstoInDistribution_zero_of_local P₂ (halfPathZero ζ₂) ν h0 h₂
  have hemb : MeasurableEmbedding (Subtype.val : CadlagLocalZero → CadlagLocal) :=
    MeasurableEmbedding.subtype_coe isClosed_cadlagLocal_zero.measurableSet
  have hμμ' : μ' = μ := by
    apply Subtype.ext
    calc (μ' : Measure CadlagLocalZero)
        = Measure.comap Subtype.val (Measure.map Subtype.val (μ' : Measure CadlagLocalZero)) :=
          (hemb.comap_map _).symm
      _ = Measure.comap Subtype.val (Measure.map Subtype.val (μ : Measure CadlagLocalZero)) := by
          rw [hmap', hmap]
      _ = μ := hemb.comap_map _
  subst hμμ'
  refine ⟨μ', hμ₁, hμ₂, ?_⟩
  have hchar : StablePartitionChar (tailKappa c) (μ' : Measure CadlagLocalZero) :=
    stablePartitionChar_of_local (tailKappa c) _ (ν : Measure CadlagLocal) hmap hpart
  obtain ⟨hind, hstat, hstab, hnd⟩ :=
    levy_of_stablePartitionChar (tailKappa c) (μ' : Measure CadlagLocalZero)
      (tailKappa_im_pos c hc) hchar
  refine ⟨inferInstance, hind, hstat, hstab, hnd, ?_⟩
  have hae := ae_upwardJumps_of_tendsto P₁ ζ₁ hd₁ hlow₁ ν h₁
  rw [← hmap] at hae
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hae

end Pair

end

end

end DirectedUST.Infrastructure.HeavyTail
