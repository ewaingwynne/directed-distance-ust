module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.MeanZero
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Decomposition
public import DirectedDistances.Probability.ProductLawConvergence

/-!
# Independent halves and gluing (packet F7b)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.3; AUTO-14).

* `tendstoInDistribution_glue`: independent half-line paths converging to `μ` and `ν` glue to a
  whole-line path converging to the glue of `μ ⊗ ν`;
* `indepFun_halfPathZero_halves`: the half paths of `ξ(· + 1)` and `-ξ(-(· + 1))` are
  independent when `ξ` is an independent family;
* hypotheses of both halves from those of the two-sided theorem.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics Set Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

section Glue

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **F7b.**  Independent halves converge jointly; the glue map is continuous. -/
theorem tendstoInDistribution_glue (P : Measure Ω) [IsProbabilityMeasure P]
    (p q : ℕ → Ω → CadlagLocalZero) (μ ν : ProbabilityMeasure CadlagLocalZero)
    (hp : TendstoInDistribution p atTop (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P)
      (μ : Measure CadlagLocalZero))
    (hq : TendstoInDistribution q atTop (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P)
      (ν : Measure CadlagLocalZero))
    (hind : ∀ k, IndepFun (p k) (q k) P) :
    TendstoInDistribution (fun k ω => wholeLineGlueZero (p k ω, q k ω)) atTop wholeLineGlueZero
      (fun _ => P) ((μ : Measure CadlagLocalZero).prod (ν : Measure CadlagLocalZero)) := by
  have hpq : ∀ k, AEMeasurable (fun ω => (p k ω, q k ω)) P := fun k =>
    (hp.forall_aemeasurable k).prodMk (hq.forall_aemeasurable k)
  refine ⟨fun k => measurable_wholeLineGlueZero.comp_aemeasurable (hpq k),
    measurable_wholeLineGlueZero.aemeasurable, ?_⟩
  have hp' := hp.tendsto
  have hq' := hq.tendsto
  have hidμ : (⟨(μ : Measure CadlagLocalZero).map id, inferInstance⟩ :
      ProbabilityMeasure CadlagLocalZero) = μ := Subtype.ext Measure.map_id
  have hidν : (⟨(ν : Measure CadlagLocalZero).map id, inferInstance⟩ :
      ProbabilityMeasure CadlagLocalZero) = ν := Subtype.ext Measure.map_id
  rw [hidμ] at hp'
  rw [hidν] at hq'
  have h := tendsto_probabilityProduct_map_wholeLineGlueZero hp' hq'
  have hlim : (probabilityProduct μ ν).map wholeLineGlueZero =
      ⟨((μ : Measure CadlagLocalZero).prod (ν : Measure CadlagLocalZero)).map wholeLineGlueZero,
        inferInstance⟩ :=
    Subtype.ext (ProbabilityMeasure.toMeasure_map _)
  rw [hlim] at h
  refine h.congr fun k => ?_
  apply Subtype.ext
  refine (ProbabilityMeasure.toMeasure_map _).trans ?_
  change Measure.map wholeLineGlueZero
    ((P.map (p k)).prod (P.map (q k))) = Measure.map (fun ω => wholeLineGlueZero (p k ω, q k ω)) P
  rw [← (indepFun_iff_map_prod_eq_prod_map_map (hp.forall_aemeasurable k)
    (hq.forall_aemeasurable k)).mp (hind k)]
  exact AEMeasurable.map_map_of_aemeasurable measurable_wholeLineGlueZero.aemeasurable (hpq k)

end Glue

section Halves

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A half-line path is a measurable function of the underlying sequence. -/
theorem measurable_halfPathZero_seq (k : ℕ) :
    Measurable (halfPathZero (fun (j : ℕ) (x : ℕ → ℝ) => x j) k) :=
  (measurable_halfPath (fun (j : ℕ) (x : ℕ → ℝ) => x j) (fun j => measurable_pi_apply j) k).subtype_mk

/-- The positive and the (reflected, shifted) negative half-line paths of an independent family
are independent. -/
theorem indepFun_halfPathZero_halves (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℤ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ P) (k : ℕ) :
    IndepFun (halfPathZero (fun (j : ℕ) ω => ξ ((j : ℤ) + 1) ω) k)
      (halfPathZero (fun (j : ℕ) ω => -ξ (-((j : ℤ) + 1)) ω) k) P := by
  set A : Ω → (ℕ → ℝ) := fun ω j => ξ ((j : ℤ) + 1) ω with hA
  set B : Ω → (ℕ → ℝ) := fun ω j => -ξ (-((j : ℤ) + 1)) ω with hB
  have hspaces : iIndep (fun i : ℤ => MeasurableSpace.comap (ξ i) inferInstance) P :=
    (iIndepFun_iff_iIndep _ _ _).mp hind
  have hle : ∀ i, MeasurableSpace.comap (ξ i) inferInstance ≤ ‹MeasurableSpace Ω› := fun i =>
    (hm i).comap_le
  have hdisj : Disjoint {i : ℤ | 1 ≤ i} {i : ℤ | i ≤ -1} := by
    rw [Set.disjoint_left]; intro i h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; omega
  have h := indep_iSup_of_disjoint hle hspaces hdisj
  set mS : MeasurableSpace Ω :=
    ⨆ i ∈ {i : ℤ | 1 ≤ i}, MeasurableSpace.comap (ξ i) inferInstance with hmS
  set mT : MeasurableSpace Ω :=
    ⨆ i ∈ {i : ℤ | i ≤ -1}, MeasurableSpace.comap (ξ i) inferInstance with hmT
  have hAm : Measurable[mS] A := by
    refine @measurable_pi_iff Ω ℕ (fun _ => ℝ) mS _ A |>.mpr fun j => ?_
    refine measurable_iff_comap_le.mpr ?_
    exact le_iSup₂_of_le ((j : ℤ) + 1) (by simp only [Set.mem_ofPred_eq]; omega) le_rfl
  have hBm : Measurable[mT] B := by
    refine @measurable_pi_iff Ω ℕ (fun _ => ℝ) mT _ B |>.mpr fun j => ?_
    have h1 : Measurable[mT] (fun ω => ξ (-((j : ℤ) + 1)) ω) := by
      refine measurable_iff_comap_le.mpr ?_
      exact le_iSup₂_of_le (-((j : ℤ) + 1)) (by simp only [Set.mem_ofPred_eq]; omega) le_rfl
    exact h1.neg
  have hAB : IndepFun A B P := by
    have h1 : Indep (MeasurableSpace.comap A inferInstance) mT P :=
      indep_of_indep_of_le_left h (hAm.comap_le)
    exact indep_of_indep_of_le_right h1 (hBm.comap_le)
  have hmA : Measurable (halfPathZero (fun (j : ℕ) (x : ℕ → ℝ) => x j) k) :=
    measurable_halfPathZero_seq k
  exact hAB.comp hmA hmA

end Halves

end

end

end DirectedUST.Infrastructure.HeavyTail
