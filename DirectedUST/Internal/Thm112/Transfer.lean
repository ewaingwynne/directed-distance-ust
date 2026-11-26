module

public import DirectedUST.Internal.Thm112.Countable
public import DirectedUST.Frozen.Probability.IsCouplingSeq
public import DirectedUST.Frozen.Brownian.IsTwoSidedPlanarBM
public import DirectedUST.Frozen.Brownian.IsBrownianRealOn
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.BrownianMotion.Basic
public import DirectedUST.Infrastructure.Brownian.Planar

/-!
# Law transfer for countable-time events (packet T5)

The one-window bounds of Theorem 1.12 are proved on the coupling spaces of Proposition 7.2, whose
Brownian motions are only `IsBrownianRealOn m` for the horizon `m`, and are used on the unrelated
space of an arbitrary two-sided planar Brownian motion.  The bridge is the law of the pair of
countable-time paths `(restrictT m L, restrictT m R) : TPath m × TPath m`, which is determined by
`BMPairOn m` (`map_pair_eq`) by uniqueness of a measure with given finite-dimensional marginals
(`IsProjectiveLimit.unique`); `measure_pair_eq` then compares probabilities of measurable events of
the pair, with no measurability assumption on the underlying (non-measurable) events of the paths.

* `FwdPair L R P`: forward halves of a two-sided planar Brownian motion (two independent
  `IsBrownianReal` processes on `ℝ≥0`); `fwdPair_of_twoSided`, `FwdPair.on`, `FwdPair.shift`.
* `BMPairOn m L R P`: exactly the fields of `IsCouplingSeq` at index `m`.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm112

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u u'

/-- Two independent Brownian motions on `ℝ≥0` (the forward halves of a two-sided planar BM). -/
structure FwdPair {Ω : Type u} [MeasurableSpace Ω] (L R : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  prob : IsProbabilityMeasure P
  hL : IsBrownianReal L P
  hR : IsBrownianReal R P
  hLR : IndepFun (fun ω t => L t ω) (fun ω t => R t ω) P

/-- Two independent Brownian motions on `[0, m]`: exactly the fields of `IsCouplingSeq` at index
`m`. -/
structure BMPairOn {Ω : Type u} [MeasurableSpace Ω] (m : ℕ) (L R : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop where
  prob : IsProbabilityMeasure P
  hL : IsBrownianRealOn (m : ℝ≥0) L P
  hR : IsBrownianRealOn (m : ℝ≥0) R P
  hLR : IndepFun (fun ω (t : Set.Icc (0 : ℝ≥0) (m : ℝ≥0)) => L t ω)
    (fun ω (t : Set.Icc (0 : ℝ≥0) (m : ℝ≥0)) => R t ω) P

/-- The coupling sequence of Proposition 7.2 gives `BMPairOn` at every index. -/
theorem IsCouplingSeq.bmPairOn {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {Z : ∀ n, Ω n → Fin n → Step} {S : ∀ n, Ω n → Fin n → Bool × Bool}
    {L R : ∀ n, ℝ≥0 → Ω n → ℝ} (h : IsCouplingSeq P Z S L R) (m : ℕ) :
    BMPairOn m (L m) (R m) (P m) :=
  ⟨h.prob m, h.hL m, h.hR m, h.hLR m⟩

/-! ### From a two-sided planar Brownian motion -/

theorem fwdPair_of_twoSided {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {L R : ℝ → Ω → ℝ} (h : IsTwoSidedPlanarBM L R P) :
    FwdPair (fun (t : ℝ≥0) ω => L t ω) (fun (t : ℝ≥0) ω => R t ω) P where
  prob := inferInstance
  hL := by simpa using h.brownian true true
  hR := by simpa using h.brownian false true
  hLR := by
    simpa using h.indep.indepFun (i := (true, true)) (j := (false, true)) (by decide)

theorem FwdPair.on {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {L R : ℝ≥0 → Ω → ℝ}
    (h : FwdPair L R P) (m : ℕ) : BMPairOn m L R P where
  prob := h.prob
  hL := ⟨fun I _ => h.hL.hasLaw I, by
    filter_upwards [h.hL.cont] with ω hω using hω.continuousOn⟩
  hR := ⟨fun I _ => h.hR.hasLaw I, by
    filter_upwards [h.hR.cont] with ω hω using hω.continuousOn⟩
  hLR := by
    have hψ : Measurable (fun (y : ℝ≥0 → ℝ) (t : Set.Icc (0 : ℝ≥0) (m : ℝ≥0)) => y t) :=
      Measurable.of_eval fun t => measurable_pi_apply (t : ℝ≥0)
    exact h.hLR.comp hψ hψ

theorem FwdPair.shift {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {L R : ℝ≥0 → Ω → ℝ}
    (h : FwdPair L R P) (t₀ : ℝ≥0) :
    FwdPair (fun t ω => L (t₀ + t) ω - L t₀ ω) (fun t ω => R (t₀ + t) ω - R t₀ ω) P where
  prob := h.prob
  hL := h.hL.shift t₀
  hR := h.hR.shift t₀
  hLR := by
    have hφ : Measurable (fun (y : ℝ≥0 → ℝ) (t : ℝ≥0) => y (t₀ + t) - y t₀) :=
      Measurable.of_eval fun t => by
        have h1 := measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) (t₀ + t)
        have h2 := measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) t₀
        exact h1.sub h2
    exact h.hLR.comp hφ hφ

/-! ### The law of the countable-time path -/

/-- The index `q ↦ q.toNNReal` of a rational time. -/
def TIdx.toNN {m : ℕ} (q : TIdx m) : ℝ≥0 := ((q.1 : ℚ) : ℝ).toNNReal

theorem TIdx.toNN_le {m : ℕ} (q : TIdx m) : q.toNN ≤ (m : ℝ≥0) := by
  have : ((q.1 : ℚ) : ℝ) ≤ m := by exact_mod_cast q.2.2
  rw [TIdx.toNN, Real.toNNReal_le_iff_le_coe]; simpa using this

theorem TIdx.toNN_coe {m : ℕ} (q : TIdx m) : (q.toNN : ℝ) = (q.1 : ℝ) := by
  have : (0 : ℝ) ≤ ((q.1 : ℚ) : ℝ) := by exact_mod_cast q.2.1
  simp [TIdx.toNN, this]

theorem aemeasurable_restrictT {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianRealOn (m : ℝ≥0) B P) :
    AEMeasurable (fun ω => restrictT m (B · ω)) P := by
  refine aemeasurable_pi_iff.2 fun q => ?_
  have h1 := (h.hasLaw {q.toNN} (by simpa using q.toNN_le)).aemeasurable
  exact (measurable_pi_apply (⟨q.toNN, by simp⟩ : ({q.toNN} : Finset ℝ≥0))).comp_aemeasurable h1

/-- The image of a finite set of rational times in `ℝ≥0`. -/
def TIdx.img {m : ℕ} (J : Finset (TIdx m)) : Finset ℝ≥0 := J.image TIdx.toNN

/-- Reindexing a family over `J.img` to a family over `J`. -/
def TIdx.reindex {m : ℕ} (J : Finset (TIdx m)) (x : ↥(TIdx.img J) → ℝ) (j : J) : ℝ :=
  x ⟨(j : TIdx m).toNN, Finset.mem_image_of_mem _ j.2⟩

theorem TIdx.measurable_reindex {m : ℕ} (J : Finset (TIdx m)) : Measurable (TIdx.reindex J) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The finite-dimensional marginal of the countable-time path only depends on `m`. -/
theorem map_restrict_restrictT {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianRealOn (m : ℝ≥0) B P) (J : Finset (TIdx m)) :
    ((P.map fun ω => restrictT m (B · ω)).map J.restrict) =
      (BrownianReal.projectiveFamily (TIdx.img J)).map (TIdx.reindex J) := by
  have hF := aemeasurable_restrictT h
  have hlaw := h.hasLaw (TIdx.img J) (by
    intro t ht
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 ht
    exact q.toNN_le)
  have hJ : Measurable (J.restrict : TPath m → (J → ℝ)) := Finset.measurable_restrict J
  rw [hJ.aemeasurable.map_map_of_aemeasurable hF]
  have hcomp : (J.restrict ∘ fun ω => restrictT m (B · ω)) =
      TIdx.reindex J ∘ (fun ω => (TIdx.img J).restrict (B · ω)) := rfl
  rw [hcomp, ← (TIdx.measurable_reindex J).aemeasurable.map_map_of_aemeasurable
    hlaw.aemeasurable, hlaw.map_eq]

/-- **The law of one countable-time path** is determined by the horizon `m`. -/
theorem map_path_eq {Ω : Type u} {Ω' : Type u'} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {m : ℕ} {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : IsBrownianRealOn (m : ℝ≥0) B P) (h' : IsBrownianRealOn (m : ℝ≥0) B' P') :
    P.map (fun ω => restrictT m (B · ω)) = P'.map (fun ω => restrictT m (B' · ω)) := by
  refine IsProjectiveLimit.unique (P := fun J : Finset (TIdx m) =>
    (P.map fun ω => restrictT m (B · ω)).map J.restrict) (fun J => rfl) ?_
  intro J
  change _ = (P.map fun ω => restrictT m (B · ω)).map J.restrict
  rw [map_restrict_restrictT h', map_restrict_restrictT h]

/-! ### Non-vacuity -/

/-- `FwdPair` is satisfiable (the forward halves of the planar Brownian motion). -/
theorem exists_fwdPair :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (L R : ℝ≥0 → Ω → ℝ), FwdPair L R P := by
  obtain ⟨Ω, _, P, _, L, R, h⟩ := Infrastructure.Brownian.exists_twoSidedPlanarBM
  exact ⟨Ω, _, P, _, _, fwdPair_of_twoSided h⟩

/-- `BMPairOn` is satisfiable at every horizon. -/
theorem exists_bmPairOn (m : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (L R : ℝ≥0 → Ω → ℝ), BMPairOn m L R P := by
  obtain ⟨Ω, _, P, L, R, h⟩ := exists_fwdPair
  exact ⟨Ω, _, P, L, R, h.on m⟩

/-! ### The law of the pair -/

theorem BMPairOn.aemeasurable_pair {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {L R : ℝ≥0 → Ω → ℝ} (h : BMPairOn m L R P) :
    AEMeasurable (fun ω => (restrictT m (L · ω), restrictT m (R · ω))) P :=
  (aemeasurable_restrictT h.hL).prodMk (aemeasurable_restrictT h.hR)

theorem BMPairOn.indepFun_restrictT {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {L R : ℝ≥0 → Ω → ℝ} (h : BMPairOn m L R P) :
    IndepFun (fun ω => restrictT m (L · ω)) (fun ω => restrictT m (R · ω)) P := by
  have hg : Measurable (fun (y : Set.Icc (0 : ℝ≥0) (m : ℝ≥0) → ℝ) (q : TIdx m) =>
      y ⟨q.toNN, bot_le, q.toNN_le⟩) :=
    Measurable.of_eval fun q => measurable_pi_apply _
  exact h.hLR.comp hg hg

/-- **Law transfer**: the law of the pair of countable-time paths `(restrictT m L, restrictT m R)`
is the same for every `BMPairOn m`, on arbitrary (possibly distinct, arbitrary-universe) spaces. -/
theorem map_pair_eq {Ω : Type u} {Ω' : Type u'} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {m : ℕ} {L R : ℝ≥0 → Ω → ℝ} {L' R' : ℝ≥0 → Ω' → ℝ}
    (h : BMPairOn m L R P) (h' : BMPairOn m L' R' P') :
    P.map (fun ω => (restrictT m (L · ω), restrictT m (R · ω))) =
      P'.map (fun ω => (restrictT m (L' · ω), restrictT m (R' · ω))) := by
  have := h.prob
  have := h'.prob
  rw [(indepFun_iff_map_prod_eq_prod_map_map (aemeasurable_restrictT h.hL)
      (aemeasurable_restrictT h.hR)).1 h.indepFun_restrictT,
    (indepFun_iff_map_prod_eq_prod_map_map (aemeasurable_restrictT h'.hL)
      (aemeasurable_restrictT h'.hR)).1 h'.indepFun_restrictT,
    map_path_eq h.hL h'.hL, map_path_eq h.hR h'.hR]

/-- Probabilities of measurable events of the pair of countable-time paths agree; the events of
`ω` are not required to be measurable (outer measure). -/
theorem measure_pair_eq {Ω : Type u} {Ω' : Type u'} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {m : ℕ} {L R : ℝ≥0 → Ω → ℝ} {L' R' : ℝ≥0 → Ω' → ℝ}
    (h : BMPairOn m L R P) (h' : BMPairOn m L' R' P') {A : Set (TPath m × TPath m)}
    (hA : MeasurableSet A) :
    P {ω | (restrictT m (L · ω), restrictT m (R · ω)) ∈ A} =
      P' {ω | (restrictT m (L' · ω), restrictT m (R' · ω)) ∈ A} := by
  have e1 := Measure.map_apply_of_aemeasurable h.aemeasurable_pair hA
  have e2 := Measure.map_apply_of_aemeasurable h'.aemeasurable_pair hA
  rw [map_pair_eq h h'] at e1
  exact e1.symm.trans e2

end DirectedUST.Internal.Thm112

end
