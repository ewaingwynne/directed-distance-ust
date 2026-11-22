module

public import DirectedUST.Internal.Section4.CondExpLaw
public import DirectedUST.Internal.Section4.ShiftLeft
public import DirectedUST.Internal.Section4.Tail
public import DirectedUST.Internal.Section4.TailAnti
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
public import DirectedDistances.Probability.BackwardIndependenceAssembly

/-!
# Conditional factorization `hfac` and block-pattern independence (packet S4F)

Stage increments `stageInc` (finite maps), the blocks `blockL`, `blockR`, the two conditional
hypotheses `IncrEqStageInc` (design `incr_eq_stageInc`) and `StageCondIndep` (design
`stage_condIndep`, the Lemma 2.19 consequence), and, conditional on them,
`hfac_of_stageCondIndep` and `block_pattern_indep_of_stageCondIndep`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk
open scoped ENNReal Topology

namespace DirectedUST.Internal

/-! ### Finite stage increments -/

/-- first time `n ≤ |w|` with `L(n) = -i` (junk value `0` if none) -/
def lHit (w : List Step) (i : ℕ) : ℕ :=
  ((List.range (w.length + 1)).filter fun n =>
    decide (((walkPos (w.take n)).getLastD (0, 0)).1 = -(i : ℤ))).headD 0

/-- first time `n ≤ |w|` with `R(n) = -j` (junk value `0` if none) -/
def rHit (w : List Step) (j : ℕ) : ℕ :=
  ((List.range (w.length + 1)).filter fun n =>
    decide (((walkPos (w.take n)).getLastD (0, 0)).2 = -(j : ℤ))).headD 0

/-- the vertex `x_k` of the finite map of `w` -/
def xStage (w : List Step) (k : ℤ) : ℕ :=
  if k ≤ 0 then (MullinTriangulation.ofWalk (w.take (lHit w k.natAbs))).u
  else (MullinTriangulation.ofWalk (w.take (rHit w k.natAbs))).u

/-- `SDP(a, u)` in the finite map of `w` (junk value `0`) -/
def dStage (w : List Step) (a : ℕ) : ℕ :=
  (MullinVertex.dist w a (MullinTriangulation.ofWalk w).u).getD 0

/-- stage increments `D_j(w) = d(x_j,u) - d(x_{j-1},u)` -/
def stageInc (w : List Step) (j : ℤ) : ℤ :=
  (dStage w (xStage w j) : ℤ) - dStage w (xStage w (j - 1))

/-- the left block of stage increments `(D_{-i})_{i<s}` -/
def stageBlockL (s : ℕ) (w : List Step) : Fin s → ℤ := fun i => stageInc w (-(i : ℤ))

/-- the right block of stage increments `(D_{i+1})_{i<s}` -/
def stageBlockR (s : ℕ) (w : List Step) : Fin s → ℤ := fun i => stageInc w ((i : ℤ) + 1)

/-- the left block of increments of the Busemann function `(D_{-i})_{i<s}` -/
def blockL (s : ℕ) (ω : ℕ → Step) : Fin s → ℤ := fun i => incr (busemannFn ω) (-(i : ℤ))

/-- the right block of increments of the Busemann function `(D_{i+1})_{i<s}` -/
def blockR (s : ℕ) (ω : ℕ → Step) : Fin s → ℤ := fun i => incr (busemannFn ω) ((i : ℤ) + 1)

theorem measurable_blockL (s : ℕ) : Measurable (blockL s) := by
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun ω : ℕ → Step => busemannFn ω (-(i : ℤ)) :=
    (measurable_pi_apply _).comp measurable_busemannFn
  have h2 : Measurable fun ω : ℕ → Step => busemannFn ω (-(i : ℤ) - 1) :=
    (measurable_pi_apply _).comp measurable_busemannFn
  exact h1.sub h2

theorem measurable_blockR (s : ℕ) : Measurable (blockR s) := by
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun ω : ℕ → Step => busemannFn ω ((i : ℤ) + 1) :=
    (measurable_pi_apply _).comp measurable_busemannFn
  have h2 : Measurable fun ω : ℕ → Step => busemannFn ω ((i : ℤ) + 1 - 1) :=
    (measurable_pi_apply _).comp measurable_busemannFn
  exact h1.sub h2

/-! ### The two conditional hypotheses -/

/-- **Stage reduction of the infinite increments** (design `incr_eq_stageInc`): almost surely,
for every `m` and `-ℓ_m < j ≤ r_m`, the increment `D_j` of the canonical Busemann function is the
stage increment of the stage prefix `Z|[0,T_{k_{m+1}}]`.  Proved later in STG from
`busemannFn_eq_stage` and `sdp_stage_eq` at the critical stage; used here as a hypothesis of the
conditional helpers `hfac_of_stageCondIndep`, `block_pattern_indep_of_stageCondIndep`. -/
def IncrEqStageInc : Prop :=
  ∀ᵐ ω ∂walkLaw, ∀ m : ℕ, ∀ j : ℤ, -(ellStage m ω : ℤ) < j → j ≤ (rStage m ω : ℤ) →
    incr (busemannFn ω) j = stageInc (stagePref (m + 1) ω) j

/-- **The stage conditional independence** (the Lemma 2.19 consequence, design `stage_condIndep`):
for every `ℓ, r`, every distance `d` and every block length `s ≤ min ℓ r`, the left and right blocks of
stage increments are conditionally independent under the Boltzmann law `boltzmannLaw ℓ r` given
`SDP(u_0, u) = d` (the conditioning event is `fdist w = d`; by Lemma 2.14/2.19 it is `|P| = d`).
Non-vacuity: its instance is the sealed-to-be `lemma_2_19` plus cut locality (`cut_locality`),
proved later in STG; it is a statement about the real Boltzmann law (not an abstract package), and
the degenerate case `s = 0` is `stageCondIndep_zero`. -/
def StageCondIndep : Prop :=
  ∀ (ℓ r d s : ℕ), s ≤ ℓ → s ≤ r → ∀ (u v : Fin s → ℤ),
    (boltzmannLaw ℓ r)[|{w | fdist w = d}] ({w | stageBlockL s w = u} ∩ {w | stageBlockR s w = v}) =
      (boltzmannLaw ℓ r)[|{w | fdist w = d}] {w | stageBlockL s w = u} *
        (boltzmannLaw ℓ r)[|{w | fdist w = d}] {w | stageBlockR s w = v}


/-- Sanity check of the package `StageCondIndep` in the degenerate case `s = 0` (both blocks are
empty, so the statement is `c = c * c` for `c ∈ {0, 1}`); the genuine instances `s ≥ 1` come from
`lemma_2_19` in STG. -/
theorem stageCondIndep_zero (ℓ r d : ℕ) (u v : Fin 0 → ℤ) :
    (boltzmannLaw ℓ r)[|{w | fdist w = d}] ({w | stageBlockL 0 w = u} ∩ {w | stageBlockR 0 w = v}) =
      (boltzmannLaw ℓ r)[|{w | fdist w = d}] {w | stageBlockL 0 w = u} *
        (boltzmannLaw ℓ r)[|{w | fdist w = d}] {w | stageBlockR 0 w = v} := by
  have hU : {w | stageBlockL 0 w = u} = Set.univ :=
    Set.eq_univ_of_forall fun w => Subsingleton.elim _ _
  have hV : {w | stageBlockR 0 w = v} = Set.univ :=
    Set.eq_univ_of_forall fun w => Subsingleton.elim _ _
  rw [hU, hV, Set.inter_univ]
  obtain ⟨hC0, hCt⟩ := boltzC_pos_lt ℓ r
  have hle : (boltzmannLaw ℓ r) {w | fdist w = d} ≤ 1 := by
    rw [boltzmannLaw_apply]
    calc (boltzC ℓ r)⁻¹ * boltzMass ℓ r {w | fdist w = d} ≤ (boltzC ℓ r)⁻¹ * boltzC ℓ r :=
          by gcongr; exact boltzMass_le_boltzC ℓ r _
      _ = 1 := ENNReal.inv_mul_cancel hC0.ne' hCt.ne
  rw [cond_apply (measurableSet_listStep _), Set.inter_univ]
  by_cases h0 : (boltzmannLaw ℓ r) {w | fdist w = d} = 0
  · simp [h0]
  · have h1 : ((boltzmannLaw ℓ r) {w | fdist w = d})⁻¹ * (boltzmannLaw ℓ r) {w | fdist w = d} = 1 :=
      ENNReal.inv_mul_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
    simp [h1]

/-! ### Conditional factorization `hfac` -/

theorem integrable_indicator_one {S : Set (ℕ → Step)} (hS : MeasurableSet S) :
    Integrable (S.indicator (1 : (ℕ → Step) → ℝ)) walkLaw :=
  (integrable_const (1 : ℝ)).indicator hS

theorem integrable_stage_indicator (M : ℕ) (S : Set (List Step)) :
    Integrable (fun ω => S.indicator (fun _ => (1 : ℝ)) (stagePref M ω)) walkLaw := by
  have hm : Measurable fun ω => S.indicator (fun _ => (1 : ℝ)) (stagePref M ω) :=
    (Measurable.of_discrete (f := S.indicator (fun _ => (1 : ℝ)))).comp (measurable_stagePref M)
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  by_cases h : stagePref M ω ∈ S <;> simp [Set.indicator, h]

/-- transport of a conditional expectation across an event of the conditioning σ-algebra -/
theorem indicator_condExp_congr {E : Set (ℕ → Step)} {m : ℕ}
    (hE : MeasurableSet[Fsig m] E) {ψ ψ' g : (ℕ → Step) → ℝ} (hψ : Integrable ψ walkLaw)
    (hψ' : Integrable ψ' walkLaw) (h : ∀ᵐ ω ∂walkLaw, ω ∈ E → ψ ω = ψ' ω)
    (hg : walkLaw[ψ' | Fsig m] =ᵐ[walkLaw] g) :
    E.indicator (walkLaw[ψ | Fsig m]) =ᵐ[walkLaw] E.indicator g := by
  have e1 := condExp_indicator (m := Fsig m) hψ hE
  have e2 := condExp_indicator (m := Fsig m) hψ' hE
  have e3 : E.indicator ψ =ᵐ[walkLaw] E.indicator ψ' := by
    filter_upwards [h] with ω hω
    by_cases hE' : ω ∈ E
    · simp [Set.indicator, hE', hω hE']
    · simp [Set.indicator, hE']
  have e4 := condExp_congr_ae (m := Fsig m) e3
  filter_upwards [e1, e2, e4, hg] with ω h1 h2 h4 h5
  calc E.indicator (walkLaw[ψ | Fsig m]) ω = (walkLaw[E.indicator ψ | Fsig m]) ω := h1.symm
    _ = (walkLaw[E.indicator ψ' | Fsig m]) ω := h4
    _ = E.indicator (walkLaw[ψ' | Fsig m]) ω := h2
    _ = E.indicator g ω := by
      by_cases hE' : ω ∈ E
      · simp [Set.indicator, hE', h5]
      · simp [Set.indicator, hE']

theorem mul_indicator_one_eq {α : Type*} (E : Set α) (f : α → ℝ) :
    f * E.indicator (1 : α → ℝ) = E.indicator f := by
  funext x; by_cases h : x ∈ E <;> simp [Set.indicator, h]

theorem indicator_mul_eq {α : Type*} (E : Set α) (f g : α → ℝ) :
    E.indicator (f * g) = E.indicator f * E.indicator g := by
  funext x; by_cases h : x ∈ E <;> simp [Set.indicator, h]

theorem hfac_of_stageCondIndep (hI : IncrEqStageInc) (hC : StageCondIndep) (s : ℕ)
    (u v : Fin s → ℤ) (m : ℕ) :
    walkLaw[({ω | blockL s ω = u}.indicator (1 : (ℕ → Step) → ℝ)) *
        ({ω | blockR s ω = v}.indicator 1) | Fsig m] * (Em s m).indicator 1 =ᵐ[walkLaw]
      walkLaw[{ω | blockL s ω = u}.indicator (1 : (ℕ → Step) → ℝ) | Fsig m] *
        walkLaw[{ω | blockR s ω = v}.indicator (1 : (ℕ → Step) → ℝ) | Fsig m] *
          (Em s m).indicator 1 := by
  classical
  set E := Em s m with hEdef
  have hEF : MeasurableSet[Fsig m] E := Em_meas s m
  set SL : Set (List Step) := {w | stageBlockL s w = u} with hSL
  set SR : Set (List Step) := {w | stageBlockR s w = v} with hSR
  set X : (ℕ → Step) → ℝ := {ω | blockL s ω = u}.indicator 1 with hX
  set Y : (ℕ → Step) → ℝ := {ω | blockR s ω = v}.indicator 1 with hY
  set X' : (ℕ → Step) → ℝ := fun ω => SL.indicator (fun _ => (1 : ℝ)) (stagePref (m + 1) ω) with hX'
  set Y' : (ℕ → Step) → ℝ := fun ω => SR.indicator (fun _ => (1 : ℝ)) (stagePref (m + 1) ω) with hY'
  have hu : MeasurableSet {ω | blockL s ω = u} := (measurable_blockL s) (measurableSet_singleton u)
  have hv : MeasurableSet {ω | blockR s ω = v} := (measurable_blockR s) (measurableSet_singleton v)
  have hXi : Integrable X walkLaw := integrable_indicator_one hu
  have hYi : Integrable Y walkLaw := integrable_indicator_one hv
  have hXY : X * Y = ({ω | blockL s ω = u} ∩ {ω | blockR s ω = v}).indicator 1 := by
    funext ω
    by_cases h1 : ω ∈ {ω | blockL s ω = u} <;> by_cases h2 : ω ∈ {ω | blockR s ω = v} <;>
      simp [hX, hY, Set.indicator, h1, h2]
  have hXYi : Integrable (X * Y) walkLaw := by rw [hXY]; exact integrable_indicator_one (hu.inter hv)
  have hX'i : Integrable X' walkLaw := integrable_stage_indicator _ SL
  have hY'i : Integrable Y' walkLaw := integrable_stage_indicator _ SR
  have hX'Y' : X' * Y' = fun ω => (SL ∩ SR).indicator (fun _ => (1 : ℝ)) (stagePref (m + 1) ω) := by
    funext ω
    by_cases h1 : stagePref (m + 1) ω ∈ SL <;> by_cases h2 : stagePref (m + 1) ω ∈ SR <;>
      simp [hX', hY', Set.indicator, h1, h2]
  have hX'Y'i : Integrable (X' * Y') walkLaw := by rw [hX'Y']; exact integrable_stage_indicator _ _
  -- the block identification on `E`
  have hblock : ∀ᵐ ω ∂walkLaw, ω ∈ E →
      blockL s ω = stageBlockL s (stagePref (m + 1) ω) ∧
        blockR s ω = stageBlockR s (stagePref (m + 1) ω) := by
    filter_upwards [hI] with ω hω hE'
    obtain ⟨h1, h2⟩ := hE'
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have := hω m (-(i : ℤ)) (by have := i.isLt; omega) (by omega)
      exact this
    · have := hω m ((i : ℤ) + 1) (by omega) (by have := i.isLt; omega)
      exact this
  have hXX' : ∀ᵐ ω ∂walkLaw, ω ∈ E → X ω = X' ω := by
    filter_upwards [hblock] with ω hω hE'
    simp only [hX, hX', hSL, Set.indicator, Set.mem_ofPred_eq, (hω hE').1, Pi.one_apply]
  have hYY' : ∀ᵐ ω ∂walkLaw, ω ∈ E → Y ω = Y' ω := by
    filter_upwards [hblock] with ω hω hE'
    simp only [hY, hY', hSR, Set.indicator, Set.mem_ofPred_eq, (hω hE').2, Pi.one_apply]
  have hXYXY' : ∀ᵐ ω ∂walkLaw, ω ∈ E → (X * Y) ω = (X' * Y') ω := by
    filter_upwards [hXX', hYY'] with ω h1 h2 hE'
    simp only [Pi.mul_apply, h1 hE', h2 hE']
  -- conditional expectations of the stage indicators
  have hceL := condExp_stagePref_indicator m SL
  have hceR := condExp_stagePref_indicator m SR
  have hceLR := condExp_stagePref_indicator m (SL ∩ SR)
  have hceLR' : walkLaw[X' * Y' | Fsig m] =ᵐ[walkLaw]
      fun ω => stageTheta (SL ∩ SR) (ellStage m ω) (rStage m ω) (stageDist (m + 1) ω) := by
    rw [hX'Y']; exact hceLR
  have kL := indicator_condExp_congr hEF hXi hX'i hXX' hceL
  have kR := indicator_condExp_congr hEF hYi hY'i hYY' hceR
  have kLR := indicator_condExp_congr hEF hXYi hX'Y'i hXYXY' hceLR'
  rw [mul_indicator_one_eq E (walkLaw[X * Y | Fsig m]),
    mul_indicator_one_eq E (walkLaw[X | Fsig m] * walkLaw[Y | Fsig m]), indicator_mul_eq]
  filter_upwards [kLR, kL, kR] with ω h1 h2 h3
  rw [h1, Pi.mul_apply, h2, h3]
  by_cases hE' : ω ∈ E
  · simp only [Set.indicator, if_pos hE']
    obtain ⟨hs1, hs2⟩ := hE'
    have := hC (ellStage m ω) (rStage m ω) (stageDist (m + 1) ω) s hs1 hs2 u v
    simp only [stageTheta, hSL, hSR, this, ENNReal.toReal_mul]
  · simp [Set.indicator, hE']


/-- **Block pattern independence (step 7)** from the two stage hypotheses: the left block
`(D_{-i})_{i<s}` and the right block `(D_{i+1})_{i<s}` of the Busemann increments are independent
patterns.  Conditional on `IncrEqStageInc` and `StageCondIndep`. -/
theorem block_pattern_indep_of_stageCondIndep (hI : IncrEqStageInc) (hC : StageCondIndep) (s : ℕ)
    (u v : Fin s → ℤ) :
    walkLaw ({ω | blockL s ω = u} ∩ {ω | blockR s ω = v}) =
      walkLaw {ω | blockL s ω = u} * walkLaw {ω | blockR s ω = v} := by
  have hu : MeasurableSet {ω | blockL s ω = u} := (measurable_blockL s) (measurableSet_singleton u)
  have hv : MeasurableSet {ω | blockR s ω = v} := (measurable_blockR s) (measurableSet_singleton v)
  have hX : MemLp ({ω | blockL s ω = u}.indicator (1 : (ℕ → Step) → ℝ)) ∞ walkLaw :=
    (memLp_top_of_bound (measurable_const.indicator hu).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        by_cases h : ω ∈ {ω | blockL s ω = u} <;> simp [h]))
  have hY : MemLp ({ω | blockR s ω = v}.indicator (1 : (ℕ → Step) → ℝ)) ∞ walkLaw :=
    (memLp_top_of_bound (measurable_const.indicator hv).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        by_cases h : ω ∈ {ω | blockR s ω = v} <;> simp [h]))
  have key := DirectedDistances.Probability.integral_mul_eq_mul_integral_of_backward_factorization
    walkLaw Fsig Fsig_le Fsig_antitone Fsig_trivial (Em s) (Em_meas s) (Em_tendsto s) _ _ hX hY
    (hfac_of_stageCondIndep hI hC s u v)
  have e1 : ({ω | blockL s ω = u}.indicator (1 : (ℕ → Step) → ℝ)) * ({ω | blockR s ω = v}.indicator 1) =
      ({ω | blockL s ω = u} ∩ {ω | blockR s ω = v}).indicator 1 := by
    funext ω
    by_cases h1 : ω ∈ {ω | blockL s ω = u} <;> by_cases h2 : ω ∈ {ω | blockR s ω = v} <;>
      simp [Set.indicator, h1, h2]
  have e2 : (fun ω => {ω | blockL s ω = u}.indicator (1 : (ℕ → Step) → ℝ) ω *
      {ω | blockR s ω = v}.indicator (1 : (ℕ → Step) → ℝ) ω) =
      ({ω | blockL s ω = u} ∩ {ω | blockR s ω = v}).indicator 1 := e1
  rw [e2] at key
  simp only [integral_indicator_one (hu.inter hv), integral_indicator_one hu,
    integral_indicator_one hv] at key
  simp only [Measure.real] at key
  rw [← ENNReal.toReal_mul] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 key

end DirectedUST.Internal
