module

public import DirectedUST.Internal.Prop35.Reversal
public import DirectedUST.Internal.Prop35.Renewal1
public import DirectedUST.Infrastructure.Walk.StrongMarkov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric tail of the number of level-zero running minimum times (packet TH4)

`rMinTimes Z` is the set of times `n` at which `R(n) = 0` is the running minimum of `R`;
`rMinCount Z` is its cardinality `N` (`0` if infinite).  We prove
`walkLaw {Z | m + 1 ≤ rMinCount Z} ≤ (3/4)^m` (`walkLaw_rMinCount`) by one application of the strong
Markov property (`strongMarkov_inter`) at `τ = min {n ≥ 1 | R(n) ∈ {0, -1}}` and induction on `m`:
seeing `m + 2` such times forces the first step to differ from `n2` and the shifted walk to see
`m + 1` such times.

`thm_1_7_3_of_pathBound` is the final real-analysis step of Theorem 1.7(3), as a lemma with the path
bound `X 1 - X 0 ≥ -(rMinCount - 1)` (almost surely) as a hypothesis.
-/

public section

open MeasureTheory DirectedUST DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

/-- The times `n` at which `R(n) = 0` is the running minimum of `R`. -/
def rMinTimes (Z : ℕ → Step) : Set ℕ := {n | (walkAt Z n).2 = 0 ∧ ∀ j ≤ n, 0 ≤ (walkAt Z j).2}

/-- The number `N` of such times (`0` when there are infinitely many). -/
noncomputable def rMinCount (Z : ℕ → Step) : ℕ := (rMinTimes Z).ncard

theorem walkAt_congr_lt {Z Z' : ℕ → Step} {n : ℕ} (h : ∀ i < n, Z i = Z' i) :
    walkAt Z n = walkAt Z' n := by
  rw [Prop35.walkAt_eq_sum, Prop35.walkAt_eq_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_ <;>
    rw [h i (Finset.mem_range.1 hi)]

theorem depsBelow_mem_rMinTimes (n : ℕ) : DepsBelow n {Z | n ∈ rMinTimes Z} := by
  intro Z Z' h
  have e : ∀ j ≤ n, walkAt Z j = walkAt Z' j := fun j hj =>
    walkAt_congr_lt fun i hi => h i (by omega)
  simp only [rMinTimes, Set.mem_ofPred_eq]
  rw [e n le_rfl]
  exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [e j hj]

/-- The predicate for the stopping time: `n ≥ 1` and `R(n) ∈ {0, -1}`. -/
def RMinHit (Z : ℕ → Step) (n : ℕ) : Prop :=
  1 ≤ n ∧ ((walkAt Z n).2 = 0 ∨ (walkAt Z n).2 = -1)

open Classical in
/-- `τ`: the first time `n ≥ 1` with `R(n) ∈ {0, -1}`, `⊤` if there is none. -/
noncomputable def rTau (Z : ℕ → Step) : ℕ∞ :=
  if h : ∃ n, RMinHit Z n then ((Nat.find h : ℕ) : ℕ∞) else ⊤

theorem rTau_eq_iff (Z : ℕ → Step) (n : ℕ) :
    rTau Z = n ↔ RMinHit Z n ∧ ∀ j < n, ¬ RMinHit Z j := by
  classical
  unfold rTau
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
  · constructor
    · intro h'; exact absurd h' (by simp)
    · rintro ⟨h1, -⟩; exact absurd ⟨n, h1⟩ h

theorem rTau_ne_top_iff (Z : ℕ → Step) : rTau Z ≠ ⊤ ↔ ∃ n, RMinHit Z n := by
  classical
  unfold rTau
  split_ifs with h
  · simp [h]
  · simp [h]

theorem depsBelow_rHit (n : ℕ) : DepsBelow n {Z | RMinHit Z n} := by
  intro Z Z' h
  simp only [RMinHit, Set.mem_ofPred_eq]
  rw [walkAt_congr_lt h]

theorem isCoordStoppingTime_rTau : IsCoordStoppingTime rTau := by
  intro n Z Z' h
  have e : ∀ j ≤ n, RMinHit Z j ↔ RMinHit Z' j := fun j hj => by
    have := depsBelow_rHit j Z Z' (fun i hi => h i (by omega))
    simpa using this
  simp only [Set.mem_ofPred_eq, rTau_eq_iff]
  rw [e n le_rfl]
  exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [e j hj.le]


/-- "At least `m` times of `rMinTimes`" (also true if `rMinTimes` is infinite). -/
def RMinAtLeast (m : ℕ) : Set (ℕ → Step) := {Z | ∃ s : Finset ℕ, m ≤ s.card ∧ ↑s ⊆ rMinTimes Z}

theorem measurableSet_rMinAtLeast (m : ℕ) : MeasurableSet (RMinAtLeast m) := by
  have : RMinAtLeast m = ⋃ s : Finset ℕ, ⋃ (_ : m ≤ s.card), ⋂ n ∈ s, {Z | n ∈ rMinTimes Z} := by
    ext Z
    simp only [RMinAtLeast, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    constructor
    · rintro ⟨s, h1, h2⟩; exact ⟨s, h1, fun n hn => h2 hn⟩
    · rintro ⟨s, h1, h2⟩; exact ⟨s, h1, fun n hn => h2 n hn⟩
  rw [this]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  exact Finset.measurableSet_biInter s fun n _ =>
    Prop35.measurableSet_of_depsBelow (depsBelow_mem_rMinTimes n)

theorem rHit_of_mem_rMinTimes {Z : ℕ → Step} {n : ℕ} (hn : n ∈ rMinTimes Z) (h0 : n ≠ 0) :
    RMinHit Z n := ⟨by omega, Or.inl hn.1⟩

theorem rMinAtLeast_subset (m : ℕ) :
    RMinAtLeast (m + 2) ⊆ {Z | Z 0 ≠ Step.n2} ∩ {Z | rTau Z ≠ ⊤} ∩
      {Z | shiftN (rTau Z).toNat Z ∈ RMinAtLeast (m + 1)} := by
  classical
  rintro Z ⟨s, hs, hsub⟩
  obtain ⟨n, hns, hn0⟩ : ∃ n ∈ s, n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : s ⊆ {0} := fun x hx => by simpa using hcon x hx
    have := Finset.card_le_card this
    simp at this
    omega
  have hn : n ∈ rMinTimes Z := hsub hns
  have hRH : RMinHit Z n := rHit_of_mem_rMinTimes hn hn0
  have hex : ∃ n, RMinHit Z n := ⟨n, hRH⟩
  have ht : rTau Z = (Nat.find hex : ℕ) :=
    (rTau_eq_iff Z _).2 ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have htle : Nat.find hex ≤ n := Nat.find_min' hex hRH
  have hspec := Nat.find_spec hex
  have hge0 : ∀ a, RMinHit Z a → Nat.find hex ≤ a := fun a ha => Nat.find_min' hex ha
  generalize Nat.find hex = t at *
  have htR : (walkAt Z t).2 = 0 := by
    have h1 := hspec.2
    have h2 := hn.2 t htle
    rcases h1 with h1 | h1 <;> omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    have h1 := hn.2 1 (by omega)
    simp [Prop35.walkAt_eq_sum, h, Step.vec] at h1
  · show rTau Z ≠ ⊤
    rw [ht]; exact ENat.natCast_ne_top t
  · have htt : (rTau Z).toNat = t := by rw [ht]; simp
    show shiftN (rTau Z).toNat Z ∈ RMinAtLeast (m + 1)
    rw [htt]
    have hge : ∀ a ∈ s.erase 0, t ≤ a := fun a ha => by
      obtain ⟨ha0, has⟩ := Finset.mem_erase.1 ha
      exact hge0 a (rHit_of_mem_rMinTimes (hsub has) ha0)
    refine ⟨(s.erase 0).image (· - t), ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      · have := Finset.pred_card_le_card_erase (s := s) (a := 0)
        omega
      · intro a ha b hb hab
        have h1 := hge a ha
        have h2 := hge b hb
        simp only at hab
        omega
    · intro k hk
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hk
      obtain ⟨a, ha, rfl⟩ := hk
      obtain ⟨ha0, has⟩ := Finset.mem_erase.1 ha
      have hat := hge a ha
      have hmem := hsub has
      refine ⟨?_, fun j hj => ?_⟩
      · rw [Prop35.walkAt_shiftN_snd, show t + (a - t) = a by omega, hmem.1, htR]; simp
      · rw [Prop35.walkAt_shiftN_snd, htR]
        have := hmem.2 (t + j) (by omega)
        omega


theorem walkLaw_ne_n2 : walkLaw {Z : ℕ → Step | Z 0 ≠ Step.n2} = 3 / 4 := by
  have hm : MeasurableSet {Z : ℕ → Step | Z 0 = Step.n2} :=
    Prop35.measurableSet_of_depsBelow (m := 1) fun Z Z' h => by
      simp only [Set.mem_ofPred_eq]; rw [h 0 (by omega)]
  have : {Z : ℕ → Step | Z 0 ≠ Step.n2} = {Z : ℕ → Step | Z 0 = Step.n2}ᶜ := rfl
  rw [this, prob_compl_eq_one_sub hm, Prop35.walkLaw_eval_zero]
  have h4 : (4 : ℝ≥0∞) * 4⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have h3 : (3 : ℝ≥0∞) / 4 + 4⁻¹ = 1 := by
    rw [div_eq_mul_inv, ← h4]
    nth_rewrite 2 [← one_mul (4⁻¹ : ℝ≥0∞)]
    rw [← add_mul]; norm_num
  rw [ENNReal.sub_eq_of_eq_add (by norm_num) h3.symm]

theorem walkLaw_rMinAtLeast (m : ℕ) : walkLaw (RMinAtLeast (m + 1)) ≤ ((3 : ℝ≥0∞) / 4) ^ m := by
  induction m with
  | zero => simpa using prob_le_one
  | succ m ih =>
    have hA : ∀ n : ℕ, DepsBelow n ({Z : ℕ → Step | Z 0 ≠ Step.n2} ∩ {ω | rTau ω = n}) := by
      intro n Z Z' h
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have key : ∀ W : ℕ → Step, rTau W ≠ ((0 : ℕ) : ℕ∞) := fun W hW =>
          absurd ((rTau_eq_iff W 0).1 hW).1.1 (by omega)
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h' => absurd h'.2 (key Z), fun h' => absurd h'.2 (key Z')⟩
      · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [h 0 hpos]
        exact and_congr_right fun _ => isCoordStoppingTime_rTau n Z Z' h
    have hSM := strongMarkov_inter uniformStep (τ := rTau)
      (A := {Z : ℕ → Step | Z 0 ≠ Step.n2}) (B := RMinAtLeast (m + 1)) hA (measurableSet_rMinAtLeast _)
    have hSM' : walkLaw ({Z : ℕ → Step | Z 0 ≠ Step.n2} ∩ {ω | rTau ω ≠ ⊤} ∩
        {ω | shiftN (rTau ω).toNat ω ∈ RMinAtLeast (m + 1)}) =
        walkLaw ({Z : ℕ → Step | Z 0 ≠ Step.n2} ∩ {ω | rTau ω ≠ ⊤}) * walkLaw (RMinAtLeast (m + 1)) :=
      hSM
    calc walkLaw (RMinAtLeast (m + 1 + 1))
        ≤ walkLaw ({Z : ℕ → Step | Z 0 ≠ Step.n2} ∩ {ω | rTau ω ≠ ⊤} ∩
          {ω | shiftN (rTau ω).toNat ω ∈ RMinAtLeast (m + 1)}) := measure_mono (rMinAtLeast_subset m)
      _ = _ := hSM'
      _ ≤ (3 / 4) * ((3 : ℝ≥0∞) / 4) ^ m := by
        refine mul_le_mul' ?_ ih
        exact (measure_mono Set.inter_subset_left).trans walkLaw_ne_n2.le
      _ = ((3 : ℝ≥0∞) / 4) ^ (m + 1) := by rw [pow_succ']

/-- **Geometric tail of `N = rMinCount`**: `P[N ≥ m + 1] ≤ (3/4)^m`. -/
theorem walkLaw_rMinCount (m : ℕ) :
    walkLaw {Z | m + 1 ≤ rMinCount Z} ≤ ((3 : ℝ≥0∞) / 4) ^ m := by
  refine le_trans (measure_mono fun Z hZ => ?_) (walkLaw_rMinAtLeast m)
  have hZ' : m + 1 ≤ (rMinTimes Z).ncard := hZ
  have hpos : 0 < (rMinTimes Z).ncard := by omega
  have hfin : (rMinTimes Z).Finite := Set.finite_of_ncard_pos hpos
  refine ⟨hfin.toFinset, ?_, by simp⟩
  rw [Set.ncard_eq_toFinset_card _ hfin] at hZ'
  exact hZ'


/-- Conditional helper (not the Theorem 1.7(3) provider): the final real-analysis step of the
assembly.  If almost surely `X 1 - X 0 ≥ -(rMinCount - 1)`, the increment has an exponential lower
tail with rate `c = log (4/3)`. -/
theorem exp_tail_of_pathBound (X : (ℕ → Step) → ℤ → ℤ)
    (hP : ∀ᵐ ω ∂walkLaw, -((rMinCount ω : ℤ) - 1) ≤ X ω 1 - X ω 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
      walkLaw.real {ω | ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x} ≤ Real.exp (-(c * x)) := by
  refine ⟨Real.log (4 / 3), Real.log_pos (by norm_num), fun x hx => ?_⟩
  have hsub : {ω | ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x} ≤ᵐ[walkLaw]
      {Z | ⌈x⌉₊ + 1 ≤ rMinCount Z} := by
    filter_upwards [hP] with ω hω hmem
    have h1 : ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x := hmem
    have h2 : (-((rMinCount ω : ℤ) - 1) : ℝ) ≤ ((X ω 1 - X ω 0 : ℤ) : ℝ) := by exact_mod_cast hω
    have h3 : x ≤ (rMinCount ω : ℝ) - 1 := by push_cast at h1 h2; linarith
    have h4 : 1 ≤ rMinCount ω := by
      by_contra hc
      have : rMinCount ω = 0 := by omega
      rw [this] at h3; push_cast at h3; linarith
    have h5 : ((rMinCount ω - 1 : ℕ) : ℝ) = (rMinCount ω : ℝ) - 1 := by
      rw [Nat.cast_sub h4]; simp
    have : ⌈x⌉₊ ≤ rMinCount ω - 1 := Nat.ceil_le.2 (by rw [h5]; exact h3)
    show ⌈x⌉₊ + 1 ≤ rMinCount ω
    omega
  have hm : walkLaw {ω | ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x} ≤ ((3 : ℝ≥0∞) / 4) ^ ⌈x⌉₊ :=
    (measure_mono_ae hsub).trans (walkLaw_rMinCount _)
  have hr : walkLaw.real {ω | ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x} ≤ ((3 : ℝ) / 4) ^ ⌈x⌉₊ := by
    have := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by norm_num))) hm
    simpa [Measure.real, ENNReal.toReal_pow, ENNReal.toReal_div] using this
  refine hr.trans ?_
  have hlog : Real.log (4 / 3) = -Real.log (3 / 4) := by
    rw [← Real.log_inv]; norm_num
  rw [hlog, neg_mul, neg_neg, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3 / 4),
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (Nat.le_ceil x)

end DirectedUST.Internal
