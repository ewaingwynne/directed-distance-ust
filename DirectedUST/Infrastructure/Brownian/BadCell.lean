module

public import DirectedUST.Infrastructure.Brownian.StrongMarkov
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# The bad-cell lemma for Brownian motion ([GHS20, `lem-bm-bad-cell`])

Let `T_r` be the hitting time of `-r` by a Brownian motion `B`.  `badCells B c r ω` is the set of
cells `j ∈ (0, T_r]` whose unit interval `[j-1, j]` reaches height `c r`; `bm_bad_cell` states
`P[#badCells > ⌈s r²⌉] ≤ a₀ e^{-a₁ s}` for `r ≥ 1`, `s > 0`, with constants depending only on `c`.

The proof follows [GHS20]: `trialTime B (c r) ρ k` are the stopping times `τ₀ = 0`,
`τₖ₊₁ = hitLEFrom B (c r) (τₖ + ρ)` with `ρ = r²`.  Deterministically (`exists_block`,
`encard_badCells_le`), if trial `K` is a success (`τ_K = ⊤`, or `B (τ_K + ρ) ≤ -r`, which
happens when the increment over the lag `ρ` is at most `-(1+c) r`), then all bad cells lie in the
first `K + 2` blocks of `⌈ρ⌉ + 2` cells.  Probabilistically, the strong Markov increment
(`strongMarkov_increment_inter_ne_top`) shows that each trial independently fails with
probability at most `q = N(0,1)((-(1+c), ∞)) < 1` (`measure_trialsFail_le`); no finiteness of the
`τₖ` is needed.  Finally a Brownian motion is replaced by a regular modification
(`exists_regular_modification`).

## Main statements

* `badCells`, `bm_bad_cell`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Set
open scoped NNReal ENNReal

namespace DirectedUST.Infrastructure.Brownian

@[expose] public section

variable {Ω : Type*}

/-- The cells `j ∈ (0, T_r]` whose unit interval `[j-1, j]` reaches height `c r`, where `T_r` is the
hitting time of `-r`. -/
def badCells (B : ℝ≥0 → Ω → ℝ) (c r : ℝ) (ω : Ω) : Set ℕ :=
  {j : ℕ | 1 ≤ j ∧ ((j : ℝ≥0) : WithTop ℝ≥0) ≤ hitLE B (-r) 0 ω ∧
     ∃ t : ℝ≥0, ((j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j) ∧ B t ω ≤ c * r}

/-- The trial times `τ₀ = 0`, `τₖ₊₁ = hitLEFrom B a (τₖ + ρ)`. -/
noncomputable def trialTime (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ρ : ℝ≥0) : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ => 0
  | k + 1 => hitLEFrom B a (fun ω => trialTime B a ρ k ω + ρ)

section Det

variable {B : ℝ≥0 → Ω → ℝ} {a : ℝ} {ρ : ℝ≥0}

lemma trialTime_zero : trialTime B a ρ 0 = fun _ => 0 := rfl

lemma trialTime_succ (k : ℕ) :
    trialTime B a ρ (k + 1) = hitLEFrom B a (fun ω => trialTime B a ρ k ω + ρ) := rfl

lemma trialTime_add_le (k : ℕ) (ω : Ω) :
    trialTime B a ρ k ω + ρ ≤ trialTime B a ρ (k + 1) ω :=
  le_hitLEFrom (fun ω => trialTime B a ρ k ω + ρ) ω

lemma trialTime_le_succ (k : ℕ) (ω : Ω) :
    trialTime B a ρ k ω ≤ trialTime B a ρ (k + 1) ω :=
  le_trans le_self_add (trialTime_add_le k ω)

lemma trialTime_mono (ω : Ω) : Monotone fun k => trialTime B a ρ k ω :=
  monotone_nat_of_le_succ fun k => trialTime_le_succ k ω

lemma coe_mul_le_trialTime (k : ℕ) (ω : Ω) :
    (((k : ℝ≥0) * ρ : ℝ≥0) : WithTop ℝ≥0) ≤ trialTime B a ρ k ω := by
  induction k with
  | zero => simp [trialTime_zero]
  | succ k ih =>
    refine le_trans ?_ (trialTime_add_le k ω)
    have : (((k + 1 : ℕ) : ℝ≥0) * ρ : ℝ≥0) = (k : ℝ≥0) * ρ + ρ := by push_cast; ring
    rw [this, WithTop.coe_add]
    exact add_le_add_left ih _

lemma trialTime_succ_le {k : ℕ} {ω : Ω} {t : ℝ≥0} (h1 : trialTime B a ρ k ω + ρ ≤ t)
    (h2 : B t ω ≤ a) : trialTime B a ρ (k + 1) ω ≤ t :=
  sInf_le ⟨t, rfl, h1, h2⟩

lemma path_le_of_trialTime {ω : Ω} (hc : Continuous (B · ω)) (h0 : B 0 ω ≤ a) {k : ℕ} {x : ℝ≥0}
    (h : trialTime B a ρ k ω = x) : B x ω ≤ a := by
  cases k with
  | zero =>
    have : x = 0 := by
      have : ((0 : ℝ≥0) : WithTop ℝ≥0) = x := h
      exact (WithTop.coe_injective this).symm
    rw [this]; exact h0
  | succ k =>
    exact (hitLEFrom_spec hc (σ := fun ω => trialTime B a ρ k ω + ρ) h).2

lemma exists_block {c r : ℝ} {ω : Ω} (hρ : 0 < ρ) (K : ℕ)
    (hK : trialTime B (c * r) ρ K ω = ⊤ ∨
      hitLE B (-r) 0 ω ≤ trialTime B (c * r) ρ K ω + ρ)
    {j : ℕ} (hj : j ∈ badCells B c r ω) :
    ∃ m ≤ K + 1, ∃ x : ℝ≥0, trialTime B (c * r) ρ m ω = x ∧ ⌈(x : ℝ)⌉₊ ≤ j ∧
      j < ⌈(x : ℝ)⌉₊ + (⌈(ρ : ℝ)⌉₊ + 2) := by
  obtain ⟨hj1, hjT, t, ⟨ht1, ht2⟩, htB⟩ := hj
  set τ := fun k => trialTime B (c * r) ρ k ω with hτ
  have hex : ∃ m : ℕ, (t : WithTop ℝ≥0) < τ (m + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / ρ)
    refine ⟨n, lt_of_lt_of_le ?_ ((coe_mul_le_trialTime n ω).trans (trialTime_le_succ n ω))⟩
    rw [WithTop.coe_lt_coe]
    rw [div_lt_iff₀ hρ] at hn
    exact hn
  classical
  set m := Nat.find hex with hm
  have hmP : (t : WithTop ℝ≥0) < τ (m + 1) := Nat.find_spec hex
  have hτm : τ m ≤ t := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h]; simp only [hτ, trialTime_zero]; exact_mod_cast (zero_le : (0 : ℝ≥0) ≤ t)
    · have := Nat.find_min hex (show m - 1 < m by omega)
      have h' : m - 1 + 1 = m := by omega
      rw [h'] at this
      exact not_lt.1 this
  have hne : τ m ≠ ⊤ := fun h => by rw [h] at hτm; exact WithTop.coe_ne_top (top_le_iff.1 hτm)
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hne
  have hxt : x ≤ t := WithTop.coe_le_coe.1 (hx ▸ hτm)
  have htx : t < x + ρ := by
    by_contra hcon
    have h1 : trialTime B (c * r) ρ m ω + ρ ≤ t := by
      have : τ m = x := hx.symm
      have h2 : ((x + ρ : ℝ≥0) : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.2 (not_lt.1 hcon)
      rw [WithTop.coe_add] at h2
      rw [show trialTime B (c * r) ρ m ω = τ m from rfl, this]
      exact h2
    have := trialTime_succ_le h1 htB
    exact absurd hmP (not_lt.2 this)
  refine ⟨m, ?_, x, hx.symm, ?_, ?_⟩
  · by_contra hlt
    have hlt' : K + 2 ≤ m := by omega
    have hKm : τ K + ρ + ρ ≤ τ m := by
      calc τ K + ρ + ρ ≤ τ (K + 1) + ρ := add_le_add_left (trialTime_add_le K ω) _
        _ ≤ τ (K + 2) := trialTime_add_le (K + 1) ω
        _ ≤ τ m := trialTime_mono ω hlt'
    have hKt : τ K ≠ ⊤ := by
      intro h
      rw [h] at hKm
      rw [top_add, top_add] at hKm
      exact hne (top_le_iff.1 hKm)
    have htj : (t : WithTop ℝ≥0) ≤ τ K + ρ := by
      rcases hK with hK | hK
      · exact absurd hK hKt
      · refine le_trans ?_ (hjT.trans hK)
        have : t ≤ (j : ℝ≥0) := by exact_mod_cast ht2
        exact_mod_cast this
    have h5 : τ K + ρ + ρ ≤ τ K + ρ := hKm.trans (hτm.trans htj)
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 hKt
    rw [← hy] at h5
    norm_cast at h5
    have := (add_le_iff_nonpos_right (a := y + ρ)).1 h5
    exact hρ.ne' (le_antisymm this (zero_le (α := ℝ≥0)))
  · exact Nat.ceil_le.2 (by
      have : (x : ℝ) ≤ t := by exact_mod_cast hxt
      linarith)
  · have h1 : (t : ℝ) < x + ρ := by exact_mod_cast htx
    have h2 : (x : ℝ) ≤ ⌈(x : ℝ)⌉₊ := Nat.le_ceil _
    have h3 : (ρ : ℝ) ≤ ⌈(ρ : ℝ)⌉₊ := Nat.le_ceil _
    have : (j : ℝ) < ⌈(x : ℝ)⌉₊ + (⌈(ρ : ℝ)⌉₊ + 2) := by linarith
    exact_mod_cast this

lemma encard_badCells_le {c r : ℝ} {ω : Ω} (hρ : 0 < ρ) (K : ℕ)
    (hK : trialTime B (c * r) ρ K ω = ⊤ ∨
      hitLE B (-r) 0 ω ≤ trialTime B (c * r) ρ K ω + ρ) :
    (badCells B c r ω).encard ≤ (((K + 2) * (⌈(ρ : ℝ)⌉₊ + 2) : ℕ) : ℕ∞) := by
  set N : ℕ := ⌈(ρ : ℝ)⌉₊ + 2 with hN
  set S : Finset ℕ := (Finset.range (K + 2)).biUnion fun m =>
    Finset.Ico (⌈(((trialTime B (c * r) ρ m ω).untopD 0 : ℝ≥0) : ℝ)⌉₊)
      (⌈(((trialTime B (c * r) ρ m ω).untopD 0 : ℝ≥0) : ℝ)⌉₊ + N) with hS
  have hsub : badCells B c r ω ⊆ (S : Set ℕ) := by
    intro j hj
    obtain ⟨m, hm, x, hx, h1, h2⟩ := exists_block hρ K hK hj
    simp only [hS, Finset.coe_biUnion, Finset.coe_range, Finset.coe_Ico, mem_iUnion, mem_Ico,
      mem_Iio, exists_prop]
    refine ⟨m, by omega, ?_⟩
    rw [hx]
    simp only [WithTop.untopD_coe]
    exact ⟨h1, by omega⟩
  calc (badCells B c r ω).encard ≤ (S : Set ℕ).encard := Set.encard_le_encard hsub
    _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ (((K + 2) * N : ℕ) : ℕ∞) := by
      refine Nat.cast_le.2 ?_
      calc S.card ≤ ∑ m ∈ Finset.range (K + 2), (Finset.Ico
            (⌈(((trialTime B (c * r) ρ m ω).untopD 0 : ℝ≥0) : ℝ)⌉₊)
            (⌈(((trialTime B (c * r) ρ m ω).untopD 0 : ℝ≥0) : ℝ)⌉₊ + N)).card :=
          Finset.card_biUnion_le
        _ = (K + 2) * N := by simp

end Det

section Prob

variable [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}

lemma isStoppingTime_trialTime (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (a : ℝ) (ρ : ℝ≥0) (k : ℕ) :
    IsStoppingTime (Filtration.natural B hm) (trialTime B a ρ k) := by
  induction k with
  | zero => exact isStoppingTime_const _ 0
  | succ k ih => exact isStoppingTime_hitLEFrom hm hc a (isStoppingTime_add_const ih ρ)

/-- Trial `k` fails: the `k`-th trial time is finite and the increment over the lag `ρ` is
larger than `-(1+c) r`. -/
def trialFail (B : ℝ≥0 → Ω → ℝ) (c r : ℝ) (ρ : ℝ≥0) (k : ℕ) : Set Ω :=
  {ω | trialTime B (c * r) ρ k ω ≠ ⊤ ∧
    -((1 + c) * r) < B (((trialTime B (c * r) ρ k ω).untopD 0) + ρ) ω -
      B ((trialTime B (c * r) ρ k ω).untopD 0) ω}

/-- The first `n` trials all fail. -/
def trialsFail (B : ℝ≥0 → Ω → ℝ) (c r : ℝ) (ρ : ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | ∀ k < n, ω ∈ trialFail B c r ρ k}

lemma measurableSet_trialFail (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (c r : ℝ) (ρ : ℝ≥0) (k : ℕ) :
    MeasurableSet[(isStoppingTime_trialTime hm hc (c * r) ρ (k + 1)).measurableSpace]
      (trialFail B c r ρ k) := by
  set f := Filtration.natural B hm with hf
  have hprog : IsStronglyProgressive f B :=
    (Filtration.stronglyAdapted_natural hm).isStronglyProgressive_of_continuous hc
  set σ := trialTime B (c * r) ρ k with hσdef
  have hσ : IsStoppingTime f σ := isStoppingTime_trialTime hm hc (c * r) ρ k
  have hσ' : IsStoppingTime f (fun ω => σ ω + ρ) := isStoppingTime_add_const hσ ρ
  have hτ' := isStoppingTime_trialTime hm hc (c * r) ρ (k + 1)
  have hle1 : σ ≤ trialTime B (c * r) ρ (k + 1) := fun ω => trialTime_le_succ k ω
  have hle2 : (fun ω => σ ω + ρ) ≤ trialTime B (c * r) ρ (k + 1) := fun ω => trialTime_add_le k ω
  have hs1 := hσ.measurableSpace_mono hτ' hle1
  have hs2 := hσ'.measurableSpace_mono hτ' hle2
  have m1 : Measurable[hτ'.measurableSpace] (stoppedValue B σ) :=
    (measurable_stoppedValue hprog hσ).mono hs1 le_rfl
  have m2 : Measurable[hτ'.measurableSpace] (stoppedValue B (fun ω => σ ω + ρ)) :=
    (measurable_stoppedValue hprog hσ').mono hs2 le_rfl
  have hσm : Measurable[hσ.measurableSpace] σ := hσ.measurable
  have m3 : MeasurableSet[hτ'.measurableSpace] {ω | σ ω ≠ ⊤} :=
    hs1 _ (hσm (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl)
  have m4 : MeasurableSet[hτ'.measurableSpace]
      {ω | -((1 + c) * r) < stoppedValue B (fun ω => σ ω + ρ) ω - stoppedValue B σ ω} :=
    (m2.sub m1) measurableSet_Ioi
  have : trialFail B c r ρ k = {ω | σ ω ≠ ⊤} ∩
      {ω | -((1 + c) * r) < stoppedValue B (fun ω => σ ω + ρ) ω - stoppedValue B σ ω} := by
    ext ω
    simp only [trialFail, mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun hne => ?_
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hne
    have hx' : σ ω = x := hx.symm
    have hx'' : trialTime B (c * r) ρ k ω = x := hx.symm
    simp only [stoppedValue, hx', hx'', ← WithTop.coe_add, WithTop.untopD_coe,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  rw [this]
  exact m3.inter m4

lemma measurableSet_trialsFail (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (c r : ℝ) (ρ : ℝ≥0) (n : ℕ) :
    MeasurableSet[(isStoppingTime_trialTime hm hc (c * r) ρ n).measurableSpace]
      (trialsFail B c r ρ n) := by
  induction n with
  | zero =>
    have : trialsFail B c r ρ 0 = univ := by ext ω; simp [trialsFail]
    rw [this]; exact MeasurableSet.univ
  | succ n ih =>
    have hτn := isStoppingTime_trialTime hm hc (c * r) ρ n
    have hτn1 := isStoppingTime_trialTime hm hc (c * r) ρ (n + 1)
    have hle : trialTime B (c * r) ρ n ≤ trialTime B (c * r) ρ (n + 1) :=
      fun ω => trialTime_le_succ n ω
    have : trialsFail B c r ρ (n + 1) = trialsFail B c r ρ n ∩ trialFail B c r ρ n := by
      ext ω
      simp only [trialsFail, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro h; exact ⟨fun k hk => h k (by omega), h n (by omega)⟩
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
        · exact h1 k h
        · rw [h]; exact h2
    rw [this]
    exact (hτn.measurableSpace_mono hτn1 hle _ ih).inter (measurableSet_trialFail hm hc c r ρ n)

variable {P : Measure Ω} [IsProbabilityMeasure P]

lemma measure_trialsFail_succ (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (c r : ℝ) (ρ : ℝ≥0) (n : ℕ) :
    P (trialsFail B c r ρ (n + 1)) ≤
      gaussianReal 0 ρ (Ioi (-((1 + c) * r))) * P (trialsFail B c r ρ n) := by
  have hτn := isStoppingTime_trialTime hm hc (c * r) ρ n
  have hA := measurableSet_trialsFail hm hc c r ρ n
  have h := strongMarkov_increment_inter_ne_top hB hm hc hτn hA ρ
    (measurableSet_Ioi (a := -((1 + c) * r)))
  have hset : trialsFail B c r ρ (n + 1) = trialsFail B c r ρ n ∩
      {ω | trialTime B (c * r) ρ n ω ≠ ⊤} ∩
      {ω | B ((trialTime B (c * r) ρ n ω).untopD 0 + ρ) ω -
        B ((trialTime B (c * r) ρ n ω).untopD 0) ω ∈ Ioi (-((1 + c) * r))} := by
    ext ω
    simp only [trialsFail, trialFail, mem_inter_iff, mem_ofPred_eq, mem_Ioi]
    constructor
    · intro h'
      exact ⟨⟨fun k hk => h' k (by omega), (h' n (by omega)).1⟩, (h' n (by omega)).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h1 k h
      · subst h; exact ⟨h2, h3⟩
  rw [hset, h, mul_comm]
  exact mul_le_mul_right (measure_mono inter_subset_left) _

lemma measure_trialsFail_le (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (c r : ℝ) (ρ : ℝ≥0) (n : ℕ) :
    P (trialsFail B c r ρ n) ≤ gaussianReal 0 ρ (Ioi (-((1 + c) * r))) ^ n := by
  induction n with
  | zero => simpa using prob_le_one
  | succ n ih =>
    calc P (trialsFail B c r ρ (n + 1)) ≤ _ := measure_trialsFail_succ hB hm hc c r ρ n
      _ ≤ gaussianReal 0 ρ (Ioi (-((1 + c) * r))) * gaussianReal 0 ρ (Ioi (-((1 + c) * r))) ^ n :=
        mul_le_mul_right ih _
      _ = _ := by rw [pow_succ']

/-- **Bad cells, regular version.** For a Brownian motion with everywhere continuous, measurable
paths started at `0`, the `n+1` blocks of `⌈r²⌉ + 2` cells bound the bad cells with probability
at least `1 - q ^ n`. -/
theorem measure_badCells_le_regular (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) {c r : ℝ} (hc0 : 0 < c) (hr : 1 ≤ r)
    (n : ℕ) :
    P {ω | (((n + 1) * (⌈r ^ 2⌉₊ + 2) : ℕ) : ℕ∞) < (badCells B c r ω).encard} ≤
      gaussianReal 0 (NNReal.mk (r ^ 2) (sq_nonneg r)) (Ioi (-((1 + c) * r))) ^ n := by
  set ρ : ℝ≥0 := (NNReal.mk (r ^ 2) (sq_nonneg r)) with hρdef
  have hρ : 0 < ρ := by
    have : (0 : ℝ) < r ^ 2 := by positivity
    exact_mod_cast this
  refine le_trans (measure_mono ?_) (measure_trialsFail_le hB hm hc c r ρ n)
  intro ω hω
  by_contra hnot
  simp only [trialsFail, mem_ofPred_eq, not_forall] at hnot
  obtain ⟨k, hk, hkf⟩ := hnot
  have hK : trialTime B (c * r) ρ k ω = ⊤ ∨
      hitLE B (-r) 0 ω ≤ trialTime B (c * r) ρ k ω + ρ := by
    by_cases htop : trialTime B (c * r) ρ k ω = ⊤
    · exact Or.inl htop
    · right
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 htop
      have hxB : B x ω ≤ c * r :=
        path_le_of_trialTime (hc ω) (by rw [h0 ω]; positivity) hx.symm
      have hnf : B (x + ρ) ω - B x ω ≤ -((1 + c) * r) := by
        by_contra hlt
        apply hkf
        refine ⟨htop, ?_⟩
        rw [← hx]
        simp only [WithTop.untopD_coe]
        linarith
      rw [← hx, ← WithTop.coe_add]
      exact hitLE_le_coe (zero_le) (by nlinarith)
  have h1 := encard_badCells_le (B := B) (c := c) (r := r) (ω := ω) hρ k hK
  have h2 : (((k + 2) * (⌈(ρ : ℝ)⌉₊ + 2) : ℕ) : ℕ∞) ≤ (((n + 1) * (⌈r ^ 2⌉₊ + 2) : ℕ) : ℕ∞) := by
    refine Nat.cast_le.2 (Nat.mul_le_mul (by omega) le_rfl)
  exact absurd (lt_of_lt_of_le hω (h1.trans (by simpa [hρdef] using h2))) (lt_irrefl _)

end Prob

section Gauss

lemma gaussianReal_scale_Ioi {r : ℝ} (hr : 0 < r) (y : ℝ) :
    gaussianReal 0 (NNReal.mk (r ^ 2) (sq_nonneg r)) (Ioi (r * y)) = gaussianReal 0 1 (Ioi y) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) r
  rw [mul_zero, mul_one] at h
  rw [← h, Measure.map_apply (measurable_const_mul r) measurableSet_Ioi]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ioi]
  exact mul_lt_mul_iff_right₀ hr

lemma gaussianReal_one_Ioi_pos (y : ℝ) : gaussianReal 0 1 (Ioi y) ≠ 0 := by
  intro h
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h
  simp at this

lemma gaussianReal_one_Ioi_lt_one (y : ℝ) : gaussianReal 0 1 (Ioi y) < 1 := by
  have h1 : gaussianReal 0 1 (Iic y) ≠ 0 := by
    intro h
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h
    simp at this
  have : Ioi y = (Iic y)ᶜ := (compl_Iic).symm
  rw [this, prob_compl_eq_one_sub measurableSet_Iic]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h1

end Gauss

section Modification

variable [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A Brownian motion (almost surely continuous paths) agrees outside a measurable null set with a
Brownian motion with measurable, everywhere continuous paths started at `0`. -/
theorem exists_regular_modification [IsProbabilityMeasure P] (hB : IsBrownianReal B P) :
    ∃ B' : ℝ≥0 → Ω → ℝ, (∀ t, StronglyMeasurable (B' t)) ∧ (∀ ω, Continuous (B' · ω)) ∧
      (∀ ω, B' 0 ω = 0) ∧ IsBrownianReal B' P ∧
      ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ ∀ ω ∉ N, ∀ t, B' t ω = B t ω := by
  set W : ℝ≥0 → Ω → ℝ := fun t => (hB.aemeasurable t).mk (B t) with hW
  have hWm : ∀ t, Measurable (W t) := fun t => (hB.aemeasurable t).measurable_mk
  have hae : ∀ t, B t =ᵐ[P] W t := fun t => (hB.aemeasurable t).ae_eq_mk
  have hgood : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ B 0 ω = 0 ∧
      ∀ m k : ℕ, B (dyadicPt m k) ω = W (dyadicPt m k) ω := by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero,
      ae_all_iff.2 fun m : ℕ => ae_all_iff.2 fun k : ℕ => hae (dyadicPt m k)] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hgoodN : ∀ ω ∉ N, Continuous (B · ω) ∧ B 0 ω = 0 ∧
      ∀ m k : ℕ, B (dyadicPt m k) ω = W (dyadicPt m k) ω := by
    intro ω hω
    by_contra h
    exact hω (hNsub h)
  refine ⟨fun t ω => Nᶜ.indicator (B t) ω, ?_, ?_, ?_, ?_, N, hNm, hN0, ?_⟩
  · intro t
    refine Measurable.stronglyMeasurable ?_
    refine measurable_of_tendsto_metrizable (f := fun m : ℕ => Nᶜ.indicator (W (dyadicUp m t)))
      (fun m => (hWm _).indicator hNm.compl) ?_
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ N
    · simp [hω]
    · have hg := hgoodN ω hω
      have : ∀ m : ℕ, Nᶜ.indicator (W (dyadicUp m t)) ω = B (dyadicUp m t) ω := by
        intro m
        simp only [indicator_of_mem (show ω ∈ Nᶜ from hω)]
        exact (hg.2.2 m _).symm
      simp only [this, indicator_of_mem (show ω ∈ Nᶜ from hω)]
      exact (hg.1.tendsto t).comp (tendsto_dyadicUp t)
  · intro ω
    by_cases hω : ω ∈ N
    · simp only [indicator_of_notMem (show ω ∉ Nᶜ from fun h => h hω)]
      exact continuous_const
    · simp only [indicator_of_mem (show ω ∈ Nᶜ from hω)]
      exact (hgoodN ω hω).1
  · intro ω
    by_cases hω : ω ∈ N
    · simp [hω]
    · simp only [indicator_of_mem (show ω ∈ Nᶜ from hω)]
      exact (hgoodN ω hω).2.1
  · have hpre : IsPreBrownianReal (fun t ω => Nᶜ.indicator (B t) ω) P := by
      refine hB.toIsPreBrownianReal.congr fun t => ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
      simp [indicator_of_mem (show ω ∈ Nᶜ from hω)]
    refine ⟨hpre, ae_of_all _ fun ω => ?_⟩
    by_cases hω : ω ∈ N
    · simp only [indicator_of_notMem (show ω ∉ Nᶜ from fun h => h hω)]
      exact continuous_const
    · simp only [indicator_of_mem (show ω ∈ Nᶜ from hω)]
      exact (hgoodN ω hω).1
  · intro ω hω t
    simp [indicator_of_mem (show ω ∈ Nᶜ from hω)]

end Modification

lemma badCells_congr {B B' : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ∀ t, B' t ω = B t ω) (c r : ℝ) :
    badCells B' c r ω = badCells B c r ω := by
  simp only [badCells, hitLE, h]

/-- **[GHS20, `lem-bm-bad-cell`].**  With `T_r` the hitting time of `-r`,
`P[#{j ∈ (0, T_r] : inf_{[j-1,j]} B ≤ c r} > s r²] ≤ a₀ e^{-a₁ s}` for `r ≥ 1`, `s > 0`, with
constants depending only on `c`. -/
theorem bm_bad_cell (c : ℝ) (hc : 0 < c) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ 0 < a₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → ℝ),
        IsBrownianReal B P → ∀ r s : ℝ, 1 ≤ r → 0 < s →
          P {ω | ((⌈s * r ^ 2⌉₊ : ℕ) : ℕ∞) < (badCells B c r ω).encard} ≤
            ENNReal.ofReal (a₀ * Real.exp (-(a₁ * s))) := by
  set qe : ℝ≥0∞ := gaussianReal 0 1 (Ioi (-(1 + c))) with hqe
  set q : ℝ := qe.toReal with hq
  have hqlt : qe < 1 := gaussianReal_one_Ioi_lt_one _
  have hqne : qe ≠ 0 := gaussianReal_one_Ioi_pos _
  have hq0 : 0 < q := ENNReal.toReal_pos hqne (ne_top_of_lt hqlt)
  have hq1 : q < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hqlt
    simpa using this
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have hqeq : qe = ENNReal.ofReal q := (ENNReal.ofReal_toReal (ne_top_of_lt hqlt)).symm
  refine ⟨Real.exp (-2 * Real.log q), -Real.log q / 4, Real.exp_pos _, by linarith, ?_⟩
  intro Ω _ P _ B hB r s hr hs
  obtain ⟨B', hm, hcont, h0, hB', N, hNm, hN0, hBN⟩ := exists_regular_modification hB
  have hr0 : 0 < r := by linarith
  have hsub : {ω | ((⌈s * r ^ 2⌉₊ : ℕ) : ℕ∞) < (badCells B c r ω).encard} ⊆
      {ω | ((⌈s * r ^ 2⌉₊ : ℕ) : ℕ∞) < (badCells B' c r ω).encard} ∪ N := by
    intro ω hω
    by_cases hωN : ω ∈ N
    · exact Or.inr hωN
    · left
      simp only [mem_ofPred_eq] at hω ⊢
      rwa [badCells_congr (hBN ω hωN)]
  have hmain : P {ω | ((⌈s * r ^ 2⌉₊ : ℕ) : ℕ∞) < (badCells B' c r ω).encard} ≤
      ENNReal.ofReal (Real.exp (-2 * Real.log q) * Real.exp (-(-Real.log q / 4 * s))) := by
    rw [← Real.exp_add]
    by_cases hs4 : s < 4
    · refine le_trans prob_le_one ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      nlinarith
    · push Not at hs4
      set m := ⌊s / 4⌋₊ with hmdef
      have hm1 : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
      obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hmle : (m : ℝ) ≤ s / 4 := Nat.floor_le (by positivity)
      have hmgt : s / 4 - 1 < m := by have := Nat.lt_floor_add_one (s / 4); linarith
      have hNle : ((⌈r ^ 2⌉₊ + 2 : ℕ) : ℝ) ≤ 4 * r ^ 2 := by
        have := Nat.ceil_lt_add_one (show 0 ≤ r ^ 2 by positivity)
        push_cast
        nlinarith
      have hcard : (((n + 1) * (⌈r ^ 2⌉₊ + 2) : ℕ) : ℝ) ≤ s * r ^ 2 := by
        have h1 : ((n + 1 : ℕ) : ℝ) ≤ s / 4 := by rw [← hn]; exact hmle
        push_cast at hNle ⊢
        push_cast at h1
        have h2 : (0 : ℝ) ≤ ((⌈r ^ 2⌉₊ : ℝ) + 2) := by positivity
        calc ((n : ℝ) + 1) * (⌈r ^ 2⌉₊ + 2) ≤ s / 4 * (⌈r ^ 2⌉₊ + 2) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ ≤ s / 4 * (4 * r ^ 2) := mul_le_mul_of_nonneg_left hNle (by positivity)
          _ = s * r ^ 2 := by ring
      have hle : (n + 1) * (⌈r ^ 2⌉₊ + 2) ≤ ⌈s * r ^ 2⌉₊ :=
        (Nat.cast_le (α := ℝ)).1 (hcard.trans (Nat.le_ceil _))
      have hsub2 : {ω | ((⌈s * r ^ 2⌉₊ : ℕ) : ℕ∞) < (badCells B' c r ω).encard} ⊆
          {ω | (((n + 1) * (⌈r ^ 2⌉₊ + 2) : ℕ) : ℕ∞) < (badCells B' c r ω).encard} :=
        by
          intro ω hω
          simp only [mem_ofPred_eq] at hω ⊢
          exact lt_of_le_of_lt (by exact_mod_cast hle) hω
      have hbound := measure_badCells_le_regular hB' hm hcont h0 hc hr n
      have hscale : gaussianReal 0 (NNReal.mk (r ^ 2) (sq_nonneg r))
          (Ioi (-((1 + c) * r))) = qe := by
        rw [hqe, show -((1 + c) * r) = r * (-(1 + c)) by ring]
        exact gaussianReal_scale_Ioi hr0 _
      rw [hscale, hqeq, ← ENNReal.ofReal_pow hq0.le] at hbound
      refine (measure_mono hsub2).trans (hbound.trans (ENNReal.ofReal_le_ofReal ?_))
      have h3 : q ^ n = Real.exp ((n : ℝ) * Real.log q) := by
        rw [Real.exp_nat_mul, Real.exp_log hq0]
      rw [h3]
      refine Real.exp_le_exp.2 ?_
      have hnreal : s / 4 - 2 ≤ (n : ℝ) := by
        have : (m : ℝ) = n + 1 := by rw [hn]; push_cast; ring
        linarith
      nlinarith
  calc _ ≤ P ({ω | ((⌈s * r ^ 2⌉₊ : ℕ) : ℕ∞) < (badCells B' c r ω).encard} ∪ N) :=
        measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by rw [hN0, add_zero]; exact hmain

end

end DirectedUST.Infrastructure.Brownian
