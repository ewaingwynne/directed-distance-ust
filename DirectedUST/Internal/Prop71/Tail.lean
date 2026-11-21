module

public import DirectedUST.Internal.Prop35.Reversal
public import DirectedUST.Internal.Prop35.Renewal1
public import DirectedUST.Infrastructure.Walk.StrongMarkov
public import DirectedUST.Frozen.Walk.ListWalkAt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Geometric tail of the number of visits (packet P71d)

`lvlTimes Z` is the set of times `n` at which `L(n) = 0` is the running minimum of the first
coordinate `L`; `walkLaw_lvlAtLeast` is the strong Markov argument `P[at least m + 1 such times] ≤
(3/4)^m` (the first coordinate twin of `Internal.Thm17.GeomTail`).

* `visits xs t₀`: the number of `t ∈ [t₀, n]` with `L(t) = L(t₀)` and `L ≥ L(t₀)` on `[t₀, t]`.
* `visits_tail`: `P[k + 1 ≤ visits (W|[0,n]) t₀] ≤ (3/4)^k` (shift by `t₀`, then the strong Markov
  argument; each block exits with probability `≥ 1/4`).
* `tail_constants`: with `k = ⌈(p+1) log n / log (4/3)⌉₊`, `2k ≤ C log n` and
  `(n+1) (3/4)^k ≤ 2 n^{-p}` for `C = 2(p+1)/log(4/3) + 3`.
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

/-- The times `n` at which `R(n) = 0` is the running minimum of `R`. -/
def lvlTimes (Z : ℕ → Step) : Set ℕ := {n | (walkAt Z n).1 = 0 ∧ ∀ j ≤ n, 0 ≤ (walkAt Z j).1}

theorem walkAt_congr_lt' {Z Z' : ℕ → Step} {n : ℕ} (h : ∀ i < n, Z i = Z' i) :
    walkAt Z n = walkAt Z' n := by
  rw [Prop35.walkAt_eq_sum, Prop35.walkAt_eq_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_ <;>
    rw [h i (Finset.mem_range.1 hi)]

theorem depsBelow_mem_lvlTimes (n : ℕ) : DepsBelow n {Z | n ∈ lvlTimes Z} := by
  intro Z Z' h
  have e : ∀ j ≤ n, walkAt Z j = walkAt Z' j := fun j hj =>
    walkAt_congr_lt' fun i hi => h i (by omega)
  simp only [lvlTimes, Set.mem_ofPred_eq]
  rw [e n le_rfl]
  exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [e j hj]

/-- The predicate for the stopping time: `n ≥ 1` and `R(n) ∈ {0, -1}`. -/
def LvlHit (Z : ℕ → Step) (n : ℕ) : Prop :=
  1 ≤ n ∧ ((walkAt Z n).1 = 0 ∨ (walkAt Z n).1 = -1)

open Classical in
/-- `τ`: the first time `n ≥ 1` with `R(n) ∈ {0, -1}`, `⊤` if there is none. -/
noncomputable def lvlTau (Z : ℕ → Step) : ℕ∞ :=
  if h : ∃ n, LvlHit Z n then ((Nat.find h : ℕ) : ℕ∞) else ⊤

theorem lvlTau_eq_iff (Z : ℕ → Step) (n : ℕ) :
    lvlTau Z = n ↔ LvlHit Z n ∧ ∀ j < n, ¬ LvlHit Z j := by
  classical
  unfold lvlTau
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
  · constructor
    · intro h'; exact absurd h' (by simp)
    · rintro ⟨h1, -⟩; exact absurd ⟨n, h1⟩ h

theorem lvlTau_ne_top_iff (Z : ℕ → Step) : lvlTau Z ≠ ⊤ ↔ ∃ n, LvlHit Z n := by
  classical
  unfold lvlTau
  split_ifs with h
  · simp [h]
  · simp [h]

theorem depsBelow_lvlHit (n : ℕ) : DepsBelow n {Z | LvlHit Z n} := by
  intro Z Z' h
  simp only [LvlHit, Set.mem_ofPred_eq]
  rw [walkAt_congr_lt' h]

theorem isCoordStoppingTime_lvlTau : IsCoordStoppingTime lvlTau := by
  intro n Z Z' h
  have e : ∀ j ≤ n, LvlHit Z j ↔ LvlHit Z' j := fun j hj => by
    have := depsBelow_lvlHit j Z Z' (fun i hi => h i (by omega))
    simpa using this
  simp only [Set.mem_ofPred_eq, lvlTau_eq_iff]
  rw [e n le_rfl]
  exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [e j hj.le]


/-- "At least `m` times of `lvlTimes`" (also true if `lvlTimes` is infinite). -/
def LvlAtLeast (m : ℕ) : Set (ℕ → Step) := {Z | ∃ s : Finset ℕ, m ≤ s.card ∧ ↑s ⊆ lvlTimes Z}

theorem measurableSet_lvlAtLeast (m : ℕ) : MeasurableSet (LvlAtLeast m) := by
  have : LvlAtLeast m = ⋃ s : Finset ℕ, ⋃ (_ : m ≤ s.card), ⋂ n ∈ s, {Z | n ∈ lvlTimes Z} := by
    ext Z
    simp only [LvlAtLeast, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    constructor
    · rintro ⟨s, h1, h2⟩; exact ⟨s, h1, fun n hn => h2 hn⟩
    · rintro ⟨s, h1, h2⟩; exact ⟨s, h1, fun n hn => h2 n hn⟩
  rw [this]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  exact Finset.measurableSet_biInter s fun n _ =>
    Prop35.measurableSet_of_depsBelow (depsBelow_mem_lvlTimes n)

theorem lvlHit_of_mem_lvlTimes {Z : ℕ → Step} {n : ℕ} (hn : n ∈ lvlTimes Z) (h0 : n ≠ 0) :
    LvlHit Z n := ⟨by omega, Or.inl hn.1⟩

theorem lvlAtLeast_subset (m : ℕ) :
    LvlAtLeast (m + 2) ⊆ {Z | Z 0 ≠ Step.n1} ∩ {Z | lvlTau Z ≠ ⊤} ∩
      {Z | shiftN (lvlTau Z).toNat Z ∈ LvlAtLeast (m + 1)} := by
  classical
  rintro Z ⟨s, hs, hsub⟩
  obtain ⟨n, hns, hn0⟩ : ∃ n ∈ s, n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : s ⊆ {0} := fun x hx => by simpa using hcon x hx
    have := Finset.card_le_card this
    simp at this
    omega
  have hn : n ∈ lvlTimes Z := hsub hns
  have hRH : LvlHit Z n := lvlHit_of_mem_lvlTimes hn hn0
  have hex : ∃ n, LvlHit Z n := ⟨n, hRH⟩
  have ht : lvlTau Z = (Nat.find hex : ℕ) :=
    (lvlTau_eq_iff Z _).2 ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have htle : Nat.find hex ≤ n := Nat.find_min' hex hRH
  have hspec := Nat.find_spec hex
  have hge0 : ∀ a, LvlHit Z a → Nat.find hex ≤ a := fun a ha => Nat.find_min' hex ha
  generalize Nat.find hex = t at *
  have htR : (walkAt Z t).1 = 0 := by
    have h1 := hspec.2
    have h2 := hn.2 t htle
    rcases h1 with h1 | h1 <;> omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    have h1 := hn.2 1 (by omega)
    simp [Prop35.walkAt_eq_sum, h, Step.vec] at h1
  · show lvlTau Z ≠ ⊤
    rw [ht]; exact ENat.natCast_ne_top t
  · have htt : (lvlTau Z).toNat = t := by rw [ht]; simp
    show shiftN (lvlTau Z).toNat Z ∈ LvlAtLeast (m + 1)
    rw [htt]
    have hge : ∀ a ∈ s.erase 0, t ≤ a := fun a ha => by
      obtain ⟨ha0, has⟩ := Finset.mem_erase.1 ha
      exact hge0 a (lvlHit_of_mem_lvlTimes (hsub has) ha0)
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
      · rw [Prop35.walkAt_shiftN_fst, show t + (a - t) = a by omega, hmem.1, htR]; simp
      · rw [Prop35.walkAt_shiftN_fst, htR]
        have := hmem.2 (t + j) (by omega)
        omega


theorem walkLaw_ne_n1 : walkLaw {Z : ℕ → Step | Z 0 ≠ Step.n1} = 3 / 4 := by
  have hm : MeasurableSet {Z : ℕ → Step | Z 0 = Step.n1} :=
    Prop35.measurableSet_of_depsBelow (m := 1) fun Z Z' h => by
      simp only [Set.mem_ofPred_eq]; rw [h 0 (by omega)]
  have : {Z : ℕ → Step | Z 0 ≠ Step.n1} = {Z : ℕ → Step | Z 0 = Step.n1}ᶜ := rfl
  rw [this, prob_compl_eq_one_sub hm, Prop35.walkLaw_eval_zero]
  have h4 : (4 : ℝ≥0∞) * 4⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have h3 : (3 : ℝ≥0∞) / 4 + 4⁻¹ = 1 := by
    rw [div_eq_mul_inv, ← h4]
    nth_rewrite 2 [← one_mul (4⁻¹ : ℝ≥0∞)]
    rw [← add_mul]; norm_num
  rw [ENNReal.sub_eq_of_eq_add (by norm_num) h3.symm]

theorem walkLaw_lvlAtLeast (m : ℕ) : walkLaw (LvlAtLeast (m + 1)) ≤ ((3 : ℝ≥0∞) / 4) ^ m := by
  induction m with
  | zero => simpa using prob_le_one
  | succ m ih =>
    have hA : ∀ n : ℕ, DepsBelow n ({Z : ℕ → Step | Z 0 ≠ Step.n1} ∩ {ω | lvlTau ω = n}) := by
      intro n Z Z' h
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have key : ∀ W : ℕ → Step, lvlTau W ≠ ((0 : ℕ) : ℕ∞) := fun W hW =>
          absurd ((lvlTau_eq_iff W 0).1 hW).1.1 (by omega)
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h' => absurd h'.2 (key Z), fun h' => absurd h'.2 (key Z')⟩
      · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [h 0 hpos]
        exact and_congr_right fun _ => isCoordStoppingTime_lvlTau n Z Z' h
    have hSM := strongMarkov_inter uniformStep (τ := lvlTau)
      (A := {Z : ℕ → Step | Z 0 ≠ Step.n1}) (B := LvlAtLeast (m + 1)) hA (measurableSet_lvlAtLeast _)
    have hSM' : walkLaw ({Z : ℕ → Step | Z 0 ≠ Step.n1} ∩ {ω | lvlTau ω ≠ ⊤} ∩
        {ω | shiftN (lvlTau ω).toNat ω ∈ LvlAtLeast (m + 1)}) =
        walkLaw ({Z : ℕ → Step | Z 0 ≠ Step.n1} ∩ {ω | lvlTau ω ≠ ⊤}) * walkLaw (LvlAtLeast (m + 1)) :=
      hSM
    calc walkLaw (LvlAtLeast (m + 1 + 1))
        ≤ walkLaw ({Z : ℕ → Step | Z 0 ≠ Step.n1} ∩ {ω | lvlTau ω ≠ ⊤} ∩
          {ω | shiftN (lvlTau ω).toNat ω ∈ LvlAtLeast (m + 1)}) := measure_mono (lvlAtLeast_subset m)
      _ = _ := hSM'
      _ ≤ (3 / 4) * ((3 : ℝ≥0∞) / 4) ^ m := by
        refine mul_le_mul' ?_ ih
        exact (measure_mono Set.inter_subset_left).trans walkLaw_ne_n1.le
      _ = ((3 : ℝ≥0∞) / 4) ^ (m + 1) := by rw [pow_succ']



/-! ### Visits -/

/-- The first coordinate `L` of the walk `xs` at time `t`. -/
def Lpos (xs : List Step) (t : ℕ) : ℤ := (listWalkAt xs t).1

/-- `visits xs t₀`: the number of times `t ∈ [t₀, |xs|]` with `L(t) = L(t₀)` and `L ≥ L(t₀)` on
`[t₀, t]`; it depends only on the increments after `t₀`. -/
def visits (xs : List Step) (t₀ : ℕ) : ℕ :=
  ((Finset.Icc t₀ xs.length).filter fun t =>
    Lpos xs t = Lpos xs t₀ ∧ ∀ r ∈ Finset.Icc t₀ t, Lpos xs t₀ ≤ Lpos xs r).card

theorem prefixList_length' (Z : ℕ → Step) (n : ℕ) : (prefixList Z n).length = n := by
  simp [prefixList]

theorem prefixList_take' (Z : ℕ → Step) {n j : ℕ} (hj : j ≤ n) :
    (prefixList Z n).take j = prefixList Z j := by
  unfold prefixList
  rw [← List.map_take, List.take_range, Nat.min_eq_left hj]

theorem Lpos_prefixList (Z : ℕ → Step) {n j : ℕ} (hj : j ≤ n) :
    Lpos (prefixList Z n) j = (walkAt Z j).1 := by
  unfold Lpos listWalkAt walkAt
  rw [prefixList_take' Z hj]

theorem visits_subset (n t₀ k : ℕ) :
    {ω : ℕ → Step | k + 1 ≤ visits (prefixList ω n) t₀} ⊆
      shiftN t₀ ⁻¹' LvlAtLeast (k + 1) := by
  intro ω hω
  have hω' : k + 1 ≤ visits (prefixList ω n) t₀ := hω
  unfold visits at hω'
  rw [prefixList_length'] at hω'
  set F := (Finset.Icc t₀ n).filter fun t =>
    Lpos (prefixList ω n) t = Lpos (prefixList ω n) t₀ ∧
      ∀ r ∈ Finset.Icc t₀ t, Lpos (prefixList ω n) t₀ ≤ Lpos (prefixList ω n) r with hF
  have hmem : ∀ t ∈ F, t₀ ≤ t ∧ t ≤ n ∧ Lpos (prefixList ω n) t = Lpos (prefixList ω n) t₀ ∧
      ∀ r ∈ Finset.Icc t₀ t, Lpos (prefixList ω n) t₀ ≤ Lpos (prefixList ω n) r := by
    intro t ht
    rw [hF, Finset.mem_filter, Finset.mem_Icc] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2.1, ht.2.2⟩
  refine ⟨F.image (· - t₀), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hω'
    · intro a ha b hb hab
      have h1 := (hmem a ha).1
      have h2 := (hmem b hb).1
      simp only at hab
      omega
  · intro j hj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    obtain ⟨h1, h2, h3, h4⟩ := hmem t ht
    rw [Lpos_prefixList ω h2, Lpos_prefixList ω (by omega : t₀ ≤ n)] at h3
    refine ⟨?_, fun i hi => ?_⟩
    · rw [Prop35.walkAt_shiftN_fst, show t₀ + (t - t₀) = t by omega, h3]; simp
    · rw [Prop35.walkAt_shiftN_fst]
      have := h4 (t₀ + i) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      rw [Lpos_prefixList ω (by omega : t₀ + i ≤ n), Lpos_prefixList ω (by omega : t₀ ≤ n)] at this
      omega

/-- **Geometric tail of the visit count** (shift by `t₀`, then the strong Markov argument). -/
theorem visits_tail (n t₀ k : ℕ) :
    walkLaw.real {ω : ℕ → Step | k + 1 ≤ visits (prefixList ω n) t₀} ≤ (3 / 4 : ℝ) ^ k := by
  have hmp := measurePreserving_shiftN uniformStep t₀
  have hm : MeasurableSet (LvlAtLeast (k + 1)) := measurableSet_lvlAtLeast _
  have h1 : walkLaw {ω : ℕ → Step | k + 1 ≤ visits (prefixList ω n) t₀} ≤ ((3 : ℝ≥0∞) / 4) ^ k := by
    calc walkLaw {ω : ℕ → Step | k + 1 ≤ visits (prefixList ω n) t₀}
        ≤ walkLaw (shiftN t₀ ⁻¹' LvlAtLeast (k + 1)) := measure_mono (visits_subset n t₀ k)
      _ = walkLaw (LvlAtLeast (k + 1)) := hmp.measure_preimage hm.nullMeasurableSet
      _ ≤ _ := walkLaw_lvlAtLeast k
  have := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by norm_num))) h1
  simpa [Measure.real, ENNReal.toReal_pow, ENNReal.toReal_div] using this


/-! ### Constants -/

/-- The constants of the degree tail: with `k = ⌈(p+1) log n / log (4/3)⌉₊` we have `2k ≤ C log n`
and `(n+1) (3/4)^k ≤ 2 n^{-p}`. -/
theorem tail_constants (p : ℝ) (hp : 0 ≤ p) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
    k = ⌈(p + 1) * Real.log n / Real.log (4 / 3)⌉₊ →
      ((2 * k : ℕ) : ℝ) ≤ C * Real.log n ∧
        ((n : ℝ) + 1) * (3 / 4 : ℝ) ^ k ≤ 2 * (n : ℝ) ^ (-p) := by
  have hl : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨2 * (p + 1) / Real.log (4 / 3) + 3, by positivity, fun n hn k hk => ?_⟩
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 2 / 3 ≤ Real.log n := by
    have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn1
    have := Real.log_two_gt_d9
    linarith
  have hlogn0 : 0 ≤ Real.log n := by linarith
  set x := (p + 1) * Real.log n / Real.log (4 / 3) with hx
  have hx0 : 0 ≤ x := by positivity
  constructor
  · have h1 : (k : ℝ) < x + 1 := by rw [hk]; exact Nat.ceil_lt_add_one hx0
    have h2 : (2 * (p + 1) / Real.log (4 / 3)) * Real.log n = 2 * x := by
      rw [hx]; field_simp
    push_cast
    nlinarith [h2]
  · have hkx : x ≤ k := by rw [hk]; exact Nat.le_ceil x
    have h3 : (3 / 4 : ℝ) ^ k ≤ (n : ℝ) ^ (-(p + 1)) := by
      calc (3 / 4 : ℝ) ^ k = (3 / 4 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (3 / 4 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hkx
        _ = (n : ℝ) ^ (-(p + 1)) := by
          have hlog : Real.log (3 / 4) = -Real.log (4 / 3) := by
            rw [← Real.log_inv]; norm_num
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
            Real.rpow_def_of_pos hn0, hlog, hx]
          congr 1
          field_simp
    have h4 : (n : ℝ) ^ (-(p + 1)) = (n : ℝ) ^ (-p) * (n : ℝ)⁻¹ := by
      rw [show -(p + 1) = -p + (-1) by ring, Real.rpow_add hn0, Real.rpow_neg_one]
    have h5 : 0 ≤ (n : ℝ) ^ (-p) := by positivity
    calc ((n : ℝ) + 1) * (3 / 4 : ℝ) ^ k ≤ ((n : ℝ) + 1) * ((n : ℝ) ^ (-p) * (n : ℝ)⁻¹) := by
          rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (n : ℝ) ^ (-p) * (1 + (n : ℝ)⁻¹) := by field_simp
      _ ≤ (n : ℝ) ^ (-p) * 2 := by
          have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) h5
      _ = 2 * (n : ℝ) ^ (-p) := by ring

end DirectedUST.Internal
