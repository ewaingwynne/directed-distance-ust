module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Generic analysis for the scale arguments of Section 7.3 (packet T1)

* `exp_neg_logpow_isBigO`: `exp (-c ((log n)^{5/3})^{3/4}) = O(n^{-p})` (7.22).
* `union_windows_upper`: the union bound over all windows `0 ≤ i < j ≤ c n` (7.25), (7.32), with the
  uniformity repair (windows of length at most `n^{1/3} (log n)^8` are null).
* `block_lower`: the `⌊(log n)²⌋` independent blocks, each of probability at most `1/2`
  (7.31), (7.33).
* `cond_bound`: conditioning on an event of probability at least `c` costs a factor `1/c`.
* `chain_up_arith`, `chain_low_arith`: the exponent bookkeeping in `ℝ≥0∞` of (7.23)-(7.24),
  (7.27)-(7.28).
-/

@[expose] public section

namespace DirectedUST.Mated

open MeasureTheory ProbabilityTheory Filter Asymptotics Finset
open scoped ENNReal Topology

/-- The natural-number casts of `log` tend to infinity. -/
theorem tendsto_log_natCast : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `L ^ s` is eventually (in `n`) at least `K`, with `L = log n`, for `s > 0`. -/
theorem eventually_le_log_rpow (K s : ℝ) (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, K ≤ Real.log (n : ℝ) ^ s :=
  ((tendsto_rpow_atTop hs).comp tendsto_log_natCast).eventually_ge_atTop K

/-- **(7.22)**: `exp (-c ((log n)^{5/3})^{3/4}) = O(n^{-p})`. -/
theorem exp_neg_logpow_isBigO {c : ℝ} (hc : 0 < c) (p : ℝ) :
    (fun n : ℕ => Real.exp (-(c * (((Real.log (n : ℝ)) ^ (5 / 3 : ℝ)) ^ (3 / 4 : ℝ)))))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-p)) := by
  have h1 : ∀ᶠ n : ℕ in atTop, p / c ≤ Real.log (n : ℝ) ^ (1 / 4 : ℝ) :=
    eventually_le_log_rpow _ _ (by norm_num)
  have h2 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  refine IsBigO.of_bound 1 ?_
  filter_upwards [h1, h2, eventually_ge_atTop 3] with n hn hn1 hn3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have e1 : ((Real.log (n : ℝ)) ^ (5 / 3 : ℝ)) ^ (3 / 4 : ℝ) = Real.log (n : ℝ) ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_mul hL]; norm_num
  have e2 : Real.log (n : ℝ) ^ (5 / 4 : ℝ) = Real.log (n : ℝ) * Real.log (n : ℝ) ^ (1 / 4 : ℝ) := by
    conv_lhs => rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num]
    by_cases h0 : Real.log (n : ℝ) = 0
    · rw [h0, Real.zero_rpow (by norm_num)]; simp
    · rw [Real.rpow_add (lt_of_le_of_ne hL (Ne.symm h0)), Real.rpow_one]
  have e3 : (n : ℝ) ^ (-p) = Real.exp (-(p * Real.log (n : ℝ))) := by
    rw [Real.rpow_def_of_pos hn0]; ring_nf
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), e3,
    one_mul, e1, e2]
  apply Real.exp_le_exp.2
  have hcl : p ≤ c * Real.log (n : ℝ) ^ (1 / 4 : ℝ) := by
    have := (div_le_iff₀ hc).1 hn; linarith
  nlinarith [hcl, hL]


/-- Conditioning on an event of probability at least `c > 0` costs at most a factor `1/c`. -/
theorem cond_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D Bad : Set Ω) (hD : MeasurableSet D) {c : ℝ} (hc : 0 < c) (hDlow : c ≤ P.real D) :
    (P[|D]).real Bad ≤ P.real Bad / c := by
  have hPD : 0 < P.real D := lt_of_lt_of_le hc hDlow
  have h1 : (P[|D]).real Bad = (P.real D)⁻¹ * P.real (D ∩ Bad) := by
    simp only [Measure.real, cond_apply hD, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  have h2 : P.real (D ∩ Bad) ≤ P.real Bad := measureReal_mono Set.inter_subset_right
  have h3 : (P.real D)⁻¹ ≤ c⁻¹ := inv_anti₀ hc hDlow
  calc (P.real D)⁻¹ * P.real (D ∩ Bad) ≤ c⁻¹ * P.real Bad :=
        mul_le_mul h3 h2 measureReal_nonneg (inv_nonneg.2 hc.le)
    _ = P.real Bad / c := by rw [div_eq_inv_mul]

/-- **(7.31)/(7.33)**: `⌊(log n)²⌋` blocks, each of probability at most `1/2`, with the product
bound, give `O(n^{-p})`. -/
theorem block_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Bad : ℕ → Set Ω) (F : ℕ → ℕ → Set Ω) (p : ℝ) (N : ℕ)
    (hsub : ∀ n : ℕ, Bad n ⊆ ⋂ a ∈ Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, F n a)
    (hmul : ∀ n : ℕ, P.real (⋂ a ∈ Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, F n a) ≤
      ∏ a ∈ Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, P.real (F n a))
    (hhalf : ∀ n : ℕ, N ≤ n → ∀ a ∈ Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, P.real (F n a) ≤ 1 / 2) :
    (fun n : ℕ => P.real (Bad n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-p)) := by
  have hev : ∀ᶠ n : ℕ in atTop, p + 1 ≤ Real.log (n : ℝ) * Real.log 2 := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := (tendsto_log_natCast.atTop_mul_const h2).eventually_ge_atTop (p + 1)
    exact this
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hev, eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hnN hn1
  set k := ⌊(Real.log (n : ℝ)) ^ 2⌋₊ with hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hb1 : P.real (Bad n) ≤ (1 / 2 : ℝ) ^ k := by
    calc P.real (Bad n) ≤ P.real (⋂ a ∈ Icc 1 k, F n a) := measureReal_mono (hsub n)
      _ ≤ ∏ a ∈ Icc 1 k, P.real (F n a) := hmul n
      _ ≤ ∏ a ∈ Icc 1 k, (1 / 2 : ℝ) :=
          Finset.prod_le_prod₀ (fun a _ => measureReal_nonneg) (fun a ha => hhalf n hnN a ha)
      _ = (1 / 2 : ℝ) ^ k := by simp
  -- (1/2)^k ≤ 2 * n^{-p}
  have hk1 : (Real.log (n : ℝ)) ^ 2 < k + 1 := Nat.lt_floor_add_one _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
    have h2 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [one_div, inv_pow, h2, Real.exp_neg]
  have e3 : (n : ℝ) ^ (-p) = Real.exp (-(p * Real.log (n : ℝ))) := by
    rw [Real.rpow_def_of_pos hn0]; ring_nf
  have hexp : -((k : ℝ) * Real.log 2) ≤ Real.log 2 + -(p * Real.log (n : ℝ)) := by
    have h3 : (Real.log (n : ℝ)) ^ 2 * Real.log 2 ≥ (p + 1) * Real.log (n : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hn hL]
    nlinarith [mul_lt_mul_of_pos_right hk1 hlog2]
  have hfin : (1 / 2 : ℝ) ^ k ≤ 2 * (n : ℝ) ^ (-p) := by
    rw [e1, e3]
    calc Real.exp (-((k : ℝ) * Real.log 2)) ≤ Real.exp (Real.log 2 + -(p * Real.log (n : ℝ))) :=
          Real.exp_le_exp.2 hexp
      _ = 2 * Real.exp (-(p * Real.log (n : ℝ))) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]
  exact hb1.trans hfin


/-- **(7.25)/(7.32)**: the union bound over all windows `0 ≤ i < j ≤ c n`. Windows of length at most
`n^{1/3} (log n)^8` are null; longer windows have probability `≤ C m^{-3(p+2)}`, and
`m > n^{1/3}`. -/
theorem union_windows_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℕ) (E : ℕ → ℕ → ℕ → Set Ω) (p C : ℝ) (hp : 0 < p) (N : ℕ)
    (hsmall : ∀ n i j : ℕ, i < j → j ≤ c * n →
      ((j - i : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8 → P (E n i j) = 0)
    (hbig : ∀ n i j : ℕ, i < j → j ≤ c * n → N ≤ j - i →
      P.real (E n i j) ≤ C * ((j - i : ℕ) : ℝ) ^ (-(3 * (p + 2)))) :
    (fun n : ℕ => P.real (⋃ i ∈ range (c * n + 1), ⋃ j ∈ range (c * n + 1), ⋃ (_ : i < j),
        E n i j)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-p)) := by
  classical
  have hlog1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := tendsto_log_natCast.eventually_ge_atTop 1
  refine IsBigO.of_bound (((c : ℝ) + 1) ^ 2 * |C|) ?_
  filter_upwards [hlog1, eventually_ge_atTop (N ^ 3), eventually_ge_atTop 1] with n hnl hnN hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set S : Finset (ℕ × ℕ) :=
    (range (c * n + 1) ×ˢ range (c * n + 1)).filter (fun q => q.1 < q.2) with hS
  have hU : (⋃ i ∈ range (c * n + 1), ⋃ j ∈ range (c * n + 1), ⋃ (_ : i < j), E n i j) =
      ⋃ q ∈ S, E n q.1 q.2 := by
    ext ω
    simp only [Set.mem_iUnion, hS, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨i, hi, j, hj, hij, h⟩
      exact ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, h⟩
    · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, h⟩
      exact ⟨i, hi, j, hj, hij, h⟩
  rw [hU]
  -- the per-window bound
  have hterm : ∀ q ∈ S, P.real (E n q.1 q.2) ≤ |C| * (n : ℝ) ^ (-(p + 2)) := by
    intro q hq
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨⟨hi, hj⟩, hij⟩ := hq
    have hjc : q.2 ≤ c * n := by omega
    have hrhs : 0 ≤ |C| * (n : ℝ) ^ (-(p + 2)) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hn0.le _)
    by_cases hm : ((q.2 - q.1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8
    · have := hsmall n q.1 q.2 hij hjc hm
      rw [Measure.real, this]; simpa using hrhs
    · rw [not_le] at hm
      have hn13 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
      have hT : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8 := by
        have : (1 : ℝ) ≤ (Real.log n) ^ 8 := one_le_pow₀ hnl
        nlinarith
      have hmn : (n : ℝ) ^ (1 / 3 : ℝ) < ((q.2 - q.1 : ℕ) : ℝ) := lt_of_le_of_lt hT hm
      have hNm : N ≤ q.2 - q.1 := by
        have h1 : (N : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          have h3 : ((N : ℝ) ^ 3) ≤ (n : ℝ) := by exact_mod_cast hnN
          calc (N : ℝ) = (((N : ℝ) ^ 3)) ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
            _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow (by positivity) h3 (by norm_num)
        exact_mod_cast (h1.trans hmn.le)
      refine (hbig n q.1 q.2 hij hjc hNm).trans ?_
      have hmpos : (0 : ℝ) < ((q.2 - q.1 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hmn.le
      have hpow : ((q.2 - q.1 : ℕ) : ℝ) ^ (-(3 * (p + 2))) ≤ (n : ℝ) ^ (-(p + 2)) := by
        calc ((q.2 - q.1 : ℕ) : ℝ) ^ (-(3 * (p + 2)))
            ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(3 * (p + 2))) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hmn.le (by linarith)
          _ = (n : ℝ) ^ (-(p + 2)) := by
              rw [← Real.rpow_mul hn0.le]; congr 1; ring
      calc C * ((q.2 - q.1 : ℕ) : ℝ) ^ (-(3 * (p + 2)))
          ≤ |C| * ((q.2 - q.1 : ℕ) : ℝ) ^ (-(3 * (p + 2))) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hmpos.le _)
        _ ≤ |C| * (n : ℝ) ^ (-(p + 2)) := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  have hsum : P.real (⋃ q ∈ S, E n q.1 q.2) ≤ (S.card : ℝ) * (|C| * (n : ℝ) ^ (-(p + 2))) := by
    refine (measureReal_biUnion_finset_le S _).trans ?_
    calc ∑ q ∈ S, P.real (E n q.1 q.2) ≤ ∑ q ∈ S, |C| * (n : ℝ) ^ (-(p + 2)) :=
          Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (|C| * (n : ℝ) ^ (-(p + 2))) := by simp
  have hcard : (S.card : ℝ) ≤ ((c : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 := by
    have h1 : S.card ≤ (c * n + 1) * (c * n + 1) := by
      calc S.card ≤ (range (c * n + 1) ×ˢ range (c * n + 1)).card := Finset.card_filter_le _ _
        _ = _ := by simp
    have h2 : ((c * n + 1) * (c * n + 1) : ℕ) ≤ (c + 1) ^ 2 * n ^ 2 := by
      have : c * n + 1 ≤ (c + 1) * n := by nlinarith
      calc (c * n + 1) * (c * n + 1) ≤ ((c + 1) * n) * ((c + 1) * n) := Nat.mul_le_mul this this
        _ = (c + 1) ^ 2 * n ^ 2 := by ring
    exact_mod_cast h1.trans h2
  have hnp : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(p + 2)) = (n : ℝ) ^ (-p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0]; congr 1; push_cast; ring
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]
  calc P.real (⋃ q ∈ S, E n q.1 q.2) ≤ (S.card : ℝ) * (|C| * (n : ℝ) ^ (-(p + 2))) := hsum
    _ ≤ (((c : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2) * (|C| * (n : ℝ) ^ (-(p + 2))) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hn0.le _))
    _ = ((c : ℝ) + 1) ^ 2 * |C| * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-(p + 2))) := by ring
    _ = ((c : ℝ) + 1) ^ 2 * |C| * (n : ℝ) ^ (-p) := by rw [hnp]


/-- A value below `ofReal A` is `ofReal r` with `0 ≤ r < A`. -/
theorem exists_ofReal_of_lt {x : ℝ≥0∞} {A : ℝ} (h : x < ENNReal.ofReal A) :
    ∃ r : ℝ, 0 ≤ r ∧ r < A ∧ x = ENNReal.ofReal r := by
  have hx : x ≠ ⊤ := ne_top_of_lt h
  refine ⟨x.toReal, ENNReal.toReal_nonneg, ?_, (ENNReal.ofReal_toReal hx).symm⟩
  have := (ENNReal.ofReal_toReal hx).symm ▸ h
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 this)

/-- The real core of `chain_up_arith`. -/
theorem chain_up_core {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') {L M : ℝ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (ht : 2 * (c * c') < L ^ (1 / 12 : ℝ)) :
    c * L ^ 3 * (c' * L * (M * L ^ (11 / 3 : ℝ) + 1)) < M * L ^ (31 / 4 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ (31 / 4 : ℝ) = L ^ (23 / 3 : ℝ) * L ^ (1 / 12 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have h2 : L ^ 3 * L = L ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have h3 : L ^ (23 / 3 : ℝ) = L ^ (4 : ℝ) * L ^ (11 / 3 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have h4 : L ^ (4 : ℝ) ≤ L ^ (23 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hX : 0 < L ^ (23 / 3 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hκ : 0 < c * c' := mul_pos hc hc'
  have e : c * L ^ 3 * (c' * L * (M * L ^ (11 / 3 : ℝ) + 1)) =
      (c * c') * (L ^ (4 : ℝ) * (M * L ^ (11 / 3 : ℝ) + 1)) := by
    rw [← h2]; ring
  rw [e, h1]
  have h5 : L ^ (4 : ℝ) * (M * L ^ (11 / 3 : ℝ) + 1) ≤ 2 * (M * L ^ (23 / 3 : ℝ)) := by
    rw [h3]
    have : L ^ (4 : ℝ) ≤ M * (L ^ (4 : ℝ) * L ^ (11 / 3 : ℝ)) := by
      have h6 : 1 ≤ L ^ (11 / 3 : ℝ) := Real.one_le_rpow hL (by norm_num)
      have h7 : L ^ (4 : ℝ) ≤ L ^ (4 : ℝ) * L ^ (11 / 3 : ℝ) := by
        have := Real.rpow_nonneg hL0.le (4 : ℝ); nlinarith
      nlinarith
    nlinarith
  have h8 : 0 < M * L ^ (23 / 3 : ℝ) := by positivity
  calc (c * c') * (L ^ (4 : ℝ) * (M * L ^ (11 / 3 : ℝ) + 1))
      ≤ (c * c') * (2 * (M * L ^ (23 / 3 : ℝ))) := mul_le_mul_of_nonneg_left h5 hκ.le
    _ < (L ^ (1 / 12 : ℝ)) * (M * L ^ (23 / 3 : ℝ)) := by nlinarith
    _ = M * (L ^ (23 / 3 : ℝ) * L ^ (1 / 12 : ℝ)) := by ring

/-- **(7.23)-(7.24)** exponent bookkeeping: `4 + 11/3 = 23/3 < 31/4`. -/
theorem chain_up_arith (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ x : ℝ≥0∞,
      x < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (11 / 3 : ℝ)) →
      ENNReal.ofReal (c * Real.log m ^ 3) * (ENNReal.ofReal (c' * Real.log m) * (x + 1)) <
        ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) := by
  have h1 : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (m : ℝ) := tendsto_log_natCast.eventually_ge_atTop 1
  have h2 : ∀ᶠ m : ℕ in atTop, 2 * (c * c') < Real.log (m : ℝ) ^ (1 / 12 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
      tendsto_log_natCast).eventually_gt_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop 1)))
  refine ⟨N, fun m hm x hx => ?_⟩
  obtain ⟨hL, ht, hm1⟩ := hN m hm
  obtain ⟨r, hr0, hrA, rfl⟩ := exists_ofReal_of_lt hx
  have hM : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hm1) (by norm_num)
  have hL0 : (0 : ℝ) < Real.log m := by linarith
  have hcore := chain_up_core hc hc' hL hM ht
  have ha : 0 ≤ c * Real.log m ^ 3 := by positivity
  have hb : 0 ≤ c' * Real.log m := by positivity
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hr0 zero_le_one,
    ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul ha]
  rw [ENNReal.ofReal_lt_ofReal_iff (by
    have := Real.rpow_pos_of_pos hL0 (31 / 4 : ℝ)
    have : (0 : ℝ) < (m : ℝ) ^ (1 / 3 : ℝ) := by linarith
    positivity)]
  have hr1 : r + 1 ≤ (m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (11 / 3 : ℝ) + 1 := by linarith
  calc c * Real.log m ^ 3 * (c' * Real.log m * (r + 1))
      ≤ c * Real.log m ^ 3 * (c' * Real.log m *
          ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (11 / 3 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 hb) ha
    _ < _ := hcore


/-- The real core of `chain_low_arith`. -/
theorem chain_low_core {c A : ℝ} (hc : 1 ≤ c) (hA : 1 < A) {L M r : ℝ} (hL : 1 ≤ L)
    (hM : 2 * A ≤ M) (hw : 2 * A * c ≤ L ^ (5 / 4 : ℝ)) (hr : A⁻¹ * M - 1 ≤ r) :
    M * L ^ (-(17 / 4) : ℝ) ≤ c⁻¹ * (L ^ 3)⁻¹ * r := by
  have hL0 : 0 < L := by linarith
  have hA0 : 0 < A := by linarith
  have hc0 : 0 < c := by linarith
  have e : L ^ (-(17 / 4) : ℝ) = (L ^ 3)⁻¹ * (L ^ (5 / 4 : ℝ))⁻¹ := by
    have : L ^ (-(17 / 4) : ℝ) = L ^ (-(3 : ℝ) + -(5 / 4 : ℝ)) := by norm_num
    rw [this, Real.rpow_add hL0, Real.rpow_neg hL0.le, Real.rpow_neg hL0.le]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hq : 0 < (L ^ 3)⁻¹ := by positivity
  have hw0 : 0 < L ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hr2 : M / (2 * A) ≤ r := by
    have h1 : 1 ≤ M / (2 * A) := by rw [le_div_iff₀ (by positivity)]; linarith
    have : A⁻¹ * M - 1 ≥ M / (2 * A) := by
      have : A⁻¹ * M = 2 * (M / (2 * A)) := by field_simp
      linarith
    linarith
  have h3 : M * (L ^ (5 / 4 : ℝ))⁻¹ ≤ c⁻¹ * r := by
    have h4 : (L ^ (5 / 4 : ℝ))⁻¹ ≤ (2 * A * c)⁻¹ := inv_anti₀ (by positivity) hw
    have hM0 : 0 ≤ M := by linarith
    calc M * (L ^ (5 / 4 : ℝ))⁻¹ ≤ M * (2 * A * c)⁻¹ := mul_le_mul_of_nonneg_left h4 hM0
      _ = c⁻¹ * (M / (2 * A)) := by field_simp
      _ ≤ c⁻¹ * r := mul_le_mul_of_nonneg_left hr2 (inv_nonneg.2 hc0.le)
  rw [e]
  calc M * ((L ^ 3)⁻¹ * (L ^ (5 / 4 : ℝ))⁻¹) = (L ^ 3)⁻¹ * (M * (L ^ (5 / 4 : ℝ))⁻¹) := by ring
    _ ≤ (L ^ 3)⁻¹ * (c⁻¹ * r) := mul_le_mul_of_nonneg_left h3 hq.le
    _ = c⁻¹ * (L ^ 3)⁻¹ * r := by ring

/-- **(7.27)-(7.28)** exponent bookkeeping: `(log m)^{-17/4}` against `(log m)^{-3}`. -/
theorem chain_low_arith (c A : ℝ) (hc : 1 ≤ c) (hA : 1 < A) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ x : ℝ≥0∞,
      ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤ x →
      ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ)) ≤
        ENNReal.ofReal (c⁻¹ * (Real.log m ^ 3)⁻¹) * x := by
  have h1 : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (m : ℝ) := tendsto_log_natCast.eventually_ge_atTop 1
  have h2 : ∀ᶠ m : ℕ in atTop, 2 * A * c ≤ Real.log (m : ℝ) ^ (5 / 4 : ℝ) :=
    eventually_le_log_rpow _ _ (by norm_num)
  have h3 : ∀ᶠ m : ℕ in atTop, 2 * A ≤ (m : ℝ) ^ (1 / 3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨N, fun m hm x hx => ?_⟩
  obtain ⟨hL, hw, hM⟩ := hN m hm
  have hL0 : (0 : ℝ) < Real.log m := by linarith
  have hcpos : 0 < c⁻¹ * (Real.log m ^ 3)⁻¹ := by
    have : (0 : ℝ) < c := by linarith
    positivity
  by_cases hxt : x = ⊤
  · rw [hxt, ENNReal.mul_top (by simpa using hcpos)]; exact le_top
  · have hx0 : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hxt).symm
    rw [hx0, ← ENNReal.ofReal_mul hcpos.le]
    rw [hx0] at hx
    have hr := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hx
    exact ENNReal.ofReal_le_ofReal (chain_low_core hc hA hL hM hw hr)

end DirectedUST.Mated
