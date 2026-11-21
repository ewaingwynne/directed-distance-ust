module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Basic

import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal
import Mathlib.Tactic.Positivity

/-!
# Heavy-tailed FCLT: origin decomposition and measurability (packet F1)

The scaling path of the two-sided walk `S = twoSidedWalk ξ` equals the glue of the two rescaled
half-line paths of `ξ(· + 1)` and `-ξ(-(· + 1))`, up to the constant `(k+1)^{-2/3} ξ 0` on `t < 0`
(`glue_apply_sub_scalingPathR`); hence the local J1 distance is at most `(k+1)^{-2/3} |ξ 0|`
(`dist_scalingPathR_glue_le`).  Also: `measurable_scalingPathR`.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open DirectedDistances.Probability
open scoped Topology

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- The whole-line local J1 distance is bounded by the uniform distance. -/
theorem dist_wholeLine_le_of_forall {f g : WholeLineCadlag} {δ : ℝ}
    (h : ∀ t, |f.1 t - g.1 t| ≤ δ) : dist f g ≤ δ := by
  change wholeLineLocalJ1Distance f g ≤ δ
  unfold wholeLineLocalJ1Distance
  have hterm : ∀ m : ℕ, wholeLineLocalJ1Term m f g ≤ (1 / 2 : ℝ) ^ (m + 1) * δ := by
    intro m
    unfold wholeLineLocalJ1Term
    refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity)
    unfold wholeLineJ1WindowDistance
    refine (j1WindowDist_le_sup_dist _ _ _).trans ?_
    have : Nonempty (J1Window (2 * ((m : ℝ) + 1))) := ⟨⟨0, le_rfl, by positivity⟩⟩
    refine ciSup_le fun u => ?_
    show |wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) * f.1 ((u : ℝ) - ((m : ℝ) + 1)) -
      wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) * g.1 ((u : ℝ) - ((m : ℝ) + 1))| ≤ δ
    rw [← mul_sub, abs_mul]
    have h0 : 0 ≤ wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) := by
      unfold wholeLineJ1Cutoff; exact le_max_left _ _
    have h1 : wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) ≤ 1 := by
      unfold wholeLineJ1Cutoff
      exact max_le (by norm_num) ((min_le_left _ _))
    rw [abs_of_nonneg h0]
    calc _ ≤ 1 * δ := mul_le_mul h1 (h _) (abs_nonneg _) (by norm_num)
      _ = δ := one_mul δ
  have hnn : ∀ m : ℕ, 0 ≤ wholeLineLocalJ1Term m f g := fun m => by
    unfold wholeLineLocalJ1Term
    refine mul_nonneg (by positivity) (le_min (by norm_num) ?_)
    exact j1WindowDist_nonneg _ _ _
  have hgeo : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) := by
    simpa [Nat.add_comm] using
      (summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) 1).mpr summable_geometric_two
  have hsum : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num
  calc ∑' m, wholeLineLocalJ1Term m f g ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * δ := by
        refine Summable.tsum_le_tsum hterm ?_ ?_
        · exact Summable.of_nonneg_of_le hnn hterm (hgeo.mul_right δ)
        · exact hgeo.mul_right δ
    _ = δ := by
        rw [tsum_mul_right, hsum, one_mul]


/-- Partial sums of the geometric weights. -/
theorem sum_range_half_pow (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The `m`th local J1 term is at most `(1/2)^{m+1} δ` when the paths are `δ`-close on `|t| ≤ m + 1`. -/
theorem wholeLineLocalJ1Term_le {f g : WholeLineCadlag} {δ : ℝ} (m : ℕ)
    (h : ∀ t : ℝ, |t| < (m : ℝ) + 1 → |f.1 t - g.1 t| ≤ δ) (hδ : 0 ≤ δ) :
    wholeLineLocalJ1Term m f g ≤ (1 / 2 : ℝ) ^ (m + 1) * δ := by
  unfold wholeLineLocalJ1Term
  refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity)
  unfold wholeLineJ1WindowDistance
  refine (j1WindowDist_le_sup_dist _ _ _).trans ?_
  have : Nonempty (J1Window (2 * ((m : ℝ) + 1))) := ⟨⟨0, le_rfl, by positivity⟩⟩
  refine ciSup_le fun u => ?_
  show |wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) * f.1 ((u : ℝ) - ((m : ℝ) + 1)) -
    wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) * g.1 ((u : ℝ) - ((m : ℝ) + 1))| ≤ δ
  rw [← mul_sub, abs_mul]
  have h0 : 0 ≤ wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) := by
    unfold wholeLineJ1Cutoff; exact le_max_left _ _
  have h1 : wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) ≤ 1 := by
    unfold wholeLineJ1Cutoff
    exact max_le (by norm_num) ((min_le_left _ _))
  rw [abs_of_nonneg h0]
  by_cases hu : |(u : ℝ) - ((m : ℝ) + 1)| < (m : ℝ) + 1
  · calc _ ≤ 1 * δ := mul_le_mul h1 (h _ hu) (abs_nonneg _) (by norm_num)
      _ = δ := one_mul δ
  · rw [wholeLineJ1Cutoff_eq_zero (not_lt.mp hu)]; simpa using hδ

/-- The `m`th local J1 term is at most `(1/2)^{m+1}`. -/
theorem wholeLineLocalJ1Term_le_geom (f g : WholeLineCadlag) (m : ℕ) :
    wholeLineLocalJ1Term m f g ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  unfold wholeLineLocalJ1Term
  calc _ ≤ (1 / 2 : ℝ) ^ (m + 1) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = _ := mul_one _

/-- The `m`th local J1 term is nonnegative. -/
theorem wholeLineLocalJ1Term_nonneg (f g : WholeLineCadlag) (m : ℕ) :
    0 ≤ wholeLineLocalJ1Term m f g := by
  unfold wholeLineLocalJ1Term
  refine mul_nonneg (by positivity) (le_min (by norm_num) ?_)
  exact j1WindowDist_nonneg _ _ _

/-- Local J1 distance bound from closeness on a finite window `|t| < N + 1`. -/
theorem dist_wholeLine_le_of_window {f g : WholeLineCadlag} {δ : ℝ} (N : ℕ) (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |t| < (N : ℝ) + 1 → |f.1 t - g.1 t| ≤ δ) :
    dist f g ≤ δ + (1 / 2 : ℝ) ^ (N + 1) := by
  change wholeLineLocalJ1Distance f g ≤ _
  unfold wholeLineLocalJ1Distance
  have hgeo : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) := by
    simpa [Nat.add_comm] using
      (summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) 1).mpr summable_geometric_two
  have hsum : Summable (fun m => wholeLineLocalJ1Term m f g) :=
    Summable.of_nonneg_of_le (wholeLineLocalJ1Term_nonneg f g) (wholeLineLocalJ1Term_le_geom f g) hgeo
  rw [← hsum.sum_add_tsum_nat_add (N + 1)]
  have h1 : ∑ i ∈ Finset.range (N + 1), wholeLineLocalJ1Term i f g ≤ δ := by
    calc _ ≤ ∑ i ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (i + 1) * δ := by
          refine Finset.sum_le_sum fun i hi => wholeLineLocalJ1Term_le i ?_ hδ
          intro t ht
          refine h t (ht.trans_le ?_)
          have : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact_mod_cast Nat.add_le_add_right this 1
      _ = (∑ i ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (i + 1)) * δ := by rw [Finset.sum_mul]
      _ ≤ 1 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ
          rw [sum_range_half_pow]; have : (0 : ℝ) ≤ (1 / 2) ^ (N + 1) := by positivity
          linarith
      _ = δ := one_mul δ
  have h2 : ∑' i, wholeLineLocalJ1Term (i + (N + 1)) f g ≤ (1 / 2 : ℝ) ^ (N + 1) := by
    calc _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (i + 1) := by
          refine Summable.tsum_le_tsum (fun i => ?_) ?_ ?_
          · refine (wholeLineLocalJ1Term_le_geom f g _).trans (le_of_eq ?_)
            ring
          · exact (summable_nat_add_iff (N + 1)).mpr hsum
          · exact hgeo.mul_left _
      _ = (1 / 2 : ℝ) ^ (N + 1) := by
          rw [tsum_mul_left]
          have : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
            simp only [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num
          rw [this, mul_one]
  linarith

/-- For `m ≥ 0`, `partialSumZ` is the plain sum of the first `m` terms. -/
theorem partialSumZ_of_nonneg {Ω : Type*} (ζ : ℕ → Ω → ℝ) (ω : Ω) {m : ℤ} (hm : 0 ≤ m) :
    partialSumZ ζ ω m = ∑ i ∈ Finset.range m.toNat, ζ i ω := by
  unfold partialSumZ
  split_ifs with h
  · rfl
  · have : m.toNat = 0 := by omega
    simp [this]

/-- The positive-side sum reindexed over `Ioc 0 n`. -/
theorem sum_range_succ_eq_Ioc {Ω : Type*} (ξ : ℤ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    ∑ i ∈ Finset.range n, ξ ((i : ℤ) + 1) ω = ∑ j ∈ Finset.Ioc (0 : ℤ) (n : ℤ), ξ j ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Finset.Ioc (0 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Ioc 0 (n : ℤ)) := by
      ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp), Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The negative-side sum: `∑_{(-(n+1), 0]} ξ = ξ 0 + ∑_{i < n} ξ(-(i+1))`. -/
theorem sum_Ioc_neg_eq {Ω : Type*} (ξ : ℤ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    ∑ j ∈ Finset.Ioc (-((n : ℤ) + 1)) 0, ξ j ω =
      ξ 0 ω + ∑ i ∈ Finset.range n, ξ (-((i : ℤ) + 1)) ω := by
  induction n with
  | zero =>
    have : Finset.Ioc (-(((0 : ℕ) : ℤ) + 1)) 0 = {0} := by
      ext z; simp only [Finset.mem_Ioc, Finset.mem_singleton]; push_cast; omega
    rw [this]; simp
  | succ n ih =>
    have hs : Finset.Ioc (-(((n + 1 : ℕ) : ℤ) + 1)) 0 =
        insert (-((n : ℤ) + 1)) (Finset.Ioc (-((n : ℤ) + 1)) 0) := by
      ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; push_cast; omega
    rw [hs, Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
    ring

/-- The left limit of a rescaled half-line partial-sum path at a positive time. -/
theorem halfPath_leftLim {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) {s : ℝ} (hs : 0 < s) :
    Function.leftLim (halfPath ζ k ω).1 ⟨s, hs.le⟩ =
      (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) *
        partialSumZ ζ ω (⌈((k + 1 : ℕ) : ℝ) * s⌉ - 1) := by
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have hceil : 1 ≤ ⌈K * s⌉ := by
    rw [Int.one_le_ceil_iff]; exact mul_pos hKpos hs
  set n : ℤ := ⌈K * s⌉ - 1 with hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℤ) ≤ n := by omega
    exact_mod_cast this
  have hnlt : (n : ℝ) < K * s := by
    have := Int.ceil_lt_add_one (K * s)
    have h2 := Int.lt_ceil.mp (show (n : ℤ) < ⌈K * s⌉ by omega)
    exact h2
  have hceil_le : K * s ≤ (n : ℝ) + 1 := by
    have := Int.le_ceil (K * s)
    have h3 : (⌈K * s⌉ : ℝ) = (n : ℝ) + 1 := by rw [hn]; push_cast; ring
    linarith
  let x : Set.Ici (0 : ℝ) := ⟨s, hs.le⟩
  let y : Set.Ici (0 : ℝ) := ⟨(n : ℝ) / K, div_nonneg hn0 hKpos.le⟩
  have hyx : y < x := by
    change (n : ℝ) / K < s
    rw [div_lt_iff₀ hKpos]; linarith
  have hne : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨y, hyx⟩
  have hev : ∀ᶠ u in 𝓝[<] x, (halfPath ζ k ω).1 u =
      K ^ (-(2 / 3 : ℝ)) * partialSumZ ζ ω n := by
    filter_upwards [Ioo_mem_nhdsLT hyx] with u hu
    have h1 : (n : ℝ) / K < (u : ℝ) := hu.1
    have h2 : (u : ℝ) < s := hu.2
    have h1' : (n : ℝ) < K * u := by rw [div_lt_iff₀ hKpos] at h1; linarith
    have h2' : K * u < K * s := mul_lt_mul_of_pos_left h2 hKpos
    have hfl : ⌊K * (u : ℝ)⌋ = n := by
      rw [Int.floor_eq_iff]
      constructor
      · exact h1'.le
      · linarith
    show K ^ (-(2 / 3 : ℝ)) * partialSumZ ζ ω ⌊K * (u : ℝ)⌋ = _
    rw [hfl]
  have ht : Tendsto (halfPath ζ k ω).1 (𝓝[<] x) (𝓝 (K ^ (-(2 / 3 : ℝ)) * partialSumZ ζ ω n)) :=
    tendsto_const_nhds.congr' (hev.mono fun u hu => hu.symm)
  exact leftLim_eq_of_tendsto ht

/-- Pointwise form of the origin decomposition: on `t ≥ 0` the glued path and the scaling path
agree, and on `t < 0` the glued path exceeds the scaling path by exactly
`(k+1)^{-2/3} ξ 0` (the left-limit reversal of the negative half carries one extra term). -/
theorem glue_apply_sub_scalingPathR {Ω : Type*} (ξ : ℤ → Ω → ℝ) (ω : Ω) (k : ℕ) (t : ℝ) :
    (wholeLineGlueZero (halfPathZero (fun j ω => ξ ((j : ℤ) + 1) ω) k ω,
        halfPathZero (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω)).1 t -
      (scalingPathR (fun j => twoSidedWalk ξ j ω) k).1 t =
    if 0 ≤ t then 0 else (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * ξ 0 ω := by
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have hdef : (wholeLineGlueZero (halfPathZero (fun j ω => ξ ((j : ℤ) + 1) ω) k ω,
        halfPathZero (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω)).1 t =
      wholeLineGlue (halfPathZero (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).1
        (halfPathZero (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).1
        (halfPathZero (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).2
        (halfPathZero (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).2 t := rfl
  rw [hdef]
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    have := wholeLineGlue_nonnegative (halfPathZero (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).1
        (halfPathZero (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).1
        (halfPathZero (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).2
        (halfPathZero (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).2 ⟨t, ht⟩
    rw [show wholeLineGlue _ _ _ _ t = _ from this]
    have hfl : 0 ≤ ⌊K * t⌋ := Int.floor_nonneg.mpr (mul_nonneg hKpos.le ht)
    show K ^ (-(2 / 3 : ℝ)) * partialSumZ _ ω ⌊K * t⌋ - K ^ (-(2 / 3 : ℝ)) * twoSidedWalk ξ ⌊K * t⌋ ω = 0
    rw [partialSumZ_of_nonneg _ _ hfl, sub_eq_zero]
    congr 1
    unfold twoSidedWalk
    simp only [hfl, ↓reduceIte]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hfl
    rw [hm]
    simpa using sum_range_succ_eq_Ioc ξ ω m
  · simp only [ht, ↓reduceIte]
    push Not at ht
    have := wholeLineGlue_negative (halfPathZero (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).1
        (halfPathZero (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).1
        (halfPathZero (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).2
        (halfPathZero (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).2 ht
    rw [this]
    have hs : 0 < -t := neg_pos.mpr ht
    have hl := halfPath_leftLim (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω hs
    show Function.leftLim (halfPath (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).1 ⟨-t, hs.le⟩ -
      K ^ (-(2 / 3 : ℝ)) * twoSidedWalk ξ ⌊K * t⌋ ω = _
    rw [hl, show K * -t = -(K * t) by ring, Int.ceil_neg]
    have hlt : ⌊K * t⌋ < 0 := Int.floor_lt.mpr (by simpa using mul_neg_of_pos_of_neg hKpos ht)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊K * t⌋ = -((n : ℤ) + 1) := ⟨(-⌊K * t⌋ - 1).toNat, by omega⟩
    rw [hn]
    have h1 : (-(-((n : ℤ) + 1)) - 1) = (n : ℤ) := by ring
    rw [h1, partialSumZ_of_nonneg _ _ (Int.natCast_nonneg n)]
    unfold twoSidedWalk
    have hneg : ¬ (0 ≤ -((n : ℤ) + 1)) := by omega
    simp only [hneg, ↓reduceIte, Int.toNat_natCast]
    rw [sum_Ioc_neg_eq ξ ω n, Finset.sum_neg_distrib]
    ring

/-- The origin decomposition: the scaling path of the two-sided walk `S = twoSidedWalk ξ` is
within sup-distance `(k+1)^{-2/3} |ξ 0|` (hence within the local J1 distance) of the glue of the
two rescaled half-line paths of `ξ(· + 1)` and `-ξ(-(· + 1))`.  The negative half is read through
the left-limit reversal (AUTO-13), which introduces exactly one extra term `ξ 0` at the origin. -/
theorem dist_scalingPathR_glue_le {Ω : Type*} (ξ : ℤ → Ω → ℝ) (ω : Ω) (k : ℕ) :
    dist (wholeLineGlueZero (halfPathZero (fun j ω => ξ ((j : ℤ) + 1) ω) k ω,
        halfPathZero (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω))
      (scalingPathR (fun j => twoSidedWalk ξ j ω) k) ≤
      (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * |ξ 0 ω| := by
  refine dist_wholeLine_le_of_forall fun t => ?_
  rw [glue_apply_sub_scalingPathR]
  have hK : 0 ≤ (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := by positivity
  split_ifs
  · simp only [abs_zero]; positivity
  · rw [abs_mul, abs_of_nonneg hK]

/-- The map `x ↦ scalingPathR x k` is continuous for the product topology on `ℤ → ℝ`. -/
theorem continuous_scalingPathR (k : ℕ) : Continuous (fun x : ℤ → ℝ => scalingPathR x k) := by
  refine continuous_iff_continuousAt.mpr fun x0 => ?_
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hKpos : 0 < K := by linarith
  have ha : K ^ (-(2 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hK1 (by norm_num)
  have ha0 : 0 ≤ K ^ (-(2 / 3 : ℝ)) := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  set Jn : ℤ := ⌈K * ((N : ℝ) + 1)⌉ with hJ
  have hev : ∀ᶠ y : ℤ → ℝ in 𝓝 x0, ∀ j ∈ Finset.Icc (-Jn) Jn, |y j - x0 j| < ε / 4 := by
    rw [Filter.eventually_all_finset]
    intro j _
    have := (continuous_apply j).tendsto x0
    have h2 := Metric.tendsto_nhds.mp this (ε / 4) (by positivity)
    filter_upwards [h2] with y hy
    simpa [Real.dist_eq] using hy
  filter_upwards [hev] with y hy
  have hbound : dist (scalingPathR y k) (scalingPathR x0 k) ≤ ε / 4 + (1 / 2 : ℝ) ^ (N + 1) := by
    refine dist_wholeLine_le_of_window N (by positivity) fun t ht => ?_
    have hmem : ⌊K * t⌋ ∈ Finset.Icc (-Jn) Jn := by
      have h1 : |K * t| < K * ((N : ℝ) + 1) := by
        rw [abs_mul, abs_of_pos hKpos]; exact mul_lt_mul_of_pos_left ht hKpos
      have h2 : K * ((N : ℝ) + 1) ≤ (Jn : ℝ) := Int.le_ceil _
      rw [Finset.mem_Icc]
      constructor
      · have := neg_lt_of_abs_lt h1
        refine Int.le_floor.mpr ?_
        push_cast
        linarith
      · have := (abs_lt.mp h1).2
        have : ⌊K * t⌋ < Jn := Int.floor_lt.mpr (by linarith)
        omega
    have := hy _ hmem
    show |K ^ (-(2 / 3 : ℝ)) * y ⌊K * t⌋ - K ^ (-(2 / 3 : ℝ)) * x0 ⌊K * t⌋| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg ha0]
    calc _ ≤ 1 * |y ⌊K * t⌋ - x0 ⌊K * t⌋| :=
          mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ ε / 4 := by rw [one_mul]; exact this.le
  have hpow : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
  linarith

/-- The real-valued rescaled floor path is a measurable function of the sequence `x : ℤ → ℝ`
(product σ-algebra) into the whole-line local J1 space. -/
theorem measurable_scalingPathR (k : ℕ) :
    Measurable (fun x : ℤ → ℝ => scalingPathR x k) :=
  (continuous_scalingPathR k).measurable

end

end

end DirectedUST.Infrastructure.HeavyTail
