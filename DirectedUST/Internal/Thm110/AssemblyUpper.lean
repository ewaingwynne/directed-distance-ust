module

public import DirectedUST.Internal.Thm110.AssemblyBase

/-!
# Theorem 1.10, the upper half (packet T11)

`ims_upper_prob`: the probability, under the uniform sign pair of length `2n`, that some ordered
pair of `IMS_{0,2n}` is at directed distance `> n^{1/3} (log n)^8` is `O(n^{-p})`.  Union over the
windows `[i, j] ⊆ [0, 2n]` (`union_windows_upper`, `c = 2`) on the sequence space `signSeqLaw`
(`sdpE_open_window`); windows of length at most `T_n` are empty (green path
`sdpE_open_le_sub`), the longer ones are transferred to length `m = j - i` (`measure_window_up`)
and bounded by `ims_window_up` at the exponent `31/4` (`scaleUp_mono_two`).
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory Set Filter Asymptotics DirectedUST DirectedUST.Mated
open scoped ENNReal NNReal Topology

/-- The event that the window `[i, i+m]` of a sign pair of length `2n` has a pair `(i+1, i+m)` at
distance at least `T_n` (and `n ≥ n₀`). -/
def imsUpWin (n₀ n i m : ℕ) : Set (SignPair (2 * n)) :=
  {s | n₀ ≤ n ∧ ∃ a b : SignIMS s (i : ℤ) ((i : ℤ) + m), a.val = i + 1 ∧ b.val = (i : ℤ) + m ∧
    ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) ≤ sdpE a b}

theorem ims_upper_prob (h61 : Thm61Stmt) (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => (signMeasure (2 * n)).real {s | ∃ a b : SignIMS s 0 (2 * n), a.val ≤ b.val ∧
        ¬ sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)}) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-p) := by
  classical
  obtain ⟨C, -, hCb⟩ := (ims_window_up h61 (3 * (p + 2)) (by positivity)).exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hCb.bound
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (scaleUp_mono_two.and (eventually_ge_atTop 3))
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → Set (ℕ → Bool × Bool), ∀ n i j,
      E n i j = signPrefix (2 * n) ⁻¹' imsUpWin n₀ n i (j - i) := ⟨_, fun _ _ _ => rfl⟩
  have hsmall : ∀ n i j : ℕ, i < j → j ≤ 2 * n →
      ((j - i : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8 → signSeqLaw (E n i j) = 0 := by
    intro n i j hij hjn hm
    have : E n i j = ∅ := by
      ext ω
      simp only [hE, mem_preimage, imsUpWin, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, a, b, ha, hb, hT⟩
      have hd := sdpE_open_le_sub (j - i - 1) a b (by omega)
      have hlt : ((j - i - 1 : ℕ) : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8 := by
        refine lt_of_lt_of_le ?_ hm
        exact_mod_cast (by omega : j - i - 1 < j - i)
      have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8 :=
        lt_of_le_of_lt (Nat.cast_nonneg _) hlt
      have : ((j - i - 1 : ℕ) : ℝ≥0∞) <
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff hpos]
        exact hlt
      exact absurd (hT.trans hd) (not_le.2 this)
    rw [this, measure_empty]
  have hbig : ∀ n i j : ℕ, i < j → j ≤ 2 * n → max N 1 ≤ j - i →
      signSeqLaw.real (E n i j) ≤ max C 0 * ((j - i : ℕ) : ℝ) ^ (-(3 * (p + 2))) := by
    intro n i j hij hjn hm
    obtain ⟨m, rfl⟩ : ∃ m, j = i + m := ⟨j - i, by omega⟩
    rw [Nat.add_sub_cancel_left] at hm ⊢
    have hnn : 0 ≤ max C 0 * (m : ℝ) ^ (-(3 * (p + 2))) := by positivity
    rw [hE, Nat.add_sub_cancel_left, signSeqLaw_real_prefix]
    by_cases hn : n₀ ≤ n
    · obtain ⟨hmono, hn3⟩ := hn₀ n hn
      have hNm : N ≤ m := (le_max_left _ _).trans hm
      have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
      have h1 := measure_window_up (N := 2 * n) i m (by omega)
        (fun x => ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) ≤ x)
      have h2 : imsUpWin n₀ n i m = {s | ∃ a b : SignIMS s (i : ℤ) ((i : ℤ) + m),
          a.val = i + 1 ∧ b.val = (i : ℤ) + m ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) ≤ sdpE a b} := by
        ext s; simp [imsUpWin, hn]
      have h3 : (signMeasure (2 * n)).real (imsUpWin n₀ n i m) =
          (signMeasure m).real {s | ∃ a b : SignIMS s 0 (m : ℤ), a.val = 1 ∧ b.val = m ∧
            ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) ≤ sdpE a b} := by
        rw [h2, Measure.real, Measure.real, h1]
      rw [h3]
      have h4 : (signMeasure m).real {s | ∃ a b : SignIMS s 0 (m : ℤ), a.val = 1 ∧ b.val = m ∧
            ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) ≤ sdpE a b} ≤
          (signMeasure m).real {s | ∃ a b : SignIMS s 0 (m : ℤ), a.val = 1 ∧ b.val = m ∧
            ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) ≤ sdpE a b} := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro s ⟨a, b, ha, hb, hT⟩
        exact ⟨a, b, ha, hb, (ENNReal.ofReal_le_ofReal (hmono m hm1 (by omega))).trans hT⟩
      refine h4.trans ?_
      have := hN m hNm
      rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have : imsUpWin n₀ n i m = ∅ := by
        ext s; simp [imsUpWin, hn]
      rw [this]; simpa using hnn
  have hU := union_windows_upper signSeqLaw 2 E p (max C 0) hp (max N 1) hsmall hbig
  have hsub : ∀ n : ℕ, n₀ ≤ n → signPrefix (2 * n) ⁻¹' {s | ∃ a b : SignIMS s 0 (2 * n),
        a.val ≤ b.val ∧ ¬ sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)} ⊆
      ⋃ i ∈ Finset.range (2 * n + 1), ⋃ j ∈ Finset.range (2 * n + 1), ⋃ (_ : i < j), E n i j := by
    intro n hn ω ⟨a, b, hab, hT⟩
    have hlt : a.val < b.val := by
      by_contra h
      have h1 : a.val = b.val := le_antisymm hab (not_lt.1 h)
      have : a = b := by
        cases a; cases b; simp only [OpenMeandricVertex.mk.injEq]; simpa using h1
      subst this
      simp [sdpE_self] at hT
    have ha1 := a.lo_lt
    have hbn := b.le_hi
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨(a.val - 1).toNat, by omega, b.val.toNat, by omega, by omega, ?_⟩
    rw [hE, mem_preimage]
    refine ⟨hn, ⟨a.val, by omega, by omega⟩, ⟨b.val, by omega, by omega⟩, by simp; omega,
      by simp; omega, ?_⟩
    refine (not_le.1 hT).le.trans (le_of_eq ?_)
    symm
    refine sdpE_open_window a b _ _ ?_ ?_ hab <;> rfl
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) hU
  filter_upwards [eventually_ge_atTop n₀] with n hn
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg,
    ← signSeqLaw_real_prefix]
  exact measureReal_mono (hsub n hn) (measure_ne_top _ _)

end DirectedUST.Internal.Thm110

end
