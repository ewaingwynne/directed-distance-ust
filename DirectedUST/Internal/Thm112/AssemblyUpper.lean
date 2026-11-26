module

public import DirectedUST.Internal.Thm112.AssemblyBase

/-!
# Theorem 1.12, the upper half (packet T8)

`upper_prob`: for every two-sided planar Brownian motion and `p > 0`, the probability that some pair
of vertices of `G_{0,n}(L, R)` is at directed distance `> n^{1/3} (log n)^8` is `O(n^{-p})`.  The union
over the windows `[i, j]` (`union_windows_upper`, `c = 1`) uses the window lemma `sdpE_crt_window`,
a green-path bound for the windows of length at most `T_n`, and for the longer windows the
translation `sdpE_crt_shift_nnreal`, the countable-time transport `sdpE_block` and the uniform
one-window bound `crtUp_prob_le` at the exponent `31/4`.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm112

open MeasureTheory ProbabilityTheory Set Filter Asymptotics Quiver DirectedDistances
open scoped ENNReal NNReal Topology
open DirectedUST.Mated DirectedUST.Internal.Thm110

universe u

theorem continuousOn_frozen {g : ℝ → ℝ} (hg : Continuous fun s : ℝ≥0 => g (s : ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) : ContinuousOn g (Icc a b) := by
  have h := (hg.comp continuous_real_toNNReal).continuousOn (s := Icc a b)
  refine h.congr fun t ht => ?_
  simp [Function.comp, Real.coe_toNNReal _ (ha.trans ht.1)]

theorem upper_prob (h61 : Thm61Stmt) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L R : ℝ → Ω → ℝ) (hB : IsTwoSidedPlanarBM L R P) (p : ℝ)
    (hp : 0 < p) :
    (fun n : ℕ => P.real {ω | ∃ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val ∧
        ¬ sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)}) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-p) := by
  classical
  have X := fwdPair_of_twoSided hB
  obtain ⟨C, N, hCN⟩ := crtUp_prob_le h61 (3 * (p + 2))
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → Set Ω, ∀ n i j, E n i j = {ω | 3 ≤ n ∧
      ∃ a b : MatedCRTVertex (fun t => L t ω) (fun t => R t ω) (i : ℤ) (j : ℤ),
        a.val = i + 1 ∧ b.val = j ∧
        ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) ≤ sdpE a b} :=
    ⟨_, fun _ _ _ => rfl⟩
  have hc1 : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 => L s ω) := X.hL.cont
  have hc2 : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 => R s ω) := X.hR.cont
  have hsmall : ∀ n i j : ℕ, i < j → j ≤ 1 * n →
      ((j - i : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8 → P (E n i j) = 0 := by
    intro n i j hij hjn hm
    have hnull : P {ω | ¬ (Continuous (fun s : ℝ≥0 => L s ω) ∧
        Continuous (fun s : ℝ≥0 => R s ω))} = 0 := ae_iff.1 (hc1.and hc2)
    refine measure_mono_null ?_ hnull
    intro ω hω hc
    rw [hE] at hω
    obtain ⟨-, a, b, ha, hb, hT⟩ := hω
    have hLon : ContinuousOn (fun t : ℝ => L t ω) (Icc ((i : ℤ) : ℝ) ((j : ℤ) : ℝ)) :=
      continuousOn_frozen hc.1 (by positivity)
    have hd := sdpE_crt_le_sub hLon (j - i - 1) a b (by omega)
    have hlt : ((j - i - 1 : ℕ) : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8 := by
      refine lt_of_lt_of_le ?_ hm
      exact_mod_cast (by omega : j - i - 1 < j - i)
    have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8 :=
      lt_of_le_of_lt (Nat.cast_nonneg _) hlt
    have : ((j - i - 1 : ℕ) : ℝ≥0∞) < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff hpos]
      exact hlt
    exact absurd (hT.trans hd) (not_le.2 this)
  have hbig : ∀ n i j : ℕ, i < j → j ≤ 1 * n → max N 1 ≤ j - i →
      P.real (E n i j) ≤ max C 0 * ((j - i : ℕ) : ℝ) ^ (-(3 * (p + 2))) := by
    intro n i j hij hjn hm
    obtain ⟨m, rfl⟩ : ∃ m, j = i + m := ⟨j - i, by omega⟩
    rw [Nat.add_sub_cancel_left] at hm ⊢
    have hnn : 0 ≤ max C 0 * (m : ℝ) ^ (-(3 * (p + 2))) := by positivity
    by_cases hn3 : 3 ≤ n
    · have hNm : N ≤ m := (le_max_left _ _).trans hm
      have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
      have hX := X.shift (i : ℝ≥0)
      have hP : P {ω | crtUp (ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)))
          (restrictT m (fun t : ℝ≥0 => L ((i + t : ℝ≥0) : ℝ) ω - L ((i : ℝ≥0) : ℝ) ω))
          (restrictT m (fun t : ℝ≥0 => R ((i + t : ℝ≥0) : ℝ) ω - R ((i : ℝ≥0) : ℝ) ω))} ≤
          ENNReal.ofReal (C * (m : ℝ) ^ (-(3 * (p + 2)))) := hCN hX m hNm
      have hae : E n i (i + m) ≤ᵐ[P]
          {ω | crtUp (ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)))
          (restrictT m (fun t : ℝ≥0 => L ((i + t : ℝ≥0) : ℝ) ω - L ((i : ℝ≥0) : ℝ) ω))
          (restrictT m (fun t : ℝ≥0 => R ((i + t : ℝ≥0) : ℝ) ω - R ((i : ℝ≥0) : ℝ) ω))} := by
        filter_upwards [hc1, hc2] with ω hLc hRc hS
        rw [hE] at hS
        obtain ⟨-, a, b, ha, hb, hT⟩ := hS
        have him : ((i : ℤ) + 1 ≤ i + m) := by omega
        let a₀ : MatedCRTVertex (fun t : ℝ => L t ω) (fun t : ℝ => R t ω) 0 ((i + m : ℕ) : ℤ) :=
          ⟨a.val, by omega, by omega⟩
        let b₀ : MatedCRTVertex (fun t : ℝ => L t ω) (fun t : ℝ => R t ω) 0 ((i + m : ℕ) : ℤ) :=
          ⟨b.val, by omega, by omega⟩
        have e1 : sdpE a₀ b₀ = sdpE a b := sdpE_crt_window a b a₀ b₀ rfl rfl (by omega)
        have e2 := sdpE_crt_congr (B₁ := fun t : ℝ => L t ω) (B₂ := fun t : ℝ => R t ω)
          (C₁ := fun t : ℝ => (fun s : ℝ≥0 => L (s : ℝ) ω) t.toNNReal)
          (C₂ := fun t : ℝ => (fun s : ℝ≥0 => R (s : ℝ) ω) t.toNNReal) (lo := 0) (m := i + m)
          le_rfl (fun t ht => by simp [Real.coe_toNNReal _ ht.1])
          (fun t ht => by simp [Real.coe_toNNReal _ ht.1]) a₀ b₀
        have x1 : (0 : ℤ) < 1 := one_pos
        have e3 := sdpE_block (fun s : ℝ≥0 => L (s : ℝ) ω) (fun s : ℝ≥0 => R (s : ℝ) ω) hLc hRc
          i m (i + m) (i : ℝ≥0) rfl le_rfl
          ⟨a.val, by omega, by omega⟩ ⟨b.val, by omega, by omega⟩
          ⟨1, one_pos, by exact_mod_cast hm1⟩ ⟨m, by exact_mod_cast hm1, by simp⟩
          (by simp; omega) (by simp; omega) (by simp; exact_mod_cast hm1)
        refine ⟨⟨1, one_pos, by exact_mod_cast hm1⟩, ⟨m, by exact_mod_cast hm1, by simp⟩, rfl, rfl, ?_⟩
        have hmono : ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) ≤
            ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) :=
          ENNReal.ofReal_le_ofReal (scaleUp_mono hn3 hm1 (by omega))
        rw [← e3, ← e2, e1]
        exact hmono.trans hT
      have hle : P (E n i (i + m)) ≤ ENNReal.ofReal (max C 0 * (m : ℝ) ^ (-(3 * (p + 2)))) :=
        (measure_mono_ae hae).trans (hP.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
      exact ENNReal.toReal_le_of_le_ofReal hnn hle
    · have : E n i (i + m) = ∅ := by
        rw [hE]; ext ω; simp [hn3]
      rw [this]; simpa using hnn
  have hU := union_windows_upper P 1 E p (max C 0) hp (max N 1) hsmall hbig
  have hsub : ∀ n : ℕ, 3 ≤ n → {ω | ∃ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val ∧
        ¬ sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)} ⊆
      ⋃ i ∈ Finset.range (1 * n + 1), ⋃ j ∈ Finset.range (1 * n + 1), ⋃ (_ : i < j), E n i j := by
    intro n hn ω ⟨a, b, hab, hT⟩
    have hlt : a.val < b.val := by
      by_contra h
      have h1 : a.val = b.val := le_antisymm hab (not_lt.1 h)
      have : a = b := by
        cases a; cases b; simp only [MatedCRTVertex.mk.injEq]; simpa using h1
      subst this
      simp [sdpE_self] at hT
    have ha1 := a.lo_lt
    have hbn := b.le_hi
    have key : ∀ (a' b' : MatedCRTVertex (fun t => L t ω) (fun t => R t ω)
        (((a.val - 1).toNat : ℕ) : ℤ) ((b.val.toNat : ℕ) : ℤ)), a'.val = a.val → b'.val = b.val →
        ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8) ≤ sdpE a' b' :=
      fun a' b' ha hb => by
        rw [sdpE_crt_window a b a' b' ha hb hab]
        exact (not_le.1 hT).le
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨(a.val - 1).toNat, by omega, b.val.toNat, by omega, by omega, ?_⟩
    rw [hE]
    refine ⟨hn, ⟨a.val, by omega, by omega⟩, ⟨b.val, by omega, by omega⟩, by simp; omega, by simp; omega, ?_⟩
    exact key _ _ rfl rfl
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) hU
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (hsub n hn) (measure_ne_top _ _)


end DirectedUST.Internal.Thm112

end
