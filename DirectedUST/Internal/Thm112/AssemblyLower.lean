module

public import DirectedUST.Internal.Thm112.AssemblyBase

/-!
# Theorem 1.12, the lower half (packet T8)

`lower_prob`: the probability that all pairs of vertices of `G_{0,n}(L, R)` are at directed distance
`< n^{1/3} (log n)^{-5}` is `O(n^{-p})`.  There are `⌊(log n)²⌋` consecutive blocks of length
`⌊n/(log n)²⌋`; on each block the event is contained in the small-distance event `crtLow` of the
block (`sdpE_block`), the blocks are i.i.d. (`fwdPair_block_prob`) and each has probability at most
`1/2` (`crtLow_prob_le`), so `block_lower` applies.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm112

open MeasureTheory ProbabilityTheory Set Filter Asymptotics Quiver DirectedDistances
open scoped ENNReal NNReal Topology
open DirectedUST.Mated DirectedUST.Internal.Thm110

universe u

theorem lower_prob (h64 : Thm64Stmt) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L R : ℝ → Ω → ℝ) (hB : IsTwoSidedPlanarBM L R P) (p : ℝ) :
    (fun n : ℕ => P.real {ω | ∀ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val →
        sdpE a b < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)}) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-p) := by
  classical
  have X := fwdPair_of_twoSided hB
  obtain ⟨N₀, hN₀⟩ := crtLow_prob_le.{u} h64 (1 / 2) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (scaleLow_blocks N₀)
  have hc1 : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 => L s ω) := X.hL.cont
  have hc2 : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 => R s ω) := X.hR.cont
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ n, K n = ⌊(n : ℝ) / Real.log n ^ 2⌋₊ := ⟨_, fun _ => rfl⟩
  have hN₁' : ∀ n, N₁ ≤ n → N₀ ≤ K n ∧
      (n : ℝ) ^ (1 / 3 : ℝ) / Real.log n ^ 5 ≤
        (K n : ℝ) ^ (1 / 3 : ℝ) * Real.log (K n : ℝ) ^ (-(17 / 4) : ℝ) ∧
      ⌊Real.log (n : ℝ) ^ 2⌋₊ * K n ≤ n := fun n hn => by
    have := hN₁ n hn
    simpa only [hK] using this
  obtain ⟨A, hA⟩ : ∃ A : ∀ n, Set (TPath (K n) × TPath (K n)), ∀ n,
      A n = {q | crtLow (ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)) q.1 q.2} :=
    ⟨_, fun _ => rfl⟩
  have hAm : ∀ n, MeasurableSet (A n) := fun n => by
    rw [hA]; exact measurableSet_crtLow _ _
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → Set Ω, ∀ n a, F n a = {ω |
      (restrictT (K n) (fun t : ℝ≥0 => L ((((a - 1 : ℕ) : ℝ≥0) * (K n : ℝ≥0) + t : ℝ≥0) : ℝ) ω -
          L ((((a - 1 : ℕ) : ℝ≥0) * (K n : ℝ≥0) : ℝ≥0) : ℝ) ω),
       restrictT (K n) (fun t : ℝ≥0 => R ((((a - 1 : ℕ) : ℝ≥0) * (K n : ℝ≥0) + t : ℝ≥0) : ℝ) ω -
          R ((((a - 1 : ℕ) : ℝ≥0) * (K n : ℝ≥0) : ℝ≥0) : ℝ) ω)) ∈ A n} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℕ → Set Ω, ∀ n, F0 n = {ω |
      (restrictT (K n) (fun t : ℝ≥0 => L (t : ℝ) ω), restrictT (K n) (fun t : ℝ≥0 => R (t : ℝ) ω)) ∈
        A n} := ⟨_, fun _ => rfl⟩
  have hPF : ∀ n a, P (F n a) = P (F0 n) := fun n a => by
    rw [hF, hF0]
    exact measure_pair_eq ((X.shift (((a - 1 : ℕ) : ℝ≥0) * (K n : ℝ≥0))).on (K n)) (X.on (K n)) (hAm n)
  obtain ⟨Bad', hBad'⟩ : ∃ Bad' : ℕ → Set Ω, ∀ n, Bad' n = {ω | N₁ ≤ n ∧
      (Continuous (fun s : ℝ≥0 => L s ω) ∧ Continuous (fun s : ℝ≥0 => R s ω)) ∧
      ∀ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val →
        sdpE a b < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)} := ⟨_, fun _ => rfl⟩
  have hsub : ∀ n : ℕ, Bad' n ⊆ ⋂ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, F n a := by
    intro n ω hω
    rw [hBad'] at hω
    obtain ⟨hn, ⟨hLc, hRc⟩, hbad⟩ := hω
    obtain ⟨hKN, -, hNK⟩ := hN₁' n hn
    simp only [Set.mem_iInter, Finset.mem_Icc]
    intro a ⟨ha1, ha2⟩
    rw [hF, Set.mem_ofPred_eq, hA, Set.mem_ofPred_eq]
    intro x y hxy
    obtain ⟨xv, xp, xl⟩ := x
    obtain ⟨yv, yp, yl⟩ := y
    simp only at hxy
    have hi : (a - 1) * K n + K n ≤ n := by
      calc (a - 1) * K n + K n = a * K n := by
            rw [← Nat.succ_mul]; congr 1; omega
        _ ≤ ⌊Real.log (n : ℝ) ^ 2⌋₊ * K n := Nat.mul_le_mul_right _ ha2
        _ ≤ n := hNK
    have hKle : (xv : ℤ) ≤ K n := by exact_mod_cast xl
    have hyle : (yv : ℤ) ≤ K n := by exact_mod_cast yl
    have e3 := sdpE_block (fun s : ℝ≥0 => L (s : ℝ) ω) (fun s : ℝ≥0 => R (s : ℝ) ω) hLc hRc
      ((a - 1) * K n) (K n) n (((a - 1 : ℕ) : ℝ≥0) * (K n : ℝ≥0)) (by push_cast; rfl)
      (by omega)
      ⟨(((a - 1) * K n : ℕ) : ℤ) + xv, by omega, by omega⟩
      ⟨(((a - 1) * K n : ℕ) : ℤ) + yv, by omega, by omega⟩
      ⟨xv, xp, xl⟩ ⟨yv, yp, yl⟩ rfl rfl hxy
    have e2 := sdpE_crt_congr (B₁ := fun t : ℝ => L t ω) (B₂ := fun t : ℝ => R t ω)
      (C₁ := fun t : ℝ => (fun s : ℝ≥0 => L (s : ℝ) ω) t.toNNReal)
      (C₂ := fun t : ℝ => (fun s : ℝ≥0 => R (s : ℝ) ω) t.toNNReal) (lo := 0) (m := n)
      le_rfl (fun t ht => by simp [Real.coe_toNNReal _ ht.1])
      (fun t ht => by simp [Real.coe_toNNReal _ ht.1])
      ⟨(((a - 1) * K n : ℕ) : ℤ) + xv, by omega, by omega⟩
      ⟨(((a - 1) * K n : ℕ) : ℤ) + yv, by omega, by omega⟩
    rw [← e3, ← e2]
    exact hbad _ _ (by simp; omega)
  have hnull : P {ω | ¬ (Continuous (fun s : ℝ≥0 => L s ω) ∧
      Continuous (fun s : ℝ≥0 => R s ω))} = 0 := ae_iff.1 (hc1.and hc2)
  have hmul : ∀ n : ℕ, P.real (⋂ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, F n a) ≤
      ∏ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, P.real (F n a) := by
    intro n
    have hI : (⋂ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, F n a) = {ω | ∀ a ∈ Finset.range
        ⌊(Real.log (n : ℝ)) ^ 2⌋₊,
        (restrictT (K n) (fun t : ℝ≥0 => L ((((a : ℕ) : ℝ≥0) * (K n : ℝ≥0) + t : ℝ≥0) : ℝ) ω -
          L ((((a : ℕ) : ℝ≥0) * (K n : ℝ≥0) : ℝ≥0) : ℝ) ω),
         restrictT (K n) (fun t : ℝ≥0 => R ((((a : ℕ) : ℝ≥0) * (K n : ℝ≥0) + t : ℝ≥0) : ℝ) ω -
          R ((((a : ℕ) : ℝ≥0) * (K n : ℝ≥0) : ℝ≥0) : ℝ) ω)) ∈ A n} := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_Icc, Finset.mem_range, Set.mem_ofPred_eq, hF]
      constructor
      · intro h a ha
        have := h (a + 1) ⟨by omega, by omega⟩
        simpa using this
      · intro h a ha
        exact h (a - 1) (by omega)
    have hfb := fwdPair_block_prob X (K n) ⌊(Real.log (n : ℝ)) ^ 2⌋₊ (hAm n)
    rw [hI]
    have h1 : P {ω | ∀ a ∈ Finset.range ⌊(Real.log (n : ℝ)) ^ 2⌋₊,
        (restrictT (K n) (fun t : ℝ≥0 => L ((((a : ℕ) : ℝ≥0) * (K n : ℝ≥0) + t : ℝ≥0) : ℝ) ω -
          L ((((a : ℕ) : ℝ≥0) * (K n : ℝ≥0) : ℝ≥0) : ℝ) ω),
         restrictT (K n) (fun t : ℝ≥0 => R ((((a : ℕ) : ℝ≥0) * (K n : ℝ≥0) + t : ℝ≥0) : ℝ) ω -
          R ((((a : ℕ) : ℝ≥0) * (K n : ℝ≥0) : ℝ≥0) : ℝ) ω)) ∈ A n} =
        P (F0 n) ^ ⌊(Real.log (n : ℝ)) ^ 2⌋₊ := by
      rw [hF0]; exact hfb
    have h2 : ∏ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, P.real (F n a) =
        (P.real (F0 n)) ^ ⌊(Real.log (n : ℝ)) ^ 2⌋₊ := by
      rw [Finset.prod_congr rfl (fun a _ => by rw [Measure.real, hPF n a, ← Measure.real])]
      simp
    rw [h2, Measure.real, h1, ENNReal.toReal_pow, Measure.real]
  have hhalf : ∀ n : ℕ, N₁ ≤ n → ∀ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊,
      P.real (F n a) ≤ 1 / 2 := by
    intro n hn a _
    obtain ⟨hKN, hτ, -⟩ := hN₁' n hn
    have hle : P (F0 n) ≤ ENNReal.ofReal (1 / 2) := by
      refine le_trans (measure_mono ?_) (hN₀ X (K n) hKN)
      intro ω hω
      rw [hF0, Set.mem_ofPred_eq, hA, Set.mem_ofPred_eq] at hω
      intro x y hxy
      exact (hω x y hxy).trans_le (ENNReal.ofReal_le_ofReal hτ)
    rw [Measure.real, hPF n a]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle
  have hBlock := block_lower P Bad' F p N₁ hsub hmul hhalf
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) hBlock
  filter_upwards [eventually_ge_atTop N₁] with n hn
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  have hsub2 : {ω | ∀ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val →
        sdpE a b < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)} ⊆
      Bad' n ∪ {ω | ¬ (Continuous (fun s : ℝ≥0 => L s ω) ∧ Continuous (fun s : ℝ≥0 => R s ω))} := by
    intro ω hω
    by_cases hc : Continuous (fun s : ℝ≥0 => L s ω) ∧ Continuous (fun s : ℝ≥0 => R s ω)
    · left; rw [hBad']; exact ⟨hn, hc, hω⟩
    · right; exact hc
  calc P.real _ ≤ P.real (Bad' n ∪ _) := measureReal_mono hsub2 (measure_ne_top _ _)
    _ ≤ P.real (Bad' n) + P.real {ω | ¬ (Continuous (fun s : ℝ≥0 => L s ω) ∧
          Continuous (fun s : ℝ≥0 => R s ω))} := measureReal_union_le _ _
    _ = P.real (Bad' n) := by
        have : P.real {ω | ¬ (Continuous (fun s : ℝ≥0 => L s ω) ∧
            Continuous (fun s : ℝ≥0 => R s ω))} = 0 := by
          rw [Measure.real, hnull, ENNReal.toReal_zero]
        rw [this, add_zero]


end DirectedUST.Internal.Thm112

end
