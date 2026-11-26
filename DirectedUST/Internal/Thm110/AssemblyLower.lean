module

public import DirectedUST.Internal.Thm110.AssemblyBase

/-!
# Theorem 1.10, the lower half (packet T11)

`ims_lower_prob`: the probability, under the uniform sign pair of length `2n`, that all ordered
pairs of `IMS_{0,2n}` are at directed distance `< n^{1/3} (log n)^{-5}` is `O(n^{-p})`.  There are
`⌊(log n)²⌋` consecutive disjoint blocks of length `⌊n/(log n)²⌋`; the event is contained in the
small-distance event of each block (`sdpE_open_window`), the blocks are independent
(`measure_windows_low`) and each has probability at most `1/2` (`ims_window_low`), so
`block_lower` applies (on the sequence space `signSeqLaw`).
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory Set Filter Asymptotics DirectedUST DirectedUST.Mated
open scoped ENNReal NNReal Topology

/-- `⌊(log n)²⌋ * ⌊n / (log n)²⌋ ≤ n` for every `n`. -/
theorem floor_log_mul_le (n : ℕ) :
    ⌊Real.log (n : ℝ) ^ 2⌋₊ * ⌊(n : ℝ) / Real.log n ^ 2⌋₊ ≤ n := by
  rcases (sq_nonneg (Real.log (n : ℝ))).eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 : (⌊Real.log (n : ℝ) ^ 2⌋₊ : ℝ) ≤ Real.log (n : ℝ) ^ 2 := Nat.floor_le h.le
    have h2 : (⌊(n : ℝ) / Real.log n ^ 2⌋₊ : ℝ) ≤ (n : ℝ) / Real.log n ^ 2 :=
      Nat.floor_le (by positivity)
    have : ((⌊Real.log (n : ℝ) ^ 2⌋₊ * ⌊(n : ℝ) / Real.log n ^ 2⌋₊ : ℕ) : ℝ) ≤ n := by
      push_cast
      calc (⌊Real.log (n : ℝ) ^ 2⌋₊ : ℝ) * ⌊(n : ℝ) / Real.log n ^ 2⌋₊
          ≤ Real.log (n : ℝ) ^ 2 * ((n : ℝ) / Real.log n ^ 2) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) h.le
        _ = n := by
          have hne : Real.log (n : ℝ) ≠ 0 := fun h0 => by simp [h0] at h
          field_simp
    exact_mod_cast this

theorem ims_lower_prob (h64 : Thm64Stmt) (p : ℝ) :
    (fun n : ℕ => (signMeasure (2 * n)).real {s | ∀ a b : SignIMS s 0 (2 * n), a.val ≤ b.val →
        sdpE a b < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)}) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-p) := by
  classical
  obtain ⟨N₀, hN₀⟩ := ims_window_low h64 (1 / 2) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (Thm112.scaleLow_blocks N₀)
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ n : ℕ, K n = ⌊(n : ℝ) / Real.log n ^ 2⌋₊ := ⟨_, fun _ => rfl⟩
  have hN₁' : ∀ n : ℕ, N₁ ≤ n → N₀ ≤ K n ∧
      (n : ℝ) ^ (1 / 3 : ℝ) / Real.log n ^ 5 ≤
        (K n : ℝ) ^ (1 / 3 : ℝ) * Real.log (K n : ℝ) ^ (-(17 / 4) : ℝ) := fun n hn => by
    have := hN₁ n hn
    simp only [hK]
    exact ⟨this.1, this.2.1⟩
  have hNK : ∀ n : ℕ, ⌊Real.log (n : ℝ) ^ 2⌋₊ * K n ≤ 2 * n := fun n => by
    rw [hK]; have := floor_log_mul_le n; omega
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → Set (ℕ → Bool × Bool), ∀ (n a : ℕ), F n a = signPrefix (2 * n) ⁻¹'
      {s | ∀ x y : SignIMS s (((a - 1) * K n : ℕ) : ℤ) ((((a - 1) * K n : ℕ) : ℤ) + (K n : ℕ)),
        x.val ≤ y.val →
        sdpE x y < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : ∀ n : ℕ, Set (SignPair (K n)), ∀ n : ℕ, Q0 n =
      {s | ∀ x y : SignIMS s 0 ((K n : ℕ) : ℤ), x.val ≤ y.val →
        sdpE x y < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)} := ⟨_, fun _ => rfl⟩
  have hPF : ∀ (n a : ℕ), 1 ≤ a → a ≤ ⌊Real.log (n : ℝ) ^ 2⌋₊ →
      signSeqLaw.real (F n a) = (signMeasure (K n)).real (Q0 n) := by
    intro n a ha1 ha2
    have hle : (a - 1) * K n + K n ≤ 2 * n := by
      calc (a - 1) * K n + K n = a * K n := by
            rw [← Nat.succ_mul]; congr 1; omega
        _ ≤ ⌊Real.log (n : ℝ) ^ 2⌋₊ * K n := Nat.mul_le_mul_right _ ha2
        _ ≤ 2 * n := hNK n
    rw [hF, signSeqLaw_real_prefix, hQ0]
    exact congrArg ENNReal.toReal (measure_window_low (N := 2 * n) ((a - 1) * K n) (K n) hle
      (fun x => x < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)))
  obtain ⟨Bad', hBad'⟩ : ∃ Bad' : ℕ → Set (ℕ → Bool × Bool), ∀ n, Bad' n = signPrefix (2 * n) ⁻¹'
      {s | N₁ ≤ n ∧ ∀ a b : SignIMS s 0 (2 * n), a.val ≤ b.val →
        sdpE a b < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)} :=
    ⟨_, fun _ => rfl⟩
  have hsub : ∀ n : ℕ, Bad' n ⊆ ⋂ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, F n a := by
    intro n ω hω
    rw [hBad', mem_preimage, mem_ofPred_eq] at hω
    obtain ⟨hn, hbad⟩ := hω
    simp only [Set.mem_iInter, Finset.mem_Icc]
    intro a ⟨ha1, ha2⟩
    rw [hF, mem_preimage, mem_ofPred_eq]
    intro x y hxy
    have hi : (a - 1) * K n + K n ≤ 2 * n := by
      calc (a - 1) * K n + K n = a * K n := by
            rw [← Nat.succ_mul]; congr 1; omega
        _ ≤ ⌊Real.log (n : ℝ) ^ 2⌋₊ * K n := Nat.mul_le_mul_right _ ha2
        _ ≤ 2 * n := hNK n
    have hx1 := x.lo_lt
    have hx2 := x.le_hi
    have hy1 := y.lo_lt
    have hy2 := y.le_hi
    have e := sdpE_open_window (SL := signWalk fun k => (signPrefix (2 * n) ω k).1)
      (SR := signWalk fun k => (signPrefix (2 * n) ω k).2)
      (⟨x.val, by push_cast at hx1; omega, by push_cast at hx2; omega⟩ :
        SignIMS (signPrefix (2 * n) ω) 0 (2 * n))
      ⟨y.val, by push_cast at hy1; omega, by push_cast at hy2; omega⟩ x y rfl rfl hxy
    rw [e]
    exact hbad _ _ hxy
  have hmul : ∀ n : ℕ, signSeqLaw.real (⋂ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, F n a) ≤
      ∏ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, signSeqLaw.real (F n a) := by
    intro n
    have hI : (⋂ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, F n a) = signPrefix (2 * n) ⁻¹'
        {s | ∀ (a : ℕ) (_ : a < ⌊(Real.log (n : ℝ)) ^ 2⌋₊), ∀ x y : SignIMS s ((a * K n : ℕ) : ℤ)
          (((a * K n : ℕ) : ℤ) + (K n : ℕ)), x.val ≤ y.val →
          sdpE x y < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)} := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_Icc, hF, mem_preimage, mem_ofPred_eq]
      constructor
      · intro h a ha
        have := h (a + 1) ⟨by omega, by omega⟩
        simpa using this
      · intro h a ha
        exact h (a - 1) (by omega)
    have h1 := congrArg ENNReal.toReal (measure_windows_low (N := 2 * n)
      ⌊(Real.log (n : ℝ)) ^ 2⌋₊ (K n) (hNK n)
      (fun x => x < ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5)))
    rw [hI, signSeqLaw_real_prefix]
    have h2 : ∏ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊, signSeqLaw.real (F n a) =
        ((signMeasure (K n)).real (Q0 n)) ^ ⌊(Real.log (n : ℝ)) ^ 2⌋₊ := by
      rw [Finset.prod_congr rfl (fun a ha => hPF n a (Finset.mem_Icc.1 ha).1
        (Finset.mem_Icc.1 ha).2)]
      simp
    rw [h2, hQ0]
    refine le_of_eq ?_
    simpa [Measure.real, ENNReal.toReal_pow] using h1
  have hhalf : ∀ n : ℕ, N₁ ≤ n → ∀ a ∈ Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ 2⌋₊,
      signSeqLaw.real (F n a) ≤ 1 / 2 := by
    intro n hn a ha
    obtain ⟨hKN, hτ⟩ := hN₁' n hn
    rw [hPF n a (Finset.mem_Icc.1 ha).1 (Finset.mem_Icc.1 ha).2]
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hN₀ (K n) hKN)
    intro s hs x y hxy
    rw [hQ0, mem_ofPred_eq] at hs
    exact (hs x y hxy).trans_le (ENNReal.ofReal_le_ofReal hτ)
  have hBlock := block_lower signSeqLaw Bad' F p N₁ hsub hmul hhalf
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) hBlock
  filter_upwards [eventually_ge_atTop N₁] with n hn
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg,
    hBad', signSeqLaw_real_prefix]
  refine le_of_eq (congrArg _ ?_)
  ext s
  simp [hn]

end DirectedUST.Internal.Thm110

end
