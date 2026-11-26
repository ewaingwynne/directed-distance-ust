module

public import DirectedUST.Internal.Thm112.Coupling
public import DirectedUST.Internal.Thm112.Shift
public import DirectedUST.Infrastructure.Mated.Window
public import DirectedUST.Infrastructure.Mated.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 1.12, assembly: deterministic and arithmetic lemmas (packet T8)

* `matedCond_succ`, `sdpE_crt_le_sub`: for paths continuous on the window, consecutive vertices are
  joined by an arrow, so `sdpE a b ≤ b.val - a.val` (the "green path": windows of length at most
  `T_n` cannot contain a pair at distance `≥ T_n`).
* `sdpE_crt_congr`: the frozen vertices of a window `[lo, m]` with `lo ≥ 0` only depend on the paths
  on `[0, m]`.
* `sdpE_block`: transport between the frozen window `G_{0,n}` and the countable-time block
  `(L(s + ·) - L(s))|_{[0,m]}` of the shifted pair.
* `scaleUp_mono`, `scaleLow_blocks`: the exponent bookkeeping (`T'_m ≤ T_n` for `m ≤ n`;
  `n^{1/3} (log n)^{-5} ≤ K^{1/3} (log K)^{-17/4}` for `K = ⌊n / (log n)²⌋`).
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm112

open MeasureTheory ProbabilityTheory Set Filter Asymptotics Quiver DirectedDistances
open scoped ENNReal NNReal Topology
open DirectedUST.Mated

theorem matedCond_succ {B : ℝ → ℝ} {k : ℤ} (hB : ContinuousOn B (Icc ((k : ℝ) - 1) ((k : ℝ) + 1))) :
    matedCond B k (k + 1) := by
  unfold matedCond
  have e1 : (((k + 1 : ℤ) : ℝ) - 1) = k := by push_cast; ring
  have e2 : (((k + 1 : ℤ) : ℝ)) = k + 1 := by push_cast; ring
  rw [e1, e2]
  have hs : Icc (k : ℝ) k = {(k : ℝ)} := Icc_self _
  rw [hs, image_singleton, csInf_singleton]
  have bdd : ∀ {a b : ℝ}, Icc a b ⊆ Icc ((k : ℝ) - 1) ((k : ℝ) + 1) → BddBelow (B '' Icc a b) :=
    fun h => (isCompact_Icc.image_of_continuousOn (hB.mono h)).bddBelow
  refine max_le ?_ ?_
  · refine csInf_le (bdd (Icc_subset_Icc le_rfl (by linarith))) ⟨k, ⟨by linarith, le_rfl⟩, rfl⟩
  · refine csInf_le (bdd (Icc_subset_Icc (by linarith) le_rfl)) ⟨k, ⟨le_rfl, by linarith⟩, rfl⟩

theorem sdpE_crt_le_sub {B₁ B₂ : ℝ → ℝ} {lo hi : ℤ}
    (h1 : ContinuousOn B₁ (Icc (lo : ℝ) hi)) :
    ∀ (d : ℕ) (a b : MatedCRTVertex B₁ B₂ lo hi), b.val - a.val = d → sdpE a b ≤ (d : ℝ≥0∞) := by
  intro d
  induction d with
  | zero =>
    intro a b h
    have : a = b := by
      cases a; cases b; simp only [MatedCRTVertex.mk.injEq]; simp at h; omega
    subst this
    simp [Mated.sdpE_self]
  | succ d ih =>
    intro a b h
    have hc : a.val + 1 ≤ hi := by have := b.le_hi; omega
    let c : MatedCRTVertex B₁ B₂ lo hi := ⟨a.val + 1, by have := a.lo_lt; omega, hc⟩
    have hsub : ∀ {B : ℝ → ℝ}, ContinuousOn B (Icc (lo : ℝ) hi) →
        ContinuousOn B (Icc ((a.val : ℝ) - 1) ((a.val : ℝ) + 1)) := fun {B} hB => by
      refine hB.mono (Icc_subset_Icc ?_ ?_)
      · have := a.lo_lt; have : lo ≤ a.val - 1 := by omega
        exact_mod_cast this
      · have : a.val + 1 ≤ hi := hc
        exact_mod_cast this
    have e : a ⟶ c := ⟨0, by simp [c], fun _ => matedCond_succ (hsub h1), fun h => absurd h (by decide)⟩
    have h3 : sdpE a c ≤ 1 := Mated.sdpE_le_one_of_hom e
    have h4 : sdpE c b ≤ (d : ℝ≥0∞) := ih c b (by simp [c]; omega)
    calc sdpE a b ≤ sdpE a c + sdpE c b := Mated.sdpE_triangle a c b
      _ ≤ 1 + d := add_le_add h3 h4
      _ = ((d + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

theorem sdpE_crt_congr {B₁ B₂ C₁ C₂ : ℝ → ℝ} {lo : ℤ} {m : ℕ} (h0 : 0 ≤ lo)
    (h1 : ∀ t ∈ Icc (0 : ℝ) m, B₁ t = C₁ t) (h2 : ∀ t ∈ Icc (0 : ℝ) m, B₂ t = C₂ t)
    (a b : MatedCRTVertex B₁ B₂ lo m) :
    sdpE a b = sdpE (⟨a.val, a.lo_lt, a.le_hi⟩ : MatedCRTVertex C₁ C₂ lo m)
      ⟨b.val, b.lo_lt, b.le_hi⟩ := by
  refine (Mated.sdpE_eq_of_adj_iff
    (⟨fun a => ⟨a.val, a.lo_lt, a.le_hi⟩, fun a => ⟨a.val, a.lo_lt, a.le_hi⟩,
      fun _ => rfl, fun _ => rfl⟩ : MatedCRTVertex B₁ B₂ lo m ≃ MatedCRTVertex C₁ C₂ lo m) ?_ a b).symm
  intro a b
  constructor
  · rintro ⟨⟨k, h3, h4, h5⟩⟩
    have hu : 0 < a.val := by have := a.lo_lt; omega
    exact ⟨⟨k, h3, fun hk => (matedCond_congr hu h3 b.le_hi h1).1 (h4 hk),
      fun hk => (matedCond_congr hu h3 b.le_hi h2).1 (h5 hk)⟩⟩
  · rintro ⟨⟨k, h3, h4, h5⟩⟩
    have hu : 0 < a.val := by have := a.lo_lt; omega
    exact ⟨⟨k, h3, fun hk => (matedCond_congr hu h3 b.le_hi h1).2 (h4 hk),
      fun hk => (matedCond_congr hu h3 b.le_hi h2).2 (h5 hk)⟩⟩

/-- The transport between the frozen window `[0, n]` and a shifted countable-time block. -/
theorem sdpE_block (L R : ℝ≥0 → ℝ) (hL : Continuous L) (hR : Continuous R) (i m n : ℕ)
    (s : ℝ≥0) (hs : s = i) (hin : i + m ≤ n)
    (a b : MatedCRTVertex (fun t : ℝ => L t.toNNReal) (fun t : ℝ => R t.toNNReal) 0 n)
    (x y : CRTVQ (restrictT m (fun t => L (s + t) - L s))
      (restrictT m (fun t => R (s + t) - R s)))
    (ha : a.val = i + x.val) (hb : b.val = i + y.val) (hxy : x.val ≤ y.val) :
    sdpE a b = sdpE x y := by
  subst hs
  obtain ⟨xv, xp, xl⟩ := x
  obtain ⟨yv, yp, yl⟩ := y
  simp only at ha hb hxy
  have hin' : (i : ℤ) + m ≤ n := by exact_mod_cast hin
  let a' : MatedCRTVertex (fun t : ℝ => L t.toNNReal) (fun t : ℝ => R t.toNNReal) (i : ℤ)
      ((i : ℤ) + m) := ⟨a.val, by omega, by omega⟩
  let b' : MatedCRTVertex (fun t : ℝ => L t.toNNReal) (fun t : ℝ => R t.toNNReal) (i : ℤ)
      ((i : ℤ) + m) := ⟨b.val, by omega, by omega⟩
  have e1 : sdpE a' b' = sdpE a b := Mated.sdpE_crt_window a b a' b' rfl rfl (by omega)
  have hLc : ContinuousOn L {t | t ≤ (i : ℝ≥0) + m} := hL.continuousOn
  have hRc : ContinuousOn R {t | t ≤ (i : ℝ≥0) + m} := hR.continuousOn
  have e2 := sdpE_crt_shift_nnreal hLc hRc a' b'
  have hL2 : ContinuousOn (fun t : ℝ≥0 => L ((i : ℝ≥0) + t) - L i) {t | t ≤ (m : ℝ≥0)} :=
    ((hL.comp (continuous_const.add continuous_id)).sub continuous_const).continuousOn
  have hR2 : ContinuousOn (fun t : ℝ≥0 => R ((i : ℝ≥0) + t) - R i) {t | t ≤ (m : ℝ≥0)} :=
    ((hR.comp (continuous_const.add continuous_id)).sub continuous_const).continuousOn
  have e3 := sdpE_crt_eq_crtQ_nnreal hL2 hR2
    (⟨a'.val - i, by simp [a']; omega, by simp [a']; omega⟩ :
      MatedCRTVertex (fun t : ℝ => (fun t : ℝ≥0 => L ((i : ℝ≥0) + t) - L i) t.toNNReal)
        (fun t : ℝ => (fun t : ℝ≥0 => R ((i : ℝ≥0) + t) - R i) t.toNNReal) 0 m)
    ⟨b'.val - i, by simp [b']; omega, by simp [b']; omega⟩
  rw [← e1, e2]
  refine e3.trans ?_
  have hx : (⟨a'.val - i, by simp [a']; omega, by simp [a']; omega⟩ : CRTVQ
      (restrictT m (fun t : ℝ≥0 => L ((i : ℝ≥0) + t) - L i))
      (restrictT m (fun t : ℝ≥0 => R ((i : ℝ≥0) + t) - R i))) = ⟨xv, xp, xl⟩ := by
    simp only [a', CRTVQ.mk.injEq]; omega
  have hy : (⟨b'.val - i, by simp [b']; omega, by simp [b']; omega⟩ : CRTVQ
      (restrictT m (fun t : ℝ≥0 => L ((i : ℝ≥0) + t) - L i))
      (restrictT m (fun t : ℝ≥0 => R ((i : ℝ≥0) + t) - R i))) = ⟨yv, yp, yl⟩ := by
    simp only [b', CRTVQ.mk.injEq]; omega
  rw [hx, hy]


theorem one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- `m^{1/3} (log m)^{31/4} ≤ n^{1/3} (log n)^8` for `1 ≤ m ≤ n`, `n ≥ 3`. -/
theorem scaleUp_mono {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ 8 := by
  have hl := one_le_log_of_three_le hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hlmn : Real.log (m : ℝ) ≤ Real.log n := Real.log_le_log hm0 hmn'
  refine mul_le_mul (Real.rpow_le_rpow hm0.le hmn' (by norm_num)) ?_
    (Real.rpow_nonneg hlm _) (Real.rpow_nonneg (by linarith) _)
  calc Real.log (m : ℝ) ^ (31 / 4 : ℝ) ≤ Real.log (n : ℝ) ^ (31 / 4 : ℝ) :=
        Real.rpow_le_rpow hlm hlmn (by norm_num)
    _ ≤ Real.log (n : ℝ) ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = Real.log (n : ℝ) ^ 8 := by exact_mod_cast Real.rpow_natCast _ 8

theorem eventually_div_log_sq (M : ℝ) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, M * Real.log (n : ℝ) ^ 2 ≤ n := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have := h.def (show 0 < M⁻¹ by positivity)
  filter_upwards [this, eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp, id, Real.norm_eq_abs] at hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rw [abs_of_nonneg hn0, abs_of_nonneg (by positivity)] at hn
  have := mul_le_mul_of_nonneg_left hn hM.le
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at this
  exact this

/-- the block scales of the lower bound -/
theorem scaleLow_blocks (N₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, N₀ ≤ ⌊(n : ℝ) / Real.log n ^ 2⌋₊ ∧
      (n : ℝ) ^ (1 / 3 : ℝ) / Real.log n ^ 5 ≤
        (⌊(n : ℝ) / Real.log n ^ 2⌋₊ : ℝ) ^ (1 / 3 : ℝ) *
          Real.log (⌊(n : ℝ) / Real.log n ^ 2⌋₊ : ℝ) ^ (-(17 / 4) : ℝ) ∧
      ⌊Real.log (n : ℝ) ^ 2⌋₊ * ⌊(n : ℝ) / Real.log n ^ 2⌋₊ ≤ n := by
  set M : ℕ := max N₀ 3 with hMdef
  have hM0 : (0 : ℝ) < 2 * M := by positivity
  filter_upwards [eventually_div_log_sq (2 * M) hM0,
    eventually_le_log_rpow (2 ^ (1 / 3 : ℝ)) (1 / 12) (by norm_num),
    eventually_ge_atTop 3] with n h1 h2 h3
  have hl := one_le_log_of_three_le h3
  set ℓ := Real.log (n : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set x : ℝ := (n : ℝ) / ℓ ^ 2 with hx
  have hxM : 2 * M ≤ x := by
    rw [hx, le_div_iff₀ hℓ2]; linarith
  have hx0 : 0 < x := by positivity
  set K : ℕ := ⌊x⌋₊ with hK
  have hKx : (K : ℝ) ≤ x := Nat.floor_le hx0.le
  have hKx2 : x < K + 1 := Nat.lt_floor_add_one x
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast le_max_right N₀ 3
  have hKhalf : x / 2 ≤ K := by linarith
  have hKM : M ≤ K := by
    have : (M : ℝ) ≤ K := by linarith
    exact_mod_cast this
  refine ⟨(le_max_left N₀ 3).trans hKM, ?_, ?_⟩
  · have hK3 : (3 : ℝ) ≤ K := by linarith
    have hK0 : (0 : ℝ) < K := by linarith
    have hKn : (K : ℝ) ≤ n := by
      calc (K : ℝ) ≤ x := hKx
        _ ≤ n := by
          rw [hx, div_le_iff₀ hℓ2]
          nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hl : (1:ℝ) ≤ ℓ ^ 2) hn0.le]
    have hlK : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
    have hlKn : Real.log (K : ℝ) ≤ ℓ := Real.log_le_log hK0 hKn
    have e1 : ℓ ^ (-(17 / 4) : ℝ) ≤ Real.log (K : ℝ) ^ (-(17 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hlK hlKn (by norm_num)
    have e2 : (x / 2) ^ (1 / 3 : ℝ) ≤ (K : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hKhalf (by norm_num)
    have e3 : (x / 2) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (2 ^ (1 / 3 : ℝ))⁻¹ * (ℓ ^ (2 / 3 : ℝ))⁻¹ := by
      rw [hx, Real.div_rpow (by positivity) (by norm_num), Real.div_rpow hn0.le hℓ2.le]
      have : (ℓ ^ 2) ^ (1 / 3 : ℝ) = ℓ ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; norm_num
      rw [this]; field_simp
    have e4 : ℓ ^ (-(17 / 4) : ℝ) = ℓ ^ (1 / 12 : ℝ) * ℓ ^ (2 / 3 : ℝ) * (ℓ ^ 5)⁻¹ := by
      rw [← Real.rpow_natCast ℓ 5, ← Real.rpow_neg hℓ0.le, ← Real.rpow_add hℓ0,
        ← Real.rpow_add hℓ0]
      norm_num
    have h2' : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ ℓ ^ (1 / 12 : ℝ) := h2
    have hp2 : (0 : ℝ) < 2 ^ (1 / 3 : ℝ) := by positivity
    have hq : (0 : ℝ) < (ℓ ^ (2 / 3 : ℝ)) := by positivity
    have hn3 : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    calc (n : ℝ) ^ (1 / 3 : ℝ) / ℓ ^ 5
        = ((n : ℝ) ^ (1 / 3 : ℝ) * (2 ^ (1 / 3 : ℝ))⁻¹ * (ℓ ^ (2 / 3 : ℝ))⁻¹) *
            (2 ^ (1 / 3 : ℝ) * ℓ ^ (2 / 3 : ℝ) * (ℓ ^ 5)⁻¹) := by
          field_simp
      _ ≤ ((n : ℝ) ^ (1 / 3 : ℝ) * (2 ^ (1 / 3 : ℝ))⁻¹ * (ℓ ^ (2 / 3 : ℝ))⁻¹) *
            (ℓ ^ (-(17 / 4) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [e4]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2' hq.le) (by positivity)
      _ ≤ (K : ℝ) ^ (1 / 3 : ℝ) * Real.log (K : ℝ) ^ (-(17 / 4) : ℝ) := by
          rw [← e3]
          exact mul_le_mul e2 e1 (by positivity) (by positivity)
  · have hKℓ : (K : ℝ) * ℓ ^ 2 ≤ n := by
      calc (K : ℝ) * ℓ ^ 2 ≤ x * ℓ ^ 2 := mul_le_mul_of_nonneg_right hKx hℓ2.le
        _ = n := by rw [hx]; field_simp
    have hN : (⌊ℓ ^ 2⌋₊ : ℝ) ≤ ℓ ^ 2 := Nat.floor_le hℓ2.le
    have : ((⌊ℓ ^ 2⌋₊ * K : ℕ) : ℝ) ≤ n := by
      push_cast
      calc (⌊ℓ ^ 2⌋₊ : ℝ) * K ≤ ℓ ^ 2 * K := mul_le_mul_of_nonneg_right hN (by positivity)
        _ = K * ℓ ^ 2 := by ring
        _ ≤ n := hKℓ
    exact_mod_cast this


end DirectedUST.Internal.Thm112

end
