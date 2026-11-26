module

public import DirectedUST.Internal.Thm110.AssemblyWindow
public import DirectedUST.Internal.Thm112.AssemblyBase
public import DirectedUST.Infrastructure.Mated.Analytic

/-!
# Theorem 1.10, assembly: auxiliary lemmas (packet T11)

* `signSeqLaw`: the law of an i.i.d. uniform sign-pair sequence; `signSeqLaw_map_prefix`: its first
  `m` coordinates have law `signMeasure m`.  The union bound `union_windows_upper` and the block
  bound `block_lower` are stated on one fixed space, so the events at level `2n` are pulled back
  to this space (`signSeqLaw_real_prefix`).
* `sdpE_open_le_sub`: the "green path" bound `sdp(a, b) ≤ b - a` in `IMS_{lo,hi}`.
* `scaleUp_mono_two`: `m^{1/3} (log m)^{31/4} ≤ n^{1/3} (log n)^8` for `1 ≤ m ≤ 2n`, `n` large
  (SOURCE_GAP 2: windows of the sign pair of length `2n` have length up to `2n`).
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory Set Filter Asymptotics DirectedUST DirectedUST.Mated
open scoped ENNReal NNReal Topology

/-- The law of an i.i.d. sequence of uniform sign pairs. -/
def signSeqLaw : Measure (ℕ → Bool × Bool) := Measure.infinitePi fun _ => uniformSignPair

instance : IsProbabilityMeasure signSeqLaw := by unfold signSeqLaw; infer_instance

/-- The first `m` sign pairs of a sequence. -/
def signPrefix (m : ℕ) (ω : ℕ → Bool × Bool) : SignPair m := fun i => ω i

theorem measurable_signPrefix (m : ℕ) : Measurable (signPrefix m) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

/-- The first `m` coordinates of `signSeqLaw` have law `signMeasure m`. -/
theorem signSeqLaw_map_prefix (m : ℕ) : signSeqLaw.map (signPrefix m) = signMeasure m := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_signPrefix m) (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set (Bool × Bool) := fun j => if h : j < m then s ⟨j, h⟩ else Set.univ
  have e : signPrefix m ⁻¹' (Set.univ.pi s) = Set.pi (↑(Finset.range m)) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio, signPrefix, t]
    constructor
    · intro h j hj
      simpa [hj] using h ⟨j, hj⟩
    · intro h i
      simpa using h i.1 i.2
  rw [e, signSeqLaw, Measure.infinitePi_pi _ (fun j _ => by
    by_cases h : j < m
    · simpa only [t, h, dite_true] using hs ⟨j, h⟩
    · simp [t, h])]
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [t]

theorem signSeqLaw_real_prefix (m : ℕ) (A : Set (SignPair m)) :
    signSeqLaw.real (signPrefix m ⁻¹' A) = (signMeasure m).real A := by
  rw [Measure.real, Measure.real, ← signSeqLaw_map_prefix m,
    Measure.map_apply (measurable_signPrefix m) MeasurableSet.of_discrete]

theorem signSeqLaw_prefix (m : ℕ) (A : Set (SignPair m)) :
    signSeqLaw (signPrefix m ⁻¹' A) = signMeasure m A := by
  rw [← signSeqLaw_map_prefix m, Measure.map_apply (measurable_signPrefix m) MeasurableSet.of_discrete]

/-- The "green path": in `IMS_{lo,hi}`, `sdp(a, b) ≤ b - a`. -/
theorem sdpE_open_le_sub {SL SR : ℤ → ℤ} {lo hi : ℤ} :
    ∀ (d : ℕ) (a b : OpenMeandricVertex SL SR lo hi), b.val - a.val = d → sdpE a b ≤ (d : ℝ≥0∞) := by
  intro d
  induction d with
  | zero =>
    intro a b h
    have : a = b := by
      cases a; cases b; simp only [OpenMeandricVertex.mk.injEq]; simp at h; omega
    subst this
    simp [Mated.sdpE_self]
  | succ d ih =>
    intro a b h
    have hc : a.val + 1 ≤ hi := by have := b.le_hi; omega
    let c : OpenMeandricVertex SL SR lo hi := ⟨a.val + 1, by have := a.lo_lt; omega, hc⟩
    have e : a ⟶ c := ⟨0, by simp [c], fun _ => rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    have h3 : sdpE a c ≤ 1 := Mated.sdpE_le_one_of_hom e
    have h4 : sdpE c b ≤ (d : ℝ≥0∞) := ih c b (by simp [c]; omega)
    calc sdpE a b ≤ sdpE a c + sdpE c b := Mated.sdpE_triangle a c b
      _ ≤ 1 + d := add_le_add h3 h4
      _ = ((d + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

/-- `m^{1/3} (log m)^{31/4} ≤ n^{1/3} (log n)^8` for `1 ≤ m ≤ 2n`, `n` large. -/
theorem scaleUp_mono_two :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ 2 * n →
      (m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ) ≤
        (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ 8 := by
  set K₀ : ℝ := 2 ^ (1 / 3 : ℝ) * 2 ^ (31 / 4 : ℝ) with hK₀
  have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_log_natCast
  filter_upwards [hlim.eventually_ge_atTop K₀, eventually_ge_atTop 3] with n hK hn3 m hm1 hm2
  have hl := Thm112.one_le_log_of_three_le hn3
  set ℓ := Real.log (n : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm2' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm2
  have h1 : (m : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hn0.le]
    exact Real.rpow_le_rpow hm0.le hm2' (by norm_num)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have h2 : Real.log (m : ℝ) ≤ 2 * ℓ := by
    calc Real.log (m : ℝ) ≤ Real.log (2 * n) := Real.log_le_log hm0 hm2'
      _ = Real.log 2 + ℓ := Real.log_mul (by norm_num) hn0.ne'
      _ ≤ 2 * ℓ := by linarith
  have h3 : Real.log (m : ℝ) ^ (31 / 4 : ℝ) ≤ 2 ^ (31 / 4 : ℝ) * ℓ ^ (31 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hℓ0.le]
    exact Real.rpow_le_rpow hlm h2 (by norm_num)
  have h4 : ℓ ^ (8 : ℝ) = ℓ ^ (31 / 4 : ℝ) * ℓ ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hℓ0]; norm_num
  have h5 : ℓ ^ 8 = ℓ ^ (31 / 4 : ℝ) * ℓ ^ (1 / 4 : ℝ) := by
    rw [← h4]; exact_mod_cast (Real.rpow_natCast ℓ 8).symm
  have hp2 : (0 : ℝ) < 2 ^ (1 / 3 : ℝ) := by positivity
  have hp3 : (0 : ℝ) < 2 ^ (31 / 4 : ℝ) := by positivity
  have hn3' : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hℓ31 : (0 : ℝ) < ℓ ^ (31 / 4 : ℝ) := by positivity
  calc (m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)
      ≤ (2 ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) * (2 ^ (31 / 4 : ℝ) * ℓ ^ (31 / 4 : ℝ)) :=
        mul_le_mul h1 h3 (Real.rpow_nonneg hlm _) (by positivity)
    _ = (n : ℝ) ^ (1 / 3 : ℝ) * (K₀ * ℓ ^ (31 / 4 : ℝ)) := by rw [hK₀]; ring
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (ℓ ^ (1 / 4 : ℝ) * ℓ ^ (31 / 4 : ℝ)) := by
        gcongr
    _ = (n : ℝ) ^ (1 / 3 : ℝ) * ℓ ^ 8 := by rw [h5]; ring

end DirectedUST.Internal.Thm110

end
