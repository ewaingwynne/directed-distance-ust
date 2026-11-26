module

public import DirectedUST.Internal.Section6.Core
public import DirectedUST.Internal.Section6.Range
public import DirectedUST.Internal.Section6.Busemann69
public import DirectedUST.Internal.Section6.Tight
public import DirectedUST.Internal.Section6.Lower
public import DirectedUST.Infrastructure.Walk.RunningMinWalk
public import DirectedUST.Frozen.Probability.SdpE

/-!
# Theorem 6.4: assembly (packet S6-J)

* `sec6_64_lower_far`: part (2), deterministic: for `0 ≤ j ≤ σ_0` the vertex `x_{-j}` of
  `lowerVertices` has `sdp(u_0, x_{-j}) ≥ -X(-j)` (triangle inequality through `u_T` at a
  critical `T > n`,
  `sdp_stageEmb_le` to pass from `m_{0,n}` to the infinite map);
* `sec6_64_upper_near`: part (1): from `sec6_64_key_lower` and sup-bounds on `X`, `X^n` over
  `|j| ≤ ⌈a √n⌉ + 1` and arc lengths `≤ a √n`;
* `sec6_thm_6_4`: the frozen statement; the probabilistic ingredients are `exists_arcs_le`,
  `busemann_tight`, `busemann_tight_shift`, `exists_neg_walkMinL_ge`, `sec6_walk_lower_bound`,
  each with confidence `δ / 5`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

theorem sec6_64_m1_rpow_le {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    ((⌈a * Real.sqrt n⌉₊ + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
      (a + 2) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn1
  have hc := Nat.ceil_lt_add_one (mul_nonneg ha (Real.sqrt_nonneg n))
  have h : ((⌈a * Real.sqrt n⌉₊ + 1 : ℕ) : ℝ) ≤ (a + 2) * Real.sqrt n := by
    push_cast; nlinarith
  calc ((⌈a * Real.sqrt n⌉₊ + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
      ≤ ((a + 2) * Real.sqrt n) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = (a + 2) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num

/-- **Theorem 6.4 (2), deterministic form.** For `0 ≤ j ≤ σ_0` the vertex `x_{-j}` is a vertex of
`lowerVertices` with `sdp(u_0, x_{-j}) ≥ -X(-j)`. -/
theorem sec6_64_lower_far (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : (j : ℤ) ≤ -walkMinL (prefixList ω n)) :
    ∃ v : MullinVertex (prefixList ω n),
      v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices ∧
        ENNReal.ofReal (-((busemannFn ω (-(j : ℤ)) : ℤ) : ℝ)) ≤
          sdpE (MullinVertex.u (prefixList ω n) 0) v := by
  have hne : prefixList ω n ≠ [] := by
    intro h
    have := prefixList_length ω n
    rw [h] at this; simp at this; omega
  have hk1 : walkMinL (prefixList ω n) ≤ -(j : ℤ) := by omega
  have hk2 : -(j : ℤ) ≤ -walkMinR (prefixList ω n) := by
    have := walkMinR_le_zero (prefixList ω n); omega
  obtain ⟨T, hTS, hTgt⟩ := hS.exists_gt n
  have hT : IsCriticalAt (prefixList ω T) := (isCriticalAt_iff ω (by omega)).2 hTS
  obtain ⟨β, hβ, hβy, -, hX⟩ := xk_data ω hS hx hT (by omega : n ≤ T) hk1 hk2
  refine ⟨uVtx (prefixList ω n) β, ?_, ?_⟩
  · rw [uVtx_val, ← hβy]
    exact xStage_mem_lowerVertices hne hk1 hk2
  · rw [mullinVertex_u_zero_eq_uVtx]
    set D := DirectedDistances.sdp (uVtx (prefixList ω n) 0) (uVtx (prefixList ω n) β) with hD
    unfold sdpE
    by_cases hDt : D = ⊤
    · rw [← hD, hDt]; simp
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hDt
    have hc := sdp_ne_top_stage ω hT (Nat.zero_le T)
    have hd1 := sdp_ne_top_stage ω hT (by omega : β ≤ T)
    obtain ⟨c, hc'⟩ := ENat.ne_top_iff_exists.1 hc
    obtain ⟨e, he'⟩ := ENat.ne_top_iff_exists.1 hd1
    rw [cutBase_eq_stage ω hT, ← hc', ← he'] at hX
    simp only [ENat.toNat_natCast] at hX
    -- infinite triangle
    have h1 : DirectedDistances.sdp (uVert ω 0) (uVert ω β) ≤ D := by
      have := sdp_stageEmb_le ω n (uVtx (prefixList ω n) 0) (uVtx (prefixList ω n) β)
      rwa [uVtx_eq_stageEmb ω (Nat.zero_le n), uVtx_eq_stageEmb ω hβ] at this
    have h2 := DirectedDistances.sdp_triangle (uVert ω 0) (uVert ω β) (uVert ω T)
    rw [sdp_uVert_stage ω hT (Nat.zero_le T), sdp_uVert_stage ω hT (by omega : β ≤ T)] at h2
    rw [← hc', ← he'] at h2
    have h3 : (c : ℕ∞) ≤ d + e := by
      refine h2.trans ?_
      rw [← hd] at h1
      exact add_le_add_left h1 _ |>.trans_eq' rfl
    have h4 : c ≤ d + e := by exact_mod_cast h3
    rw [← hD, ← hd]
    have : -((busemannFn ω (-(j : ℤ)) : ℤ) : ℝ) ≤ (d : ℝ) := by
      rw [hX]
      have : (c : ℤ) ≤ d + e := by exact_mod_cast h4
      push_cast
      have : ((c : ℤ) : ℝ) ≤ ((d + e : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    calc ENNReal.ofReal (-((busemannFn ω (-(j : ℤ)) : ℤ) : ℝ)) ≤ ENNReal.ofReal d :=
          ENNReal.ofReal_le_ofReal this
      _ = ((d : ℕ∞) : ℝ≥0∞) := by simp


/-- **Theorem 6.4 (1), deterministic-plus-bounds form.** If the four arcs are at most `a √n` and
`|X j|`, `|X^n j|` are at most `M m^{2/3}` for `|j| ≤ m = ⌈a√n⌉ + 1`, then every vertex of
`lowerVertices` is within `2 (M₁ + M₂) m^{2/3}` of a vertex of `upperVertices`. -/
theorem sec6_64_upper_near (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {n : ℕ} (hn : 1 ≤ n) {a M₁ M₂ : ℝ}
    (h1 : (((-walkMinL (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n)
    (h2 : (((-walkMinR (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n)
    (h3 : (((Lpos (prefixList ω n) n - walkMinL (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n)
    (h4 : (((Rw (prefixList ω n) n - walkMinR (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n)
    (hT1 : ∀ j : ℤ, |j| ≤ ((⌈a * Real.sqrt n⌉₊ + 1 : ℕ) : ℤ) →
      |((busemannFn ω j : ℤ) : ℝ)| ≤ M₁ * ((⌈a * Real.sqrt n⌉₊ + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    (hT2 : ∀ j : ℤ, |j| ≤ ((⌈a * Real.sqrt n⌉₊ + 1 : ℕ) : ℤ) →
      |((busemannFn (shiftN n ω) j : ℤ) : ℝ)| ≤
        M₂ * ((⌈a * Real.sqrt n⌉₊ + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    (v : MullinVertex (prefixList ω n))
    (hv : v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices) :
    ∃ w : MullinVertex (prefixList ω n),
      w.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧
        sdpE v w ≤ ENNReal.ofReal
          (2 * (M₁ + M₂) * ((⌈a * Real.sqrt n⌉₊ + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨k, a', b, κ, d, hk1, hk2, ha', hb, hκ1, hκ2, hsdp, hd⟩ :=
    sec6_64_key_lower ω hS hx hn hv
  have hav : a' = v := mullinVertex_ext ha'
  subst hav
  have hmin0 := walkMinL_le_zero (prefixList ω n)
  have hmax0 := walkMinR_le_zero (prefixList ω n)
  have hLpos := walkMinL_le_Lpos (prefixList ω n) (t := n) (by simp [prefixList_length])
  set m : ℕ := ⌈a * Real.sqrt n⌉₊ + 1 with hm
  have hceil : a * Real.sqrt n + 1 ≤ (m : ℝ) := by
    have := Nat.le_ceil (a * Real.sqrt n); rw [hm]; push_cast; linarith
  have rk1 : ((walkMinL (prefixList ω n) : ℤ) : ℝ) ≤ k := by exact_mod_cast hk1
  have rk2 : (k : ℝ) ≤ -((walkMinR (prefixList ω n) : ℤ) : ℝ) := by exact_mod_cast hk2
  have rκ1 : -(((Lpos (prefixList ω n) n : ℤ) : ℝ) -
      ((walkMinL (prefixList ω n) : ℤ) : ℝ)) ≤ κ := by
    exact_mod_cast hκ1
  have rκ2 : (κ : ℝ) ≤
      ((Rw (prefixList ω n) n : ℤ) : ℝ) - ((walkMinR (prefixList ω n) : ℤ) : ℝ) := by
    exact_mod_cast hκ2
  have rmin0 : ((walkMinL (prefixList ω n) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hmin0
  have rLpos : ((walkMinL (prefixList ω n) : ℤ) : ℝ) ≤ ((Lpos (prefixList ω n) n : ℤ) : ℝ) := by
    exact_mod_cast hLpos
  push_cast at h1 h2 h3 h4
  have hb : ∀ z : ℤ, (-(m : ℝ) ≤ (z : ℝ)) → ((z : ℝ) ≤ m) → |z| ≤ (m : ℤ) := by
    intro z hz1 hz2
    rw [abs_le]; constructor
    · have : (-(m : ℤ) : ℝ) ≤ z := by push_cast; exact hz1
      exact_mod_cast this
    · exact_mod_cast hz2
  have e1 : |k| ≤ (m : ℤ) := hb k (by linarith) (by linarith)
  have e2 : |κ| ≤ (m : ℤ) := hb κ (by linarith) (by linarith)
  have e3 : |-(Lpos (prefixList ω n) n - walkMinL (prefixList ω n)) - 1| ≤ (m : ℤ) :=
    hb _ (by push_cast; linarith) (by push_cast; linarith)
  have e4 : |walkMinL (prefixList ω n) - 1| ≤ (m : ℤ) :=
    hb _ (by push_cast; linarith) (by push_cast; linarith)
  have b1 := hT1 k e1
  have b2 := hT2 κ e2
  have b3 := hT2 _ e3
  have b4 := hT1 _ e4
  refine ⟨b, ‹_›, ?_⟩
  unfold sdpE
  rw [hsdp]
  have hdR : (d : ℝ) ≤ 2 * (M₁ + M₂) * (m : ℝ) ^ ((2 : ℝ) / 3) := by
    have := (Int.cast_le (R := ℝ)).2 hd
    push_cast at this
    have a1 := (abs_le.1 b1).2
    have a2 := (abs_le.1 b2).1
    have a3 := (abs_le.1 b3).2
    have a4 := (abs_le.1 b4).1
    linarith
  calc ((d : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal d := by simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal hdR


/-- **Theorem 6.4**, in the shape of the frozen statement. -/
theorem sec6_thm_6_4 : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    walkLaw.real {ω | ¬ (
      (∀ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices →
          ∃ w : MullinVertex (prefixList ω n),
            w.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧
              sdpE v w ≤ ENNReal.ofReal (A * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∃ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices ∧
          ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
            sdpE (MullinVertex.u (prefixList ω n) 0) v))} ≤ δ := by
  intro δ hδ hδ1
  have hδ' : 0 < δ / 5 := by positivity
  obtain ⟨a, ha, harc⟩ := RunningMin.exists_arcs_le hδ'
  obtain ⟨M₁, hM₁, hT1⟩ := busemann_tight hδ'
  obtain ⟨M₂, hM₂, hT2⟩ := busemann_tight_shift hδ'
  obtain ⟨a', ha', ha'1, hσ⟩ := RunningMin.exists_neg_walkMinL_ge hδ'
  obtain ⟨ε, hε, m₀, hlow⟩ := sec6_walk_lower_bound (δ / 5) hδ'
  have hap : 0 < a' ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos ha' _
  set A : ℝ := max (max 2 (2 * (M₁ + M₂) * (a + 2) ^ ((2 : ℝ) / 3)))
    (1 / (ε * a' ^ ((2 : ℝ) / 3))) with hA
  refine ⟨A, lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _)), 
    ⌈(a' ^ 4)⁻¹⌉₊ + ⌈(m₀ / a') ^ 2⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hninv : (a' ^ 4)⁻¹ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(a' ^ 4)⁻¹⌉₊ ≤ n))
  have hn' : 1 ≤ a' ^ 4 * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hninv (by positivity : (0 : ℝ) ≤ a' ^ 4)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have hsq : m₀ / a' ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(m₀ / a') ^ 2⌉₊ ≤ n))
  have hm0 : (m₀ : ℝ) ≤ a' * Real.sqrt n := by
    rw [div_le_iff₀ ha'] at hsq; linarith
  set m1 : ℕ := ⌈a * Real.sqrt n⌉₊ + 1 with hm1
  set m2 : ℕ := ⌈a' * Real.sqrt n⌉₊ with hm2
  have hm2R : a' * Real.sqrt n ≤ (m2 : ℝ) := Nat.le_ceil _
  have hm2m0 : m₀ ≤ m2 := by exact_mod_cast hm0.trans hm2R
  have hm1pos : 1 ≤ m1 := by omega
  -- the bad events
  set G1 : Set (ℕ → Step) := {ω |
        (((-walkMinL (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((-walkMinR (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((Lpos (prefixList ω n) n - walkMinL (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((Rw (prefixList ω n) n - walkMinR (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n}
    with hG1
  have hG1m : MeasurableSet G1 := by
    have : G1 = (fun ω : ℕ → Step => prefixList ω n) ⁻¹' {l : List Step |
        (((-walkMinL l : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((-walkMinR l : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((Lpos l n - walkMinL l : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((Rw l n - walkMinR l : ℤ)) : ℝ) ≤ a * Real.sqrt n} := rfl
    rw [this]
    exact (measurable_prefixList n) MeasurableSpace.measurableSet_top
  have hG1c : walkLaw.real G1ᶜ ≤ δ / 5 := by
    rw [probReal_compl_eq_one_sub hG1m]
    linarith [harc n hn1]
  set T1 : Set (ℕ → Step) := {ω | ∃ j : ℤ, |j| ≤ (m1 : ℤ) ∧
      M₁ * (m1 : ℝ) ^ (2 / 3 : ℝ) < |((busemannFn ω j : ℤ) : ℝ)|} with hT1d
  set T2 : Set (ℕ → Step) := {ω | ∃ j : ℤ, |j| ≤ (m1 : ℤ) ∧
      M₂ * (m1 : ℝ) ^ (2 / 3 : ℝ) < |((busemannFn (shiftN n ω) j : ℤ) : ℝ)|} with hT2d
  set Z4 : Set (ℕ → Step) := {ω | (((-walkMinL (prefixList ω n) : ℤ)) : ℝ) < a' * Real.sqrt n}
    with hZ4
  set Z5 : Set (ℕ → Step) := {ω | ∀ j : ℕ, j ≤ m2 →
        -((busemannFn ω (-(j : ℤ)) : ℤ) : ℝ) < ε * (m2 : ℝ) ^ ((2 : ℝ) / 3)} with hZ5
  have hsub : {ω | ¬ (
      (∀ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices →
          ∃ w : MullinVertex (prefixList ω n),
            w.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧
              sdpE v w ≤ ENNReal.ofReal (A * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∃ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices ∧
          ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
            sdpE (MullinVertex.u (prefixList ω n) 0) v))} ≤ᵐ[walkLaw]
      (G1ᶜ ∪ T1 ∪ T2 ∪ Z4 ∪ Z5) := by
    filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome] with ω hS hx hbad
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    obtain ⟨⟨⟨⟨hg, hn1'⟩, hn2'⟩, hn4⟩, hn5⟩ := hnot
    apply hbad
    obtain ⟨g1, g2, g3, g4⟩ := hg
    have hT1' : ∀ j : ℤ, |j| ≤ (m1 : ℤ) →
        |((busemannFn ω j : ℤ) : ℝ)| ≤ M₁ * (m1 : ℝ) ^ (2 / 3 : ℝ) := by
      intro j hj; by_contra h; exact hn1' ⟨j, hj, not_le.1 h⟩
    have hT2' : ∀ j : ℤ, |j| ≤ (m1 : ℤ) →
        |((busemannFn (shiftN n ω) j : ℤ) : ℝ)| ≤ M₂ * (m1 : ℝ) ^ (2 / 3 : ℝ) := by
      intro j hj; by_contra h; exact hn2' ⟨j, hj, not_le.1 h⟩
    have hpow := sec6_64_m1_rpow_le ha.le hn1
    have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    refine ⟨fun v hv => ?_, ?_⟩
    · obtain ⟨w, hw, hws⟩ := sec6_64_upper_near ω hS hx hn1 g1 g2 g3 g4 hT1' hT2' v hv
      refine ⟨w, hw, hws.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have hAge : 2 * (M₁ + M₂) * (a + 2) ^ ((2 : ℝ) / 3) ≤ A :=
        by rw [hA]; exact (le_max_right _ _).trans (le_max_left _ _)
      calc 2 * (M₁ + M₂) * (m1 : ℝ) ^ ((2 : ℝ) / 3)
          ≤ 2 * (M₁ + M₂) * ((a + 2) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * (M₁ + M₂) * (a + 2) ^ ((2 : ℝ) / 3)) * (n : ℝ) ^ ((1 : ℝ) / 3) := by ring
        _ ≤ A * (n : ℝ) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right hAge hn3
    · have hs0 : ((-walkMinL (prefixList ω n) : ℤ) : ℝ) ≥ a' * Real.sqrt n := not_lt.1 hn4
      have hmin0 := walkMinL_le_zero (prefixList ω n)
      obtain ⟨s, hs⟩ : ∃ s : ℕ, -walkMinL (prefixList ω n) = (s : ℤ) :=
        ⟨(-walkMinL (prefixList ω n)).toNat, by omega⟩
      have hsR : a' * Real.sqrt n ≤ (s : ℝ) := by
        rw [hs] at hs0; exact_mod_cast hs0
      have hm2s : m2 ≤ s := Nat.ceil_le.2 hsR
      simp only [hZ5, Set.mem_ofPred_eq, not_forall, not_lt] at hn5
      obtain ⟨j, hj, hjε⟩ := hn5
      obtain ⟨v, hv, hvs⟩ := sec6_64_lower_far ω hS hx hn1 (j := j) (by omega)
      refine ⟨v, hv, le_trans (ENNReal.ofReal_le_ofReal ?_) hvs⟩
      have hm2pow : a' ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (m2 : ℝ) ^ ((2 : ℝ) / 3) := by
        calc a' ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (a' * Real.sqrt n) ^ ((2 : ℝ) / 3) := by
              rw [Real.mul_rpow ha'.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
                ← Real.rpow_mul (Nat.cast_nonneg n)]
              norm_num
          _ ≤ (m2 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hm2R (by norm_num)
      have hAinv : A⁻¹ ≤ ε * a' ^ ((2 : ℝ) / 3) := by
        have hApos : 0 < 1 / (ε * a' ^ ((2 : ℝ) / 3)) := by positivity
        have : 1 / (ε * a' ^ ((2 : ℝ) / 3)) ≤ A := by rw [hA]; exact le_max_right _ _
        calc A⁻¹ ≤ (1 / (ε * a' ^ ((2 : ℝ) / 3)))⁻¹ := inv_anti₀ hApos this
          _ = _ := by rw [one_div, inv_inv]
      have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      calc A⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 3)
          ≤ (ε * a' ^ ((2 : ℝ) / 3)) * (n : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hAinv hn3
        _ = ε * (a' ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ ≤ ε * (m2 : ℝ) ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_left hm2pow hε.le
        _ ≤ _ := hjε
  have h5 : walkLaw.real (G1ᶜ ∪ T1 ∪ T2 ∪ Z4 ∪ Z5) ≤ δ := by
    have e1 := hT1 m1 hm1pos
    have e2 := hT2 n m1 hm1pos
    have e4 := hσ n hn'
    have e5 := hlow m2 hm2m0
    have u1 := measureReal_union_le (μ := walkLaw) (G1ᶜ ∪ T1 ∪ T2 ∪ Z4) Z5
    have u2 := measureReal_union_le (μ := walkLaw) (G1ᶜ ∪ T1 ∪ T2) Z4
    have u3 := measureReal_union_le (μ := walkLaw) (G1ᶜ ∪ T1) T2
    have u4 := measureReal_union_le (μ := walkLaw) G1ᶜ T1
    linarith
  exact (real_mono_ae_tight walkLaw hsub).trans h5

end DirectedUST.Internal
