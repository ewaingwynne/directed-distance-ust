module

public import DirectedUST.Internal.Thm112.Transfer
public import DirectedUST.Internal.Thm110.Scales
public import DirectedUST.Internal.Thm110.Bridge
public import DirectedUST.Frozen.Anchors.Prop_7_1
public import DirectedUST.Frozen.Anchors.Prop_7_2

/-!
# One-window couplings and bounds for Theorem 1.12 (packet T7)

* `exists_crt_coupling_up`, `exists_crt_coupling_low`: from the sealed `prop_7_1`, `prop_7_2` and
  the scales of the Mullin map (`scaleUp_of_thm_6_1`, `scaleLow_of_thm_6_4`, consumed only through
  the hypotheses `Thm61Stmt`, `Thm64Stmt`), the deterministic chains (7.23)-(7.24) and (7.27)-(7.28)
  (`crt_up_of_events`, `crt_low_of_events`) give a sequence of spaces carrying planar Brownian
  pairs on `[0, m]` for which the induced mated-CRT map `G_{0,m}` has
  `sdp(1, m) < m^{1/3} (log m)^{31/4}` except with probability `O(m^{-p})`, resp. has some pair at
  distance `≥ m^{1/3} (log m)^{-17/4}` except with probability `≤ δ`.
* `crtUp_prob_le`, `crtLow_prob_le`: the same bounds for the (measurable, countable-time) events
  `crtUp`, `crtLow` on an *arbitrary* `FwdPair`, with constants independent of the space, by the law
  transfer `measure_pair_eq` and a.e. continuity (`sdpE_crt_eq_crtQ_nnreal`).
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm112

open MeasureTheory ProbabilityTheory Set Filter Asymptotics Quiver DirectedDistances
  DirectedUST.Internal.Thm110
open scoped ENNReal NNReal Topology

universe u

/-- The two conclusions of Proposition 7.1 (with `n = m` in the logarithm) for a step list. -/
def prop71Ev (c : ℝ) (m : ℕ) (xs : List Step) : Prop :=
  (∀ a b : MatedVertex xs 0 xs.length, a.val < b.val →
      sdpE (MullinVertex.u xs ⟨a.val, Nat.lt_succ_of_le a.le_hi⟩)
        (MullinVertex.u xs ⟨b.val, Nat.lt_succ_of_le b.le_hi⟩) ≤ sdpE a b) ∧
  (∀ a b : MatedVertex xs 0 xs.length, a.val = 1 → b.val = xs.length →
      sdpE a b ≤ ENNReal.ofReal (c * Real.log m) *
        (sdpE (MullinVertex.u xs 0) (MullinVertex.u xs (Fin.last xs.length)) + 1))

theorem prop71_bigO (p : ℝ) (hp : 0 ≤ p) : ∃ c : ℝ, 0 < c ∧
    (fun n : ℕ => walkLaw.real {ω | ¬ prop71Ev c n (prefixList ω n)}) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-p) := by
  obtain ⟨c, hc, h⟩ := prop_7_1 p hp
  exact ⟨c, hc, h⟩

/-- `CompEvent` is monotone in the constant (for `0 < c ≤ c'`). -/
theorem compEvent_mono {n : ℕ} {c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c') {z : Fin n → Step}
    {s : Fin n → Bool × Bool} {bl br : ℝ≥0 → ℝ} (h : CompEvent n c z s bl br) :
    CompEvent n c' z s bl br := by
  intro a b hab
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h a b hab
  have hL : (0 : ℝ) ≤ (Real.log n ^ 3)⁻¹ := by
    have := Real.log_natCast_nonneg n
    positivity
  have e1 : ENNReal.ofReal (c'⁻¹ * (Real.log n ^ 3)⁻¹) ≤ ENNReal.ofReal (c⁻¹ * (Real.log n ^ 3)⁻¹) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_anti₀ hc hcc) hL)
  have e2 : ENNReal.ofReal (c * Real.log n ^ 3) ≤ ENNReal.ofReal (c' * Real.log n ^ 3) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcc (by
      have := Real.log_natCast_nonneg n; positivity))
  exact ⟨⟨le_trans (by gcongr) h1, le_trans h2 (by gcongr)⟩,
    le_trans (by gcongr) h3, le_trans h4 (by gcongr)⟩

theorem toMatedCRT_of_crt {m : ℕ} (xs : List Step) {L R : ℝ → ℝ} (a : MatedCRTVertex L R 0 m) :
    (⟨a.val.toNat, by have := a.lo_lt; omega, by have := a.le_hi; omega⟩ :
      MatedVertex xs 0 m).toMatedCRT L R = a := by
  obtain ⟨v, h1, h2⟩ := a
  simp only [MatedVertex.toMatedCRT, MatedCRTVertex.mk.injEq]
  omega

/-- (7.23)-(7.24): deterministic upper bound on the event of `CompEvent`, Proposition 7.1 (b)
and the upper scale of the Mullin map. -/
theorem crt_up_of_events {m : ℕ} (hm : 2 ≤ m) {c c₇₁ : ℝ} {z : Fin m → Step}
    {s : Fin m → Bool × Bool} {bl br : ℝ≥0 → ℝ} (hc : CompEvent m c z s bl br)
    (h71 : (prop71Ev c₇₁ m (List.ofFn z)))
    (hN : ∀ x : ℝ≥0∞,
      x < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (11 / 3 : ℝ)) →
      ENNReal.ofReal (c * Real.log m ^ 3) * (ENNReal.ofReal (c₇₁ * Real.log m) * (x + 1)) <
        ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)))
    (hsc : sdpE (MullinVertex.u (List.ofFn z) 0)
        (MullinVertex.u (List.ofFn z) (Fin.last (List.ofFn z).length)) <
      ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (11 / 3 : ℝ)))
    (a b : MatedCRTVertex (fun t => bl t.toNNReal) (fun t => br t.toNNReal) 0 m)
    (ha : a.val = 1) (hb : b.val = m) :
    sdpE a b < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) := by
  have key := sdp_G_le hm hc h71.2
    (⟨a.val.toNat, by have := a.lo_lt; omega, by have := a.le_hi; omega⟩ : MatedVertex _ 0 m)
    (⟨b.val.toNat, by have := b.lo_lt; omega, by have := b.le_hi; omega⟩ : MatedVertex _ 0 m)
    (by simp [ha]) (by simp [hb])
  rw [toMatedCRT_of_crt, toMatedCRT_of_crt] at key
  exact key.trans_lt (hN _ hsc)

/-- Transport of a distance along an equality of the upper endpoint. -/
theorem sdpE_matedVertex_cast {xs : List Step} {n n' : ℕ} (h : n = n') (a b : MatedVertex xs 0 n) :
    sdpE (⟨a.val, a.lo_lt, h ▸ a.le_hi⟩ : MatedVertex xs 0 n')
      ⟨b.val, b.lo_lt, h ▸ b.le_hi⟩ = sdpE a b := by
  subst h; rfl

/-- (7.27)-(7.28): deterministic lower bound on the event of `CompEvent`, Proposition 7.1 (a)
and the lower scale of the Mullin map. -/
theorem crt_low_of_events {m : ℕ} {c A : ℝ} {z : Fin m → Step}
    {s : Fin m → Bool × Bool} {bl br : ℝ≥0 → ℝ} (hc : CompEvent m c z s bl br)
    {c₇₁ : ℝ} (h71 : prop71Ev c₇₁ m (List.ofFn z))
    (hbig : 1 < A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ))
    (hchain : ∀ x : ℝ≥0∞, ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤ x →
      ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ)) ≤
        ENNReal.ofReal (c⁻¹ * (Real.log m ^ 3)⁻¹) * x)
    (hsc : ∃ a b : Fin ((List.ofFn z).length + 1), 1 ≤ a.val ∧ a ≤ b ∧
      ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤
        sdpE (MullinVertex.u (List.ofFn z) a) (MullinVertex.u (List.ofFn z) b)) :
    ∃ a b : MatedCRTVertex (fun t => bl t.toNNReal) (fun t => br t.toNNReal) 0 m,
      a.val ≤ b.val ∧
      ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ)) ≤ sdpE a b := by
  obtain ⟨a, b, ha, hab, hge⟩ := hsc
  have hlen : (List.ofFn z).length = m := List.length_ofFn
  have hne : a ≠ b := by
    rintro rfl
    rw [Mated.sdpE_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hge
    linarith
  have hlt : a.val < b.val := lt_of_le_of_ne hab (fun h => hne (Fin.ext h))
  have hbm : b.val ≤ m := by have := b.2; omega
  have ham : a.val ≤ m := by omega
  let a₁ : MatedVertex (List.ofFn z) 0 (List.ofFn z).length :=
    ⟨a.val, by omega, by have := a.2; omega⟩
  let b₁ : MatedVertex (List.ofFn z) 0 (List.ofFn z).length :=
    ⟨b.val, by omega, by have := b.2; omega⟩
  have h1 := h71.1 a₁ b₁ hlt
  let a₂ : MatedVertex (List.ofFn z) 0 m := ⟨a.val, by omega, ham⟩
  let b₂ : MatedVertex (List.ofFn z) 0 m := ⟨b.val, by omega, hbm⟩
  have h2 : sdpE a₂ b₂ = sdpE a₁ b₁ := sdpE_matedVertex_cast hlen a₁ b₁
  have hcomp := (hc a₂ b₂ hlt).2.1
  have hx := hchain (sdpE a₂ b₂) (by rw [h2]; exact le_trans hge h1)
  refine ⟨a₂.toMatedCRT _ _, b₂.toMatedCRT _ _, ?_, ?_⟩
  · change ((a.val : ℕ) : ℤ) ≤ ((b.val : ℕ) : ℤ)
    exact_mod_cast hab
  · exact le_trans hx hcomp

theorem isBigO_of_le_add3 {f g₁ g₂ g₃ g : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m)
    (hle : ∀ᶠ m in atTop, f m ≤ g₁ m + g₂ m + g₃ m) (h1 : g₁ =O[atTop] g) (h2 : g₂ =O[atTop] g)
    (h3 : g₃ =O[atTop] g) : f =O[atTop] g := by
  refine IsBigO.trans (g := fun m => g₁ m + g₂ m + g₃ m) (IsBigO.of_bound 1 ?_) ((h1.add h2).add h3)
  filter_upwards [hle] with m hm
  rw [Real.norm_of_nonneg (hf m), one_mul]
  rw [Real.norm_eq_abs]
  exact hm.trans (le_abs_self _)

/-- **Upper coupling** (7.23)-(7.24): there is a sequence of probability spaces carrying planar
Brownian pairs on `[0, m]` (`BMPairOn m`) such that, for every `p > 0`, the probability that some
pair `(1, m)` of `G_{0,m}` is at directed distance at least `m^{1/3} (log m)^{31/4}` is
`O(m^{-p})`.  Consumes only the statement `Thm61Stmt` of Theorem 6.1. -/
theorem exists_crt_coupling_up (h : Thm61Stmt) :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (L R : ∀ n, ℝ≥0 → Ω n → ℝ), (∀ m : ℕ, BMPairOn m (L m) (R m) (P m)) ∧
      ∀ p : ℝ, 0 < p →
        (fun m : ℕ => (P m).real {ω | ∃ a b : MatedCRTVertex (fun t => L m t.toNNReal ω)
            (fun t => R m t.toNNReal ω) 0 m, a.val = 1 ∧ b.val = m ∧
            ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) ≤ sdpE a b})
          =O[atTop] fun m : ℕ => (m : ℝ) ^ (-p) := by
  obtain ⟨Ω, _, P, Z, S, L, R, hC, hcomp⟩ := prop_7_2
  refine ⟨Ω, inferInstance, P, L, R, fun m => IsCouplingSeq.bmPairOn hC m, fun p hp => ?_⟩
  obtain ⟨c, hc, hO2⟩ := hcomp p hp
  obtain ⟨c₇₁, hc₇₁, hO1⟩ := prop71_bigO p hp.le
  have hO3 := scaleUp_of_thm_6_1 h p hp
  obtain ⟨N, hN⟩ := Mated.chain_up_arith c c₇₁ hc hc₇₁
  refine isBigO_of_le_add3 (fun _ => measureReal_nonneg) ?_ hO2 hO1 hO3
  filter_upwards [eventually_ge_atTop (max N 2)] with m hm
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hmN : N ≤ m := (le_max_left _ _).trans hm
  have := hC.prob m
  have e2 := real_ofFn_event (hC.hZ m) (fun xs => ¬ prop71Ev c₇₁ m xs)
  have e3 := real_ofFn_event (hC.hZ m) (fun xs => ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) *
    Real.log m ^ (11 / 3 : ℝ)) ≤ sdpE (MullinVertex.u xs 0) (MullinVertex.u xs (Fin.last xs.length)))
  have hsub : {ω | ∃ a b : MatedCRTVertex (fun t => L m t.toNNReal ω)
      (fun t => R m t.toNNReal ω) 0 m, a.val = 1 ∧ b.val = m ∧
      ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) ≤ sdpE a b} ⊆
      ({ω | ¬ CompEvent m c (Z m ω) (S m ω) (L m · ω) (R m · ω)} ∪
        {ω | ¬ prop71Ev c₇₁ m (List.ofFn (Z m ω))}) ∪
      {ω | ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (11 / 3 : ℝ)) ≤
        sdpE (MullinVertex.u (List.ofFn (Z m ω)) 0)
          (MullinVertex.u (List.ofFn (Z m ω)) (Fin.last (List.ofFn (Z m ω)).length))} := by
    rintro ω ⟨a, b, ha, hb, hge⟩
    by_contra hω
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hω
    obtain ⟨⟨hc1, h71⟩, hsc⟩ := hω
    exact absurd hge (not_le.2 (crt_up_of_events hm2 hc1 h71 (hN m hmN) hsc a b ha hb))
  rw [← e2, ← e3]
  exact le_trans (measureReal_mono hsub)
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))

theorem eventually_lt_of_isBigO_rpow {f : ℕ → ℝ} (hf : f =O[atTop] fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, f n < ε := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop
  exact (hf.trans_tendsto ht).eventually (gt_mem_nhds hε)

/-- **Lower coupling** (7.27)-(7.28): for `δ > 0` there is a sequence of probability spaces carrying
planar Brownian pairs on `[0, m]` such that, for all large `m`, with probability at least `1 - δ`
some pair `a ≤ b` of `G_{0,m}` is at directed distance at least `m^{1/3} (log m)^{-17/4}`.
Consumes only the statement `Thm64Stmt` of Theorem 6.4. -/
theorem exists_crt_coupling_low (h : Thm64Stmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (L R : ∀ n, ℝ≥0 → Ω n → ℝ), (∀ m : ℕ, BMPairOn m (L m) (R m) (P m)) ∧
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        (P m).real {ω | ∀ a b : MatedCRTVertex (fun t => L m t.toNNReal ω)
            (fun t => R m t.toNNReal ω) 0 m, a.val ≤ b.val →
            sdpE a b < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ))} ≤ δ := by
  obtain ⟨Ω, _, P, Z, S, L, R, hC, hcomp⟩ := prop_7_2
  refine ⟨Ω, inferInstance, P, L, R, fun m => IsCouplingSeq.bmPairOn hC m, ?_⟩
  obtain ⟨c, hc, hO2⟩ := hcomp 1 one_pos
  obtain ⟨c₇₁, hc₇₁, hO1⟩ := prop71_bigO 1 zero_le_one
  have hδ₀ : 0 < min (δ / 3) (1 / 2) := lt_min (by positivity) (by norm_num)
  obtain ⟨A, hA, N₃, hN₃⟩ := scaleLow_of_thm_6_4 h _ hδ₀
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  obtain ⟨N₄, hN₄⟩ := Mated.chain_low_arith (max c 1) A (le_max_right _ _) hA
  have hA0 : 0 < A := by linarith
  have ev2 := eventually_lt_of_isBigO_rpow hO2 (show 0 < δ / 3 by positivity)
  have ev1 := eventually_lt_of_isBigO_rpow hO1 (show 0 < δ / 3 by positivity)
  have ev4 : ∀ᶠ m : ℕ in atTop, 1 < A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (inv_pos.2 hA0)).eventually_gt_atTop 1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev4.and
    ((eventually_ge_atTop (max N₃ N₄)).and (eventually_ge_atTop 2)))))
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨e1, e2, e4, hm34, hm2⟩ := hN m hm
  have hm3 : N₃ ≤ m := (le_max_left _ _).trans hm34
  have hm4 : N₄ ≤ m := (le_max_right _ _).trans hm34
  have := hC.prob m
  have r2 := real_ofFn_event (hC.hZ m) (fun xs => ¬ prop71Ev c₇₁ m xs)
  have r3 := real_ofFn_event (hC.hZ m) (fun xs => ¬ ∃ a b : Fin (xs.length + 1), 1 ≤ a.val ∧ a ≤ b ∧
    ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤ sdpE (MullinVertex.u xs a) (MullinVertex.u xs b))
  have hsub : {ω | ∀ a b : MatedCRTVertex (fun t => L m t.toNNReal ω)
      (fun t => R m t.toNNReal ω) 0 m, a.val ≤ b.val →
      sdpE a b < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ))} ⊆
      ({ω | ¬ CompEvent m c (Z m ω) (S m ω) (L m · ω) (R m · ω)} ∪
        {ω | ¬ prop71Ev c₇₁ m (List.ofFn (Z m ω))}) ∪
      {ω | ¬ ∃ a b : Fin ((List.ofFn (Z m ω)).length + 1), 1 ≤ a.val ∧ a ≤ b ∧
        ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤
          sdpE (MullinVertex.u (List.ofFn (Z m ω)) a) (MullinVertex.u (List.ofFn (Z m ω)) b)} := by
    intro ω hω
    by_contra hbad
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hbad
    obtain ⟨⟨hc1, h71⟩, hsc⟩ := hbad
    obtain ⟨a, b, hab, hge⟩ := crt_low_of_events (compEvent_mono hc (le_max_left c 1) hc1) h71 e4
      (hN₄ m hm4) hsc
    exact absurd (hω a b hab) (not_lt.2 hge)
  have b3 : walkLaw.real {ω | ¬ ∃ a b : Fin ((prefixList ω m).length + 1), 1 ≤ a.val ∧ a ≤ b ∧
      ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤
        sdpE (MullinVertex.u (prefixList ω m) a) (MullinVertex.u (prefixList ω m) b)} ≤ δ / 3 :=
    (hN₃ m hm3).trans (min_le_left _ _)
  have hr := le_trans (measureReal_mono (μ := P m) hsub)
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  rw [r2, r3] at hr
  linarith

/-! ### Transfer to an arbitrary forward planar Brownian pair -/

/-- **One-window upper bound**, uniform over the probability space: on every `FwdPair`, the
(measurable, countable-time) event `crtUp` at threshold `m^{1/3} (log m)^{31/4}` has probability
at most `C m^{-p}` for `m ≥ N`, with `C, N` independent of the space. -/
theorem crtUp_prob_le (h : Thm61Stmt) (p : ℝ) :
    ∃ (C : ℝ) (N : ℕ), ∀ {Ω : Type u} [MeasurableSpace Ω] {L R : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      FwdPair L R P → ∀ m : ℕ, N ≤ m →
        P {ω | crtUp (ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)))
          (restrictT m (L · ω)) (restrictT m (R · ω))} ≤ ENNReal.ofReal (C * (m : ℝ) ^ (-p)) := by
  rcases le_or_gt p 0 with hp | hp
  · refine ⟨1, 1, fun {Ω} _ {L R P} hP m hm => ?_⟩
    have := hP.prob
    refine (prob_le_one).trans ?_
    rw [ENNReal.one_le_ofReal, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hm) (by linarith)
  · obtain ⟨Ω₀, _, P₀, L₀, R₀, hB, hO⟩ := exists_crt_coupling_up h
    obtain ⟨C, -, hCb⟩ := (hO p hp).exists_pos
    obtain ⟨N, hN⟩ := eventually_atTop.1 hCb.bound
    refine ⟨C, max N 1, fun {Ω} _ {L R P} hP m hm => ?_⟩
    have hmN : N ≤ m := (le_max_left _ _).trans hm
    have := (hB m).prob
    have hmeas := measure_pair_eq (hP.on m) (hB m) (measurableSet_crtUp m
      (ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ))))
    have hae : {ω | crtUp (ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)))
          (restrictT m (L₀ m · ω)) (restrictT m (R₀ m · ω))} ≤ᵐ[P₀ m]
        {ω | ∃ a b : MatedCRTVertex (fun t => L₀ m t.toNNReal ω) (fun t => R₀ m t.toNNReal ω) 0 m,
          a.val = 1 ∧ b.val = m ∧
          ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) ≤ sdpE a b} := by
      filter_upwards [(hB m).hL.cont, (hB m).hR.cont] with ω hL hR hS
      obtain ⟨a, b, ha, hb, hT⟩ := hS
      refine ⟨⟨a.val, a.pos, a.le⟩, ⟨b.val, b.pos, b.le⟩, ha, hb, ?_⟩
      rw [sdpE_crt_eq_crtQ_nnreal hL hR]
      exact hT
    calc _ = _ := hmeas
      _ ≤ _ := measure_mono_ae hae
      _ = _ := (ofReal_measureReal (measure_ne_top (P₀ m) _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have := hN m hmN
        rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)] at this
        exact this)

/-- **One-window lower bound**, uniform over the probability space. -/
theorem crtLow_prob_le (h : Thm64Stmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {Ω : Type u} [MeasurableSpace Ω] {L R : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      FwdPair L R P → ∀ m : ℕ, N ≤ m →
        P {ω | crtLow (ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ)))
          (restrictT m (L · ω)) (restrictT m (R · ω))} ≤ ENNReal.ofReal δ := by
  obtain ⟨Ω₀, _, P₀, L₀, R₀, hB, N, hN⟩ := exists_crt_coupling_low h δ hδ
  refine ⟨N, fun {Ω} _ {L R P} hP m hm => ?_⟩
  have := (hB m).prob
  have hmeas := measure_pair_eq (hP.on m) (hB m) (measurableSet_crtLow m
    (ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ))))
  have hae : {ω | crtLow (ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ)))
        (restrictT m (L₀ m · ω)) (restrictT m (R₀ m · ω))} ≤ᵐ[P₀ m]
      {ω | ∀ a b : MatedCRTVertex (fun t => L₀ m t.toNNReal ω) (fun t => R₀ m t.toNNReal ω) 0 m,
        a.val ≤ b.val →
        sdpE a b < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ))} := by
    filter_upwards [(hB m).hL.cont, (hB m).hR.cont] with ω hL hR hS a b hab
    rw [sdpE_crt_eq_crtQ_nnreal hL hR]
    exact hS ⟨a.val, a.lo_lt, a.le_hi⟩ ⟨b.val, b.lo_lt, b.le_hi⟩ hab
  calc _ = _ := hmeas
    _ ≤ _ := measure_mono_ae hae
    _ = _ := (ofReal_measureReal (measure_ne_top (P₀ m) _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hN m hm)

end DirectedUST.Internal.Thm112
