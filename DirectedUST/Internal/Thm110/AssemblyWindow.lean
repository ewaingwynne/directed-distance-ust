module

public import DirectedUST.Internal.Thm112.Coupling
public import DirectedUST.Internal.Thm110.Window
public import DirectedUST.Internal.Thm110.SignMeandric
public import DirectedUST.Frozen.MatedMeandric.MatedVertex_toOpenMeandric

/-!
# One-window bounds for the open meandric system of a sign pair (packet T11)

`ims_window_up`, `ims_window_low`: the `S`-side analogues of `exists_crt_coupling_up/low`.  The
sealed `prop_7_1`, `prop_7_2` give a coupling `(Z, S, L, R)`; the deterministic chains (7.23)-(7.24)
and (7.27)-(7.28) (with `sdp_IMS_le` and the first conjunct of `CompEvent`) bound the directed
distance in `IMS_{0,m}` of the sign pair `S m`, whose law is `signMeasure m`.  The scales of the
Mullin map are consumed only through `Thm61Stmt`, `Thm64Stmt`.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory Set Filter Asymptotics DirectedUST DirectedUST.Mated
  DirectedUST.Internal.Thm112
open scoped ENNReal NNReal Topology

/-- Transfer of a sign-pair event along a map with law `signMeasure m`. -/
theorem real_sign_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {S : Ω → SignPair m} (hS : HasLaw S (signMeasure m) P) (Q : Set (SignPair m)) :
    P.real {ω | S ω ∈ Q} = (signMeasure m).real Q := by
  have h1 : P {ω | S ω ∈ Q} = signMeasure m Q := by
    rw [← hS.map_eq, Measure.map_apply_of_aemeasurable hS.aemeasurable MeasurableSet.of_discrete]
    rfl
  simp only [Measure.real, h1]

theorem toOpen_of_ims {m : ℕ} (xs : List Step) {SL SR : ℤ → ℤ} (a : OpenMeandricVertex SL SR 0 m) :
    (⟨a.val.toNat, by have := a.lo_lt; omega, by have := a.le_hi; omega⟩ :
      MatedVertex xs 0 m).toOpenMeandric SL SR = a := by
  obtain ⟨v, h1, h2⟩ := a
  simp only [MatedVertex.toOpenMeandric, OpenMeandricVertex.mk.injEq]
  omega

/-- (7.23)-(7.24) for `IMS_{0,m}`. -/
theorem ims_up_of_events {m : ℕ} (hm : 2 ≤ m) {c c₇₁ : ℝ} {z : Fin m → Step}
    {s : Fin m → Bool × Bool} {bl br : ℝ≥0 → ℝ} (hc : CompEvent m c z s bl br)
    (h71 : prop71Ev c₇₁ m (List.ofFn z))
    (hN : ∀ x : ℝ≥0∞,
      x < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (11 / 3 : ℝ)) →
      ENNReal.ofReal (c * Real.log m ^ 3) * (ENNReal.ofReal (c₇₁ * Real.log m) * (x + 1)) <
        ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)))
    (hsc : sdpE (MullinVertex.u (List.ofFn z) 0)
        (MullinVertex.u (List.ofFn z) (Fin.last (List.ofFn z).length)) <
      ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (11 / 3 : ℝ)))
    (a b : SignIMS s 0 (m : ℤ)) (ha : a.val = 1) (hb : b.val = m) :
    sdpE a b < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) := by
  have key := sdp_IMS_le hm hc h71.2
    (⟨a.val.toNat, by have := a.lo_lt; omega, by have := a.le_hi; omega⟩ : MatedVertex _ 0 m)
    (⟨b.val.toNat, by have := b.lo_lt; omega, by have := b.le_hi; omega⟩ : MatedVertex _ 0 m)
    (by simp [ha]) (by simp [hb])
  rw [toOpen_of_ims, toOpen_of_ims] at key
  exact key.trans_lt (hN _ hsc)

/-- (7.27)-(7.28) for `IMS_{0,m}`. -/
theorem ims_low_of_events {m : ℕ} {c A : ℝ} {z : Fin m → Step}
    {s : Fin m → Bool × Bool} {bl br : ℝ≥0 → ℝ} (hc : CompEvent m c z s bl br)
    {c₇₁ : ℝ} (h71 : prop71Ev c₇₁ m (List.ofFn z))
    (hchain : ∀ x : ℝ≥0∞, ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤ x →
      ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ)) ≤
        ENNReal.ofReal (c⁻¹ * (Real.log m ^ 3)⁻¹) * x)
    (hbig : 1 < A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ))
    (hsc : ∃ a b : Fin ((List.ofFn z).length + 1), 1 ≤ a.val ∧ a ≤ b ∧
      ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤
        sdpE (MullinVertex.u (List.ofFn z) a) (MullinVertex.u (List.ofFn z) b)) :
    ∃ a b : SignIMS s 0 (m : ℤ), a.val ≤ b.val ∧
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
  have hcomp := (hc a₂ b₂ hlt).1.1
  have hx := hchain (sdpE a₂ b₂) (by rw [h2]; exact le_trans hge h1)
  refine ⟨a₂.toOpenMeandric _ _, b₂.toOpenMeandric _ _, ?_, ?_⟩
  · change ((a.val : ℕ) : ℤ) ≤ ((b.val : ℕ) : ℤ)
    exact_mod_cast hab
  · exact le_trans hx hcomp

/-- **Upper one-window bound for `IMS_{0,m}`**: for every `p > 0`, the probability, under the
uniform sign pair of length `m`, that `sdp(1, m) ≥ m^{1/3} (log m)^{31/4}` in `IMS_{0,m}` is
`O(m^{-p})`.  Consumes only the statement `Thm61Stmt` of Theorem 6.1. -/
theorem ims_window_up (h : Thm61Stmt) (p : ℝ) (hp : 0 < p) :
    (fun m : ℕ => (signMeasure m).real {s | ∃ a b : SignIMS s 0 (m : ℤ), a.val = 1 ∧ b.val = m ∧
        ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) ≤ sdpE a b}) =O[atTop]
      fun m : ℕ => (m : ℝ) ^ (-p) := by
  obtain ⟨Ω, _, P, Z, S, L, R, hC, hcomp⟩ := prop_7_2
  obtain ⟨c, hc, hO2⟩ := hcomp p hp
  obtain ⟨c₇₁, hc₇₁, hO1⟩ := prop71_bigO p hp.le
  have hO3 := scaleUp_of_thm_6_1 h p hp
  obtain ⟨N, hN⟩ := Mated.chain_up_arith c c₇₁ hc hc₇₁
  refine isBigO_of_le_add3 (fun _ => measureReal_nonneg) ?_ hO2 hO1 hO3
  filter_upwards [eventually_ge_atTop (max N 2)] with m hm
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hmN : N ≤ m := (le_max_left _ _).trans hm
  have := hC.prob m
  have e1 := real_sign_event (hC.hS m) {s | ∃ a b : SignIMS s 0 (m : ℤ), a.val = 1 ∧ b.val = m ∧
        ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) ≤ sdpE a b}
  have e2 := real_ofFn_event (hC.hZ m) (fun xs => ¬ prop71Ev c₇₁ m xs)
  have e3 := real_ofFn_event (hC.hZ m) (fun xs => ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) *
    Real.log m ^ (11 / 3 : ℝ)) ≤ sdpE (MullinVertex.u xs 0) (MullinVertex.u xs (Fin.last xs.length)))
  have hsub : {ω | S m ω ∈ {s : SignPair m | ∃ a b : SignIMS s 0 (m : ℤ), a.val = 1 ∧ b.val = m ∧
        ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (31 / 4 : ℝ)) ≤ sdpE a b}} ⊆
      ({ω | ¬ CompEvent m c (Z m ω) (S m ω) (L m · ω) (R m · ω)} ∪
        {ω | ¬ prop71Ev c₇₁ m (List.ofFn (Z m ω))}) ∪
      {ω | ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (11 / 3 : ℝ)) ≤
        sdpE (MullinVertex.u (List.ofFn (Z m ω)) 0)
          (MullinVertex.u (List.ofFn (Z m ω)) (Fin.last (List.ofFn (Z m ω)).length))} := by
    rintro ω ⟨a, b, ha, hb, hge⟩
    by_contra hω
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hω
    obtain ⟨⟨hc1, h71⟩, hsc⟩ := hω
    exact absurd hge (not_le.2 (ims_up_of_events hm2 hc1 h71 (hN m hmN) hsc a b ha hb))
  rw [← e1, ← e2, ← e3]
  exact le_trans (measureReal_mono hsub)
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))

/-- **Lower one-window bound for `IMS_{0,m}`**: for each `δ > 0` and all large `m`, with probability
at least `1 - δ` some ordered pair of `IMS_{0,m}` is at distance at least
`m^{1/3} (log m)^{-17/4}`.  Consumes only the statement `Thm64Stmt` of Theorem 6.4. -/
theorem ims_window_low (h : Thm64Stmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (signMeasure m).real {s | ∀ a b : SignIMS s 0 (m : ℤ), a.val ≤ b.val →
        sdpE a b < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ))} ≤ δ := by
  obtain ⟨Ω, _, P, Z, S, L, R, hC, hcomp⟩ := prop_7_2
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
  have r1 := real_sign_event (hC.hS m) {s | ∀ a b : SignIMS s 0 (m : ℤ), a.val ≤ b.val →
        sdpE a b < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ))}
  have r2 := real_ofFn_event (hC.hZ m) (fun xs => ¬ prop71Ev c₇₁ m xs)
  have r3 := real_ofFn_event (hC.hZ m) (fun xs => ¬ ∃ a b : Fin (xs.length + 1), 1 ≤ a.val ∧ a ≤ b ∧
    ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤ sdpE (MullinVertex.u xs a) (MullinVertex.u xs b))
  have hsub : {ω | S m ω ∈ {s : SignPair m | ∀ a b : SignIMS s 0 (m : ℤ), a.val ≤ b.val →
        sdpE a b < ENNReal.ofReal ((m : ℝ) ^ (1 / 3 : ℝ) * Real.log m ^ (-(17 / 4) : ℝ))}} ⊆
      ({ω | ¬ CompEvent m c (Z m ω) (S m ω) (L m · ω) (R m · ω)} ∪
        {ω | ¬ prop71Ev c₇₁ m (List.ofFn (Z m ω))}) ∪
      {ω | ¬ ∃ a b : Fin ((List.ofFn (Z m ω)).length + 1), 1 ≤ a.val ∧ a ≤ b ∧
        ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤
          sdpE (MullinVertex.u (List.ofFn (Z m ω)) a) (MullinVertex.u (List.ofFn (Z m ω)) b)} := by
    intro ω hω
    by_contra hbad
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hbad
    obtain ⟨⟨hc1, h71⟩, hsc⟩ := hbad
    obtain ⟨a, b, hab, hge⟩ := ims_low_of_events (compEvent_mono hc (le_max_left c 1) hc1) h71
      (hN₄ m hm4) e4 hsc
    exact absurd (hω a b hab) (not_lt.2 hge)
  have b3 : walkLaw.real {ω | ¬ ∃ a b : Fin ((prefixList ω m).length + 1), 1 ≤ a.val ∧ a ≤ b ∧
      ENNReal.ofReal (A⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤
        sdpE (MullinVertex.u (prefixList ω m) a) (MullinVertex.u (prefixList ω m) b)} ≤ δ / 3 :=
    (hN₃ m hm3).trans (min_le_left _ _)
  have hr := le_trans (measureReal_mono (μ := P m) hsub)
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  rw [← r1]
  rw [r2, r3] at hr
  linarith

end DirectedUST.Internal.Thm110

end
