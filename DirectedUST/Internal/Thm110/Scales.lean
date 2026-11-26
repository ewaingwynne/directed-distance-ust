module

public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.MullinMap.MullinVertex
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex
public import DirectedUST.Frozen.MullinMap.MullinVertex_u
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
public import DirectedUST.Frozen.Probability.SdpE
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerVertices
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_upperVertices
public import DirectedUST.Infrastructure.Mated.Stretch
public import DirectedUST.Infrastructure.Mated.Analytic
public import DirectedUST.Internal.Prop71.USurj

/-!
# The scales of the directed Mullin map from Theorems 6.1 and 6.4 (packet T12)

`Thm61Stmt` and `Thm64Stmt` are the exact types of the frozen `thm_6_1` and `thm_6_4`
(`Iff.rfl`-identical, checked in a probe against the anchor text).  They are `Prop` hypotheses, so
that the proofs of Theorems 1.10 and 1.12 can be built before the two anchors are sealed
(AUTO-26); the sealed anchors satisfy them by definition.

* `MullinUpperScale`: `P[max sdp(u_0, u_n) ≥ n^{1/3} (log n)^{11/3}] = O(n^{-p})` for every `p > 0`,
  from `Thm61Stmt` at `C = (log n)^{5/3}` (7.22): `exp (-c (log n)^{5/4}) = O(n^{-p})`.
* `MullinLowerScale`: for each `δ ∈ (0,1)` there are `A > 1`, `N` such that for `n ≥ N` with
  probability at least `1 - δ` some pair `1 ≤ a ≤ b ≤ n` has `sdp(u_a, u_b) ≥ A⁻¹ n^{1/3} - 1`,
  from part (2) of `Thm64Stmt` (7.27).  SOURCE_GAP 1: Theorem 6.4 (2) gives a *vertex* `v`; it is
  some `u_t` (`exists_u_eq`) with `t ≠ 0` (`sdp(u_0, u_0) = 0`), and
  `sdp(u_0, u_t) ≤ sdp(u_0, u_1) + sdp(u_1, u_t) ≤ 1 + sdp(u_1, u_t)` (`sdpE_u_zero_one`).
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- The type of the frozen `thm_6_1`. -/
def Thm61Stmt : Prop := ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    walkLaw.real {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} ≤
      c₃ * Real.exp (-(c₄ * C ^ (3 / 4 : ℝ)))

/-- The type of the frozen `thm_6_4`. -/
def Thm64Stmt : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    walkLaw.real {ω | ¬ (
      (∀ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices →
          ∃ w : MullinVertex (prefixList ω n),
            w.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧
              sdpE v w ≤ ENNReal.ofReal (A * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∃ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices ∧
          ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
            sdpE (MullinVertex.u (prefixList ω n) 0) v))} ≤ δ

/-- The upper scale of the Mullin map (7.22):
`P[sdp(u_0, u_n) ≥ n^{1/3} (log n)^{11/3}] = O(n^{-p})`. -/
def MullinUpperScale : Prop := ∀ p : ℝ, 0 < p →
  (fun n : ℕ => walkLaw.real {ω |
      ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (11 / 3 : ℝ)) ≤
      sdpE (MullinVertex.u (prefixList ω n) 0)
        (MullinVertex.u (prefixList ω n) (Fin.last (prefixList ω n).length))})
    =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p)

/-- The lower scale of the Mullin map (7.27). -/
def MullinLowerScale : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  walkLaw.real {ω | ¬ ∃ a b : Fin ((prefixList ω n).length + 1), 1 ≤ a.val ∧ a ≤ b ∧
      ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ) - 1) ≤
        sdpE (MullinVertex.u (prefixList ω n) a) (MullinVertex.u (prefixList ω n) b)} ≤ δ

theorem scaleUp_of_thm_6_1 (h : Thm61Stmt) : MullinUpperScale := by
  obtain ⟨c₃, c₄, hc₃, hc₄, hb⟩ := h
  intro p hp
  have hO := (DirectedUST.Mated.exp_neg_logpow_isBigO hc₄ p).const_mul_left c₃
  refine IsBigO.trans ?_ hO
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hCpos : 0 < Real.log (n : ℝ) ^ (5 / 3 : ℝ) := Real.rpow_pos_of_pos hL _
  have hsub : {ω | ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (11 / 3 : ℝ)) ≤
      sdpE (MullinVertex.u (prefixList ω n) 0)
        (MullinVertex.u (prefixList ω n) (Fin.last (prefixList ω n).length))} ⊆
      {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (Real.log (n : ℝ) ^ (5 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
          (Real.log n) ^ 2) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} := by
    intro ω hω
    refine ⟨0, Fin.last _, Fin.zero_le _, ?_⟩
    have e : Real.log (n : ℝ) ^ (5 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2 =
        (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (11 / 3 : ℝ) := by
      have : Real.log (n : ℝ) ^ (11 / 3 : ℝ) =
          Real.log (n : ℝ) ^ (5 / 3 : ℝ) * (Real.log n) ^ 2 := by
        rw [show (11 / 3 : ℝ) = 5 / 3 + ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add hL,
          Real.rpow_natCast]
      rw [this]; ring
    rw [e]; exact hω
  have h1 := (measureReal_mono hsub).trans (hb n hn _ hCpos)
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg
    (mul_nonneg hc₃.le (Real.exp_pos _).le)]
  simpa [one_mul] using h1


theorem scaleLow_of_thm_6_4 (h : Thm64Stmt) : MullinLowerScale := by
  intro δ hδ0 hδ1
  obtain ⟨A, hA, N, hN⟩ := h δ hδ0 hδ1
  refine ⟨A, hA, max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  refine le_trans (measureReal_mono ?_) (hN n hnN)
  intro ω hω hgood
  apply hω
  obtain ⟨-, v, -, hv⟩ := hgood
  obtain ⟨t, rfl⟩ := exists_u_eq (prefixList ω n) v
  have hpos : (0 : ℝ) < A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    have : 0 < A := by linarith
    positivity
  have ht0 : t.val ≠ 0 := by
    intro h0
    have : t = 0 := Fin.ext h0
    subst this
    rw [DirectedUST.Mated.sdpE_self] at hv
    exact absurd (ENNReal.ofReal_pos.2 hpos) (not_lt.2 hv)
  have ht1 : 1 ≤ (prefixList ω n).length := by
    have := t.isLt; omega
  refine ⟨⟨1, Nat.succ_lt_succ ht1⟩, t, le_rfl, ?_, ?_⟩
  · change 1 ≤ t.val
    omega
  · have h01 := sdpE_u_zero_one (prefixList ω n) ht1
    have htri := DirectedUST.Mated.sdpE_triangle (MullinVertex.u (prefixList ω n) 0)
      (MullinVertex.u (prefixList ω n) ⟨1, Nat.succ_lt_succ ht1⟩)
      (MullinVertex.u (prefixList ω n) t)
    have h2 : ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
        sdpE (MullinVertex.u (prefixList ω n) ⟨1, Nat.succ_lt_succ ht1⟩)
          (MullinVertex.u (prefixList ω n) t) + 1 := by
      calc _ ≤ _ := hv
        _ ≤ _ := htri
        _ ≤ 1 + _ := add_le_add_left h01 _
        _ = _ := add_comm _ _
    rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
    exact tsub_le_iff_right.2 h2

end DirectedUST.Internal.Thm110

end
