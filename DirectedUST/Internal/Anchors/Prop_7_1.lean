/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Prop71.Chain
public import DirectedUST.Internal.Prop71.Tail
public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.MullinMap.MullinVertex_u
public import DirectedUST.Frozen.MatedMeandric.MatedVertex
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Probability.SdpE
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Provider for `DirectedUST.prop_7_1`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Prop_7_1.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

`prop_7_1` is proved by the deterministic parts `sdpE_u_le` (Proposition 7.1 (a)) and
`sdpE_first_last_le` (the chain bound, (b)) together with the tail bound `maxTriDeg_tail` and the
constants `tail_constants`: the bad event is contained in `{2k < maxTriDeg}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

open DirectedUST

/-- Proposition 7.1 (`paper.txt:L4242-4260`): for every `p ≥ 0` there is `c_pd > 0` such that with probability
`1 - O_n(n^{-p})`: `sdp_{DM_{0,n}}(i*, j*) ≥ sdp_{m_{0,n}}(u_i, u_j)` for all `1 ≤ i < j ≤ n`, and
`sdp_{DM_{0,n}}(1*, n*) ≤ c_pd log n (sdp_{m_{0,n}}(u_0, u_n) + 1)`. -/
theorem prop_7_1 (p : ℝ) (hp : 0 ≤ p) : ∃ c : ℝ, 0 < c ∧
    (fun n : ℕ => walkLaw.real {ω | ¬ (
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length, a.val < b.val →
        sdpE (MullinVertex.u (prefixList ω n) ⟨a.val, Nat.lt_succ_of_le a.le_hi⟩)
            (MullinVertex.u (prefixList ω n) ⟨b.val, Nat.lt_succ_of_le b.le_hi⟩) ≤ sdpE a b) ∧
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length,
        a.val = 1 → b.val = (prefixList ω n).length →
          sdpE a b ≤ ENNReal.ofReal (c * Real.log n) *
            (sdpE (MullinVertex.u (prefixList ω n) 0)
              (MullinVertex.u (prefixList ω n) (Fin.last (prefixList ω n).length)) + 1)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := by
  obtain ⟨C, hC, hconst⟩ := tail_constants p hp
  refine ⟨C, hC, ?_⟩
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  set k := ⌈(p + 1) * Real.log n / Real.log (4 / 3)⌉₊ with hk
  obtain ⟨hk1, hk2⟩ := hconst n hn k hk
  have hsub : {ω : ℕ → Step | ¬ (
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length, a.val < b.val →
        sdpE (MullinVertex.u (prefixList ω n) ⟨a.val, Nat.lt_succ_of_le a.le_hi⟩)
            (MullinVertex.u (prefixList ω n) ⟨b.val, Nat.lt_succ_of_le b.le_hi⟩) ≤ sdpE a b) ∧
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length,
        a.val = 1 → b.val = (prefixList ω n).length →
          sdpE a b ≤ ENNReal.ofReal (C * Real.log n) *
            (sdpE (MullinVertex.u (prefixList ω n) 0)
              (MullinVertex.u (prefixList ω n) (Fin.last (prefixList ω n).length)) + 1)))} ⊆
      {ω : ℕ → Step | 2 * k < maxTriDeg (prefixList ω n)} := by
    intro ω hω
    by_contra hcon
    have hle : maxTriDeg (prefixList ω n) ≤ 2 * k := not_lt.1 hcon
    refine hω ⟨fun a b _ => sdpE_u_le (prefixList ω n) a b, fun a b ha hb => ?_⟩
    refine (sdpE_first_last_le (prefixList ω n) (2 * k) hle a b ha hb).trans ?_
    gcongr
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hk1
  have hmono := measureReal_mono (μ := walkLaw) hsub (measure_ne_top _ _)
  have htail := maxTriDeg_tail n k
  have h0 : 0 ≤ walkLaw.real {ω : ℕ → Step | ¬ (
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length, a.val < b.val →
        sdpE (MullinVertex.u (prefixList ω n) ⟨a.val, Nat.lt_succ_of_le a.le_hi⟩)
            (MullinVertex.u (prefixList ω n) ⟨b.val, Nat.lt_succ_of_le b.le_hi⟩) ≤ sdpE a b) ∧
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length,
        a.val = 1 → b.val = (prefixList ω n).length →
          sdpE a b ≤ ENNReal.ofReal (C * Real.log n) *
            (sdpE (MullinVertex.u (prefixList ω n) 0)
              (MullinVertex.u (prefixList ω n) (Fin.last (prefixList ω n).length)) + 1)))} :=
    measureReal_nonneg
  have hpos : 0 ≤ (n : ℝ) ^ (-p) := by positivity
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg hpos]
  exact hmono.trans (htail.trans hk2)

end DirectedUST.Internal

end
