module

public import DirectedUST.Internal.Section6.ClassesSdp
public import DirectedUST.Internal.Section4.ShiftLeft

/-!
# Equation (6.9): `sdp(u_0, u_k) = -X(L(k))` at simultaneous running minimum times (packet S6-B)

For a walk `ω` with infinitely many simultaneous running minimum times and all `x_j` present, and
`k` a simultaneous running minimum time, the distance `sdp(u_0, u_k)` in the Mullin map of the
prefix `prefixList ω k` equals `-X(L(k))` where `X = busemannFn ω`.  The proof reads the Busemann
function at the critical stage `k` (`busemannFn_eq_cut`), where `x_{L(k)} = u_k` by `level_eq_u`.
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

/-- `MullinVertex.u xs 0` is the time-`0` vertex `uVtx xs 0`. -/
theorem mullinVertex_u_zero_eq_uVtx (xs : List Step) :
    MullinVertex.u xs 0 = uVtx xs 0 :=
  mullinVertex_ext' (by rw [mullinVertex_u_val]; rfl)

/-- `MullinVertex.u xs (Fin.last _)` is the final vertex `uVtx xs |xs|`. -/
theorem mullinVertex_u_last_eq_uVtx (xs : List Step) :
    MullinVertex.u xs (Fin.last xs.length) = uVtx xs xs.length :=
  mullinVertex_ext' (by rw [mullinVertex_u_val]; rfl)

/-- `sdpEnds` as a distance between the vertices `uVtx`. -/
theorem sdpEnds_eq_sdpE_uVtx (xs : List Step) :
    sdpEnds xs = sdpE (uVtx xs 0) (uVtx xs xs.length) := by
  unfold sdpEnds
  rw [mullinVertex_u_zero_eq_uVtx, mullinVertex_u_last_eq_uVtx]

/-- At a simultaneous running minimum time the hitting time of the level `L(k)` is `≤ k`, and
`x_{L(k)} = u_k`. -/
theorem xVertex_level_eq_uVert (ω : ℕ → Step) (hx : ∀ j, (xVertex ω j).isSome) {k : ℕ}
    (hk : IsSimultaneousRunningMin ω k) :
    xVertex ω (walkAt ω k).1 = some (uVert ω k) := by
  have hL0 : (walkAt ω k).1 ≤ 0 := by
    have := (hk.2 0 (Nat.zero_le _)).1
    rwa [walkAt_zero_fst] at this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (walkAt ω k).1 = -(m : ℤ) := ⟨(-(walkAt ω k).1).toNat, by omega⟩
  obtain ⟨n, hn⟩ := hitTimeL_isSome_of_xVertex hx m
  have hn' := (hitTimeL_eq_some_iff ω m n).1 hn
  have hnk : n ≤ k := by
    by_contra h
    exact hn'.2 k (by omega) hm
  rw [hm, xVertex_neg_eq ω hn]
  congr 1
  have e1 : uVert ω n = stageEmb ω k (uVtx (prefixList ω k) n) := (uVtx_eq_stageEmb ω hnk).symm
  have e2 : uVert ω k = stageEmb ω k (uVtx (prefixList ω k) k) := (uVtx_length_eq ω k).symm
  rw [e1, e2]
  apply FutureVertex.ext_val
  simp only [stageEmb_val, uVtx_val]
  refine level_eq_u (prefixList ω k) hnk (by rw [prefixList_length]) ?_ ?_
  · unfold Lpos
    rw [← walkAt_eq_listWalkAt ω hnk, ← walkAt_eq_listWalkAt ω le_rfl, hn'.1, hm]
  · intro r hr1 hr2
    unfold Lpos
    rw [← walkAt_eq_listWalkAt ω hnk, ← walkAt_eq_listWalkAt ω hr2, hn'.1, ← hm]
    exact (hk.2 r hr2).1

/-- **Equation (6.9)** (deterministic form): at a simultaneous running minimum time `k`,
`sdp(u_0, u_k) = -X(L(k))` for the Busemann function `X = busemannFn ω`. -/
theorem sec6_eq69 (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {k : ℕ} (hk : k ∈ simultaneousRunningMinTimes ω) :
    sdpEnds (prefixList ω k) = ENNReal.ofReal (-(busemannFn ω (walkAt ω k).1 : ℝ)) := by
  have hk' : IsSimultaneousRunningMin ω k := hk
  have hT : IsCriticalAt (prefixList ω k) := (isCriticalAt_iff ω hk'.1).2 hk'
  have hxk := xVertex_level_eq_uVert ω hx hk'
  have h1 := busemannFn_eq_cut ω hS hx hxk hT (isVert_uVert ω k)
  rw [DirectedDistances.sdp_self, cutBase_eq_stage ω hT] at h1
  have hne := sdp_ne_top_stage ω hT (Nat.zero_le k)
  rw [sdpEnds_eq_sdpE_uVtx, prefixList_length]
  simp only [sdpE]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hd] at h1 ⊢
  simp only [ENat.toNat_natCast, ENat.toNat_zero, Nat.cast_zero, zero_sub] at h1
  rw [h1]
  simp

/-- **Equation (6.9)**, almost sure form. -/
theorem sec6_eq69_ae : ∀ᵐ ω ∂walkLaw, ∀ k ∈ simultaneousRunningMinTimes ω,
    sdpEnds (prefixList ω k) = ENNReal.ofReal (-(busemannFn ω (walkAt ω k).1 : ℝ)) := by
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome] with ω hS hx k hk
  exact sec6_eq69 ω hS hx hk

end DirectedUST.Internal
