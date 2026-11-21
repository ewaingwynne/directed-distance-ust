/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Prop35.Renewal2

/-!
# Infinitely many simultaneous running minimum times

From `T₁ < ∞` almost surely and the invariance of `walkLaw` under the shift `θ_m`, by induction:
almost surely, `S` has an element `≥ N` for every `N`.
-/

public section

open MeasureTheory DirectedUST DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal.Prop35

theorem ae_exists_srm_ge (N : ℕ) :
    ∀ᵐ Z ∂walkLaw, ∃ n, N ≤ n ∧ IsSimultaneousRunningMin Z n := by
  induction N with
  | zero => filter_upwards [ae_exists_srm] with Z ⟨n, hn⟩ using ⟨n, Nat.zero_le _, hn⟩
  | succ N ih =>
    have hsh : ∀ m : ℕ, ∀ᵐ Z ∂walkLaw, ∃ n, N ≤ n ∧ IsSimultaneousRunningMin (shiftN m Z) n :=
      fun m => (measurePreserving_shiftN uniformStep m).quasiMeasurePreserving.ae ih
    filter_upwards [ae_exists_srm, ae_all_iff.2 hsh] with Z ⟨m, hm⟩ h
    obtain ⟨n, hn, hn'⟩ := h m
    refine ⟨m + n, ?_, (srm_add_iff hm hn'.1).2 hn'⟩
    have := hm.1
    omega

theorem ae_srm_infinite : ∀ᵐ Z ∂walkLaw, (simultaneousRunningMinTimes Z).Infinite := by
  filter_upwards [ae_all_iff.2 ae_exists_srm_ge] with Z hZ
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨n, hn, h⟩ := hZ (a + 1)
  exact ⟨n, h, by omega⟩

end DirectedUST.Internal.Prop35
