/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Prop35.Reversal

/-!
# Renewal decomposition at the first simultaneous running minimum time

`firstSRM m` is the event `T₁ = m`.  For `n ≥ 1`, the event `{n ∈ S}` is the disjoint union over
`m ∈ [1, n]` of `{T₁ = m} ∩ θ_m⁻¹{n - m = 0 ∨ n - m ∈ S}` (deterministic-time Markov property only).
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Infrastructure.Walk Finset
open scoped ENNReal

namespace DirectedUST.Internal.Prop35

/-- The event `T₁ = m`. -/
def firstSRM (m : ℕ) : Set (ℕ → Step) :=
  {Z | IsSimultaneousRunningMin Z m ∧ ∀ j, 1 ≤ j → j < m → ¬ IsSimultaneousRunningMin Z j}

/-- The event `k = 0 ∨ k ∈ S`. -/
def zeroOrSRM (k : ℕ) : Set (ℕ → Step) := {Z | k = 0 ∨ IsSimultaneousRunningMin Z k}

theorem walkAt_shiftN_fst (Z : ℕ → Step) (m j : ℕ) :
    (walkAt (shiftN m Z) j).1 = (walkAt Z (m + j)).1 - (walkAt Z m).1 := by
  simp only [walkAt_eq_sum, Finset.sum_range_add, shiftN]
  ring

theorem walkAt_shiftN_snd (Z : ℕ → Step) (m j : ℕ) :
    (walkAt (shiftN m Z) j).2 = (walkAt Z (m + j)).2 - (walkAt Z m).2 := by
  simp only [walkAt_eq_sum, Finset.sum_range_add, shiftN]
  ring

theorem srm_add_iff {Z : ℕ → Step} {m : ℕ} (hZ : IsSimultaneousRunningMin Z m) {k : ℕ}
    (hk : 1 ≤ k) :
    IsSimultaneousRunningMin Z (m + k) ↔ IsSimultaneousRunningMin (shiftN m Z) k := by
  unfold IsSimultaneousRunningMin at hZ ⊢
  simp only [walkAt_shiftN_fst, walkAt_shiftN_snd]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨hk, fun i hi => ?_⟩
    have := h (m + i) (by omega)
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨_, h⟩
    refine ⟨by omega, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j m with hjm | hjm
    · have h0 := h 0 (Nat.zero_le _)
      have h1 := hZ.2 j hjm.le
      simp only [Nat.add_zero] at h0
      constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjm
      have := h i (by omega)
      constructor <;> linarith [this.1, this.2]

theorem depsBelow_srm {j m : ℕ} (hj : j ≤ m) : DepsBelow m {Z | IsSimultaneousRunningMin Z j} := by
  intro Z Z' h
  have := depsBelow_sufLE j 0 0 Z Z' (fun i hi => h i (by omega))
  simp only [Set.mem_ofPred_eq, isSRM_iff]
  exact and_congr_right fun _ => this

theorem depsBelow_firstSRM (m : ℕ) : DepsBelow m (firstSRM m) := by
  intro Z Z' h
  have e : ∀ j, j ≤ m → (IsSimultaneousRunningMin Z j ↔ IsSimultaneousRunningMin Z' j) :=
    fun j hj => depsBelow_srm hj Z Z' h
  simp only [firstSRM, Set.mem_ofPred_eq]
  rw [e m le_rfl]
  exact and_congr_right fun _ => forall₂_congr fun j hj => forall_congr' fun hj' => by
    rw [e j (by omega)]

theorem depsBelow_zeroOrSRM (k : ℕ) : DepsBelow k (zeroOrSRM k) := by
  intro Z Z' h
  have := depsBelow_srm (le_refl k) Z Z' h
  simp only [zeroOrSRM, Set.mem_ofPred_eq] at this ⊢
  exact or_congr_right this

theorem firstSRM_pairwise {m m' : ℕ} (h : m ≠ m') : Disjoint (firstSRM m) (firstSRM m') := by
  rw [Set.disjoint_left]
  intro Z hZ hZ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · exact hZ'.2 m hZ.1.1 hlt hZ.1
  · exact hZ.2 m' hZ'.1.1 hlt hZ'.1

theorem srm_eq_iUnion (n : ℕ) :
    {Z | IsSimultaneousRunningMin Z n} =
      ⋃ m ∈ Finset.Icc 1 n, (firstSRM m ∩ shiftN m ⁻¹' zeroOrSRM (n - m)) := by
  classical
  ext Z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, exists_prop,
    Finset.mem_Icc]
  constructor
  · intro h
    have hex : ∃ m, IsSimultaneousRunningMin Z m := ⟨n, h⟩
    have hm := Nat.find_spec hex
    have hmn : Nat.find hex ≤ n := Nat.find_min' hex h
    refine ⟨Nat.find hex, ⟨hm.1, hmn⟩, ⟨hm, fun j hj1 hjm => ?_⟩, ?_⟩
    · exact Nat.find_min hex hjm
    · show (n - Nat.find hex = 0) ∨ _
      by_cases hk : n - Nat.find hex = 0
      · exact Or.inl hk
      · right
        have := (srm_add_iff hm (k := n - Nat.find hex) (by omega)).1
        rw [show Nat.find hex + (n - Nat.find hex) = n by omega] at this
        exact this h
  · rintro ⟨m, ⟨hm1, hmn⟩, hfirst, hz⟩
    rcases hz with hz | hz
    · have : n = m := by omega
      subst this
      exact hfirst.1
    · have := (srm_add_iff hfirst.1 (k := n - m) hz.1).2 hz
      rwa [show m + (n - m) = n by omega] at this

end DirectedUST.Internal.Prop35
