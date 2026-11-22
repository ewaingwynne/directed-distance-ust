/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Section4.Stationary

/-!
# Provider for `DirectedUST.thm_1_7_2`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_1_7_2.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- **Theorem 1.7 (2)** (`paper.txt:L464-491`; ruling AUTO-8): the increments for `k ≥ 1` have the same distribution, and the
increments for `k ≤ 0` have the same distribution. -/
theorem thm_1_7_2 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    (∀ k : ℤ, 1 ≤ k →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 1 - X ω 0) walkLaw walkLaw) ∧
    (∀ k : ℤ, k ≤ 0 →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 0 - X ω (-1)) walkLaw walkLaw) := by
  have hXe := ae_eq_busemannFn X hB
  have hXm : ∀ j : ℤ, Measurable fun ω => X ω j := fun j => (measurable_pi_apply j).comp hX
  have hinc : ∀ j : ℤ, IdentDistrib (fun ω => X ω j - X ω (j - 1))
      (fun ω => incr (busemannFn ω) j) walkLaw walkLaw := fun j =>
    IdentDistrib.of_ae_eq ((hXm j).sub (hXm (j - 1))).aemeasurable (by
      filter_upwards [hXe] with ω h
      simp [incr, h])
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have e : (1 : ℤ) - 1 = 0 := rfl
    have h1 := hinc 1
    rw [e] at h1
    by_cases hk1 : k = 1
    · subst hk1; exact (hinc 1).trans h1.symm
    · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = (k' : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      have hk' : 1 ≤ k' := by omega
      refine (hinc _).trans ((identDistrib_incr_busemannFn_right k' hk').trans h1.symm)
  · have e : (0 : ℤ) - 1 = -1 := rfl
    have h0 := hinc 0
    rw [e] at h0
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    exact (hinc _).trans ((identDistrib_incr_busemannFn_left m).trans (by simpa [e] using (hinc 0).symm))

end DirectedUST.Internal

end

end
