/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Lemma210.Measure

/-!
# Provider for `DirectedUST.lemma_2_10`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Lemma_2_10.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Proof: part (1) is `lemma210_part1` (`orient_iso_invariant` for the Mullin maps of walks, which are
Mullin by Proposition 2.7); part (2) is `lemma210_part2`: `uniformWalk_cond` (uniform on a finite
type), `class_ncard` (the class is in bijection with the `(|ba| + 1)(#halves + 1)` cells of marks,
by `exists_unique_walk_with_marks` and `marks_in_range`).
-/

public section

namespace DirectedUST.Internal

open DirectedUST MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem lemma_2_10 (n : ℕ) :
    (∀ (w w' : Fin n → Step) (m m' : MData MDart), mullinMap (List.ofFn w) = .proper m →
      mullinMap (List.ofFn w') = .proper m' → ∀ f : MDart → MDart, MData.IsUnmarkedIso f m m' →
        ∀ d ∈ m.dom, (d ∈ m.orient ↔ f d ∈ m'.orient)) ∧
    (∀ (w₀ : Fin n → Step) (i j : ℕ), i ≤ (mullinMap (List.ofFn w₀)).arcLen →
      j ≤ (mullinMap (List.ofFn w₀)).halfCount →
        (uniformWalk n)[| {w | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}]
            {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j} =
          ((((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) : ℕ) : ℝ≥0∞)⁻¹) :=
  ⟨lemma210_part1 n, fun w₀ i j hi hj => lemma210_part2 n w₀ i j hi hj⟩

end DirectedUST.Internal
