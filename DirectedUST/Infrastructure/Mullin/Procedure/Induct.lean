module

public import DirectedUST.Infrastructure.Mullin.Procedure.Base

/-!
# The invariant along every walk (packet PR3)
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem cinv_single (x : Step) : CInv (MullinTriangulation.ofWalk [x]) := by
  have hs := ofWalk_wf [x]
  have hE := ofWalk_two_le_edges (xs := [x]) (by simp)
  cases x with
  | e1 =>
    exact base_left _ hs hE (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | n1 =>
    exact base_left _ hs hE (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | e2 =>
    exact base_right _ hs hE (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  | n2 =>
    exact base_right _ hs hE (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)

theorem cinv_step (s : MullinTriangulation) (hI : CInv s) (j : ℕ) (hj : j = s.tris.length + 1)
    (x : Step) : CInv (s.step j x) := by
  rcases step_cases s j x with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, p, rest, hl, hp, h⟩ | ⟨-, hn, h⟩ |
    ⟨-, q, rest, hr, hq, h⟩ | ⟨-, hn, h⟩
  · rw [h]; exact cinv_pushL hI hj (Or.inl rfl)
  · rw [h]; exact cinv_pushR hI hj (Or.inl rfl)
  · rw [h]; exact cinv_popL hI hj hl hp
  · rw [h]; exact cinv_pushL hI hj (Or.inr ⟨rfl, hn⟩)
  · rw [h]; exact cinv_popR hI hj hr hq
  · rw [h]; exact cinv_pushR hI hj (Or.inr ⟨rfl, hn⟩)

/-- The invariant holds along every nonempty walk. -/
theorem cinv_ofWalk (xs : List Step) (hxs : xs ≠ []) : CInv (MullinTriangulation.ofWalk xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact absurd rfl hxs
  | append_singleton xs x ih =>
    by_cases h : xs = []
    · subst h; exact cinv_single x
    · rw [ofWalk_append_singleton]
      exact cinv_step _ (ih h) _ (by rw [tris_length_ofWalk]) x

end DirectedUST.Mullin
