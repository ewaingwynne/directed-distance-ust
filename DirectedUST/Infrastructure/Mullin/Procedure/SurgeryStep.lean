module

public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryPopL

/-!
# Dispatch of the one-step surgery lemmas (packet PR2)

`step_cases` classifies `s.step j x` into the six cases (`pushL red`, `pushR blue`, `popL`,
`pushL yellow`, `popR`, `pushR purple`) with the exact hypotheses of the surgery lemmas
`pushL_toData`, `pushR_toData`, `popL_toData`, `popR_toData`; `ofWalk_step_hyps` supplies the
standing hypotheses (`WF`, at least two edges, the birth index) for `ofWalk xs` with `xs ≠ []`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem step_cases (s : MullinTriangulation) (j : ℕ) (x : Step) :
    (x = .e1 ∧ s.step j x = s.pushL j .red) ∨
    (x = .e2 ∧ s.step j x = s.pushR j .blue) ∨
    (x = .n1 ∧ ∃ p rest, s.lst = p :: rest ∧ s.dcol p = .red ∧ s.step j x = s.popL j p rest) ∨
    (x = .n1 ∧ (∀ p ∈ s.lst.head?, s.dcol p ≠ .red) ∧ s.step j x = s.pushL j .yellow) ∨
    (x = .n2 ∧ ∃ q rest, s.rst = q :: rest ∧ s.dcol q = .blue ∧ s.step j x = s.popR j q rest) ∨
    (x = .n2 ∧ (∀ q ∈ s.rst.head?, s.dcol q ≠ .blue) ∧ s.step j x = s.pushR j .purple) := by
  cases x with
  | e1 => exact Or.inl ⟨rfl, rfl⟩
  | e2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | n1 =>
    right; right
    cases hl : s.lst with
    | nil => right; left; exact ⟨rfl, by simp, by simp [MullinTriangulation.step, hl]⟩
    | cons p rest =>
      by_cases hp : s.dcol p = .red
      · left; exact ⟨rfl, p, rest, rfl, hp, by simp [MullinTriangulation.step, hl, hp]⟩
      · right; left
        exact ⟨rfl, by simpa using hp, by simp [MullinTriangulation.step, hl, hp]⟩
  | n2 =>
    right; right; right; right
    cases hr : s.rst with
    | nil => right; exact ⟨rfl, by simp, by simp [MullinTriangulation.step, hr]⟩
    | cons q rest =>
      by_cases hq : s.dcol q = .blue
      · left; exact ⟨rfl, q, rest, rfl, hq, by simp [MullinTriangulation.step, hr, hq]⟩
      · right
        exact ⟨rfl, by simpa using hq, by simp [MullinTriangulation.step, hr, hq]⟩

/-- The standing hypotheses of the surgery lemmas for `s = ofWalk xs`, `xs ≠ []`, and the step
index `j = xs.length + 1`. -/
theorem ofWalk_step_hyps {xs : List Step} (hxs : xs ≠ []) :
    WF (MullinTriangulation.ofWalk xs) ∧ 2 ≤ (MullinTriangulation.ofWalk xs).edges.length ∧
      xs.length + 1 = (MullinTriangulation.ofWalk xs).tris.length + 1 :=
  ⟨ofWalk_wf xs, ofWalk_two_le_edges hxs, by rw [tris_length_ofWalk]⟩

/-! ### The first step from `init` (where the surgery lemmas, which need two edges, do not apply) -/

theorem ofWalk_single_e1 :
    (MullinTriangulation.ofWalk [.e1]).toData.dom = [Sum.inl 2, Sum.inl 3] ∧
    (MullinTriangulation.ofWalk [.e1]).toData.dom.map (MullinTriangulation.ofWalk [.e1]).toData.sig =
      [Sum.inl 2, Sum.inl 3] ∧
    (MullinTriangulation.ofWalk [.e1]).toData.dom.map (MullinTriangulation.ofWalk [.e1]).toData.alp =
      [Sum.inl 3, Sum.inl 2] ∧
    (MullinTriangulation.ofWalk [.e1]).toData.dom.map
      (MullinTriangulation.ofWalk [.e1]).toData.tree = [true, true] ∧
    (MullinTriangulation.ofWalk [.e1]).toData.c1 = Sum.inl 2 ∧
    (MullinTriangulation.ofWalk [.e1]).toData.c2 = Sum.inl 3 ∧
    (MullinTriangulation.ofWalk [.e1]).toData.vidx = 0 ∧
    (MullinTriangulation.ofWalk [.e1]).toData.ebar = none := by decide

theorem ofWalk_single_e2 :
    (MullinTriangulation.ofWalk [.e2]).toData.dom = [Sum.inr 1] ∧
    (MullinTriangulation.ofWalk [.e2]).toData.dom.map (MullinTriangulation.ofWalk [.e2]).toData.sig =
      [Sum.inr 1] ∧
    (MullinTriangulation.ofWalk [.e2]).toData.dom.map (MullinTriangulation.ofWalk [.e2]).toData.alp =
      [Sum.inr 1] ∧
    (MullinTriangulation.ofWalk [.e2]).toData.dom.map
      (MullinTriangulation.ofWalk [.e2]).toData.tree = [false] ∧
    (MullinTriangulation.ofWalk [.e2]).toData.c1 = Sum.inr 1 ∧
    (MullinTriangulation.ofWalk [.e2]).toData.c2 = Sum.inr 1 ∧
    (MullinTriangulation.ofWalk [.e2]).toData.vidx = 0 ∧
    (MullinTriangulation.ofWalk [.e2]).toData.ebar = some (Sum.inr 1) := by decide

theorem ofWalk_single_n1 :
    (MullinTriangulation.ofWalk [.n1]).toData.dom = [Sum.inl 2, Sum.inl 3] ∧
    (MullinTriangulation.ofWalk [.n1]).toData.dom.map (MullinTriangulation.ofWalk [.n1]).toData.sig =
      [Sum.inl 2, Sum.inl 3] ∧
    (MullinTriangulation.ofWalk [.n1]).toData.dom.map (MullinTriangulation.ofWalk [.n1]).toData.alp =
      [Sum.inl 3, Sum.inl 2] ∧
    (MullinTriangulation.ofWalk [.n1]).toData.dom.map
      (MullinTriangulation.ofWalk [.n1]).toData.tree = [true, true] ∧
    (MullinTriangulation.ofWalk [.n1]).toData.c1 = Sum.inl 2 ∧
    (MullinTriangulation.ofWalk [.n1]).toData.c2 = Sum.inl 3 ∧
    (MullinTriangulation.ofWalk [.n1]).toData.vidx = 1 ∧
    (MullinTriangulation.ofWalk [.n1]).toData.ebar = none := by decide

theorem ofWalk_single_n2 :
    (MullinTriangulation.ofWalk [.n2]).toData.dom = [Sum.inr 1] ∧
    (MullinTriangulation.ofWalk [.n2]).toData.dom.map (MullinTriangulation.ofWalk [.n2]).toData.sig =
      [Sum.inr 1] ∧
    (MullinTriangulation.ofWalk [.n2]).toData.dom.map (MullinTriangulation.ofWalk [.n2]).toData.alp =
      [Sum.inr 1] ∧
    (MullinTriangulation.ofWalk [.n2]).toData.dom.map
      (MullinTriangulation.ofWalk [.n2]).toData.tree = [false] ∧
    (MullinTriangulation.ofWalk [.n2]).toData.c1 = Sum.inr 1 ∧
    (MullinTriangulation.ofWalk [.n2]).toData.c2 = Sum.inr 1 ∧
    (MullinTriangulation.ofWalk [.n2]).toData.vidx = 0 ∧
    (MullinTriangulation.ofWalk [.n2]).toData.ebar = none := by decide

end DirectedUST.Mullin
