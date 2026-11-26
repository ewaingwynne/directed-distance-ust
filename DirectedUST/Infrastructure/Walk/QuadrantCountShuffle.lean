module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import DirectedUST.Frozen.Walk.Step
public import DirectedUST.Frozen.Walk.Step_vec
public import DirectedUST.Frozen.Walk.WalkPos
public import DirectedUST.Frozen.Probability.IsQuadrantExcursion

/-!
# Shuffles of two Dyck words are quadrant excursions (packet S6-E)

A mask `m : List Bool` interleaves a word `a` (steps `e1`/`n1`, first coordinate) with a word `b`
(steps `e2`/`n2`, second coordinate): `shuf m a b`.  If `a`, `b` are Dyck words and the mask has
`|a|` entries `true` and `|b|` entries `false`, then `shuf m a b` is a quadrant excursion
(`shuf_isQuadrantExcursion`), and `(m, a, b)` is recovered from `shuf m a b` (`unshuf_shuf`).
-/

@[expose] public section

namespace DirectedUST.Infrastructure.Walk.QuadrantCount

open DirectedUST DyckStep

/-- The first-coordinate step attached to a Dyck letter. -/
def stepL : DyckStep → Step
  | U => .e1
  | D => .n1

/-- The second-coordinate step attached to a Dyck letter. -/
def stepR : DyckStep → Step
  | U => .e2
  | D => .n2

/-- Interleave `a` (first coordinate) and `b` (second coordinate) according to the mask. -/
def shuf : List Bool → List DyckStep → List DyckStep → List Step
  | [], _, _ => []
  | true :: m, x :: a, b => stepL x :: shuf m a b
  | true :: _, [], _ => []
  | false :: m, a, y :: b => stepR y :: shuf m a b
  | false :: _, _, [] => []

/-- Inverse of `shuf` on valid triples. -/
def unshuf : List Step → List Bool × List DyckStep × List DyckStep
  | [] => ([], [], [])
  | s :: xs =>
    match s with
    | .e1 => (true :: (unshuf xs).1, U :: (unshuf xs).2.1, (unshuf xs).2.2)
    | .n1 => (true :: (unshuf xs).1, D :: (unshuf xs).2.1, (unshuf xs).2.2)
    | .e2 => (false :: (unshuf xs).1, (unshuf xs).2.1, U :: (unshuf xs).2.2)
    | .n2 => (false :: (unshuf xs).1, (unshuf xs).2.1, D :: (unshuf xs).2.2)

/-- Height change of one letter. -/
def dv : DyckStep → ℤ
  | U => 1
  | D => -1

/-- Height change of a Dyck word. -/
def dl (l : List DyckStep) : ℤ := (l.count U : ℤ) - l.count D

/-- All prefixes of `a` stay nonnegative when started at height `h`. -/
def NonnegFrom (h : ℤ) (a : List DyckStep) : Prop := ∀ i, 0 ≤ h + dl (a.take i)

/-- The step of the walk. -/
def stp (p : ℤ × ℤ) (x : Step) : ℤ × ℤ := (p.1 + x.vec.1, p.2 + x.vec.2)

theorem walkPos_eq (xs : List Step) : walkPos xs = xs.scanl stp (0, 0) := rfl

theorem dl_nil : dl [] = 0 := by simp [dl]

theorem dl_cons (x : DyckStep) (a : List DyckStep) :
    dl (x :: a) = dv x + dl a := by
  cases x <;> simp [dl, dv] <;> ring

theorem nonnegFrom_cons {h : ℤ} {x : DyckStep} {a : List DyckStep} (hn : NonnegFrom h (x :: a)) :
    0 ≤ h ∧ NonnegFrom (h + dv x) a := by
  refine ⟨by simpa [dl] using hn 0, fun i => ?_⟩
  have := hn (i + 1)
  rw [List.take_succ_cons, dl_cons] at this
  linarith

theorem nonnegFrom_nil {h : ℤ} (hh : 0 ≤ h) : NonnegFrom h [] := by
  intro i; simpa [dl] using hh

theorem quad_shuf : ∀ (m : List Bool) (a b : List DyckStep) (h h' : ℤ),
    m.count true = a.length → m.count false = b.length → NonnegFrom h a → NonnegFrom h' b →
    (∀ p ∈ (shuf m a b).scanl stp (h, h'), 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
      (shuf m a b).foldl stp (h, h') = (h + dl a, h' + dl b) := by
  intro m
  induction m with
  | nil =>
    intro a b h h' ha hb hA hB
    have ha0 : a = [] := List.length_eq_zero_iff.1 (by simpa using ha.symm)
    have hb0 : b = [] := List.length_eq_zero_iff.1 (by simpa using hb.symm)
    subst ha0; subst hb0
    have h0 := hA 0; have h1 := hB 0
    simp [dl, shuf] at h0 h1 ⊢
    exact ⟨h0, h1⟩
  | cons c m ih =>
    intro a b h h' ha hb hA hB
    cases c with
    | true =>
      cases a with
      | nil => simp at ha
      | cons x a =>
        obtain ⟨h0, hA'⟩ := nonnegFrom_cons hA
        have h1 := hB 0
        simp [dl] at h1
        have ha' : m.count true = a.length := by simpa [List.count_cons] using ha
        have hb' : m.count false = b.length := by simpa [List.count_cons] using hb
        obtain ⟨hq, hf⟩ := ih a b _ h' ha' hb' hA' hB
        have e : stp (h, h') (stepL x) = (h + dv x, h') := by
          cases x <;> simp [stp, stepL, Step.vec, dv]
        simp only [shuf, List.scanl_cons, List.foldl_cons, e]
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨h0, h1⟩
          · exact hq p hp
        · rw [hf, dl_cons]; ext <;> simp; ring
    | false =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        obtain ⟨h0, hB'⟩ := nonnegFrom_cons hB
        have h1 := hA 0
        simp [dl] at h1
        have ha' : m.count true = a.length := by simpa [List.count_cons] using ha
        have hb' : m.count false = b.length := by simpa [List.count_cons] using hb
        obtain ⟨hq, hf⟩ := ih a b h _ ha' hb' hA hB'
        have e : stp (h, h') (stepR y) = (h, h' + dv y) := by
          cases y <;> simp [stp, stepR, Step.vec, dv]
        simp only [shuf, List.scanl_cons, List.foldl_cons, e]
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨h1, h0⟩
          · exact hq p hp
        · rw [hf, dl_cons]; ext <;> simp; ring

theorem unshuf_shuf : ∀ (m : List Bool) (a b : List DyckStep),
    m.count true = a.length → m.count false = b.length → unshuf (shuf m a b) = (m, a, b) := by
  intro m
  induction m with
  | nil =>
    intro a b ha hb
    have ha0 : a = [] := List.length_eq_zero_iff.1 (by simpa using ha.symm)
    have hb0 : b = [] := List.length_eq_zero_iff.1 (by simpa using hb.symm)
    subst ha0; subst hb0; rfl
  | cons c m ih =>
    intro a b ha hb
    cases c with
    | true =>
      cases a with
      | nil => simp at ha
      | cons x a =>
        have ha' : m.count true = a.length := by simpa [List.count_cons] using ha
        have hb' : m.count false = b.length := by simpa [List.count_cons] using hb
        have := ih a b ha' hb'
        cases x <;> simp [shuf, stepL, unshuf, this]
    | false =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        have ha' : m.count true = a.length := by simpa [List.count_cons] using ha
        have hb' : m.count false = b.length := by simpa [List.count_cons] using hb
        have := ih a b ha' hb'
        cases y <;> simp [shuf, stepR, unshuf, this]

theorem length_shuf : ∀ (m : List Bool) (a b : List DyckStep),
    m.count true = a.length → m.count false = b.length → (shuf m a b).length = m.length := by
  intro m a b ha hb
  have := congrArg (fun t => t.1.length) (unshuf_shuf m a b ha hb)
  have h2 : ∀ xs : List Step, (unshuf xs).1.length = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons s xs ih => cases s <;> simp [unshuf, ih]
  simpa [h2] using this

/-- The shuffle of two Dyck words is a quadrant excursion. -/
theorem shuf_isQuadrant (m : List Bool) (a b : DyckWord) (ha : m.count true = a.toList.length)
    (hb : m.count false = b.toList.length) :
    (∀ p ∈ walkPos (shuf m a.toList b.toList), 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
      (walkPos (shuf m a.toList b.toList)).getLastD (0, 0) = (0, 0) := by
  have hnn : ∀ w : DyckWord, NonnegFrom 0 w.toList := by
    intro w i
    have := w.count_D_le_count_U i
    simp only [dl]; omega
  have hdl : ∀ w : DyckWord, dl w.toList = 0 := by
    intro w; have := w.count_U_eq_count_D; simp [dl, this]
  obtain ⟨hq, hf⟩ := quad_shuf m _ _ 0 0 ha hb (hnn a) (hnn b)
  rw [walkPos_eq]
  refine ⟨hq, ?_⟩
  have key : ∀ (xs : List Step) (s d : ℤ × ℤ), (xs.scanl stp s).getLastD d = xs.foldl stp s := by
    intro xs; induction xs with
    | nil => intro s d; simp
    | cons x xs ih => intro s d; rw [List.scanl_cons, List.getLastD_cons, ih]; rfl
  rw [key, hf, hdl, hdl]; simp

end DirectedUST.Infrastructure.Walk.QuadrantCount
