module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup

/-!
# Closed chains of a function on a list (packet PR3)

List lemmas for the face-path invariant of the Mullin procedure: a closed chain of `f` is a list
`l = c :: l₀` with `IsChain (f a = b) (l ++ [c])`.  The lemmas describe how such a chain changes
when the image of one element is redirected, and how it splits when the images of two elements are
exchanged.
-/

@[expose] public section

namespace DirectedUST.Mullin

variable {D : Type}

theorem fchain_congr_init {f f' : D → D} {A : List D} {x : D} (h : List.IsChain (fun a b => f a = b) (A ++ [x]))
    (hA : ∀ a ∈ A, f' a = f a) : List.IsChain (fun a b => f' a = b) (A ++ [x]) := by
  induction A with
  | nil => exact List.isChain_singleton x
  | cons a A ih =>
    have h1 : List.IsChain (fun a b => f a = b) (a :: (A ++ [x])) := by simpa using h
    rw [List.isChain_cons] at h1
    have h2 := ih h1.2 (fun b hb => hA b (List.mem_cons_of_mem _ hb))
    have : List.IsChain (fun a b => f' a = b) (a :: (A ++ [x])) := by
      rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, h2⟩
      rw [hA a (List.mem_cons_self)]
      exact h1.1 y hy
    simpa using this

theorem fchain_snoc {f : D → D} {A : List D} {x y : D} (h : List.IsChain (fun a b => f a = b) (A ++ [x]))
    (hxy : f x = y) : List.IsChain (fun a b => f a = b) (A ++ [x, y]) := by
  have : A ++ [x, y] = (A ++ [x]) ++ [y] := by simp
  rw [this, List.isChain_append]
  refine ⟨h, List.isChain_singleton y, fun a ha b hb => ?_⟩
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
    Option.some.injEq, List.head?_cons] at ha hb
  rw [← ha, ← hb]; exact hxy

/-- Redirecting the image of the last element of a closed chain. -/
theorem fchain_redirect {f f' : D → D} {A : List D} {x c n : D}
    (hC : List.IsChain (fun a b => f a = b) (A ++ [x] ++ [c])) (hA : ∀ a ∈ A, f' a = f a) (hx : f' x = n) :
    List.IsChain (fun a b => f' a = b) (A ++ [x] ++ [n]) := by
  have h1 : List.IsChain (fun a b => f a = b) (A ++ [x]) := List.IsChain.left_of_append hC
  have h2 := fchain_congr_init h1 hA
  have := fchain_snoc h2 hx
  simpa using this

/-- The last pair of a closed chain. -/
theorem fchain_last {f : D → D} {A : List D} {x c : D} (hC : List.IsChain (fun a b => f a = b) (A ++ [x] ++ [c])) :
    f x = c := by
  rw [List.isChain_append] at hC
  have := hC.2.2 x (by simp) c (by simp)
  exact this

/-- Rotating a closed chain: the last element becomes the first. -/
theorem fchain_rotate {f : D → D} {A : List D} {x c : D} (hC : List.IsChain (fun a b => f a = b) (A ++ [x] ++ [c]))
    (hc : (A ++ [x]).head? = some c) : List.IsChain (fun a b => f a = b) (x :: (A ++ [x])) := by
  rw [List.isChain_cons]
  refine ⟨fun y hy => ?_, List.IsChain.left_of_append hC⟩
  rw [hc] at hy
  cases hy
  exact fchain_last hC

/-- Splitting a closed chain `P ++ h :: Q ++ [n]` (closed at the head `c` of `P ++ [h]`) by
exchanging the images of `h` and `n`: two closed chains. -/
theorem fchain_swap {f f' : D → D} {P Q : List D} {h n c : D}
    (hC : List.IsChain (fun a b => f a = b) (P ++ h :: Q ++ [n] ++ [c])) (hc : (P ++ [h]).head? = some c)
    (hP : ∀ a ∈ P, f' a = f a) (hQ : ∀ a ∈ Q, f' a = f a) (hh : f' h = c) (hn : f' n = f h) :
    List.IsChain (fun a b => f' a = b) (P ++ [h] ++ [c]) ∧ List.IsChain (fun a b => f' a = b) (n :: (Q ++ [n])) := by
  have hC' : List.IsChain (fun a b => f a = b) ((P ++ [h]) ++ (Q ++ [n] ++ [c])) := by simpa using hC
  constructor
  · have h1 : List.IsChain (fun a b => f a = b) (P ++ [h]) := List.IsChain.left_of_append hC'
    have h2 := fchain_congr_init h1 hP
    have := fchain_snoc h2 hh
    simpa using this
  · have h1 : List.IsChain (fun a b => f a = b) (h :: (Q ++ [n] ++ [c])) := by
      have := List.IsChain.right_of_append (l₁ := P) (l₂ := h :: (Q ++ [n] ++ [c])) (by simpa using hC)
      exact this
    have h2 : List.IsChain (fun a b => f a = b) (h :: (Q ++ [n])) := by
      have : h :: (Q ++ [n]) ++ [c] = h :: (Q ++ [n] ++ [c]) := by simp
      exact List.IsChain.left_of_append (l₂ := [c]) (by rw [this]; exact h1)
    rw [List.isChain_cons] at h2 ⊢
    refine ⟨fun y hy => ?_, fchain_congr_init h2.2 hQ⟩
    rw [hn]; exact h2.1 y hy

theorem fchain_congr_mem {f f' : D → D} : ∀ {l : List D}, List.IsChain (fun a b => f a = b) l →
    (∀ a ∈ l, ∀ b ∈ l, f a = b → f' a = b) → List.IsChain (fun a b => f' a = b) l
  | [], _, _ => List.isChain_nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: l, h, hR => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨hR a (by simp) b (by simp) h.1,
      fchain_congr_mem h.2 (fun x hx y hy hxy => hR x (by simp [hx]) y (by simp [hy]) hxy)⟩

theorem fchain_iter {f : D → D} : ∀ {l : List D} {a b : D},
    List.IsChain (fun x y => f x = y) (a :: l) → (a :: l).getLast? = some b →
      f^[l.length] a = b
  | [], a, b, _, h => by simpa using h
  | y :: l, a, b, hc, h => by
    rw [List.isChain_cons] at hc
    have h1 : f a = y := hc.1 y (by simp)
    have := fchain_iter (f := f) (l := l) (a := y) (b := b) hc.2 (by simpa using h)
    simp only [List.length_cons]
    rw [Function.iterate_succ_apply, h1]
    exact this

end DirectedUST.Mullin
