module

public import DirectedUST.Infrastructure.Mated.Stretch

/-!
# Window lemmas (packet MT1)

All arrows of `IMS_{lo,hi}`, `G_{lo,hi}`, `t*_{lo,hi}` increase the integer label `val`, and the arrows
between two vertices depend only on the labels.  Hence the directed distance between `a ≤ b` is the
same in every window containing both (this is the shift/window step (7.25) of Theorem 1.12):
`sdpE_open_window`, `sdpE_crt_window`, `sdpE_mated_window`.
-/

@[expose] public section

namespace DirectedUST.Mated

open Quiver DirectedDistances
open scoped ENNReal

universe u v u' v'

/-- Generic window lemma: if `ι : W → V` is an injective, adjacency-reflecting and adjacency-preserving
embedding, arrows of `V` increase `val`, and `ι` is onto the labels between `ι a` and `ι b`, then
`sdpE (ι a) (ι b) = sdpE a b`. -/
theorem sdpE_embed_eq {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W] (ι : W → V)
    (val : V → ℤ) (hval : ∀ x y : V, Nonempty (x ⟶ y) → val x < val y)
    (hinj : Function.Injective ι)
    (hmap : ∀ x y : W, Nonempty (x ⟶ y) → Nonempty (ι x ⟶ ι y))
    (hlift : ∀ x y : W, Nonempty (ι x ⟶ ι y) → Nonempty (x ⟶ y))
    (hrange : ∀ (w : V) (a b : W), val (ι a) ≤ val w → val w ≤ val (ι b) → ∃ x, ι x = w)
    (a b : W) : sdpE (ι a) (ι b) = sdpE a b := by
  have hmono : ∀ {u w : V} (p : Path u w), val u ≤ val w := by
    intro u w p
    induction p with
    | nil => exact le_rfl
    | cons p e ih => exact ih.trans (hval _ _ ⟨e⟩).le
  apply le_antisymm
  · refine sdpE_le_of_adj ι (fun x y hxy => ?_) a b
    obtain ⟨e⟩ := hmap x y hxy
    exact sdpE_le_one_of_hom e
  · by_cases hr : Reachable (ι a) (ι b)
    · obtain ⟨p, hp⟩ := exists_path_length_eq_sdpE hr
      have key : ∀ {u w : V} (p : Path u w) (x : W), ι x = u → val w ≤ val (ι b) →
          ∃ y : W, ι y = w ∧ ∃ q : Path x y, q.length = p.length := by
        intro u w p
        induction p with
        | nil =>
          intro x hx _
          exact ⟨x, hx, Path.nil, rfl⟩
        | @cons w₀ w p e ih =>
          intro x hx hw
          have hlt := hval _ _ ⟨e⟩
          obtain ⟨y₀, hy₀, q, hq⟩ := ih x hx (hlt.le.trans hw)
          have hlow : val (ι x) ≤ val w := by
            rw [hx]; exact (hmono p).trans hlt.le
          obtain ⟨y, hy⟩ := hrange w x b hlow hw
          subst hy
          subst hy₀
          obtain ⟨f⟩ := hlift _ _ ⟨e⟩
          exact ⟨y, rfl, q.cons f, by simp [hq]⟩
      obtain ⟨y, hy, q, hq⟩ := key p a rfl le_rfl
      have hyb : y = b := hinj hy
      subst hyb
      calc sdpE a y ≤ (q.length : ℝ≥0∞) := sdpE_le_length q
        _ = sdpE (ι a) (ι y) := by rw [hq, hp]
    · rw [sdpE_eq_top_of_not_reachable hr]
      exact le_top


/-! ### Open meandric systems -/

/-- The inclusion of vertices of a smaller window into a larger one. -/
def _root_.DirectedUST.OpenMeandricVertex.widen {SL SR : ℤ → ℤ} {lo hi lo' hi' : ℤ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    (a : OpenMeandricVertex SL SR lo hi) : OpenMeandricVertex SL SR lo' hi' :=
  ⟨a.val, lt_of_le_of_lt h1 a.lo_lt, a.le_hi.trans h2⟩

theorem sdpE_widen_open {SL SR : ℤ → ℤ} {lo hi lo' hi' : ℤ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    (a b : OpenMeandricVertex SL SR lo hi) :
    sdpE (a.widen h1 h2) (b.widen h1 h2) = sdpE a b := by
  refine sdpE_embed_eq (DirectedUST.OpenMeandricVertex.widen h1 h2) (fun x => x.val)
    (fun x y ⟨e⟩ => e.2.1) ?_ (fun x y ⟨e⟩ => ⟨⟨e.1, e.2⟩⟩) (fun x y ⟨e⟩ => ⟨⟨e.1, e.2⟩⟩) ?_ a b
  · intro x y hxy
    cases x; cases y
    simp only [OpenMeandricVertex.widen, OpenMeandricVertex.mk.injEq] at hxy ⊢
    exact hxy
  · intro w x y hx hy
    exact ⟨⟨w.val, lt_of_lt_of_le x.lo_lt hx, hy.trans y.le_hi⟩, rfl⟩

/-- Window lemma for `IMS`: the directed distance between `a ≤ b` does not depend on the window
containing both. -/
theorem sdpE_open_window {SL SR : ℤ → ℤ} {lo hi lo' hi' : ℤ}
    (a b : OpenMeandricVertex SL SR lo hi) (a' b' : OpenMeandricVertex SL SR lo' hi')
    (ha : a'.val = a.val) (hb : b'.val = b.val) (hab : a.val ≤ b.val) :
    sdpE a' b' = sdpE a b := by
  let ta : OpenMeandricVertex SL SR (a.val - 1) b.val := ⟨a.val, by omega, hab⟩
  let tb : OpenMeandricVertex SL SR (a.val - 1) b.val := ⟨b.val, by omega, le_rfl⟩
  have e1 := sdpE_widen_open (SL := SL) (SR := SR) (lo := a.val - 1) (hi := b.val) (lo' := lo)
    (hi' := hi) (by have := a.lo_lt; omega) b.le_hi ta tb
  have e2 := sdpE_widen_open (SL := SL) (SR := SR) (lo := a.val - 1) (hi := b.val) (lo' := lo')
    (hi' := hi') (by have := a'.lo_lt; omega) (by have := b'.le_hi; omega) ta tb
  have h1 : ta.widen (by have := a.lo_lt; omega) b.le_hi = a := rfl
  have h2 : tb.widen (by have := a.lo_lt; omega) b.le_hi = b := rfl
  have h3 : ta.widen (by have := a'.lo_lt; omega) (by have := b'.le_hi; omega) = a' := by
    obtain ⟨v, _, _⟩ := a'; simp only [OpenMeandricVertex.widen, ta, OpenMeandricVertex.mk.injEq]; exact ha.symm
  have h4 : tb.widen (by have := a'.lo_lt; omega) (by have := b'.le_hi; omega) = b' := by
    obtain ⟨v, _, _⟩ := b'; simp only [OpenMeandricVertex.widen, tb, OpenMeandricVertex.mk.injEq]; exact hb.symm
  rw [h3, h4] at e2
  rw [h1, h2] at e1
  rw [e2, e1]

/-! ### The mated-CRT map -/

/-- The inclusion of vertices of a smaller window into a larger one. -/
def _root_.DirectedUST.MatedCRTVertex.widen {L R : ℝ → ℝ} {lo hi lo' hi' : ℤ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    (a : MatedCRTVertex L R lo hi) : MatedCRTVertex L R lo' hi' :=
  ⟨a.val, lt_of_le_of_lt h1 a.lo_lt, a.le_hi.trans h2⟩

theorem sdpE_widen_crt {L R : ℝ → ℝ} {lo hi lo' hi' : ℤ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    (a b : MatedCRTVertex L R lo hi) :
    sdpE (a.widen h1 h2) (b.widen h1 h2) = sdpE a b := by
  refine sdpE_embed_eq (DirectedUST.MatedCRTVertex.widen h1 h2) (fun x => x.val)
    (fun x y ⟨e⟩ => e.2.1) ?_ (fun x y ⟨e⟩ => ⟨⟨e.1, e.2⟩⟩) (fun x y ⟨e⟩ => ⟨⟨e.1, e.2⟩⟩) ?_ a b
  · intro x y hxy
    cases x; cases y
    simp only [MatedCRTVertex.widen, MatedCRTVertex.mk.injEq] at hxy ⊢
    exact hxy
  · intro w x y hx hy
    exact ⟨⟨w.val, lt_of_lt_of_le x.lo_lt hx, hy.trans y.le_hi⟩, rfl⟩

/-- Window lemma for `G`: the directed distance between `a ≤ b` does not depend on the window
containing both. -/
theorem sdpE_crt_window {L R : ℝ → ℝ} {lo hi lo' hi' : ℤ}
    (a b : MatedCRTVertex L R lo hi) (a' b' : MatedCRTVertex L R lo' hi')
    (ha : a'.val = a.val) (hb : b'.val = b.val) (hab : a.val ≤ b.val) :
    sdpE a' b' = sdpE a b := by
  let ta : MatedCRTVertex L R (a.val - 1) b.val := ⟨a.val, by omega, hab⟩
  let tb : MatedCRTVertex L R (a.val - 1) b.val := ⟨b.val, by omega, le_rfl⟩
  have e1 := sdpE_widen_crt (L := L) (R := R) (lo := a.val - 1) (hi := b.val) (lo' := lo)
    (hi' := hi) (by have := a.lo_lt; omega) b.le_hi ta tb
  have e2 := sdpE_widen_crt (L := L) (R := R) (lo := a.val - 1) (hi := b.val) (lo' := lo')
    (hi' := hi') (by have := a'.lo_lt; omega) (by have := b'.le_hi; omega) ta tb
  have h1 : ta.widen (by have := a.lo_lt; omega) b.le_hi = a := rfl
  have h2 : tb.widen (by have := a.lo_lt; omega) b.le_hi = b := rfl
  have h3 : ta.widen (by have := a'.lo_lt; omega) (by have := b'.le_hi; omega) = a' := by
    obtain ⟨v, _, _⟩ := a'; simp only [MatedCRTVertex.widen, ta, MatedCRTVertex.mk.injEq]; exact ha.symm
  have h4 : tb.widen (by have := a'.lo_lt; omega) (by have := b'.le_hi; omega) = b' := by
    obtain ⟨v, _, _⟩ := b'; simp only [MatedCRTVertex.widen, tb, MatedCRTVertex.mk.injEq]; exact hb.symm
  rw [h3, h4] at e2
  rw [h1, h2] at e1
  rw [e2, e1]

/-! ### The discrete mated map -/

/-- The inclusion of vertices of a smaller window into a larger one. -/
def _root_.DirectedUST.MatedVertex.widen {xs : List Step} {lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    (a : MatedVertex xs lo hi) : MatedVertex xs lo' hi' :=
  ⟨a.val, lt_of_le_of_lt h1 a.lo_lt, a.le_hi.trans h2⟩

theorem sdpE_widen_mated {xs : List Step} {lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    (a b : MatedVertex xs lo hi) :
    sdpE (a.widen h1 h2) (b.widen h1 h2) = sdpE a b := by
  refine sdpE_embed_eq (DirectedUST.MatedVertex.widen h1 h2) (fun x => (x.val : ℤ))
    (fun x y ⟨e⟩ => by exact_mod_cast e.2.2) ?_
    (fun x y ⟨e⟩ => ⟨⟨e.1, e.2⟩⟩) (fun x y ⟨e⟩ => ⟨⟨e.1, e.2⟩⟩) ?_ a b
  · intro x y hxy
    cases x; cases y
    simp only [MatedVertex.widen, MatedVertex.mk.injEq] at hxy ⊢
    exact hxy
  · intro w x y hx hy
    refine ⟨⟨w.val, lt_of_lt_of_le x.lo_lt (by exact_mod_cast hx),
      (by exact_mod_cast hy : w.val ≤ y.val).trans y.le_hi⟩, rfl⟩

/-- Window lemma for `t*`: the directed distance between `a ≤ b` does not depend on the window
containing both. -/
theorem sdpE_mated_window {xs : List Step} {lo hi lo' hi' : ℕ}
    (a b : MatedVertex xs lo hi) (a' b' : MatedVertex xs lo' hi')
    (ha : a'.val = a.val) (hb : b'.val = b.val) (hab : a.val ≤ b.val) :
    sdpE a' b' = sdpE a b := by
  let ta : MatedVertex xs (a.val - 1) b.val := ⟨a.val, by have := a.lo_lt; omega, hab⟩
  let tb : MatedVertex xs (a.val - 1) b.val := ⟨b.val, by have := a.lo_lt; omega, le_rfl⟩
  have e1 := sdpE_widen_mated (xs := xs) (lo := a.val - 1) (hi := b.val) (lo' := lo)
    (hi' := hi) (by have := a.lo_lt; omega) b.le_hi ta tb
  have e2 := sdpE_widen_mated (xs := xs) (lo := a.val - 1) (hi := b.val) (lo' := lo')
    (hi' := hi') (by have := a'.lo_lt; omega) (by have := b'.le_hi; omega) ta tb
  have h1 : ta.widen (by have := a.lo_lt; omega) b.le_hi = a := rfl
  have h2 : tb.widen (by have := a.lo_lt; omega) b.le_hi = b := rfl
  have h3 : ta.widen (by have := a'.lo_lt; omega) (by have := b'.le_hi; omega) = a' := by
    obtain ⟨v, _, _⟩ := a'; simp only [MatedVertex.widen, ta, MatedVertex.mk.injEq]; exact ha.symm
  have h4 : tb.widen (by have := a'.lo_lt; omega) (by have := b'.le_hi; omega) = b' := by
    obtain ⟨v, _, _⟩ := b'; simp only [MatedVertex.widen, tb, MatedVertex.mk.injEq]; exact hb.symm
  rw [h3, h4] at e2
  rw [h1, h2] at e1
  rw [e2, e1]

end DirectedUST.Mated
