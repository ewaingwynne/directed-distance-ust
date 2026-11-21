module

public import DirectedUST.Infrastructure.Mated.AdequacyMain

/-!
# Adequacy of the frozen discrete mated map (packet MT3)

The frozen discrete mated map `t*_{lo,hi}` of the walk `xs` (the quiver of `dualEdge` pairs of
`MullinTriangulation.ofWalk xs`) is the open meandric system of the two coordinate walks
(equations (7.4)-(7.6), `Universality.tex` Section 7.1):

* `matedVertex_nonempty_hom_iff`: there is an arrow `a* → b*` iff `a < b` and `b = a + 1` (green),
  or `(a, b)` is an arc of `L` (red) or of `R` (blue);
* `matedEquivOpen`: the identification `MatedVertex xs 0 n ≃ OpenMeandricVertex L R 0 n`;
* `sdpE_matedVertex_eq_open`: it preserves the directed distance.

Both `matedVertex_nonempty_hom_iff` and `sdpE_matedVertex_eq_open` need the window to lie inside
the walk (`hi ≤ |xs|`, resp. `n ≤ |xs|`): for `xs = []` the quiver has no arrows
(`matedVertex_hom_iff_fails_beyond`).
-/

@[expose] public section

namespace DirectedUST.Mated

open Quiver DirectedDistances DirectedUST DirectedUST.Mullin

/-- (7.4)-(7.6): the arrows of the discrete mated map `t*_{lo,hi}` (`hi ≤ |xs|`) are the segments,
the arcs of `L` and the arcs of `R`. -/
theorem matedVertex_nonempty_hom_iff (xs : List Step) {lo hi : ℕ} (hhi : hi ≤ xs.length)
    (a b : MatedVertex xs lo hi) :
    Nonempty (a ⟶ b) ↔ a.val < b.val ∧
      (b.val = a.val + 1 ∨ IsMeandricArc (coordL xs) a.val b.val ∨
        IsMeandricArc (coordR xs) a.val b.val) := by
  have key : Nonempty (a ⟶ b) ↔ (a.val, b.val) ∈ adqDset (MullinTriangulation.ofWalk xs) ∧
      a.val < b.val := by
    constructor
    · rintro ⟨⟨k, hk, hlt⟩⟩
      exact ⟨⟨k, hk⟩, hlt⟩
    · rintro ⟨⟨k, hk⟩, hlt⟩
      exact ⟨⟨k, hk, hlt⟩⟩
  rw [key, adqDset_ofWalk]
  have h1 := a.lo_lt
  have h2 := b.le_hi
  simp only [adqPset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, -, -, h⟩, hlt⟩
    exact ⟨hlt, h⟩
  · rintro ⟨hlt, h⟩
    exact ⟨⟨by omega, hlt, by omega, h⟩, hlt⟩

/-- Beyond the walk the statement fails: `t*_{0,2}` of the empty walk has no arrows. -/
theorem matedVertex_hom_iff_fails_beyond :
    ¬ (∀ a b : MatedVertex ([] : List Step) 0 2, Nonempty (a ⟶ b) ↔ a.val < b.val ∧
      (b.val = a.val + 1 ∨ IsMeandricArc (coordL []) a.val b.val ∨
        IsMeandricArc (coordR []) a.val b.val)) := by
  intro h
  have := (h ⟨1, by omega, by omega⟩ ⟨2, by omega, by omega⟩).2 ⟨by simp, Or.inl rfl⟩
  obtain ⟨⟨k, hk, -⟩⟩ := this
  simp [MullinTriangulation.dualEdge, MullinTriangulation.ofWalk, MullinTriangulation.triOf,
    MullinTriangulation.init] at hk

/-- The arrows of `IMS_{lo,hi}(S, S')` between two vertices. -/
theorem open_nonempty_hom_iff {SL SR : ℤ → ℤ} {lo hi : ℤ} (x y : OpenMeandricVertex SL SR lo hi) :
    Nonempty (x ⟶ y) ↔ x.val < y.val ∧
      (y.val = x.val + 1 ∨ IsMeandricArc SL x.val y.val ∨ IsMeandricArc SR x.val y.val) := by
  constructor
  · rintro ⟨⟨e, hlt, h0, h1, h2⟩⟩
    refine ⟨hlt, ?_⟩
    fin_cases e
    · exact Or.inl (h0 rfl)
    · exact Or.inr (Or.inl (h1 rfl))
    · exact Or.inr (Or.inr (h2 rfl))
  · rintro ⟨hlt, h | h | h⟩
    · exact open_hom_seg x y h
    · exact open_hom_arc1 x y h
    · exact open_hom_arc2 x y h

/-- The identification of the vertices of `t*_{0,n}` with those of `IMS_{0,n}(L, R)` by the label. -/
def matedEquivOpen (xs : List Step) (n : ℕ) :
    MatedVertex xs 0 n ≃ OpenMeandricVertex (coordL xs) (coordR xs) 0 n :=
  openEquiv xs n (coordL xs) (coordR xs)

@[simp] theorem matedEquivOpen_apply (xs : List Step) (n : ℕ) (a : MatedVertex xs 0 n) :
    matedEquivOpen xs n a = a.toOpenMeandric (coordL xs) (coordR xs) := rfl

/-- The discrete mated map `t*_{0,n}` and `IMS_{0,n}(L, R)` have the same directed distances. -/
theorem sdpE_matedVertex_eq_open (xs : List Step) (n : ℕ) (hn : n ≤ xs.length)
    (a b : MatedVertex xs 0 n) :
    sdpE (a.toOpenMeandric (coordL xs) (coordR xs)) (b.toOpenMeandric (coordL xs) (coordR xs)) =
      sdpE a b := by
  have h := sdpE_eq_of_adj_iff (matedEquivOpen xs n) (fun x y => by
    rw [matedVertex_nonempty_hom_iff xs hn, open_nonempty_hom_iff]
    simp only [matedEquivOpen_apply, MatedVertex.toOpenMeandric]
    refine and_congr (by omega) (or_congr ?_ Iff.rfl)
    omega) a b
  exact h

end DirectedUST.Mated
