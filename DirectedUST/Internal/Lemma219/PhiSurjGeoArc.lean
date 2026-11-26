module

public import DirectedUST.Internal.Lemma219.ArcSector

/-!
# A converse of the sector step: recognising the literal leftmost arc (packet LG18b)

`leftmostGeodesic_of_arc`: if a list `P` of darts of `M̄` starts at the first `D`-dart `st` at the
corner `C¹`, is followed by the face permutation `φ_U` of the union `D` of the geodesics, and the
`φ_U`-orbit of `st` first meets the first `D`-dart `en` at `C²` at index `|P|`, then the frozen arc
`leftmostGeodesic w` is `some P`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

theorem leftmostGeodesic_of_arc {w : List Step} {P : List MDart} {len : ℕ}
    (hlen : MullinVertex.dist w 0 (MullinTriangulation.ofWalk w).u = some len) (hpos : len ≠ 0)
    {st en : MDart}
    (hst : (MullinTriangulation.ofWalk w).firstIn (geoD w) (MullinTriangulation.ofWalk w).startM
      = some st)
    (hen : (MullinTriangulation.ofWalk w).firstIn (geoD w) (MullinTriangulation.ofWalk w).endM
      = some en)
    (hP0 : P.head? = some st)
    (hstep : ∀ i (hi : i + 1 < P.length), P[i + 1] = phiU w P[i])
    (hlast : (phiU w)^[P.length] st = en)
    (hne : ∀ i, i < P.length → (phiU w)^[i] st ≠ en)
    (hnd : P.Nodup) (hmd : ∀ p ∈ P, p ∈ (MullinTriangulation.ofWalk w).mdarts) :
    leftmostGeodesic w = some P := by
  have hPne : P ≠ [] := by
    intro h; rw [h] at hP0; simp at hP0
  have hn : 0 < P.length := List.length_pos_iff.2 hPne
  have hnth : ∀ i (hi : i < P.length), P[i] = (phiU w)^[i] st := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hP0
      exact Option.some.inj hP0
    | succ i ih =>
      intro hi
      rw [hstep i hi, ih (by omega), Function.iterate_succ_apply']
  have hcard : P.length ≤ (MullinTriangulation.ofWalk w).mdarts.length :=
    (List.subperm_of_subset hnd hmd).length_le
  rw [leftmostGeodesic_unfold hlen hpos hst hen,
    orbit_arc_eq (phiU w) _ st en P.length (by omega) hne hlast]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact (hnth i h2).symm

end DirectedUST.Internal
