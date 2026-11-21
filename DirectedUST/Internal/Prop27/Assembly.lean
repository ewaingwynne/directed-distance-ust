module

public import DirectedUST.Infrastructure.Mullin.Procedure.EncodingWalk
public import DirectedUST.Infrastructure.Mullin.Generic.Reconstruct
public import DirectedUST.Infrastructure.Mullin.Generic.Transport
public import DirectedUST.Infrastructure.Mullin.Generic.ReconstructPairs
public import DirectedUST.Frozen.MullinMap.MMap
public import DirectedUST.Frozen.MullinMap.MMap_Iso
public import DirectedUST.Frozen.MullinMap.MMap_IsMullin
public import DirectedUST.Frozen.MullinMap.MMap_size
public import DirectedUST.Frozen.MullinMap.MMap_encodingWalk
public import DirectedUST.Frozen.MullinMap.MullinMap

/-!
# Assembly of Proposition 2.7 (packet A1)

The three conjuncts of the statement of `DirectedUST.prop_2_7` from the combinatorial core:

* `prop27_conj1`: `mullinMap_isMullin`, `mullinMap_size`, `mullinMap_encodingWalk` (procedure side,
  packets PR1-PR4);
* `prop27_conj2`: the encoding walk of an intrinsic Mullin map has length its size and the map is
  isomorphic to `mullinMap` of it (`iso_of_encodingWalk_eq`, reconstruction from the contour);
* `prop27_conj3`: the encoding walk is invariant under isomorphism
  (`mmap_encodingWalk_iso_invariant`).
-/

@[expose] public section

namespace DirectedUST.Internal.Prop27

open DirectedUST DirectedUST.Mullin

/-- Conjunct 1: `f₂ ∘ f₁` maps every walk to an intrinsic Mullin map of the same size, and
`f₃ ∘ f₂ ∘ f₁ = id`. -/
theorem prop27_conj1 (xs : List Step) :
    (mullinMap xs).IsMullin ∧ (mullinMap xs).size = xs.length ∧
      (mullinMap xs).encodingWalk = xs :=
  ⟨mullinMap_isMullin xs, mullinMap_size xs, mullinMap_encodingWalk xs⟩

/-- Conjunct 2: the encoding walk of an intrinsic Mullin map has length its size, and the map is
isomorphic to the Mullin map of its encoding walk. -/
theorem prop27_conj2 (D : Type) [DecidableEq D] (m : MMap D) (hm : m.IsMullin) :
    m.encodingWalk.length = m.size ∧ MMap.Iso m (mullinMap m.encodingWalk) := by
  cases m with
  | point =>
    refine ⟨rfl, ?_⟩
    simp [MMap.encodingWalk, mullinMap, MMap.Iso]
  | proper a =>
    have hlen : a.encodingWalk.length = a.size := by
      rw [Recon.encodingWalk_length', IsMullin.contour_length hm]
    refine ⟨hlen, ?_⟩
    have hne : a.encodingWalk ≠ [] := by
      intro h
      have := IsMullin.size_pos hm
      rw [h] at hlen
      simp at hlen
      omega
    have h' : a.encodingWalk.isEmpty = false := by simpa using hne
    simp only [MMap.encodingWalk, mullinMap, h', Bool.false_eq_true, ite_false, MMap.Iso]
    exact iso_of_encodingWalk_eq hm (ofWalk_isMullin _ hne) (ofWalk_encodingWalk _ hne).symm

/-- Conjunct 3: the encoding walk is invariant under isomorphism. -/
theorem prop27_conj3 (D D' : Type) [DecidableEq D] [DecidableEq D'] (m : MMap D) (m' : MMap D')
    (hm : m.IsMullin) (hm' : m'.IsMullin) (h : MMap.Iso m m') :
    m.encodingWalk = m'.encodingWalk :=
  mmap_encodingWalk_iso_invariant hm hm' h

end DirectedUST.Internal.Prop27
