/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Prop27.Assembly

/-!
# Provider for `DirectedUST.prop_2_7`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Prop_2_7.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Proof: the three conjuncts are `DirectedUST.Internal.Prop27.prop27_conj1` (procedure side:
`mullinMap_isMullin`, `mullinMap_size`, `mullinMap_encodingWalk`), `prop27_conj2` (reconstruction
from the contour, `iso_of_encodingWalk_eq`) and `prop27_conj3` (isomorphism invariance of the
encoding walk).
-/

public section

namespace DirectedUST.Internal

open DirectedUST

theorem prop_2_7 :
    (∀ xs : List Step, (mullinMap xs).IsMullin ∧ (mullinMap xs).size = xs.length ∧
      (mullinMap xs).encodingWalk = xs) ∧
    (∀ (D : Type) [DecidableEq D] (m : MMap D), m.IsMullin →
      m.encodingWalk.length = m.size ∧ MMap.Iso m (mullinMap m.encodingWalk)) ∧
    (∀ (D D' : Type) [DecidableEq D] [DecidableEq D'] (m : MMap D) (m' : MMap D'),
      m.IsMullin → m'.IsMullin → MMap.Iso m m' → m.encodingWalk = m'.encodingWalk) :=
  ⟨Prop27.prop27_conj1, fun D _ m hm => Prop27.prop27_conj2 D m hm,
    fun D D' _ _ m m' hm hm' h => Prop27.prop27_conj3 D D' m m' hm hm' h⟩

end DirectedUST.Internal
