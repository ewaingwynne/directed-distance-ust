/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Lemma218.Finite
public import DirectedUST.Frozen.Boltzmann.BoltzC
public import DirectedUST.Frozen.Boltzmann.BoltzmannLaw
public import DirectedUST.Frozen.Boltzmann.TauOf
public import DirectedUST.Frozen.Boltzmann.EEvent
public import DirectedUST.Frozen.Probability.WalkLaw

/-!
# Provider for `DirectedUST.lemma_2_18`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Lemma_2_18.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The corrected Lemma 2.18 (erratum E1): positivity and finiteness of `C_{ℓ,r}`, and for `ℓ = 0` the
printed identities.  The proof is `Lemma218/Finite.lean` (`lemma_2_18_core`): the walk-level
decomposition of `E_{ℓ,r}` into cylinders of first-passage walks (`Lemma218/Tau.lean`,
`Lemma218/Core.lean`), a Kraft inequality for `C_{ℓ,r}`, and `A_{0,r} = FirstPassage 0 r`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem lemma_2_18 :
    (∀ ℓ r : ℕ, 0 < boltzC ℓ r ∧ boltzC ℓ r < ⊤) ∧
    (∀ r : ℕ, walkLaw (EEvent 0 r) ≠ 0 ∧ boltzC 0 r = 4 * walkLaw (EEvent 0 r) ∧
      (walkLaw[| EEvent 0 r]).map (fun ω => prefixList ω ((tauOf ω).toNat - 1)) =
        boltzmannLaw 0 r) :=
  Lemma218.lemma_2_18_core

end DirectedUST.Internal

end

end
