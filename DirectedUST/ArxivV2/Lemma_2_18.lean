module

public import DirectedUST.Frozen.Anchors.Lemma_2_18

/-!
# Lemma 2.18 of arXiv:2609.22514v2

The revised statement (`paper-v2.txt:L1604-L1605`) is the finiteness part of the
first conjunct of the sealed theorem `DirectedUST.lemma_2_18`.
-/

public section

namespace DirectedUST

/-- The unnormalized Boltzmann mass in Definition 2.17 is finite for all boundary sizes. -/
theorem lemma_2_18_v2 (ℓ r : ℕ) : boltzC ℓ r < ⊤ :=
  ((lemma_2_18).1 ℓ r).2

end DirectedUST
