module

public import DirectedUST.Internal.Section4.CondExp
public import DirectedUST.Internal.Section4.CondExpAlg
public import DirectedUST.Internal.Section4.StageBridge
public import DirectedUST.Internal.Section4.CutLocalityFinalRight
public import DirectedUST.Internal.Lemma219.RightHalves
public import DirectedUST.Internal.Lemma219.CutClasses
public import DirectedUST.Internal.Section4.CutAll

/-!
# `StageCondIndep` from the conditional independence of Lemma 2.19 (packet STG)

* `Lemma219CI`: the second conjunct of the frozen statement `lemma_2_19`, as a `Prop` (it is the
  statement of the anchor, not a new assumption on the real objects: once `lemma_2_19` is sealed,
  `(lemma_2_19 ℓ r s).2` is exactly a proof of the `(ℓ, r, s)` instance).
* `stageCondIndep_of_atoms`: `Lemma219CI` and the right-halves order `hord` give `StageCondIndep`.
* `stageCondIndep_of_CI`: `hord` discharged by `halves_rightGeodesicMap`.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin
open scoped ENNReal

/-- the second conjunct of the frozen `lemma_2_19`, verbatim as a `Prop` -/
def Lemma219CI : Prop :=
  ∀ (ℓ r s : ℕ) (a b : List Step),
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
          {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (rightGeodesicMap w).encodingWalk = b}

/-- the Boltzmann law does not see sets modulo `A_{ℓ,r}` -/
theorem boltzmannLaw_congr_isA (ℓ r : ℕ) {X Y : Set (List Step)}
    (h : ∀ w, IsA ℓ r w → (w ∈ X ↔ w ∈ Y)) : boltzmannLaw ℓ r X = boltzmannLaw ℓ r Y := by
  rw [boltzmannLaw_apply, boltzmannLaw_apply]
  congr 1
  unfold boltzMass
  refine tsum_congr fun w => ?_
  by_cases hA : IsA ℓ r w
  · by_cases hX : w ∈ X
    · have hY := (h w hA).1 hX
      simp [Set.indicator, hX, hY]
    · have hY : w ∉ Y := fun hY => hX ((h w hA).2 hY)
      simp [Set.indicator, hX, hY]
  · have : boltzWeight ℓ r w = 0 := by unfold boltzWeight; simp [hA]
    simp [Set.indicator, this]

theorem cond_congr_isA (ℓ r : ℕ) {D G X Y : Set (List Step)}
    (hDG : ∀ w, IsA ℓ r w → (w ∈ D ↔ w ∈ G)) (hXY : ∀ w, IsA ℓ r w → (w ∈ X ↔ w ∈ Y)) :
    (boltzmannLaw ℓ r)[|D] X = (boltzmannLaw ℓ r)[|G] Y := by
  rw [cond_apply (measurableSet_listStep D), cond_apply (measurableSet_listStep G)]
  rw [boltzmannLaw_congr_isA ℓ r (X := D) (Y := G) hDG,
    boltzmannLaw_congr_isA ℓ r (X := D ∩ X) (Y := G ∩ Y)]
  intro w hw
  simp only [Set.mem_inter_iff]
  rw [hDG w hw, hXY w hw]

/-- **`StageCondIndep` from the atom factorization of Lemma 2.19** (conditional helper). -/
theorem stageCondIndep_of_atoms (CI : Lemma219CI)
    (hord : ∀ (ℓ r : ℕ) (w : List Step), IsA ℓ r w → ∀ mR : MData MDart,
      rightGeodesicMap w = .proper mR → mR.halves = (MullinTriangulation.ofWalk w).toData.halves) :
    StageCondIndep := by
  intro ℓ r d s hsl hsr u v
  set G : Set (List Step) := {w | (leftmostGeodesic w).map List.length = some d} with hG
  set ν := (boltzmannLaw ℓ r)[|G] with hν
  set encL : List Step → List Step := fun w => (leftGeodesicMap w).encodingWalk with hencL
  set encR : List Step → List Step := fun w => (rightGeodesicMap w).encodingWalk with hencR
  have hDG : ∀ w, IsA ℓ r w → (w ∈ {w | fdist w = d} ↔ w ∈ G) := by
    intro w hw
    exact (geoLen_iff_fdist hw d).symm
  set TL : Set (List Step) := {a | stageBlockL s a = u} with hTL
  set TR : Set (List Step) := {a | stageBlockR s a = v} with hTR
  have hL : ∀ w, IsA ℓ r w → (w ∈ {w | stageBlockL s w = u} ↔ w ∈ encL ⁻¹' TL) := by
    intro w hw
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hTL, hencL]
    rw [stageBlockL_eq_enc hw hsl]
  have hR : ∀ w, IsA ℓ r w → (w ∈ {w | stageBlockR s w = v} ↔ w ∈ encR ⁻¹' TR) := by
    intro w hw
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hTR, hencR]
    rw [stageBlockR_eq_enc_of_halves hw (hord ℓ r w hw) hsr]
  have hLR : ∀ w, IsA ℓ r w → (w ∈ {w | stageBlockL s w = u} ∩ {w | stageBlockR s w = v} ↔
      w ∈ (fun w => (encL w, encR w)) ⁻¹' (TL ×ˢ TR)) := by
    intro w hw
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    rw [hL w hw, hR w hw]
    rfl
  have hmL : Measurable encL := fun _ _ => measurableSet_listStep _
  have hmR : Measurable encR := fun _ _ => measurableSet_listStep _
  have hmP : Measurable (fun w => (encL w, encR w)) := fun _ _ => measurableSet_listStep _
  have hcount : ∀ S : Set (List Step), MeasurableSet S := fun S => measurableSet_listStep S
  have : MeasurableSingletonClass (List Step) := ⟨fun x => measurableSet_listStep _⟩
  have hcountP : ∀ S : Set (List Step × List Step), MeasurableSet S := fun S =>
    S.to_countable.measurableSet
  have e1 : ∀ a b : List Step, (fun w => (encL w, encR w)) ⁻¹' ({a} ×ˢ {b}) =
      {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} := by
    intro a b; ext w; simp [hencL, hencR]
  have hprod : ν.map (fun w => (encL w, encR w)) = (ν.map encL).prod (ν.map encR) := by
    refine Measure.ext_of_singleton fun p => ?_
    obtain ⟨a, b⟩ := p
    have hs : ({(a, b)} : Set (List Step × List Step)) = ({a} : Set (List Step)) ×ˢ {b} := by
      ext ⟨x, y⟩; simp
    rw [hs, Measure.prod_prod, Measure.map_apply hmP (hcountP _), Measure.map_apply hmL (hcount _),
      Measure.map_apply hmR (hcount _), e1]
    exact CI ℓ r d a b
  rw [cond_congr_isA ℓ r hDG hLR, cond_congr_isA ℓ r hDG hL, cond_congr_isA ℓ r hDG hR]
  rw [← Measure.map_apply hmP (hcountP _), hprod, Measure.prod_prod,
    Measure.map_apply hmL (hcount _), Measure.map_apply hmR (hcount _)]

/-- **`StageCondIndep` from the conditional independence of Lemma 2.19**, with `hord` discharged by
`halves_rightGeodesicMap`. -/
theorem stageCondIndep_of_CI (CI : Lemma219CI) : StageCondIndep :=
  stageCondIndep_of_atoms CI fun _ _ _ hw => halves_rightGeodesicMap hw

/-- **Theorem 1.7 (1)**: the frozen `thm_1_7_1` statement, conditional on `Lemma219CI`. -/
theorem thm_1_7_1_of_CI (CI : Lemma219CI) (X : (ℕ → Step) → ℤ → ℤ)
    (hX : Measurable X) (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => X ω k - X ω (k - 1)) walkLaw :=
  thm_1_7_1_of_stageCondIndep (stageCondIndep_of_CI CI) X hX hB

end DirectedUST.Internal

end

end
