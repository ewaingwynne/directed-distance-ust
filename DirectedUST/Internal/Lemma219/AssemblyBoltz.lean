/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Lemma219.AssemblyRect
public import DirectedUST.Internal.Section4.CondExpAlg
public import DirectedUST.Internal.Lemma219.CutClasses2d
public import DirectedUST.Internal.Lemma219.PhiInj
public import DirectedUST.Internal.Lemma219.CutOrient

/-!
# The measure-theoretic assembly of Lemma 2.19 (packet LG19, steps 2-3)

* `cond_boltz_eq`: conditioning the Boltzmann law is the ratio of Boltzmann masses.
* `condIndep_trivial`: the case `s = 0` (the left cut map is the point, so its encoding walk is a
  constant on the conditioning event).
* `condIndep_of_rectangle_of_surj`: the case `s ≥ 1`, with the surjectivity of `Φ` (the gluing,
  packet LG18) as an explicit hypothesis; `condIndep_of_rectangle` is the unconditional form.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin
open scoped ENNReal

namespace DirectedUST.Internal

/-- conditioning the Boltzmann law is the ratio of Boltzmann masses -/
theorem cond_boltz_eq (ℓ r : ℕ) (D X : Set (List Step)) :
    (boltzmannLaw ℓ r)[|D] X = (boltzMass ℓ r D)⁻¹ * boltzMass ℓ r (D ∩ X) := by
  obtain ⟨hC0, hCt⟩ := boltzC_pos_lt ℓ r
  have hc0 : boltzC ℓ r ≠ 0 := hC0.ne'
  have hct : boltzC ℓ r ≠ ⊤ := hCt.ne
  rw [cond_apply (measurableSet_listStep D), boltzmannLaw_apply, boltzmannLaw_apply,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hct)) (Or.inl (ENNReal.inv_ne_top.2 hc0)),
    inv_inv]
  calc boltzC ℓ r * (boltzMass ℓ r D)⁻¹ * ((boltzC ℓ r)⁻¹ * boltzMass ℓ r (D ∩ X))
      = (boltzC ℓ r * (boltzC ℓ r)⁻¹) * ((boltzMass ℓ r D)⁻¹ * boltzMass ℓ r (D ∩ X)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hc0 hct, one_mul]

/-- the Boltzmann law is a sub-probability measure on every set -/
theorem boltzMass_ne_top (ℓ r : ℕ) (X : Set (List Step)) : boltzMass ℓ r X ≠ ⊤ :=
  ne_top_of_le_ne_top (boltzC_pos_lt ℓ r).2.ne (boltzMass_le_boltzC ℓ r X)

/-- the case `s = 0`: the left map is the point and the right map is `m` -/
theorem condIndep_trivial (ℓ r : ℕ) :
    (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some 0}]
          {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some 0}]
            {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some 0}]
            {w | (rightGeodesicMap w).encodingWalk = b}) := by
  intro a b
  set D : Set (List Step) := {w | (leftmostGeodesic w).map List.length = some 0} with hD
  have hnil : ∀ w ∈ D, leftGeodesicMap w = leftGeodesicMap [] := by
    intro w hw
    have hP : leftmostGeodesic w = some [] := by
      have h : (leftmostGeodesic w).map List.length = some 0 := hw
      cases hh : leftmostGeodesic w with
      | none => rw [hh] at h; simp at h
      | some P =>
        rw [hh] at h
        have : P.length = 0 := Option.some.inj h
        rw [List.length_eq_zero_iff.1 this]
    rw [(cutMaps_of_nil w hP).1, (cutMaps_of_nil [] leftmostGeodesic_nil_eq).1]
  rw [cond_boltz_eq, cond_boltz_eq, cond_boltz_eq]
  set c₀ := (leftGeodesicMap []).encodingWalk
  by_cases ha : a = c₀
  · have e1 : D ∩ {w | (leftGeodesicMap w).encodingWalk = a ∧
        (rightGeodesicMap w).encodingWalk = b} =
        D ∩ {w | (rightGeodesicMap w).encodingWalk = b} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [hnil w h1, ha], h3⟩
    have e2 : D ∩ {w | (leftGeodesicMap w).encodingWalk = a} = D := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [hnil w h, ha]⟩⟩
    rw [e1, e2]
    by_cases h0 : boltzMass ℓ r D = 0
    · have : boltzMass ℓ r (D ∩ {w | (rightGeodesicMap w).encodingWalk = b}) = 0 :=
        le_antisymm (h0 ▸ boltzMass_mono ℓ r Set.inter_subset_left) bot_le
      simp [this]
    · rw [ENNReal.inv_mul_cancel h0 (boltzMass_ne_top ℓ r D), one_mul]
  · have e1 : D ∩ {w | (leftGeodesicMap w).encodingWalk = a ∧
        (rightGeodesicMap w).encodingWalk = b} = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩
      exact ha (by rw [← h2, hnil w h1])
    have e2 : D ∩ {w | (leftGeodesicMap w).encodingWalk = a} = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      exact ha (by rw [← h2, hnil w h1])
    rw [e1, e2]
    simp [boltzMass]

/-- the weight identity `4^{-|w|} = 4^s 4^{-|a|} 4^{-|b|}` from `|w| + s = |a| + |b|` -/
theorem weight_split (n s p q : ℕ) (h : n + s = p + q) :
    (4⁻¹ : ℝ≥0∞) ^ n = (4 : ℝ≥0∞) ^ s * (4⁻¹ : ℝ≥0∞) ^ p * (4⁻¹ : ℝ≥0∞) ^ q := by
  have h4 : (4 : ℝ≥0∞) ^ s * (4⁻¹ : ℝ≥0∞) ^ s = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc (4⁻¹ : ℝ≥0∞) ^ n = ((4 : ℝ≥0∞) ^ s * (4⁻¹ : ℝ≥0∞) ^ s) * (4⁻¹ : ℝ≥0∞) ^ n := by
        rw [h4, one_mul]
    _ = (4 : ℝ≥0∞) ^ s * ((4⁻¹ : ℝ≥0∞) ^ (n + s)) := by rw [pow_add]; ring
    _ = _ := by rw [h, pow_add]; ring

/-- the case `s ≥ 1`, with the surjectivity of `Φ` as an explicit hypothesis (conditional helper;
`condIndep_of_rectangle` is the unconditional form once `phi_surjective` lands) -/
theorem condIndep_of_rectangle_of_surj (ℓ r s : ℕ) (hs : 1 ≤ s)
    (hsurj : ∀ a b : List Step, IsLeftClass ℓ s a → IsRightClass s r b →
      ∃ w, IsA ℓ r w ∧ GeoLen s w ∧ (leftGeodesicMap w).encodingWalk = a ∧
        (rightGeodesicMap w).encodingWalk = b) :
    (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
          {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (rightGeodesicMap w).encodingWalk = b}) := by
  intro a b
  set D : Set (List Step) := {w | (leftmostGeodesic w).map List.length = some s} with hD
  set F₁ : List Step → List Step := fun w => (leftGeodesicMap w).encodingWalk with hF₁
  set F₂ : List Step → List Step := fun w => (rightGeodesicMap w).encodingWalk with hF₂
  set W : Set (List Step) := {w | IsA ℓ r w ∧ GeoLen s w} with hW
  have hinj : ∀ w ∈ W, ∀ w' ∈ W, F₁ w = F₁ w' → F₂ w = F₂ w' → w = w' :=
    fun w hw w' hw' h1 h2 => phi_injective ℓ r s hw.1 hw'.1 hw.2 hw'.2 h1 h2
  have hmem : ∀ w ∈ W, F₁ w ∈ {a | IsLeftClass ℓ s a} ∧ F₂ w ∈ {b | IsRightClass s r b} :=
    fun w hw => cut_mem_classes ℓ r s w hw.1 hw.2 hs
  have hsurj' : ∀ a ∈ {a | IsLeftClass ℓ s a}, ∀ b ∈ {b | IsRightClass s r b},
      ∃ w ∈ W, F₁ w = a ∧ F₂ w = b := by
    intro a ha b hb
    obtain ⟨w, h1, h2, h3, h4⟩ := hsurj a b ha hb
    exact ⟨w, ⟨h1, h2⟩, h3, h4⟩
  have hν : ∀ w ∈ W, boltzWeight ℓ r w =
      (4 : ℝ≥0∞) ^ s * (4⁻¹ : ℝ≥0∞) ^ (F₁ w).length * (4⁻¹ : ℝ≥0∞) ^ (F₂ w).length := by
    intro w hw
    unfold boltzWeight
    simp only [hw.1, ↓reduceIte]
    exact weight_split _ _ _ _ (cut_size_add ℓ r s w hw.1 hw.2)
  -- the mass of `D ∩ F⁻¹ S` is the rectangle mass
  have hmass : ∀ S : Set (List Step × List Step),
      boltzMass ℓ r (D ∩ {w | (F₁ w, F₂ w) ∈ S}) =
        rectMass (boltzWeight ℓ r) W F₁ F₂ S := by
    intro S
    unfold boltzMass rectMass
    refine tsum_congr fun w => ?_
    by_cases hA : IsA ℓ r w
    · by_cases hw : w ∈ D ∩ {w | (F₁ w, F₂ w) ∈ S}
      · have hw' : w ∈ W ∩ {w | (F₁ w, F₂ w) ∈ S} := ⟨⟨hA, hw.1⟩, hw.2⟩
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
      · have hw' : w ∉ W ∩ {w | (F₁ w, F₂ w) ∈ S} := fun h => hw ⟨h.1.2, h.2⟩
        rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
    · have h0 : boltzWeight ℓ r w = 0 := by unfold boltzWeight; simp [hA]
      simp [Set.indicator, h0]
  have eD : D = D ∩ {w | (F₁ w, F₂ w) ∈ (Set.univ : Set (List Step × List Step))} := by
    ext w; simp
  have e1 : D ∩ {w | (leftGeodesicMap w).encodingWalk = a ∧
      (rightGeodesicMap w).encodingWalk = b} =
      D ∩ {w | (F₁ w, F₂ w) ∈ ({(a, b)} : Set (List Step × List Step))} := by
    ext w; simp [hF₁, hF₂, Prod.ext_iff]
  have e2 : D ∩ {w | (leftGeodesicMap w).encodingWalk = a} =
      D ∩ {w | (F₁ w, F₂ w) ∈ ({a} ×ˢ Set.univ : Set (List Step × List Step))} := by
    ext w; simp [hF₁]
  have e3 : D ∩ {w | (rightGeodesicMap w).encodingWalk = b} =
      D ∩ {w | (F₁ w, F₂ w) ∈ (Set.univ ×ˢ {b} : Set (List Step × List Step))} := by
    ext w; simp [hF₂]
  have hT : rectMass (boltzWeight ℓ r) W F₁ F₂ Set.univ ≠ ⊤ := by
    rw [← hmass]
    exact boltzMass_ne_top ℓ r _
  rw [cond_boltz_eq, cond_boltz_eq, cond_boltz_eq, e1, e2, e3, hmass, hmass, hmass]
  rw [eD, hmass]
  exact rect_cond_factor (f := fun x : List Step => (4⁻¹ : ℝ≥0∞) ^ x.length)
    (g := fun x : List Step => (4⁻¹ : ℝ≥0∞) ^ x.length) hinj hmem hsurj' hν hT a b

end DirectedUST.Internal

end

end
