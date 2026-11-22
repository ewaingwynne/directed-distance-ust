/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The generic rectangle lemma (packet LG19, step 1)

If `ν` is a weight on a type `α`, `W ⊆ α`, and `F = (F₁, F₂)` is injective on `W` with image the
rectangle `A ×ˢ B` and `ν w = κ * f (F₁ w) * g (F₂ w)` on `W`, then the `ν`-masses of the events
`{F₁ = a ∧ F₂ = b}`, `{F₁ = a}`, `{F₂ = b}` inside `W` satisfy the product identity
`m(a,b) * m(W) = m(a) * m(b)` (a pure identity in the commutative semiring `ℝ≥0∞`; no
cancellation, so no `0 · ∞` issue).  `rect_cond_factor` turns it into the factorization of the
conditional ratios when the mass of `W` is finite.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace DirectedUST.Internal

section Rect

variable {α β₁ β₂ : Type*} (ν : α → ℝ≥0∞) (W : Set α) (F₁ : α → β₁) (F₂ : α → β₂)
  (A : Set β₁) (B : Set β₂) (κ : ℝ≥0∞) (f : β₁ → ℝ≥0∞) (g : β₂ → ℝ≥0∞)

/-- mass of `W ∩ F⁻¹ S` -/
def rectMass (S : Set (β₁ × β₂)) : ℝ≥0∞ :=
  ∑' w, (W ∩ {w | (F₁ w, F₂ w) ∈ S}).indicator ν w

variable {ν W F₁ F₂ A B κ f g}

theorem tsum_pair' (G : β₁ × β₂ → ℝ≥0∞) : ∑' x, G x = ∑' a, ∑' b, G (a, b) :=
  tsum_prod (f := fun a b => G (a, b))

theorem rectMass_eq
    (hinj : ∀ w ∈ W, ∀ w' ∈ W, F₁ w = F₁ w' → F₂ w = F₂ w' → w = w')
    (hmem : ∀ w ∈ W, F₁ w ∈ A ∧ F₂ w ∈ B)
    (hsurj : ∀ a ∈ A, ∀ b ∈ B, ∃ w ∈ W, F₁ w = a ∧ F₂ w = b)
    (hν : ∀ w ∈ W, ν w = κ * f (F₁ w) * g (F₂ w)) (S : Set (β₁ × β₂)) :
    rectMass ν W F₁ F₂ S =
      ∑' x : β₁ × β₂, (S ∩ A ×ˢ B).indicator (fun x => κ * f x.1 * g x.2) x := by
  unfold rectMass
  set j : W → β₁ × β₂ := fun w => (F₁ w.1, F₂ w.1) with hj
  have hjinj : Function.Injective j := by
    intro w w' h
    have h1 : F₁ w.1 = F₁ w'.1 := congrArg Prod.fst h
    have h2 : F₂ w.1 = F₂ w'.1 := congrArg Prod.snd h
    exact Subtype.ext (hinj _ w.2 _ w'.2 h1 h2)
  set G : β₁ × β₂ → ℝ≥0∞ := (S ∩ A ×ˢ B).indicator (fun x => κ * f x.1 * g x.2) with hG
  have hsupp : Function.support G ⊆ Set.range j := by
    intro x hx
    have hx' : x ∈ S ∩ A ×ˢ B := by
      by_contra h
      exact hx (by simp [hG, h])
    obtain ⟨w, hw, h1, h2⟩ := hsurj x.1 hx'.2.1 x.2 hx'.2.2
    exact ⟨⟨w, hw⟩, Prod.ext h1 h2⟩
  rw [← hjinj.tsum_eq hsupp]
  have : ∀ w : α, (W ∩ {w | (F₁ w, F₂ w) ∈ S}).indicator ν w
      = W.indicator (fun w => G (F₁ w, F₂ w)) w := by
    intro w
    by_cases hw : w ∈ W
    · have hm := hmem w hw
      by_cases hS : (F₁ w, F₂ w) ∈ S
      · simp [Set.indicator, hw, hS, hG, hm, hν w hw]
      · simp [Set.indicator, hw, hS, hG]
    · simp [Set.indicator, hw]
  simp_rw [this]
  rw [← tsum_subtype W (fun w => G (F₁ w, F₂ w))]

theorem rectMass_mono (S : Set (β₁ × β₂)) :
    rectMass ν W F₁ F₂ S ≤ rectMass ν W F₁ F₂ Set.univ := by
  refine tsum_le_tsum fun w => ?_
  refine Set.indicator_le_indicator_of_subset ?_ (fun _ => bot_le) w
  intro w hw
  exact ⟨hw.1, by simp⟩

theorem rect_identity
    (hinj : ∀ w ∈ W, ∀ w' ∈ W, F₁ w = F₁ w' → F₂ w = F₂ w' → w = w')
    (hmem : ∀ w ∈ W, F₁ w ∈ A ∧ F₂ w ∈ B)
    (hsurj : ∀ a ∈ A, ∀ b ∈ B, ∃ w ∈ W, F₁ w = a ∧ F₂ w = b)
    (hν : ∀ w ∈ W, ν w = κ * f (F₁ w) * g (F₂ w)) (a : β₁) (b : β₂) :
    rectMass ν W F₁ F₂ {(a, b)} * rectMass ν W F₁ F₂ Set.univ =
      rectMass ν W F₁ F₂ ({a} ×ˢ Set.univ) * rectMass ν W F₁ F₂ (Set.univ ×ˢ {b}) := by
  classical
  rw [rectMass_eq hinj hmem hsurj hν, rectMass_eq hinj hmem hsurj hν,
    rectMass_eq hinj hmem hsurj hν, rectMass_eq hinj hmem hsurj hν]
  set Sα := ∑' x, A.indicator f x with hSα
  set Sβ := ∑' x, B.indicator g x with hSβ
  have hT : ∑' x : β₁ × β₂, (Set.univ ∩ A ×ˢ B).indicator (fun x => κ * f x.1 * g x.2) x
      = κ * (Sα * Sβ) := by
    rw [tsum_pair']
    have : ∀ x y, (Set.univ ∩ A ×ˢ B).indicator (fun x : β₁ × β₂ => κ * f x.1 * g x.2) (x, y)
        = κ * (A.indicator f x * B.indicator g y) := by
      intro x y
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [Set.indicator, hx, hy, mul_assoc]
    simp_rw [this]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rfl
  have hp : ∑' x : β₁ × β₂, ({(a, b)} ∩ A ×ˢ B).indicator (fun x => κ * f x.1 * g x.2) x
      = A.indicator f a * B.indicator g b * κ := by
    rw [tsum_eq_single (a, b)]
    · by_cases hx : a ∈ A <;> by_cases hy : b ∈ B <;> simp [Set.indicator, hx, hy]; ring
    · intro x hx
      simp [Set.indicator, hx]
  have hp1 : ∑' x : β₁ × β₂, (({a} ×ˢ Set.univ) ∩ A ×ˢ B).indicator
      (fun x => κ * f x.1 * g x.2) x = A.indicator f a * Sβ * κ := by
    rw [tsum_pair', tsum_eq_single a]
    · have : ∀ y, (({a} ×ˢ Set.univ) ∩ A ×ˢ B).indicator
          (fun x : β₁ × β₂ => κ * f x.1 * g x.2) (a, y)
          = A.indicator f a * κ * B.indicator g y := by
        intro y
        by_cases hx : a ∈ A <;> by_cases hy : y ∈ B <;> simp [Set.indicator, hx, hy]; ring
      simp_rw [this]
      rw [ENNReal.tsum_mul_left]; ring
    · intro x hx
      simp [Set.indicator, hx]
  have hp2 : ∑' x : β₁ × β₂, ((Set.univ ×ˢ {b}) ∩ A ×ˢ B).indicator
      (fun x => κ * f x.1 * g x.2) x = Sα * B.indicator g b * κ := by
    rw [tsum_pair']
    have : ∀ x, ∑' y, ((Set.univ ×ˢ {b}) ∩ A ×ˢ B).indicator
        (fun x : β₁ × β₂ => κ * f x.1 * g x.2) (x, y) = A.indicator f x * B.indicator g b * κ := by
      intro x
      rw [tsum_eq_single b]
      · by_cases hx : x ∈ A <;> by_cases hy : b ∈ B <;> simp [Set.indicator, hx, hy]; ring
      · intro y hy
        simp [Set.indicator, hy]
    simp_rw [this]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
  rw [hT, hp, hp1, hp2]
  ring

/-- the conditional ratios factorize (the mass of `W` is finite). -/
theorem rect_cond_factor
    (hinj : ∀ w ∈ W, ∀ w' ∈ W, F₁ w = F₁ w' → F₂ w = F₂ w' → w = w')
    (hmem : ∀ w ∈ W, F₁ w ∈ A ∧ F₂ w ∈ B)
    (hsurj : ∀ a ∈ A, ∀ b ∈ B, ∃ w ∈ W, F₁ w = a ∧ F₂ w = b)
    (hν : ∀ w ∈ W, ν w = κ * f (F₁ w) * g (F₂ w))
    (hT : rectMass ν W F₁ F₂ Set.univ ≠ ⊤) (a : β₁) (b : β₂) :
    (rectMass ν W F₁ F₂ Set.univ)⁻¹ * rectMass ν W F₁ F₂ {(a, b)} =
      ((rectMass ν W F₁ F₂ Set.univ)⁻¹ * rectMass ν W F₁ F₂ ({a} ×ˢ Set.univ)) *
        ((rectMass ν W F₁ F₂ Set.univ)⁻¹ * rectMass ν W F₁ F₂ (Set.univ ×ˢ {b})) := by
  have key := rect_identity hinj hmem hsurj hν a b
  set T := rectMass ν W F₁ F₂ Set.univ
  set p := rectMass ν W F₁ F₂ {(a, b)}
  by_cases h0 : T = 0
  · have hz : ∀ S, rectMass ν W F₁ F₂ S = 0 := fun S => by
      refine le_antisymm ?_ bot_le
      rw [← h0]
      exact rectMass_mono S
    have hp0 : p = 0 := hz _
    rw [hp0, hz ({a} ×ˢ Set.univ), hz (Set.univ ×ˢ {b})]
    simp
  · have hTT : T * T⁻¹ = 1 := ENNReal.mul_inv_cancel h0 hT
    calc T⁻¹ * p = T⁻¹ * (p * (T * T⁻¹)) := by rw [hTT, mul_one]
      _ = T⁻¹ * ((p * T) * T⁻¹) := by ring
      _ = _ := by rw [key]; ring

end Rect

end DirectedUST.Internal

end

end
