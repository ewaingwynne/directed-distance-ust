module

public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueMullin
public import DirectedUST.Internal.Lemma219.CutClasses2d

/-!
# Boundary counts and size of the glued map (packet LG11)

`glue_encodingWalk` (Lemma 2.19, `#gluing`): for `a ∈ M^L_{ℓ,s}`, `b ∈ M^R_{s,r}` the encoding walk of
`glue mL mR` is in `A_{ℓ,r}` and `|g| + s = |a| + |b|`.

* `GM.marks_of_isA`: for `w ∈ A_{ℓ,r}` the intrinsic data of `w` has `v̄` at the end of `ba` (index
  `ℓ`), `|ba| = ℓ`, and size `|w|`.
* `GM.size_add_ba`: `size + |ba| = (number of non-fixed darts) + (number of half edges)` for any
  intrinsic Mullin datum.
* `GM.glue_half_iff`, `GM.glue_halves_length`: the half edges of the glue are those of `m^R`
  (they lie on `restSeg(m^R)`, away from `ba(m^R) = P`), `m^L` having none.
* `isA_encodingWalk` (boundary counts of any Mullin encoding walk, `vidx = |ba|`, `ebar = none`)
  then gives `IsA ℓ r`, and `glue_counts` (`E(g) + s = E(m^L) + E(m^R)`) gives the size.
-/

@[expose] public section

namespace DirectedUST.Mullin.GM

open DirectedUST DirectedUST.Internal

section Marks

theorem proper_toData {w : List Step} {m : MData MDart} (h : mullinMap w = .proper m) :
    w ≠ [] ∧ (MullinTriangulation.ofWalk w).toData = m := by
  have hne : w ≠ [] := by
    rintro rfl
    simp [mullinMap] at h
  refine ⟨hne, ?_⟩
  unfold mullinMap at h
  have : w.isEmpty = false := by simpa using hne
  simp only [this] at h
  exact MMap.proper.inj h

/-- the marks of a map of `A_{ℓ,r}`: `v̄` is the end of `ba`, which has length `ℓ` -/
theorem marks_of_isA {ℓ r : ℕ} {w : List Step} (hw : IsA ℓ r w) {m : MData MDart}
    (h : mullinMap w = .proper m) :
    m.vidx = ℓ ∧ m.baSeg.length = ℓ ∧ m.size = w.length := by
  obtain ⟨hne, rfl⟩ := proper_toData h
  refine ⟨?_, (stageBoundary_left_of_isA hw).1, ofWalk_size w hne⟩
  have h1 := ofWalk_vidx w
  have h2 := (walkMin_of_isA hw).1
  have h3 : (((MullinTriangulation.ofWalk w).toData.vidx : ℕ) : ℤ) = (ℓ : ℤ) := by
    rw [h1, h2]; simp
  exact_mod_cast h3

end Marks

section Count

variable {D : Type} [DecidableEq D] {m : MData D}

/-- `size + |ba| = (number of non-fixed darts) + (number of half edges)` -/
theorem size_add_ba (h : m.IsMullin) :
    m.size + m.baSeg.length = nfcOf m + (m.dom.filter fun d => m.alp d = d).length := by
  have h1 := h.length_dom_eq
  have h2 := h.size_eq
  have h3 : m.baSeg.length ≤ m.dom.length := by
    obtain ⟨L, hL, hLN, -⟩ := ba_spec h
    omega
  unfold nfcOf
  omega

end Count

section Halves

variable {mL : MData MDart} {mR : MData MDart}

theorem glue_alp_inr (d : MDart) : (glue mL mR).alp (Sum.inr d) = embR mL mR (mR.alp d) := rfl
theorem glue_alp_inl (x : MDart) : (glue mL mR).alp (Sum.inl x) = Sum.inl (mL.alp x) := rfl

/-- on `restSeg(m^R)` the half edges of the glue are those of `m^R` -/
theorem glue_half_iff (G : GlueGood mL mR) (hno : ∀ x ∈ mL.dom, mL.alp x ≠ x) {d : MDart}
    (hd : d ∈ mR.restSeg) :
    (glue mL mR).alp (embR mL mR d) = embR mL mR d ↔ mR.alp d = d := by
  have hdd : d ∈ mR.dom := G.hR.closed.restSeg_subset G.hR.c2_mem hd
  have hnb : d ∉ mR.baSeg := fun hb => ba_rest_disj G.hR hb hd
  constructor
  · intro h
    rcases he : embR mL mR d with x | d'
    · rw [he] at h
      have hx : Sum.inl x ∈ (glue mL mR).dom := he ▸ embR_mem_dom G hdd
      obtain ⟨x', hx', hxx⟩ | ⟨d2, -, -, hh⟩ := mem_glue_dom.1 hx
      · have := Sum.inl.inj hxx
        subst this
        rw [glue_alp_inl] at h
        exact absurd (Sum.inl.inj h) (hno x hx')
      · exact absurd hh (by simp)
    · obtain ⟨rfl, -, -⟩ := embR_eq_inr G hdd he
      rw [he, glue_alp_inr] at h
      rw [← he] at h
      exact embR_inj G (G.hR.alp_mem hdd) hdd h
  · intro h
    have hr : embR mL mR d = Sum.inr d := embR_rest (by exact hnb) (by rw [h]; exact hnb)
    rw [hr, glue_alp_inr, h, hr]

theorem glue_halves_length (G : GlueGood mL mR) (hno : ∀ x ∈ mL.dom, mL.alp x ≠ x) :
    (glue mL mR).halves.length = mR.halves.length := by
  unfold MData.halves
  rw [glue_restSeg G, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro d hd
  simp only [Function.comp]
  exact decide_eq_decide.2 (glue_half_iff G hno hd)

end Halves

end DirectedUST.Mullin.GM

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Internal

/-- **(GL2) the glued map has the boundary counts `(ℓ, r)`** (Lemma 2.19, `#gluing`): its encoding
walk is in `A_{ℓ,r}` and has length `|a| + |b| - s` (stated as `|g| + s = |a| + |b|`). -/
theorem glue_encodingWalk {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a)
    (hb : IsRightClass s r b) {mL mR : MData MDart} (hL : mullinMap a = .proper mL)
    (hR : mullinMap b = .proper mR) :
    IsA ℓ r (glue mL mR).encodingWalk ∧
      (glue mL mR).encodingWalk.length + s = a.length + b.length := by
  have G := GlueGood.of_classes ha hb hL hR
  have hno := GM.noHalf_of_leftClass ha hL
  have hg : (glue mL mR).IsMullin := glue_isMullin ha hb hL hR
  obtain ⟨-, hA, -⟩ := ha
  obtain ⟨-, hB, m', hm', -, hbs⟩ := hb
  have e2 : mR = m' := MMap.proper.inj (hR.symm.trans hm')
  subst e2
  obtain ⟨hvL, hbaL, hsizeL⟩ := GM.marks_of_isA hA hL
  obtain ⟨hvR, hbaR, hsizeR⟩ := GM.marks_of_isA hB hR
  obtain ⟨hneb, hdb⟩ := GM.proper_toData hR
  have hhal : mR.halves.length = r := by
    rw [← hdb]; exact real_halves_length hB hneb
  have hbaG : (glue mL mR).baSeg.length = ℓ := by rw [GM.glue_baSeg G, List.length_map, hbaL]
  have hvG : (glue mL mR).vidx = (glue mL mR).baSeg.length := by
    rw [hbaG]; exact hvL
  have hAG := isA_encodingWalk hg hvG rfl
  have hhG : (glue mL mR).halves.length = r := (GM.glue_halves_length G hno).trans hhal
  rw [hbaG, hhG] at hAG
  refine ⟨hAG, ?_⟩
  -- sizes
  have hlen : (glue mL mR).encodingWalk.length = (glue mL mR).size := by
    rw [Recon.encodingWalk_length', IsMullin.contour_length hg]
  have hcount := GM.glue_counts G
  have e1 := GM.size_add_ba hg
  have e2 := GM.size_add_ba G.hL
  have e3 := GM.size_add_ba G.hR
  have hfixG : ((glue mL mR).dom.filter fun d => (glue mL mR).alp d = d).length =
      (mR.dom.filter fun d => mR.alp d = d).length := by
    rw [← halves_length_eq hg, ← halves_length_eq G.hR, GM.glue_halves_length G hno]
  have hfixL : (mL.dom.filter fun d => mL.alp d = d).length = 0 := by
    refine List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun d hd hh => ?_)
    exact hno d hd (of_decide_eq_true hh)
  rw [hbaG] at e1
  rw [hbaL] at e2
  rw [hbaR] at e3
  rw [hlen]
  omega

end DirectedUST.Mullin
