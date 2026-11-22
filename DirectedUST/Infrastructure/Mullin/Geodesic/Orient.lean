module

public import DirectedUST.Infrastructure.Mullin.Geodesic.Transfer
public import DirectedUST.Infrastructure.Mullin.Geodesic.Classes
public import DirectedUST.Infrastructure.Mullin.Orientation.Characterize

/-!
# Orientation of a restriction (packet LG3)

`restrict_orient_left`, `restrict_orient_right`: the orientation of an intrinsic restriction `m'`
of `m` is the restriction of the orientation of `m` (left form), resp. the same with the darts of
the geodesic `P = ba(m')` singly oriented along `P` (right form).  Proved by Lemma 2.12
(`orient_unique`) on `m'`, the clockwise condition (4) coming from `isCW_transfer` and
`no_cw_cycle` on `m`.

Both statements carry a hypothesis `hbaS` relative to the design (Appendix A of the Lemma 2.19
design): no dart of `S` lies on an edge of `ba(m)` unless that edge is the edge of a dart of `P`
(resp. `ba(m') = ba(m)` in the left form).  Without it the statements are false (a tree edge of
`ba(m)` kept in `S` but outside `P` is oriented one way in `m` and is two-way in `m'`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D]

/-- (O-L) the orientation of the left restriction is the restriction of the orientation. -/
theorem restrict_orient_left {m m' : MData D} (h : m.IsMullin) (h' : m'.IsMullin)
    {S : List D} {c1 c2 : D} {v : ℕ} (hm' : m' = restrict m S m.tree c1 c2 v) (hS : S ⊆ m.dom)
    (hba : m'.baSeg = m.baSeg)
    (hext : ∀ C : List D, (∀ x ∈ C, x ∈ S) → FReach h C {fc h m.c1} (fc h c1)) :
    ∀ d ∈ S, d ∈ m'.orient ↔ d ∈ m.orient := by
  have hO := orient_isOrientationL212 h
  subst hm'
  have hα : ∀ x ∈ S, m.alp x ∈ S := fun x hx => h'.alp_mem hx
  have hE : IsOrientationL212 h' (fun d => d ∈ S ∧ d ∈ m.orient) := by
    refine ⟨fun x hx => ⟨hx.1, (hO.subset x hx.2).2⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx ht hb hab
      exact ⟨hx, hO.tree_off_ba x (hS hx) ht (by rwa [hba] at hb) (by rwa [hba] at hab)⟩
    · intro x hx
      have hxS : x ∈ S := h'.baSeg_subset_dom hx
      rw [hba] at hx
      exact ⟨⟨hxS, (hO.ba_single x hx).1⟩, fun hn => (hO.ba_single x hx).2 hn.2⟩
    · intro x hx ht hab
      have hax := hα x hx
      have := hO.nontree_single x (hS hx) ht hab
      constructor
      · intro hh hh'
        exact (this.1 hh.2) hh'.2
      · intro hh
        refine ⟨hx, ?_⟩
        by_contra hn
        exact hh ⟨hax, by_contra fun h2 => hn (this.2 h2)⟩
    · intro C hC hCE hcw
      have hCS : ∀ x ∈ C, x ∈ S := fun x hx => (hC.mem_dom x hx).1
      obtain ⟨hc, hcw'⟩ := isCW_transfer h h' rfl hS hC (hext C hCS) hcw
      exact no_cw_cycle h hc (fun x hx => (hCE x hx).2) hcw'
  intro d hd
  rw [← orient_unique h' hE d]
  exact ⟨fun hh => hh.2, fun hh => ⟨hd, hh⟩⟩

/-- (O-R) the orientation of the right restriction: the restriction of the orientation, with the
edges of `P = ba(m')` singly oriented along `P`.  `hbaS`: a dart of `S` on an edge of `ba(m)` is on
an edge of `P`. -/
theorem restrict_orient_right {m m' : MData D} (h : m.IsMullin) (h' : m'.IsMullin)
    {S : List D} {c1 c2 : D} {v : ℕ} {P : List D} (hP : IsPath12 m P)
    (hm' : m' = restrict m S (fun y => m.tree y || P.contains y || P.contains (m.alp y)) c1 c2 v)
    (hS : S ⊆ m.dom) (hba : m'.baSeg = P)
    (hbaS : ∀ x ∈ S, (x ∈ m.baSeg ∨ m.alp x ∈ m.baSeg) → x ∈ P ∨ m.alp x ∈ P)
    (hext : ∀ C : List D, (∀ x ∈ C, x ∈ S) → FReach h C {fc h m.c1} (fc h c1)) :
    ∀ d ∈ S, d ∈ m'.orient ↔ (if d ∈ P ∨ m.alp d ∈ P then d ∈ P else d ∈ m.orient) := by
  have hO := orient_isOrientationL212 h
  have hPo : ∀ x ∈ P, x ∈ m.orient := hP.1.1
  have hal : ∀ x, m'.alp x = m.alp x := fun x => by subst hm'; rfl
  have hdom : m'.dom = S := by subst hm'; rfl
  have htr : ∀ x, m'.tree x = (m.tree x || P.contains x || P.contains (m.alp x)) := fun x => by
    subst hm'; rfl
  have hα : ∀ x ∈ S, m.alp x ∈ S := fun x hx => by
    have := h'.alp_mem (show x ∈ m'.dom by rw [hdom]; exact hx)
    rwa [hal, hdom] at this
  have hPS : ∀ x ∈ P, x ∈ S := fun x hx => by
    have := h'.baSeg_subset_dom (show x ∈ m'.baSeg by rw [hba]; exact hx)
    rwa [hdom] at this
  have hPalp : ∀ x ∈ P, m.alp x ∉ P := fun x hx hax => by
    have := alp_baSeg_ne_baSeg h' (b := x) (b' := m.alp x) (by rw [hba]; exact hx)
      (by rw [hba]; exact hax)
    exact this (hal x)
  have hE : IsOrientationL212 h'
      (fun d => d ∈ S ∧ (if d ∈ P ∨ m.alp d ∈ P then d ∈ P else d ∈ m.orient)) := by
    refine ⟨fun x hx => ⟨by rw [hdom]; exact hx.1, ?_⟩, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hxS, hx2⟩ := hx
      rw [hal]
      by_cases hc : x ∈ P ∨ m.alp x ∈ P
      · simp only [hc, ↓reduceIte] at hx2
        exact (hO.subset x (hPo x hx2)).2
      · simp only [hc, ↓reduceIte] at hx2
        exact (hO.subset x hx2).2
    · intro x hx ht hb hab
      rw [hdom] at hx
      rw [hba] at hb hab
      rw [hal] at hab
      rw [htr] at ht
      have hnt : m.tree x = true := by simpa [hb, hab] using ht
      have hnb : x ∉ m.baSeg ∧ m.alp x ∉ m.baSeg := by
        constructor <;> intro hh <;> rcases hbaS x hx (by tauto) with hh' | hh' <;> contradiction
      refine ⟨hx, ?_⟩
      simp only [show ¬ (x ∈ P ∨ m.alp x ∈ P) by tauto, ↓reduceIte]
      exact hO.tree_off_ba x (hS hx) hnt hnb.1 hnb.2
    · intro x hx
      have hxP : x ∈ P := by rwa [hba] at hx
      have hxa : x ∈ P ∨ m.alp x ∈ P := Or.inl hxP
      refine ⟨⟨hPS x hxP, ?_⟩, fun hn => ?_⟩
      · simp only [hxa, ↓reduceIte]; exact hxP
      · obtain ⟨-, hn2⟩ := hn
        rw [hal] at hn2
        have hxx : m.alp (m.alp x) ∈ P := by rw [h.alp_alp (hS (hPS x hxP))]; exact hxP
        simp only [show m.alp x ∈ P ∨ m.alp (m.alp x) ∈ P from Or.inr hxx, ↓reduceIte] at hn2
        exact hPalp x hxP hn2
    · intro x hx ht hab
      rw [hdom] at hx
      rw [htr] at ht
      rw [hal] at hab
      have hnt : m.tree x = false ∧ x ∉ P ∧ m.alp x ∉ P := by
        simpa [Bool.or_eq_false_iff, not_or, and_assoc] using ht
      have hdd := h.alp_alp (hS hx)
      have hax := hα x hx
      have e1 : ¬ (x ∈ P ∨ m.alp x ∈ P) := by tauto
      have e2 : ¬ (m.alp x ∈ P ∨ m.alp (m.alp x) ∈ P) := by rw [hdd]; tauto
      have := hO.nontree_single x (hS hx) hnt.1 hab
      simp only [hal, e1, e2, ↓reduceIte]
      constructor
      · intro hh hh'
        exact (this.1 hh.2) hh'.2
      · intro hh
        refine ⟨hx, ?_⟩
        by_contra hn
        exact hh ⟨hax, by_contra fun h2 => hn (this.2 h2)⟩
    · intro C hC hCE hcw
      have hCS : ∀ x ∈ C, x ∈ S := fun x hx => by
        have := (hC.mem_dom x hx).1
        rwa [hdom] at this
      obtain ⟨hc, hcw'⟩ := isCW_transfer h h' hm' hS hC (hext C hCS) hcw
      refine no_cw_cycle h hc (fun x hx => ?_) hcw'
      obtain ⟨-, hx2⟩ := hCE x hx
      by_cases hcc : x ∈ P ∨ m.alp x ∈ P
      · simp only [hcc, ↓reduceIte] at hx2; exact hPo x hx2
      · simp only [hcc, ↓reduceIte] at hx2; exact hx2
  intro d hd
  rw [← orient_unique h' hE d]
  exact ⟨fun hh => hh.2, fun hh => ⟨hd, hh⟩⟩

end DirectedUST.Mullin
