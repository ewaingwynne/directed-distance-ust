module

public import DirectedUST.Infrastructure.Mullin.Generic.ContourCycle
public import DirectedUST.Infrastructure.Mullin.Generic.TreeGraph

/-!
# Faces of an intrinsic Mullin datum (packet C2-C, part 1)

The faces are the `phi`-orbits.  A tree step of the contour stays in a face, a non-tree step crosses
the edge `{x, α x}`.  `faces_eq`: the number of faces is the number of non-tree edges plus one.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

/-- The number of non-tree full edges. -/
def nontreeEdges (m : MData D) : ℕ :=
  (m.dom.filter fun d => !m.tree d && m.alp d ≠ d).length / 2

/-! ### Transversals of the dart pairs of an `α`-closed set -/

/-- A set `P` of darts closed under `α` without fixed points has a transversal: a finset `A` of
representatives, one for each pair `{d, α d}`. -/
theorem exists_transversal (h : m.IsMullin) (P : D → Prop) [DecidablePred P]
    (hP : ∀ d ∈ m.dom, P d → P (m.alp d) ∧ m.alp d ≠ d) :
    ∃ A : Finset D, (∀ a ∈ A, a ∈ m.dom ∧ P a) ∧
      (∀ b ∈ m.dom, P b → ∃ a ∈ A, a = b ∨ a = m.alp b) ∧
      2 * A.card = (m.dom.filter fun d => decide (P d)).length := by
  classical
  let TD : Finset D := m.dom.toFinset.filter fun d => P d
  have hTD : (m.dom.filter fun d => decide (P d)).length = TD.card := by
    rw [← List.toFinset_card_of_nodup (h.nodup.filter _)]
    congr 1
    ext a
    simp [TD]
  let A : Finset D := TD.filter fun d => m.dom.idxOf d < m.dom.idxOf (m.alp d)
  let A' : Finset D := TD.filter fun d => ¬ m.dom.idxOf d < m.dom.idxOf (m.alp d)
  have hmemTD : ∀ a, a ∈ TD ↔ a ∈ m.dom ∧ P a := by intro a; simp [TD]
  have hne : ∀ a ∈ TD, m.dom.idxOf a ≠ m.dom.idxOf (m.alp a) := by
    intro a ha heq
    rw [hmemTD] at ha
    exact (hP a ha.1 ha.2).2 ((List.idxOf_inj ha.1).1 heq).symm
  have hcardsum : A.card + A'.card = TD.card := Finset.card_filter_add_card_filter_not _
  have hcardeq : A.card = A'.card := by
    apply Finset.card_bij (fun a _ => m.alp a)
    · intro a ha
      simp only [A, A', Finset.mem_filter, hmemTD] at ha ⊢
      obtain ⟨⟨hd, ht⟩, hlt⟩ := ha
      have hne' := hne a ((hmemTD a).2 ⟨hd, ht⟩)
      refine ⟨⟨h.alp_mem hd, (hP a hd ht).1⟩, ?_⟩
      rw [h.alp_alp hd]; omega
    · intro a ha b hb hab
      simp only [A, Finset.mem_filter, hmemTD] at ha hb
      rw [← h.alp_alp ha.1.1, hab, h.alp_alp hb.1.1]
    · intro b hb
      simp only [A, A', Finset.mem_filter, hmemTD] at hb ⊢
      obtain ⟨⟨hd, ht⟩, hlt⟩ := hb
      have hne' := hne b ((hmemTD b).2 ⟨hd, ht⟩)
      refine ⟨m.alp b, ⟨⟨h.alp_mem hd, (hP b hd ht).1⟩, ?_⟩, h.alp_alp hd⟩
      rw [h.alp_alp hd]; omega
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    simp only [A, Finset.mem_filter, hmemTD] at ha
    exact ha.1
  · intro b hb ht
    by_cases hlt : m.dom.idxOf b < m.dom.idxOf (m.alp b)
    · exact ⟨b, by simp [A, hmemTD, hb, ht, hlt], Or.inl rfl⟩
    · refine ⟨m.alp b, ?_, Or.inr rfl⟩
      have hne' := hne b ((hmemTD b).2 ⟨hb, ht⟩)
      simp only [A, Finset.mem_filter, hmemTD]
      refine ⟨⟨h.alp_mem hb, (hP b hb ht).1⟩, ?_⟩
      rw [h.alp_alp hb]; omega
  · rw [hTD]; omega

/-! ### The face count -/

theorem filter_alp_ne_split (h : m.IsMullin) :
    (m.dom.filter fun d => decide (m.alp d ≠ d)).length =
      (m.dom.filter fun d => m.tree d).length +
        (m.dom.filter fun d => !m.tree d && m.alp d ≠ d).length := by
  have h1 := List.length_eq_length_filter_add (l := m.dom.filter fun d => decide (m.alp d ≠ d))
    (fun d => m.tree d)
  rw [List.filter_filter, List.filter_filter] at h1
  rw [h1]
  congr 1
  · congr 1
    apply List.filter_congr
    intro x hx
    by_cases ht : m.tree x = true
    · have := (h.alp_ne_of_tree hx ht)
      simp [ht, this]
    · simp [ht]

theorem even_length_filter_tree (h : m.IsMullin) :
    Even (m.dom.filter fun d => m.tree d).length := by
  obtain ⟨A, -, -, hA⟩ := exists_transversal h (fun d => m.tree d = true)
    (fun d hd ht => ⟨h.tree_alp hd ht, h.alp_ne_of_tree hd ht⟩)
  exact ⟨A.card, by have := hA; simp at this; omega⟩

theorem even_length_filter_nontree (h : m.IsMullin) :
    Even (m.dom.filter fun d => !m.tree d && m.alp d ≠ d).length := by
  have := filter_alp_ne_split h
  have h2 := h.even_length_filter_alp_ne
  have h3 := even_length_filter_tree h
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  exact ⟨a - b, by omega⟩

theorem tree_not_nontree {d : D} (ht : m.tree d = true) : (!m.tree d && m.alp d ≠ d) = false := by
  simp [ht]

/-- planarity ⇒ the dual graph (faces; one edge per non-tree edge) is a tree. -/
theorem IsMullin.faces_eq (h : m.IsMullin) : m.orbCount m.phi = nontreeEdges m + 1 := by
  have e1 := h.2.2.1
  have e2 := h.card_tree
  have hs := filter_alp_ne_split h
  obtain ⟨a, ha⟩ := even_length_filter_tree h
  obtain ⟨b, hb⟩ := even_length_filter_nontree h
  unfold nontreeEdges
  omega

end DirectedUST.Mullin
