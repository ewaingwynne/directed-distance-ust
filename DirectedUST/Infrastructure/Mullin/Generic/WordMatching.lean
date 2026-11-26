module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Common

/-!
# Position matchings (abstract core of the word matching)

`PosMatching O C R` : `R` is a matching of positions of one coordinate of a word, where `O i`
(`C i`) says that position `i` carries an opener (closer) of this coordinate.  The pairs are
non-crossing (nested), no position of the coordinate lies unmatched strictly inside a pair, and no
unmatched opener precedes an unmatched closer.  `PosMatching.unique` shows that two such matchings
of the same word coincide: such a matching is the greedy stack matching of the word, and its sets
of unmatched openers and closers (hence their counts, Lemma 2.8) are word invariants.
-/

@[expose] public section

namespace DirectedUST.Mullin

/-- A matching of positions of one coordinate of a word, see the module docstring. -/
structure PosMatching (O C : ℕ → Prop) (R : ℕ → ℕ → Prop) : Prop where
  lt : ∀ {i j}, R i j → i < j
  opener : ∀ {i j}, R i j → O i
  closer : ∀ {i j}, R i j → C j
  right_unique : ∀ {i j j'}, R i j → R i j' → j = j'
  left_unique : ∀ {i i' j}, R i j → R i' j → i = i'
  nested : ∀ {i j k l}, R i j → R k l → i < k → k < j → l < j
  cover : ∀ {i j t}, R i j → i < t → t < j → (O t ∨ C t) →
    (∃ s, R s t) ∨ (∃ s, R t s)
  order : ∀ {s t}, s < t → O s → (¬ ∃ j, R s j) → C t → (¬ ∃ i, R i t) → False

namespace PosMatching

variable {O C : ℕ → Prop} {R R' : ℕ → ℕ → Prop}

/-- inclusion of two matchings of the same word (opener and closer are disjoint). -/
theorem subset_aux (hdis : ∀ i, O i → C i → False) (hR : PosMatching O C R)
    (hR' : PosMatching O C R') : ∀ d i j, j - i = d → R i j → R' i j := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro i j hd hij
  -- interior pairs of `R` are pairs of `R'`
  have K : ∀ t, i < t → t < j → (O t ∨ C t) →
      (∃ s, R' s t ∧ i < s) ∨ (∃ s, R' t s ∧ s < j) := by
    intro t hit htj hOC
    rcases hR.cover hij hit htj hOC with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hsi : i < s := by
        by_contra hle
        rcases Nat.lt_or_ge s i with h | h
        · have := hR.nested hs hij h hit
          omega
        · have hsi : s = i := by omega
          subst hsi
          have := hR.right_unique hs hij
          omega
      have hst := hR.lt hs
      exact Or.inl ⟨s, ih (t - s) (by omega) s t rfl hs, hsi⟩
    · have hsj : s < j := hR.nested hij hs hit htj
      have hts := hR.lt hs
      exact Or.inr ⟨s, ih (s - t) (by omega) t s rfl hs, hsj⟩
  have hOi : O i := hR.opener hij
  have hCj : C j := hR.closer hij
  by_cases h1 : ∃ j', R' i j'
  · obtain ⟨j', hj'⟩ := h1
    have hij' := hR'.lt hj'
    have hCj' := hR'.closer hj'
    rcases Nat.lt_trichotomy j' j with h | h | h
    · exfalso
      rcases K j' hij' h (Or.inr hCj') with ⟨s, hs, hsi⟩ | ⟨s, hs, _⟩
      · have := hR'.left_unique hs hj'
        omega
      · exact hdis j' (hR'.opener hs) hCj'
    · subst h; exact hj'
    · exfalso
      have hjj' : i < j := hR.lt hij
      rcases hR'.cover hj' hjj' h (Or.inr hCj) with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hsj := hR'.lt hs
        have hsi : i < s := by
          rcases Nat.lt_or_ge s i with h' | h'
          · have := hR'.nested hs hj' h' hjj'
            omega
          · rcases Nat.eq_or_lt_of_le h' with h'' | h''
            · subst h''
              have := hR'.right_unique hs hj'
              omega
            · exact h''
        have hOs := hR'.opener hs
        rcases K s hsi hsj (Or.inl hOs) with ⟨s', hs', _⟩ | ⟨s', hs', hs'j⟩
        · exact hdis s hOs (hR'.closer hs')
        · have := hR'.right_unique hs hs'
          omega
      · exact hdis j (hR'.opener hs) hCj
  · exfalso
    by_cases h2 : ∃ a, R' a j
    · obtain ⟨a, ha⟩ := h2
      have haj := hR'.lt ha
      rcases Nat.lt_trichotomy a i with h | h | h
      · rcases hR'.cover ha h (hR.lt hij) (Or.inl hOi) with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact hdis i hOi (hR'.closer hs)
        · exact h1 ⟨s, hs⟩
      · subst h; exact h1 ⟨j, ha⟩
      · have hOa := hR'.opener ha
        rcases K a h haj (Or.inl hOa) with ⟨s, hs, _⟩ | ⟨s, hs, hsj⟩
        · exact hdis a hOa (hR'.closer hs)
        · have := hR'.right_unique ha hs
          omega
    · exact hR'.order (hR.lt hij) hOi h1 hCj h2

/-- Uniqueness: two position matchings of the same word coincide. -/
theorem unique (hdis : ∀ i, O i → C i → False) (hR : PosMatching O C R)
    (hR' : PosMatching O C R') (i j : ℕ) : R i j ↔ R' i j :=
  ⟨fun h => subset_aux hdis hR hR' _ i j rfl h, fun h => subset_aux hdis hR' hR _ i j rfl h⟩

end PosMatching

end DirectedUST.Mullin
