module

public import DirectedUST.Internal.Prop71.Vertex

/-!
# The vertex `u_t` is determined by the level of `L` (packet P71b, `u_eq_level`)

`u_eq_level`: `u_a = u_b` (`a ≤ b`) implies `L(a) = L(b)` and `L ≥ L(a)` on `[a, b]`.
`level_eq_u`: the converse.  Both are proved by strong induction on the length of the walk from
`step_summary`: a step either creates a fresh vertex, or returns to `u_{c-1}` for the matching
unmatched `e1` step `c` (and then `L` stays above `L(c-1) + 1` on `[c, n]`), or does not move.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mated

theorem length_take_of_le' (w : List Step) {m : ℕ} (h : m ≤ w.length) : (w.take m).length = m := by
  simp [List.length_take]; omega

theorem eq_snoc_of_length (w : List Step) (n : ℕ) (hw : w.length = n + 1) :
    ∃ w0 x, w = w0 ++ [x] ∧ w0.length = n := by
  rcases List.eq_nil_or_concat w with h | ⟨w0, x, h⟩
  · subst h; simp at hw
  · have h' : w = w0 ++ [x] := by rw [h]; simp
    exact ⟨w0, x, h', by subst h'; simpa using hw⟩

theorem u_eq_level_aux : ∀ (n : ℕ) (w : List Step), w.length = n → ∀ a, a ≤ n →
    uV (w.take a) = uV w →
    Lpos w a = Lpos w n ∧ ∀ r, a ≤ r → r ≤ n → Lpos w a ≤ Lpos w r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw a han hu
  rcases Nat.eq_or_lt_of_le han with rfl | hlt
  · exact ⟨rfl, fun r h1 h2 => by rw [show r = a by omega]⟩
  · obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by omega⟩
    obtain ⟨w0, x, rfl, hw0⟩ := eq_snoc_of_length w n0 hw
    have e : ∀ t, t ≤ n0 → Lpos (w0 ++ [x]) t = Lpos w0 t := fun t ht => by
      rw [Lpos_snoc_le w0 x (by omega)]
    have hatake : (w0 ++ [x]).take a = w0.take a := List.take_append_of_le_length (by omega)
    rw [hatake] at hu
    subst hw0
    rcases step_summary w0 x with ⟨-, hfresh⟩ | ⟨-, c, hc1, hc2, hc3, hc4, hc5, hc6⟩ |
      ⟨-, hL, hlazy⟩
    · exfalso
      have := uV_take_lt w0 a
      omega
    · rw [hc6] at hu
      by_cases hac : a ≤ c - 1
      · have hlen := length_take_of_le' w0 (m := c - 1) (by omega)
        have := ih (c - 1) (by omega) (w0.take (c - 1)) hlen a hac
          (by rw [List.take_take, Nat.min_eq_left hac]; exact hu)
        obtain ⟨h1, h2⟩ := this
        rw [Lpos_take w0 hac, Lpos_take w0 le_rfl] at h1
        refine ⟨?_, fun r hr1 hr2 => ?_⟩
        · rw [e a (by omega), hc5, h1, ← hc3]
        · rw [e a (by omega)]
          by_cases hrc : r ≤ c - 1
          · have := h2 r hr1 hrc
            rw [Lpos_take w0 hac, Lpos_take w0 hrc] at this
            rw [e r (by omega)]; exact this
          · by_cases hrn : r ≤ w0.length
            · have := hc4 r (by omega) hrn
              rw [e r hrn]; omega
            · have : r = w0.length + 1 := by omega
              subst this; rw [hc5]; omega
      · exfalso
        have hlen := length_take_of_le' w0 (m := a) (by omega)
        have := ih a (by omega) (w0.take a) hlen (c - 1) (by omega)
          (by rw [List.take_take, Nat.min_eq_left (by omega)]; exact hu.symm)
        obtain ⟨h1, -⟩ := this
        rw [Lpos_take w0 (by omega), Lpos_take w0 le_rfl] at h1
        have := hc4 a (by omega) (by omega)
        omega
    · have := ih w0.length (by omega) w0 rfl a (by omega) (by rw [← hlazy]; exact hu)
      obtain ⟨h1, h2⟩ := this
      refine ⟨?_, fun r hr1 hr2 => ?_⟩
      · rw [e a (by omega), hL, h1]
      · rw [e a (by omega)]
        by_cases hrn : r ≤ w0.length
        · rw [e r hrn]; exact h2 r hr1 hrn
        · have : r = w0.length + 1 := by omega
          subst this; rw [hL, ← h1]

/-- **`u_eq_level`**: if `u_a = u_b` (`a ≤ b ≤ n`) then `L(a) = L(b)` and `L ≥ L(a)` on `[a, b]`. -/
theorem u_eq_level (xs : List Step) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ xs.length)
    (h : uIdx xs a = uIdx xs b) :
    Lpos xs a = Lpos xs b ∧ ∀ r, a ≤ r → r ≤ b → Lpos xs a ≤ Lpos xs r := by
  have hlen := length_take_of_le' xs hb
  have := u_eq_level_aux b (xs.take b) hlen a hab (by
    rw [List.take_take, Nat.min_eq_left hab]; exact h)
  obtain ⟨h1, h2⟩ := this
  refine ⟨?_, fun r hr1 hr2 => ?_⟩
  · rw [Lpos_take xs hab, Lpos_take xs le_rfl] at h1; exact h1
  · have := h2 r hr1 hr2
    rwa [Lpos_take xs hab, Lpos_take xs hr2] at this

theorem level_eq_u_aux : ∀ (n : ℕ) (w : List Step), w.length = n → ∀ a, a ≤ n →
    Lpos w a = Lpos w n → (∀ r, a ≤ r → r ≤ n → Lpos w a ≤ Lpos w r) → uV (w.take a) = uV w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw a han hL hmin
  rcases Nat.eq_or_lt_of_le han with rfl | hlt
  · rw [← hw, List.take_length]
  · obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by omega⟩
    obtain ⟨w0, x, rfl, hw0⟩ := eq_snoc_of_length w n0 hw
    have e : ∀ t, t ≤ n0 → Lpos (w0 ++ [x]) t = Lpos w0 t := fun t ht => by
      rw [Lpos_snoc_le w0 x (by omega)]
    have hatake : (w0 ++ [x]).take a = w0.take a := List.take_append_of_le_length (by omega)
    rw [hatake]
    subst hw0
    rw [e a (by omega)] at hL hmin
    rcases step_summary w0 x with ⟨hf, hfresh⟩ | ⟨-, c, hc1, hc2, hc3, hc4, hc5, hc6⟩ |
      ⟨-, hL', hlazy⟩
    · exfalso
      have hmn := hmin w0.length (by omega) (by omega)
      rw [e w0.length le_rfl] at hmn
      rcases hf with ⟨-, h⟩ | ⟨-, h, hk⟩
      · rw [h] at hL; omega
      · have := hk a (by omega)
        rw [h] at hL; omega
    · rw [hc6]
      have hac : a ≤ c - 1 := by
        by_contra hcon
        have := hc4 a (by omega) (by omega)
        rw [hc5] at hL; omega
      have hlen := length_take_of_le' w0 (m := c - 1) (by omega)
      have := ih (c - 1) (by omega) (w0.take (c - 1)) hlen a hac
        (by rw [Lpos_take w0 hac, Lpos_take w0 le_rfl]; omega)
        (fun r hr1 hr2 => by
          rw [Lpos_take w0 hac, Lpos_take w0 hr2]
          have := hmin r hr1 (by omega)
          rwa [e r (by omega)] at this)
      rwa [List.take_take, Nat.min_eq_left hac] at this
    · rw [hlazy]
      refine ih w0.length (by omega) w0 rfl a (by omega) (by rw [hL, hL']) (fun r hr1 hr2 => ?_)
      have := hmin r hr1 (by omega)
      rwa [e r hr2] at this

/-- The converse of `u_eq_level`. -/
theorem level_eq_u (xs : List Step) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ xs.length)
    (hL : Lpos xs a = Lpos xs b) (hmin : ∀ r, a ≤ r → r ≤ b → Lpos xs a ≤ Lpos xs r) :
    uIdx xs a = uIdx xs b := by
  have hlen := length_take_of_le' xs hb
  have := level_eq_u_aux b (xs.take b) hlen a hab
    (by rw [Lpos_take xs hab, Lpos_take xs le_rfl]; exact hL)
    (fun r hr1 hr2 => by
      rw [Lpos_take xs hab, Lpos_take xs hr2]; exact hmin r hr1 hr2)
  rw [List.take_take, Nat.min_eq_left hab] at this
  exact this

end DirectedUST.Internal
