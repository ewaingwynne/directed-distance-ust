module

public import DirectedUST.Infrastructure.Mullin.Generic.Tree

/-!
# Completeness of `treeReach` under weak hypotheses (packet PR3)

The proof of `mem_treeReach_of_tconn` uses of `IsMullin` only that `dom` has no repeated dart,
`sig` permutes it, `alp` preserves it and `c1 ∈ dom`; this version states exactly these, so that
it can be used to prove the conjunct of `IsMullin` that mentions `treeReach`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem mem_treeReach_of_tconn_aux {D : Type} [DecidableEq D] {m : MData D} (hnd : m.dom.Nodup)
    (hPerm : PermOn m m.sig) (halp : ∀ d ∈ m.dom, m.alp d ∈ m.dom) (hc1 : m.c1 ∈ m.dom) {d : D}
    (hd : TConn m m.c1 d) : d ∈ m.treeReach := by
  set S : ℕ → List D := fun n => (reachStep m)^[n] (m.orbit m.sig m.c1) with hS
  have hSsucc : ∀ n, S (n + 1) = reachStep m (S n) := fun n => by
    simp only [hS]; rw [Function.iterate_succ_apply']
  have hmono : ∀ n, ∀ x ∈ S n, x ∈ S (n + 1) := fun n x hx => by
    rw [hSsucc]; exact mem_reachStep.2 (Or.inl hx)
  have hmono' : ∀ n x, x ∈ m.orbit m.sig m.c1 → x ∈ S n := by
    intro n
    induction n with
    | zero => intro x hx; exact hx
    | succ n ih => intro x hx; exact hmono n x (ih x hx)
  -- invariants
  have hinv : ∀ n, ∀ x ∈ S n, x ∈ m.dom ∧ m.sig x ∈ S n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain ⟨k, rfl⟩ := mem_orbit_exists hx
      refine ⟨hPerm.iterate_mem hc1 k, ?_⟩
      show m.sig (m.sig^[k] m.c1) ∈ m.orbit m.sig m.c1
      rw [← Function.iterate_succ_apply' m.sig k]
      exact iterate_mem_orbit hnd hPerm hc1 _
    | succ n ih =>
      intro x hx
      rw [hSsucc] at hx ⊢
      rcases mem_reachStep.1 hx with hx | ⟨s, hs, hts, hx⟩
      · exact ⟨(ih x hx).1, mem_reachStep.2 (Or.inl (ih x hx).2)⟩
      · have hsd := (ih s hs).1
        have had := halp _ hsd
        obtain ⟨k, rfl⟩ := mem_orbit_exists hx
        refine ⟨hPerm.iterate_mem had k, mem_reachStep.2 (Or.inr ⟨s, hs, hts, ?_⟩)⟩
        rw [← Function.iterate_succ_apply' m.sig k]
        exact iterate_mem_orbit hnd hPerm had _
  have hcl : ∀ n, (∀ x, x ∈ reachStep m (S n) → x ∈ S n) ∨ n + 1 ≤ (S n).toFinset.card := by
    intro n
    induction n with
    | zero =>
      right
      have : m.c1 ∈ S 0 := iterate_mem_orbit hnd hPerm hc1 0
      simpa using Finset.card_pos.2 ⟨m.c1, List.mem_toFinset.2 this⟩
    | succ n ih =>
      by_cases hc : ∀ x, x ∈ reachStep m (S n) → x ∈ S n
      · left
        have heq : ∀ x, x ∈ S (n + 1) ↔ x ∈ S n := fun x =>
          ⟨fun hx => by rw [hSsucc] at hx; exact hc x hx, hmono n x⟩
        intro x hx
        rw [heq]
        have : x ∈ reachStep m (S n) := by
          rcases mem_reachStep.1 hx with hx | ⟨s, hs, hts, hx⟩
          · exact mem_reachStep.2 (Or.inl ((heq x).1 hx))
          · exact mem_reachStep.2 (Or.inr ⟨s, (heq s).1 hs, hts, hx⟩)
        exact hc x this
      · right
        have hn : n + 1 ≤ (S n).toFinset.card := ih.resolve_left hc
        push Not at hc
        obtain ⟨x, hx1, hx2⟩ := hc
        have hsub : (S n).toFinset ⊂ (S (n + 1)).toFinset := by
          refine Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.2 ⟨x, ?_, ?_⟩
          · exact List.mem_toFinset.2 (hmono n y (List.mem_toFinset.1 hy))
          · exact List.mem_toFinset.2 (by rw [hSsucc]; exact hx1)
          · exact fun hh => hx2 (List.mem_toFinset.1 hh)
        have := Finset.card_lt_card hsub
        omega
  have hclosed : ∀ x, x ∈ reachStep m (S m.dom.length) → x ∈ S m.dom.length := by
    rcases hcl m.dom.length with hc | hc
    · exact hc
    · exfalso
      have hsub : (S m.dom.length).toFinset ⊆ m.dom.toFinset := fun y hy =>
        List.mem_toFinset.2 ((hinv _ y (List.mem_toFinset.1 hy)).1)
      have := Finset.card_le_card hsub
      have := List.toFinset_card_le m.dom
      omega
  have hmain : ∀ x, TConn m m.c1 x → x ∈ S m.dom.length := by
    intro x hx
    induction hx with
    | refl => exact hmono' _ _ (iterate_mem_orbit hnd hPerm hc1 0)
    | @tail b c _ hstep ih =>
      rcases hstep with rfl | ⟨htb, rfl⟩
      · exact (hinv _ b ih).2
      · apply hclosed
        refine mem_reachStep.2 (Or.inr ⟨b, ih, htb, ?_⟩)
        exact iterate_mem_orbit hnd hPerm (halp _ (hinv _ b ih).1) 0
  exact hmain d hd


end DirectedUST.Mullin
