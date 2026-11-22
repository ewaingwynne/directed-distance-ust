module

public import DirectedUST.Internal.Lemma219.Dist

/-!
# Cut locality, generic core (packet CM)

The shortcut argument behind `cut_locality`: let `E` be the arrows of an ambient directed map,
`S` the darts of a sub-map (`m^L` or `m^R`), `E'` the arrows of the sub-map, `Pv` the vertices of the
directed geodesic `P` along which the map is cut and `a` the endpoint of `P`.  Assume

* `E' ⊆ E ∩ S`, and every arrow of `E` in `S` with tail off `Pv` is an arrow of `E'`;
* `S` is closed under the reversal `alp`, which swaps tail and head;
* (separation) a vertex off `Pv` that carries a dart of `S` carries no arrow of `E` outside `S`;
* from every vertex of `Pv` the sub-map reaches `a` no more slowly than the ambient map.

Then every `E`-walk to `a` that starts at a vertex of the sub-map is matched by an `E'`-walk to `a`
that is not longer (first hit of `Pv`, then shortcut along `P`).
-/

@[expose] public section

namespace DirectedUST.Internal

section Core

variable {D : Type} {E E' S : D → Prop} {tl hd : D → ℕ} {alp : D → D} {Pv : ℕ → Prop}

/-- **Shortcut lemma** (generic core of CM). -/
theorem cutLocality_walk_core
    (hres : ∀ d, E d → S d → ¬ Pv (tl d) → E' d)
    (halp : ∀ d, S d → S (alp d) ∧ tl (alp d) = hd d)
    (hsep : ∀ d d', S d → E d' → ¬ S d' → tl d = tl d' → Pv (tl d))
    {a : ℕ}
    (hP : ∀ v, Pv v → ∀ Q, LWalk E tl hd v a Q →
      ∃ Q', LWalk E' tl hd v a Q' ∧ Q'.length ≤ Q.length) :
    ∀ (Q : List D) (x : ℕ), (Pv x ∨ ∃ d₀, S d₀ ∧ tl d₀ = x) → LWalk E tl hd x a Q →
      ∃ Q', LWalk E' tl hd x a Q' ∧ Q'.length ≤ Q.length := by
  intro Q
  induction Q with
  | nil =>
    intro x _ hQ
    exact ⟨[], hQ, le_rfl⟩
  | cons d Q ih =>
    intro x hx hQ
    by_cases hv : Pv x
    · exact hP x hv _ hQ
    · obtain ⟨hEd, htl, hQ0⟩ := (lwalk_cons).1 hQ
      obtain ⟨d₀, hS₀, htl₀⟩ : ∃ d₀, S d₀ ∧ tl d₀ = x := hx.resolve_left hv
      have hSd : S d := by
        by_contra hn
        exact hv (htl₀ ▸ hsep d₀ d hS₀ hEd hn (htl₀.trans htl.symm))
      have hE'd : E' d := hres d hEd hSd (by rw [htl]; exact hv)
      obtain ⟨hSa, hta⟩ := halp d hSd
      obtain ⟨Q', hQ', hlen⟩ := ih (hd d) (Or.inr ⟨alp d, hSa, hta⟩) hQ0
      exact ⟨d :: Q', (lwalk_cons).2 ⟨hE'd, htl, hQ'⟩, by simpa using hlen⟩

/-- Length-bounded reachability agrees in the ambient map and the sub-map. -/
theorem cutLocality_reach_iff
    (hE' : ∀ d, E' d → E d ∧ S d)
    (hres : ∀ d, E d → S d → ¬ Pv (tl d) → E' d)
    (halp : ∀ d, S d → S (alp d) ∧ tl (alp d) = hd d)
    (hsep : ∀ d d', S d → E d' → ¬ S d' → tl d = tl d' → Pv (tl d))
    {a : ℕ}
    (hP : ∀ v, Pv v → ∀ Q, LWalk E tl hd v a Q →
      ∃ Q', LWalk E' tl hd v a Q' ∧ Q'.length ≤ Q.length)
    {x : ℕ} (hx : Pv x ∨ ∃ d₀, S d₀ ∧ tl d₀ = x) (k : ℕ) :
    (∃ Q, LWalk E tl hd x a Q ∧ Q.length ≤ k) ↔ (∃ Q, LWalk E' tl hd x a Q ∧ Q.length ≤ k) := by
  constructor
  · rintro ⟨Q, hQ, hk⟩
    obtain ⟨Q', hQ', hl⟩ := cutLocality_walk_core hres halp hsep hP Q x hx hQ
    exact ⟨Q', hQ', hl.trans hk⟩
  · rintro ⟨Q, hQ, hk⟩
    refine ⟨Q, ?_, hk⟩
    have : ∀ (Q : List D) (y : ℕ), LWalk E' tl hd y a Q → LWalk E tl hd y a Q := by
      intro Q
      induction Q with
      | nil => exact fun _ h => h
      | cons d Q ih =>
        intro y h
        obtain ⟨h1, h2, h3⟩ := (lwalk_cons).1 h
        exact (lwalk_cons).2 ⟨(hE' d h1).1, h2, ih _ h3⟩
    exact this Q x hQ

/-- the head of an arrow of a walk is the end of the walk or the tail of an arrow of the walk -/
theorem lwalk_head_mem : ∀ {Q : List D} {a b : ℕ} {p : D}, LWalk E tl hd a b Q → p ∈ Q →
    hd p = b ∨ ∃ q ∈ Q, tl q = hd p
  | [], _, _, _, _, hp => absurd hp List.not_mem_nil
  | x :: Q, a, b, p, h, hp => by
    obtain ⟨h1, h2, h3⟩ := (lwalk_cons).1 h
    rcases List.mem_cons.1 hp with rfl | hm
    · cases Q with
      | nil => exact Or.inl (by simpa using h3)
      | cons y Q' =>
        right
        exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, ((lwalk_cons).1 h3).2.1⟩
    · rcases lwalk_head_mem h3 hm with h4 | ⟨q, hq, h5⟩
      · exact Or.inl h4
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h5⟩

/-- the last arrow of a walk ends at the end of the walk -/
theorem lwalk_last : ∀ {Q : List D} {a b : ℕ} {p : D}, LWalk E tl hd a b Q → Q.getLast? = some p →
    hd p = b
  | [], _, _, _, _, hp => by simp at hp
  | [x], a, b, p, h, hp => by
    obtain ⟨-, -, h3⟩ := (lwalk_cons).1 h
    have : x = p := by simpa using hp
    subst this
    exact h3
  | x :: y :: Q, a, b, p, h, hp => by
    obtain ⟨-, -, h3⟩ := (lwalk_cons).1 h
    exact lwalk_last h3 (by simpa using hp)

/-- the same walk, read in a smaller arrow set that contains all its arrows -/
theorem lwalk_mono {E E' : D → Prop} : ∀ {Q : List D} {a b : ℕ}, LWalk E tl hd a b Q →
    (∀ d ∈ Q, E' d) → LWalk E' tl hd a b Q
  | [], _, _, h, _ => h
  | d :: Q, _, _, h, hQ => by
    obtain ⟨h1, h2, h3⟩ := (lwalk_cons).1 h
    exact (lwalk_cons).2 ⟨hQ d (List.mem_cons_self), h2, lwalk_mono h3 fun x hx => hQ x (List.mem_cons_of_mem _ hx)⟩

/-- splitting a walk at one of its arrows -/
theorem lwalk_split : ∀ {Q : List D} {a b : ℕ} {d : D}, LWalk E tl hd a b Q → d ∈ Q →
    ∃ Q₁ Q₂, Q = Q₁ ++ d :: Q₂ ∧ LWalk E tl hd a (tl d) Q₁ ∧ LWalk E tl hd (tl d) b (d :: Q₂)
  | [], _, _, _, _, hd' => absurd hd' (List.not_mem_nil)
  | x :: Q, a, b, d, h, hmem => by
    obtain ⟨h1, h2, h3⟩ := (lwalk_cons).1 h
    rcases List.mem_cons.1 hmem with rfl | hm
    · subst h2
      exact ⟨[], Q, rfl, rfl, h⟩
    · obtain ⟨Q₁, Q₂, rfl, hA, hB⟩ := lwalk_split h3 hm
      refine ⟨x :: Q₁, Q₂, rfl, (lwalk_cons).2 ⟨h1, h2, hA⟩, hB⟩

/-- Suffixes of a shortest walk `P` are shortest: from a vertex of `P` the sub-map (which contains all
arrows of `P`) reaches the endpoint of `P` no more slowly than any ambient walk. -/
theorem cutLocality_suffix {E E' : D → Prop} {s a : ℕ} {P : List D}
    (hP : LWalk E tl hd s a P) (hmin : ∀ Q, LWalk E tl hd s a Q → P.length ≤ Q.length)
    (hPE' : ∀ d ∈ P, E' d) :
    ∀ v, (v = a ∨ ∃ d ∈ P, tl d = v) → ∀ Q, LWalk E tl hd v a Q →
      ∃ Q', LWalk E' tl hd v a Q' ∧ Q'.length ≤ Q.length := by
  intro v hv Q hQ
  rcases hv with rfl | ⟨d, hdP, rfl⟩
  · exact ⟨[], rfl, Nat.zero_le _⟩
  · obtain ⟨P₁, P₂, rfl, hA, hB⟩ := lwalk_split hP hdP
    have hlen := hmin _ (hA.append hQ)
    simp only [List.length_append, List.length_cons] at hlen
    refine ⟨d :: P₂, lwalk_mono hB ?_, ?_⟩
    · intro x hx; exact hPE' x (List.mem_append_right _ hx)
    · simp only [List.length_cons]; omega

end Core

end DirectedUST.Internal

