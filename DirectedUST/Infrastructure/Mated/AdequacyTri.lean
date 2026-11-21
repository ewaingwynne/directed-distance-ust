module

public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryStep
public import DirectedUST.Infrastructure.Mullin.Procedure.PopWF
public import DirectedUST.Infrastructure.Mullin.Procedure.Stacks
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_dualEdge

/-!
# `dualEdge` pairs of an append-only step (packet MT3, triangulation half)

`adqPair s d` is the pair of births of the two triangles owning the dart `d` and its reverse;
`dualEdge s k = adqPair s (2k)`.  `adqDset s` is the set of pairs.  `adqDset_step` computes how the
set changes under an append-only step that adds one triangle `T`.
-/

@[expose] public section

namespace DirectedUST.Mated

open DirectedUST DirectedUST.Mullin

/-- The pair of births of the triangles owning `d` and `dartRev d`, if both exist. -/
def adqPair (s : MullinTriangulation) (d : ℕ) : Option (ℕ × ℕ) :=
  match s.triOf d, s.triOf (dartRev d) with
  | some t₁, some t₂ => some (min t₁.birth t₂.birth, max t₁.birth t₂.birth)
  | _, _ => none

/-- The set of `dualEdge` pairs of a triangulation. -/
def adqDset (s : MullinTriangulation) : Set (ℕ × ℕ) := {p | ∃ k, s.dualEdge k = some p}

theorem adqPair_dartRev (s : MullinTriangulation) (d : ℕ) : adqPair s (dartRev d) = adqPair s d := by
  unfold adqPair
  rw [dartRev_dartRev]
  cases s.triOf d <;> cases s.triOf (dartRev d) <;> simp [min_comm, max_comm]

theorem dualEdge_eq_adqPair (s : MullinTriangulation) (k : ℕ) : s.dualEdge k = adqPair s (2 * k) := by
  unfold MullinTriangulation.dualEdge adqPair
  rw [dartRev_even]
  cases s.triOf (2 * k) <;> cases s.triOf (2 * k + 1) <;> rfl

theorem mem_adqDset_iff (s : MullinTriangulation) (p : ℕ × ℕ) :
    p ∈ adqDset s ↔ ∃ d, adqPair s d = some p := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨2 * k, by rw [← dualEdge_eq_adqPair]; exact hk⟩
  · rintro ⟨d, hd⟩
    refine ⟨d / 2, ?_⟩
    rw [dualEdge_eq_adqPair]
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · have : 2 * k / 2 = k := by omega
      rw [this]; exact hd
    · have : (2 * k + 1) / 2 = k := by omega
      rw [this]
      rw [← adqPair_dartRev, dartRev_odd] at hd
      exact hd

/-! ### `triOf` -/

theorem mem_darts {t : TTri} {d : ℕ} : d ∈ t.darts ↔ d = t.d1 ∨ d = t.d2 ∨ d = t.d3 := by
  simp [TTri.darts]

theorem adqTriOf_eq_none_iff (s : MullinTriangulation) (d : ℕ) :
    s.triOf d = none ↔ d ∉ s.tris.flatMap TTri.darts := by
  unfold MullinTriangulation.triOf
  rw [List.find?_eq_none]
  simp only [List.mem_flatMap, not_exists, not_and, mem_darts]
  constructor
  · intro h t ht hd
    apply h t ht
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hd with hd | hd | hd <;> simp [hd]
  · intro h t ht hp
    apply h t ht
    simp only [Bool.or_eq_true, beq_iff_eq] at hp
    tauto

theorem triOf_some_mem {s : MullinTriangulation} {d : ℕ} {t : TTri} (h : s.triOf d = some t) :
    t ∈ s.tris ∧ d ∈ t.darts := by
  unfold MullinTriangulation.triOf at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rw [mem_darts]; tauto

theorem triOf_append {s s' : MullinTriangulation} {T : TTri} (h : s'.tris = s.tris ++ [T]) (d : ℕ) :
    s'.triOf d = (s.triOf d).or (if d ∈ T.darts then some T else none) := by
  unfold MullinTriangulation.triOf
  rw [h, List.find?_append]
  congr 1
  by_cases hd : d ∈ T.darts
  · have hp : (d == T.d1 || d == T.d2 || d == T.d3) = true := by
      rw [mem_darts] at hd; simp only [Bool.or_eq_true, beq_iff_eq]; tauto
    simp [hp, hd]
  · have hp : (d == T.d1 || d == T.d2 || d == T.d3) = false := by
      rw [mem_darts] at hd; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
    simp [hp, hd]

/-! ### The step lemma for the pair set -/

theorem adqDset_step {s s' : MullinTriangulation} {new : List TEdge} {T : TTri} (hs : WF s)
    (hs' : WF s') (ho : AppendOnly s s' new T)
    (hT : ∀ d ∈ T.darts, dartRev d ∉ T.darts)
    (hb : ∀ t ∈ s.tris, t.birth < T.birth) :
    adqDset s' = adqDset s ∪ {p | ∃ d ∈ T.darts, d < 2 * s.edges.length ∧
      ∃ t, s.triOf (dartRev d) = some t ∧ p = (t.birth, T.birth)} := by
  have hnd := hs'.tri_nodup
  rw [ho.tris, List.flatMap_append, List.flatMap_singleton, List.nodup_append] at hnd
  have F2 : ∀ d ∈ T.darts, s.triOf d = none := by
    intro d hd
    rw [adqTriOf_eq_none_iff]
    intro hmem
    exact hnd.2.2 d hmem d hd rfl
  have F3 : ∀ d ∈ T.darts, s'.triOf d = some T := by
    intro d hd
    rw [triOf_append ho.tris, F2 d hd]; simp [hd]
  have F4 : ∀ d, d ∉ T.darts → s'.triOf d = s.triOf d := by
    intro d hd
    rw [triOf_append ho.tris]; simp [hd]
  have F5 : ∀ d t, s.triOf d = some t → s'.triOf d = some t := by
    intro d t h
    rw [triOf_append ho.tris, h]; rfl
  have side : ∀ d p, d ∈ T.darts → dartRev d ∉ T.darts → adqPair s' d = some p →
      ∃ d ∈ T.darts, d < 2 * s.edges.length ∧
        ∃ t, s.triOf (dartRev d) = some t ∧ p = (t.birth, T.birth) := by
    intro d p hd hd' hp
    unfold adqPair at hp
    rw [F3 d hd, F4 _ hd'] at hp
    cases h2 : s.triOf (dartRev d) with
    | none => rw [h2] at hp; simp at hp
    | some t2 =>
      rw [h2] at hp
      simp only [Option.some.injEq] at hp
      have hlt : t2.birth < T.birth := hb t2 (triOf_some_mem h2).1
      refine ⟨d, hd, ?_, t2, h2, ?_⟩
      · by_contra hge
        have : 2 * s.edges.length ≤ dartRev d := by
          have := dartRev_div d; omega
        rw [triOf_none_of_ge hs this] at h2; simp at h2
      · rw [← hp, min_eq_right hlt.le, max_eq_left hlt.le]
  ext p
  rw [Set.mem_union]
  constructor
  · intro hp
    rw [mem_adqDset_iff] at hp
    obtain ⟨d, hd⟩ := hp
    by_cases h1 : d ∈ T.darts
    · by_cases h2 : dartRev d ∈ T.darts
      · exact absurd h2 (hT d h1)
      · exact Or.inr (side d p h1 h2 hd)
    · by_cases h2 : dartRev d ∈ T.darts
      · rw [← adqPair_dartRev] at hd
        exact Or.inr (side _ p h2 (by rwa [dartRev_dartRev]) hd)
      · left
        rw [mem_adqDset_iff]
        refine ⟨d, ?_⟩
        unfold adqPair at hd ⊢
        rwa [F4 _ h1, F4 _ h2] at hd
  · rintro (hp | ⟨d, hd, hlt, t, ht, rfl⟩)
    · rw [mem_adqDset_iff] at hp ⊢
      obtain ⟨d, hd⟩ := hp
      refine ⟨d, ?_⟩
      unfold adqPair at hd ⊢
      rcases h1 : s.triOf d with _ | t1
      · simp [h1] at hd
      rcases h2 : s.triOf (dartRev d) with _ | t2
      · simp [h1, h2] at hd
      simp only [h1, h2] at hd
      rw [F5 _ _ h1, F5 _ _ h2]
      exact hd
    · rw [mem_adqDset_iff]
      refine ⟨d, ?_⟩
      unfold adqPair
      have hlt' := hb t (triOf_some_mem ht).1
      rw [F3 d hd, F5 _ _ ht]
      simp [min_eq_right hlt'.le, max_eq_left hlt'.le]

end DirectedUST.Mated
