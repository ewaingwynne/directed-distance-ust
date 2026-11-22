module

public import DirectedUST.Frozen.Triangulation.MullinTriangulation_floodFaces
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_faceId
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_edgeId
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_mdarts
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_alp
public import DirectedUST.Infrastructure.Mullin.Procedure.RotLaws

/-!
# Adequacy of the frozen `floodFaces` (Lemma 2.19 packet LG7, T1)

The frozen `MullinTriangulation.floodFaces s B f0` iterates `|mdarts| + 2` times one round of a
symmetric closure of `[f0]` over the face-pairs `(faceId y, faceId (α̂ y))` of the full edges `y`
whose `edgeId` is not in `B`.  This file shows that the fuel suffices and that the result is
exactly the set of faces dual-reachable from `f0` across edges not in `B`.

* `fstep`, `fS`, `fS_final_closed`: the abstract flood over an adjacency list `adj` on `ℕ`; if
  every id occurring in `adj` and `f0` lie in a finset `V`, then `card V + 1` rounds reach a closed
  set (every round either closes the set or adds a new id).
* `DualReach t B f0 f` (the design's `DualReach`): dual reachability across edges not in `B`, in
  the forward direction `faceId y ↦ faceId (α̂ y)`; `DualReachSym` also allows the backward
  direction and is the exact content of the flood.
* `floodFaces_iff_sym`: for any `t` whose `mdarts` is closed under an involutive `α̂`,
  `f ∈ floodFaces ↔ DualReachSym`.
* `floodFaces_iff` (**T1**): for a well-formed `t` and `f0` a face id of a dart of `t`,
  `f ∈ floodFaces ↔ DualReach` (the backward step is the forward step for `α̂ y`).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin


/-- one round of the symmetric flood over an adjacency list -/
def fstep (adj : List (ℕ × ℕ)) (seen : List ℕ) : List ℕ :=
  (seen ++ adj.flatMap fun p =>
    (if seen.contains p.1 then [p.2] else []) ++ (if seen.contains p.2 then [p.1] else [])).eraseDups

theorem mem_fstep (adj : List (ℕ × ℕ)) (seen : List ℕ) (x : ℕ) :
    x ∈ fstep adj seen ↔ x ∈ seen ∨ ∃ p ∈ adj, (p.1 ∈ seen ∧ x = p.2) ∨ (p.2 ∈ seen ∧ x = p.1) := by
  unfold fstep
  rw [List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, ?_⟩
    rw [List.mem_append] at h
    rcases h with h | h
    · split_ifs at h with h1
      · simp at h; exact Or.inl ⟨by simpa using h1, h⟩
      · simp at h
    · split_ifs at h with h1
      · simp at h; exact Or.inr ⟨by simpa using h1, h⟩
      · simp at h
  · rintro ⟨p, hp, h | h⟩
    · exact ⟨p, hp, List.mem_append.2 (Or.inl (by simp [h.1, h.2]))⟩
    · exact ⟨p, hp, List.mem_append.2 (Or.inr (by simp [h.1, h.2]))⟩

theorem sub_fstep (adj : List (ℕ × ℕ)) (seen : List ℕ) : ∀ x ∈ seen, x ∈ fstep adj seen :=
  fun x hx => (mem_fstep adj seen x).2 (Or.inl hx)

/-- `seen` is closed under flood steps -/
def FloodClosed (adj : List (ℕ × ℕ)) (seen : List ℕ) : Prop := ∀ x ∈ fstep adj seen, x ∈ seen

theorem closed_step {adj : List (ℕ × ℕ)} {seen : List ℕ} (h : FloodClosed adj seen) :
    FloodClosed adj (fstep adj seen) := by
  intro x hx
  rw [mem_fstep] at hx
  rcases hx with hx | ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact hx
  · exact (mem_fstep adj seen x).2 (Or.inr ⟨p, hp, Or.inl ⟨h _ h1, h2⟩⟩)
  · exact (mem_fstep adj seen x).2 (Or.inr ⟨p, hp, Or.inr ⟨h _ h1, h2⟩⟩)

/-- the `n`-th flood set -/
def fS (adj : List (ℕ × ℕ)) (f0 : ℕ) (n : ℕ) : List ℕ := (fstep adj)^[n] [f0]

theorem fS_succ (adj : List (ℕ × ℕ)) (f0 n : ℕ) : fS adj f0 (n + 1) = fstep adj (fS adj f0 n) :=
  Function.iterate_succ_apply' _ _ _

theorem fS_mono (adj : List (ℕ × ℕ)) (f0 : ℕ) {m n : ℕ} (h : m ≤ n) :
    ∀ x ∈ fS adj f0 m, x ∈ fS adj f0 n := by
  induction h with
  | refl => exact fun x hx => hx
  | step _ ih => exact fun x hx => by rw [fS_succ]; exact sub_fstep _ _ _ (ih x hx)

theorem fS_sub (adj : List (ℕ × ℕ)) (f0 : ℕ) (V : Finset ℕ) (hV : ∀ p ∈ adj, p.1 ∈ V ∧ p.2 ∈ V)
    (hf0 : f0 ∈ V) (n : ℕ) : ∀ x ∈ fS adj f0 n, x ∈ V := by
  induction n with
  | zero => intro x hx; simp [fS] at hx; rw [hx]; exact hf0
  | succ n ih =>
    intro x hx
    rw [fS_succ, mem_fstep] at hx
    rcases hx with hx | ⟨p, hp, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact ih x hx
    · exact (hV p hp).2
    · exact (hV p hp).1

theorem fS_closed (adj : List (ℕ × ℕ)) (f0 : ℕ) (n : ℕ) : FloodClosed adj (fS adj f0 n) ∨ n + 1 ≤ (fS adj f0 n).toFinset.card := by
  induction n with
  | zero => right; simp [fS]
  | succ n ih =>
    by_cases hc : FloodClosed adj (fS adj f0 n)
    · left; rw [fS_succ]; exact closed_step hc
    · right
      rcases ih with ih | ih
      · exact absurd ih hc
      · unfold FloodClosed at hc
        push Not at hc
        obtain ⟨x, hx, hxn⟩ := hc
        have hsub : (fS adj f0 n).toFinset ⊂ (fS adj f0 (n + 1)).toFinset := by
          refine Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.2 ⟨x, ?_, ?_⟩
          · rw [List.mem_toFinset] at hy ⊢
            exact fS_mono adj f0 (Nat.le_succ n) y hy
          · rw [List.mem_toFinset, fS_succ]; exact hx
          · rwa [List.mem_toFinset]
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Finset.card_lt_card hsub))

theorem fS_final_closed (adj : List (ℕ × ℕ)) (f0 : ℕ) (V : Finset ℕ)
    (hV : ∀ p ∈ adj, p.1 ∈ V ∧ p.2 ∈ V) (hf0 : f0 ∈ V) {N : ℕ} (hN : V.card < N + 1) :
    FloodClosed adj (fS adj f0 N) := by
  rcases fS_closed adj f0 N with h | h
  · exact h
  · exfalso
    have : (fS adj f0 N).toFinset ⊆ V := fun x hx => fS_sub adj f0 V hV hf0 N x (List.mem_toFinset.1 hx)
    have := Finset.card_le_card this
    omega


/-! ### The frozen flood as the abstract flood -/

/-- the face-pair adjacency used by the frozen `floodFaces` -/
def floodAdj (t : MullinTriangulation) (B : List ℕ) : List (ℕ × ℕ) :=
  (t.mdarts.filter fun y => t.alp y != y && !B.contains (t.edgeId y)).map
    fun y => (t.faceId y, t.faceId (t.alp y))

theorem floodFaces_eq (t : MullinTriangulation) (B : List ℕ) (f0 : ℕ) :
    t.floodFaces B f0 = fS (floodAdj t B) f0 (t.mdarts.length + 2) := rfl

theorem mem_floodAdj {t : MullinTriangulation} {B : List ℕ} {p : ℕ × ℕ} :
    p ∈ floodAdj t B ↔ ∃ y ∈ t.mdarts, t.alp y ≠ y ∧ t.edgeId y ∉ B ∧
      p = (t.faceId y, t.faceId (t.alp y)) := by
  unfold floodAdj
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.contains, List.elem_eq_mem,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨y, ⟨hy, h1, h2⟩, rfl⟩
    exact ⟨y, hy, h1, h2, rfl⟩
  · rintro ⟨y, hy, h1, h2, rfl⟩
    exact ⟨y, ⟨hy, h1, h2⟩, rfl⟩

/-- dual reachability from the face `f0` across full edges whose `edgeId` is not in `B` (forward
steps `faceId y ↦ faceId (α̂ y)`) -/
inductive DualReach (t : MullinTriangulation) (B : List ℕ) (f0 : ℕ) : ℕ → Prop
  | seed : DualReach t B f0 f0
  | step {y : MDart} {f : ℕ} : y ∈ t.mdarts → t.alp y ≠ y → t.edgeId y ∉ B → t.faceId y = f →
      DualReach t B f0 f → DualReach t B f0 (t.faceId (t.alp y))

/-- dual reachability with forward and backward steps -/
inductive DualReachSym (t : MullinTriangulation) (B : List ℕ) (f0 : ℕ) : ℕ → Prop
  | seed : DualReachSym t B f0 f0
  | fwd {y : MDart} {f : ℕ} : y ∈ t.mdarts → t.alp y ≠ y → t.edgeId y ∉ B → t.faceId y = f →
      DualReachSym t B f0 f → DualReachSym t B f0 (t.faceId (t.alp y))
  | bwd {y : MDart} {f : ℕ} : y ∈ t.mdarts → t.alp y ≠ y → t.edgeId y ∉ B →
      t.faceId (t.alp y) = f → DualReachSym t B f0 f → DualReachSym t B f0 (t.faceId y)

theorem dualReach_sym {t : MullinTriangulation} {B : List ℕ} {f0 f : ℕ}
    (hcl : ∀ y ∈ t.mdarts, t.alp y ∈ t.mdarts ∧ t.alp (t.alp y) = y)
    (h : DualReachSym t B f0 f) : DualReach t B f0 f := by
  induction h with
  | seed => exact DualReach.seed
  | fwd hy h1 h2 h3 _ ih => exact DualReach.step hy h1 h2 h3 ih
  | @bwd y f hy h1 h2 h3 _ ih =>
    obtain ⟨hy', hyy⟩ := hcl y hy
    have e : t.edgeId (t.alp y) = t.edgeId y := by
      unfold MullinTriangulation.edgeId; rw [hyy]; exact min_comm _ _
    have := DualReach.step (t := t) (B := B) (f0 := f0) hy' (by rw [hyy]; exact h1.symm)
      (by rw [e]; exact h2) h3 ih
    rwa [hyy] at this

theorem dualReach_to_sym {t : MullinTriangulation} {B : List ℕ} {f0 f : ℕ}
    (h : DualReach t B f0 f) : DualReachSym t B f0 f := by
  induction h with
  | seed => exact DualReachSym.seed
  | step hy h1 h2 h3 _ ih => exact DualReachSym.fwd hy h1 h2 h3 ih

/-- the flood is the symmetric dual reachability (the fuel `|mdarts| + 2` suffices) -/
theorem floodFaces_iff_sym (t : MullinTriangulation)
    (hcl : ∀ y ∈ t.mdarts, t.alp y ∈ t.mdarts ∧ t.alp (t.alp y) = y) (B : List ℕ) (f0 f : ℕ)
    (hf0 : ∃ y ∈ t.mdarts, t.faceId y = f0) :
    f ∈ t.floodFaces B f0 ↔ DualReachSym t B f0 f := by
  set V : Finset ℕ := (t.mdarts.map t.faceId).toFinset with hVdef
  have hVc : V.card ≤ t.mdarts.length := by
    rw [hVdef]; exact (List.toFinset_card_le _).trans (by simp)
  have hmemV : ∀ {y : MDart}, y ∈ t.mdarts → t.faceId y ∈ V := fun hy => by
    rw [hVdef, List.mem_toFinset]; exact List.mem_map_of_mem hy
  have hV : ∀ p ∈ floodAdj t B, p.1 ∈ V ∧ p.2 ∈ V := by
    intro p hp
    obtain ⟨y, hy, -, -, rfl⟩ := mem_floodAdj.1 hp
    exact ⟨hmemV hy, hmemV (hcl y hy).1⟩
  have hf0V : f0 ∈ V := by
    obtain ⟨y, hy, rfl⟩ := hf0; exact hmemV hy
  have hcl' := fS_final_closed (floodAdj t B) f0 V hV hf0V (N := t.mdarts.length + 2) (by omega)
  rw [floodFaces_eq]
  constructor
  · -- soundness
    have : ∀ n, ∀ x ∈ fS (floodAdj t B) f0 n, DualReachSym t B f0 x := by
      intro n
      induction n with
      | zero => intro x hx; simp [fS] at hx; rw [hx]; exact DualReachSym.seed
      | succ n ih =>
        intro x hx
        rw [fS_succ, mem_fstep] at hx
        rcases hx with hx | ⟨p, hp, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · exact ih x hx
        · obtain ⟨y, hy, h2, h3, rfl⟩ := mem_floodAdj.1 hp
          exact DualReachSym.fwd hy h2 h3 rfl (ih _ h1)
        · obtain ⟨y, hy, h2, h3, rfl⟩ := mem_floodAdj.1 hp
          exact DualReachSym.bwd hy h2 h3 rfl (ih _ h1)
    exact this _ f
  · -- completeness
    intro h
    induction h with
    | seed =>
      exact fS_mono (floodAdj t B) _ (Nat.zero_le _) _ (by simp [fS])
    | @fwd y f' hy h1 h2 h3 _ ih =>
      apply hcl'
      rw [mem_fstep]
      exact Or.inr ⟨_, mem_floodAdj.2 ⟨y, hy, h1, h2, rfl⟩, Or.inl ⟨h3 ▸ ih, rfl⟩⟩
    | @bwd y f' hy h1 h2 h3 _ ih =>
      apply hcl'
      rw [mem_fstep]
      exact Or.inr ⟨_, mem_floodAdj.2 ⟨y, hy, h1, h2, rfl⟩, Or.inr ⟨h3 ▸ ih, rfl⟩⟩

/-- **T1** (`floodFaces_iff`): the frozen flood computes exactly the dual reachability. -/
theorem floodFaces_iff (t : MullinTriangulation) (hs : WF t) (B : List ℕ) (f0 f : ℕ)
    (hf0 : ∃ y ∈ t.mdarts, t.faceId y = f0) :
    f ∈ t.floodFaces B f0 ↔ DualReach t B f0 f := by
  have hcl : ∀ y ∈ t.mdarts, t.alp y ∈ t.mdarts ∧ t.alp (t.alp y) = y := fun y hy => hs.alp_mem hy
  rw [floodFaces_iff_sym t hcl B f0 f hf0]
  exact ⟨dualReach_sym hcl, dualReach_to_sym⟩

end DirectedUST.Internal
