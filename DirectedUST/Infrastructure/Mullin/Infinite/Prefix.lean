module

public import DirectedUST.Frozen.Future.IsBusemann
public import DirectedUST.Frozen.Future.InstQuiverFutureVertex
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex
public import DirectedUST.Frozen.MullinMap.MullinVertex_u
public import DirectedUST.Infrastructure.Mullin.Procedure.PopWF

/-!
# Infinite maps: stability under extending the prefix (packet INF-A1)

The infinite map `m_{0,∞}` of `paper.txt` §2.7 is built from the finite maps `m_{0,n}` of the
prefixes `W|[0,n]`.  Vertex ids are stable (`vred_prefix_mono`: every step only appends to `vred`),
so `IsVert (prefixList Z n)` is monotone in `n`; `u_red` shows that the cut vertex `u_n` is always a
red vertex; `xVertex_isSome_iff` identifies the existence of `x_k` with finiteness of a hitting time;
`nonempty_hom_iff` unfolds the quiver of the infinite map; `stageFunctor` embeds each stage quiver in
the infinite one; the hitting times `hitTimeL/R` are determined by finite prefixes
(`hitTimeL_eq_some_congr`).
-/

@[expose] public section

open DirectedUST

namespace DirectedUST.Mullin

/-! ### Prefix lists -/

theorem prefixList_succ (Z : ℕ → Step) (n : ℕ) :
    prefixList Z (n + 1) = prefixList Z n ++ [Z n] := by
  simp [prefixList, List.range_succ]

theorem prefixList_length (Z : ℕ → Step) (n : ℕ) : (prefixList Z n).length = n := by
  simp [prefixList]

/-! ### Stability of vertex ids -/

theorem step_vred_prefix (s : MullinTriangulation) (j : ℕ) (x : Step) :
    s.vred <+: (s.step j x).vred := by
  cases x
  · exact ⟨[true], rfl⟩
  · exact ⟨[false], rfl⟩
  · simp only [MullinTriangulation.step]
    split
    · split_ifs
      · exact List.prefix_refl _
      · exact ⟨[true], rfl⟩
    · exact ⟨[true], rfl⟩
  · simp only [MullinTriangulation.step]
    split
    · split_ifs
      · exact List.prefix_refl _
      · exact ⟨[false], rfl⟩
    · exact ⟨[false], rfl⟩

theorem ofWalk_vred_prefix_snoc (xs : List Step) (x : Step) :
    (MullinTriangulation.ofWalk xs).vred <+: (MullinTriangulation.ofWalk (xs ++ [x])).vred := by
  rw [ofWalk_append_singleton]
  exact step_vred_prefix _ _ _

/-- (S1) Vertex colours are stable under extending the prefix: every step only appends to `vred`. -/
theorem vred_prefix_mono (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) :
    (MullinTriangulation.ofWalk (prefixList Z m)).vred <+:
      (MullinTriangulation.ofWalk (prefixList Z n)).vred := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, prefixList_succ]
    exact (ih (Nat.le_add_right _ _)).trans (ofWalk_vred_prefix_snoc _ _)

/-- `v` is a vertex of the finite map `m_{0,|xs|}`: a red vertex id of `t_{|xs|}` (`0` is always red). -/
def IsVert (xs : List Step) (v : ℕ) : Prop :=
  v = 0 ∨ (MullinTriangulation.ofWalk xs).vred[v]? = some true

theorem isVert_mono (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {v : ℕ}
    (hv : IsVert (prefixList Z m) v) : IsVert (prefixList Z n) v := by
  rcases hv with hv | hv
  · exact Or.inl hv
  · right
    obtain ⟨t, ht⟩ := vred_prefix_mono Z h
    have hlt : v < (MullinTriangulation.ofWalk (prefixList Z m)).vred.length :=
      (List.getElem?_eq_some_iff.1 hv).1
    rw [← ht, List.getElem?_append_left hlt]
    exact hv

theorem isVert_iff_of_vred_getElem (xs : List Step) (v : ℕ) :
    IsVert xs v ↔ v = 0 ∨ (MullinTriangulation.ofWalk xs).vred[v]? = some true := Iff.rfl

/-- Every vertex of the infinite map is a vertex of all sufficiently late stages. -/
theorem FutureVertex.exists_isVert (Z : ℕ → Step) (a : FutureVertex Z) :
    ∃ n₀, ∀ n ≥ n₀, IsVert (prefixList Z n) a.val := by
  rcases a.property with h | ⟨n₀, h⟩
  · exact ⟨0, fun n _ => Or.inl h⟩
  · exact ⟨n₀, fun n hn => isVert_mono Z hn (Or.inr h)⟩

/-- Vertices of a stage with an id inside `vred` are vertices of the infinite map. -/
theorem MullinVertex.isVert (xs : List Step) (v : MullinVertex xs) : IsVert xs v.val := v.property

/-! ### The cut vertex `u_n` is red -/

/-- `u_n` is a red vertex of `t_n`: `u_red`. -/
theorem u_red (xs : List Step) :
    (MullinTriangulation.ofWalk xs).vred[(MullinTriangulation.ofWalk xs).u]? = some true := by
  have hs := ofWalk_wf xs
  have h1 := hs.act_tail_red
  have h2 : (MullinTriangulation.ofWalk xs).u < (MullinTriangulation.ofWalk xs).vred.length :=
    hs.dtail_lt hs.act_lt
  have h3 : (MullinTriangulation.ofWalk xs).vred[(MullinTriangulation.ofWalk xs).u]! = true := h1
  rw [getElem!_pos (MullinTriangulation.ofWalk xs).vred (MullinTriangulation.ofWalk xs).u h2] at h3
  rw [List.getElem?_eq_getElem h2, h3]

theorem isVert_u (xs : List Step) : IsVert xs (MullinTriangulation.ofWalk xs).u :=
  Or.inr (u_red xs)

/-- `u_n` as a vertex of `m_{0,∞}` (red at stage `n`). -/
noncomputable def uVert (Z : ℕ → Step) (n : ℕ) : FutureVertex Z :=
  if h : (MullinTriangulation.ofWalk (prefixList Z n)).vred[(MullinTriangulation.ofWalk
      (prefixList Z n)).u]? = some true then ⟨_, Or.inr ⟨n, h⟩⟩ else ⟨0, Or.inl rfl⟩

theorem uVert_val (Z : ℕ → Step) (n : ℕ) :
    (uVert Z n).val = (MullinTriangulation.ofWalk (prefixList Z n)).u := by
  simp [uVert, u_red]

theorem isVert_uVert (Z : ℕ → Step) (n : ℕ) : IsVert (prefixList Z n) (uVert Z n).val := by
  rw [uVert_val]; exact isVert_u _

/-! ### Existence of `x_k` -/

theorem xVertex_nat_eq (Z : ℕ → Step) {j n : ℕ} (hj : j ≠ 0) (hn : hitTimeR Z j = some n) :
    xVertex Z (j : ℤ) = some (uVert Z n) := by
  simp only [xVertex, hj, hn, Option.bind_some, ite_false]
  simp [uVert, u_red]

theorem xVertex_negSucc_eq (Z : ℕ → Step) {j n : ℕ} (hn : hitTimeL Z (j + 1) = some n) :
    xVertex Z (Int.negSucc j) = some (uVert Z n) := by
  simp only [xVertex, hn, Option.bind_some]
  simp [uVert, u_red]

theorem xVertex_zero (Z : ℕ → Step) : xVertex Z 0 = some ⟨0, Or.inl rfl⟩ := by
  simp [xVertex]

theorem xVertex_nat_isSome_iff (Z : ℕ → Step) {j : ℕ} (hj : j ≠ 0) :
    (xVertex Z (j : ℤ)).isSome ↔ (hitTimeR Z j).isSome := by
  cases h : hitTimeR Z j with
  | none => simp [xVertex, hj, h]
  | some n => simp [xVertex_nat_eq Z hj h]

theorem xVertex_negSucc_isSome_iff (Z : ℕ → Step) (j : ℕ) :
    (xVertex Z (Int.negSucc j)).isSome ↔ (hitTimeL Z (j + 1)).isSome := by
  cases h : hitTimeL Z (j + 1) with
  | none => simp [xVertex, h]
  | some n => simp [xVertex_negSucc_eq Z h]

/-- `x_k` exists iff the corresponding hitting time is finite (`k ≠ 0`); `x_0` always exists. -/
theorem xVertex_isSome_iff (Z : ℕ → Step) (k : ℤ) :
    (xVertex Z k).isSome ↔
      k = 0 ∨ (0 < k ∧ (hitTimeR Z k.toNat).isSome) ∨ (k < 0 ∧ (hitTimeL Z (-k).toNat).isSome) := by
  rcases k with j | j
  · by_cases hj : j = 0
    · subst hj; simp [xVertex]
    · have h1 : (0 : ℤ) < Int.ofNat j := (show (0:ℤ) < (j:ℤ) by exact_mod_cast Nat.pos_of_ne_zero hj)
      have h2 : Int.ofNat j ≠ 0 := h1.ne'
      have h3 : ¬ (Int.ofNat j < 0) := not_lt.2 h1.le
      have h4 : (Int.ofNat j).toNat = j := rfl
      rw [h4]
      simp only [h2, h1, h3, false_or, true_and, false_and, or_false]
      exact xVertex_nat_isSome_iff Z hj
  · have h2 : Int.negSucc j ≠ 0 := by omega
    have h3 : ¬ (0 < Int.negSucc j) := by omega
    have h4 : Int.negSucc j < 0 := by omega
    have h5 : (-Int.negSucc j).toNat = j + 1 := by omega
    rw [h5]
    simp only [h2, h3, h4, false_or, false_and, true_and, false_or]
    exact xVertex_negSucc_isSome_iff Z j

/-! ### Arrows of the infinite map -/

/-- `a → b` is an arrow of `(m_{0,|xs|}, E)`: an oriented dart of the stage `xs` with tail `a`, head `b`. -/
def Arr (xs : List Step) (a b : ℕ) : Prop :=
  ∃ x ∈ orientation xs, (MullinTriangulation.ofWalk xs).tailM x = a ∧
    (MullinTriangulation.ofWalk xs).headM x = b

/-- Arrows of the infinite map are the arrows at some finite stage. -/
theorem nonempty_hom_iff (Z : ℕ → Step) (a b : FutureVertex Z) :
    Nonempty (a ⟶ b) ↔ ∃ n, Arr (prefixList Z n) a.val b.val := by
  constructor
  · rintro ⟨⟨x, n, h1, h2, h3⟩⟩
    exact ⟨n, x, h1, h2, h3⟩
  · rintro ⟨n, x, h1, h2, h3⟩
    exact ⟨⟨x, n, h1, h2, h3⟩⟩

/-- The vertex `v` of the stage `n` as a vertex of the infinite map. -/
def stageEmb (Z : ℕ → Step) (n : ℕ) (v : MullinVertex (prefixList Z n)) : FutureVertex Z :=
  ⟨v.val, by
    rcases v.property with h | h
    · exact Or.inl h
    · exact Or.inr ⟨n, h⟩⟩

@[simp] theorem stageEmb_val (Z : ℕ → Step) (n : ℕ) (v : MullinVertex (prefixList Z n)) :
    (stageEmb Z n v).val = v.val := rfl

theorem stageEmb_injective (Z : ℕ → Step) (n : ℕ) : Function.Injective (stageEmb Z n) := by
  intro a b h
  cases a; cases b
  simpa [stageEmb] using congrArg FutureVertex.val h

/-- The stage quiver embeds in the infinite quiver (identity on dart ids). -/
def stageFunctor (Z : ℕ → Step) (n : ℕ) :
    MullinVertex (prefixList Z n) ⥤q FutureVertex Z where
  obj := stageEmb Z n
  map := fun {_ _} f => ⟨f.1, n, f.2.1, f.2.2.1, f.2.2.2⟩

@[simp] theorem stageFunctor_obj (Z : ℕ → Step) (n : ℕ) (v : MullinVertex (prefixList Z n)) :
    (stageFunctor Z n).obj v = stageEmb Z n v := rfl

@[simp] theorem stageFunctor_map_val (Z : ℕ → Step) (n : ℕ) {a b : MullinVertex (prefixList Z n)}
    (f : a ⟶ b) : ((stageFunctor Z n).map f).1 = f.1 := rfl

theorem arr_of_hom (xs : List Step) {a b : MullinVertex xs} (f : a ⟶ b) : Arr xs a.val b.val :=
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩

/-! ### Stopping-time dependence of the hitting times -/

theorem prefixList_congr {Z Z' : ℕ → Step} {n : ℕ} (h : ∀ i < n, Z i = Z' i) :
    prefixList Z n = prefixList Z' n := by
  unfold prefixList
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.1 hi)

theorem walkAt_congr {Z Z' : ℕ → Step} {n : ℕ} (h : ∀ i < n, Z i = Z' i) :
    walkAt Z n = walkAt Z' n := by
  unfold walkAt; rw [prefixList_congr h]

theorem hitTimeL_eq_some_iff (Z : ℕ → Step) (k n : ℕ) :
    hitTimeL Z k = some n ↔
      (walkAt Z n).1 = -(k : ℤ) ∧ ∀ j < n, (walkAt Z j).1 ≠ -(k : ℤ) := by
  unfold hitTimeL
  by_cases h : ∃ m, (walkAt Z m).1 = -(k : ℤ)
  · simp only [h, dite_true, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm (Nat.find_min' h h1)
        (not_lt.1 fun hlt => h2 _ hlt (Nat.find_spec h))
  · simp only [h, dite_false]
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun h1 => absurd ⟨n, h1⟩ h

theorem hitTimeR_eq_some_iff (Z : ℕ → Step) (k n : ℕ) :
    hitTimeR Z k = some n ↔
      (walkAt Z n).2 = -(k : ℤ) ∧ ∀ j < n, (walkAt Z j).2 ≠ -(k : ℤ) := by
  unfold hitTimeR
  by_cases h : ∃ m, (walkAt Z m).2 = -(k : ℤ)
  · simp only [h, dite_true, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm (Nat.find_min' h h1)
        (not_lt.1 fun hlt => h2 _ hlt (Nat.find_spec h))
  · simp only [h, dite_false]
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun h1 => absurd ⟨n, h1⟩ h

theorem hitTimeL_eq_none_iff (Z : ℕ → Step) (k : ℕ) :
    hitTimeL Z k = none ↔ ∀ n, (walkAt Z n).1 ≠ -(k : ℤ) := by
  unfold hitTimeL
  by_cases h : ∃ m, (walkAt Z m).1 = -(k : ℤ)
  · simp only [h, dite_true]; simp only [reduceCtorEq, false_iff, not_forall, not_not]; exact h
  · simp only [h, dite_false]; simpa using h

theorem hitTimeR_eq_none_iff (Z : ℕ → Step) (k : ℕ) :
    hitTimeR Z k = none ↔ ∀ n, (walkAt Z n).2 ≠ -(k : ℤ) := by
  unfold hitTimeR
  by_cases h : ∃ m, (walkAt Z m).2 = -(k : ℤ)
  · simp only [h, dite_true]; simp only [reduceCtorEq, false_iff, not_forall, not_not]; exact h
  · simp only [h, dite_false]; simpa using h

/-- `{hitTimeL Z k = some n}` depends only on the first `n` coordinates of `Z` (stopping time). -/
theorem hitTimeL_eq_some_congr {Z Z' : ℕ → Step} {n : ℕ} (h : ∀ i < n, Z i = Z' i) (k : ℕ) :
    hitTimeL Z k = some n ↔ hitTimeL Z' k = some n := by
  rw [hitTimeL_eq_some_iff, hitTimeL_eq_some_iff,
    walkAt_congr h]
  refine and_congr Iff.rfl (forall₂_congr fun j hj => ?_)
  rw [walkAt_congr (fun i hi => h i (hi.trans hj))]

/-- `{hitTimeR Z k = some n}` depends only on the first `n` coordinates of `Z`. -/
theorem hitTimeR_eq_some_congr {Z Z' : ℕ → Step} {n : ℕ} (h : ∀ i < n, Z i = Z' i) (k : ℕ) :
    hitTimeR Z k = some n ↔ hitTimeR Z' k = some n := by
  rw [hitTimeR_eq_some_iff, hitTimeR_eq_some_iff,
    walkAt_congr h]
  refine and_congr Iff.rfl (forall₂_congr fun j hj => ?_)
  rw [walkAt_congr (fun i hi => h i (hi.trans hj))]

end DirectedUST.Mullin
