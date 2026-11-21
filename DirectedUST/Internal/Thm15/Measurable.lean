/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Frozen.Future.IsBusemann
public import DirectedUST.Frozen.MullinMap.MullinVertex_dist
public import DirectedUST.Frozen.Future.XVertex
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Internal.Section3.Lemma34
public import DirectedUST.Infrastructure.Walk.StrongMarkov
public import DirectedUST.Infrastructure.Walk.StoppedMeasurable
public import DirectedUST.Infrastructure.Mullin.Infinite.Prefix

/-!
# A measurable version of the Busemann function (packet INF-A7, part 1)

`m1 ω k` is the first index `j` with `T_j < ∞` such that `x_k` is a vertex of `m_{0,T_j}`; `busemannFn`
is `d(x_k, u_T) - d(x_0, u_T)` at stage `T = T_{m1 ω k}` computed with the frozen finite distance
`MullinVertex.dist`, and `0` if `x_k` does not exist.  All choices are by `Nat.find`.

* `exists_good_of_infinite`: when `S` is infinite and `x_k` exists, the defining `∃` of `m1` holds, so
  `m1` is a genuine first index (`good_m1`, `not_good_of_lt_m1`);
* `measurable_busemannFn`: `ω ↦ busemannFn ω` is measurable for the product σ-algebra on `ℤ → ℤ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open DirectedUST DirectedUST.Internal DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

open Classical in
/-- the choice `m₁(k)`: first index `j` with `T_j < ∞` such that `x_k` is a vertex of `m_{0,T_j}`
(x_0 always is). -/
noncomputable def m1 (ω : ℕ → Step) (k : ℤ) : ℕ :=
  if h : ∃ j : ℕ, srmTime j ω ≠ ⊤ ∧ ∃ a, xVertex ω k = some a ∧
      (a.val = 0 ∨ (MullinTriangulation.ofWalk (prefixList ω (srmTime j ω).toNat)).vred[a.val]? = some true)
  then Nat.find h else 0

open Classical in
/-- `X(k) = d(x_k, u_T) - d(x_0, u_T)` at stage `T = T_{m₁(k)}`, computed with the frozen finite
distance `MullinVertex.dist` -/
noncomputable def busemannFn (ω : ℕ → Step) (k : ℤ) : ℤ :=
  let T := (srmTime (m1 ω k) ω).toNat
  let xs := prefixList ω T
  match xVertex ω k with
  | none => 0
  | some a =>
    ((MullinVertex.dist xs a.val (MullinTriangulation.ofWalk xs).u).getD 0 : ℤ) -
      ((MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u).getD 0 : ℤ)

/-- The predicate whose first witness is `m1`: `T_j < ∞` and `x_k` is a vertex of `m_{0,T_j}`. -/
def Good (k : ℤ) (j : ℕ) (ω : ℕ → Step) : Prop :=
  srmTime j ω ≠ ⊤ ∧ ∃ a, xVertex ω k = some a ∧
      (a.val = 0 ∨ (MullinTriangulation.ofWalk (prefixList ω (srmTime j ω).toNat)).vred[a.val]? =
        some true)

/-- Every index with `T_j < ∞` large enough is good, hence `m1` is well defined. -/
theorem exists_good_of_infinite {ω : ℕ → Step} (hS : (simultaneousRunningMinTimes ω).Infinite)
    {k : ℤ} (hx : (xVertex ω k).isSome) : ∃ j, Good k j ω := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hx
  rcases a.property with h0 | ⟨n₀, hn₀⟩
  · exact ⟨0, by simp [srmTime_zero], a, ha, Or.inl h0⟩
  · refine ⟨n₀ + 1, ?_⟩
    have hT := srmTime_succ_eq_nth hS n₀
    have hle : n₀ ≤ Nat.nth (· ∈ simultaneousRunningMinTimes ω) n₀ :=
      (Nat.nth_strictMono hS).id_le n₀
    refine ⟨by rw [hT]; exact ENat.natCast_ne_top _, a, ha, ?_⟩
    rw [hT, ENat.toNat_natCast]
    exact Mullin.isVert_mono ω hle (Or.inr hn₀ : Mullin.IsVert (prefixList ω n₀) a.val)

theorem m1_eq_iff (ω : ℕ → Step) (k : ℤ) (j : ℕ) :
    m1 ω k = j ↔ (Good k j ω ∧ ∀ i < j, ¬ Good k i ω) ∨ (j = 0 ∧ ∀ i, ¬ Good k i ω) := by
  classical
  unfold m1
  by_cases h : ∃ j : ℕ, srmTime j ω ≠ ⊤ ∧ ∃ a, xVertex ω k = some a ∧
      (a.val = 0 ∨ (MullinTriangulation.ofWalk (prefixList ω (srmTime j ω).toNat)).vred[a.val]? =
        some true)
  · simp only [h, dite_true]
    rw [Nat.find_eq_iff]
    constructor
    · intro hh; exact Or.inl hh
    · rintro (hh | ⟨_, hh⟩)
      · exact hh
      · exact absurd h (by simpa [Good] using hh)
  · simp only [h, dite_false]
    have hh : ∀ i, ¬ Good k i ω := fun i hi => h ⟨i, hi⟩
    constructor
    · rintro rfl; exact Or.inr ⟨rfl, hh⟩
    · rintro (⟨hg, _⟩ | ⟨rfl, _⟩)
      · exact absurd hg (hh j)
      · rfl

/-- On the good event, `T_{m1} < ∞` and `x_k` is a vertex of `m_{0,T_{m1}}`. -/
theorem good_m1 {ω : ℕ → Step} {k : ℤ} (h : ∃ j, Good k j ω) : Good k (m1 ω k) ω := by
  classical
  have h' : ∃ j : ℕ, srmTime j ω ≠ ⊤ ∧ ∃ a, xVertex ω k = some a ∧
      (a.val = 0 ∨ (MullinTriangulation.ofWalk (prefixList ω (srmTime j ω).toNat)).vred[a.val]? =
        some true) := h
  unfold m1
  simp only [h', dite_true]
  exact Nat.find_spec h'

/-- `m1` is minimal. -/
theorem not_good_of_lt_m1 {ω : ℕ → Step} {k : ℤ} (_h : ∃ j, Good k j ω) {i : ℕ}
    (hi : i < m1 ω k) : ¬ Good k i ω := by
  rcases (m1_eq_iff ω k (m1 ω k)).1 rfl with ⟨_, hmin⟩ | ⟨h0, _⟩
  · exact hmin i hi
  · omega

theorem srmTime_m1_ne_top (ω : ℕ → Step) (k : ℤ) : srmTime (m1 ω k) ω ≠ ⊤ ∨ m1 ω k = 0 := by
  by_cases h : ∃ j, Good k j ω
  · exact Or.inl (good_m1 h).1
  · right
    rcases (m1_eq_iff ω k (m1 ω k)).1 rfl with ⟨hg, _⟩ | ⟨h0, _⟩
    · exact absurd ⟨_, hg⟩ h
    · exact h0

theorem srmTime_m1_ne_top' (ω : ℕ → Step) (k : ℤ) : srmTime (m1 ω k) ω ≠ ⊤ := by
  rcases srmTime_m1_ne_top ω k with h | h
  · exact h
  · rw [h, srmTime_zero]; simp

/-! ### `x_k` as a function of the prefix at a stopping time -/

theorem isCoordStoppingTime_hitTimeL (k : ℕ) :
    IsCoordStoppingTime (fun Z : ℕ → Step => ((hitTimeL Z k).map (fun n : ℕ => (n : ℕ∞))).getD ⊤) := by
  intro n Z Z' h
  have key : ∀ W : ℕ → Step, ((hitTimeL W k).map (fun n : ℕ => (n : ℕ∞))).getD ⊤ = (n : ℕ∞) ↔
      hitTimeL W k = some n := by
    intro W
    cases hW : hitTimeL W k <;> simp [eq_comm]
  simp only [Set.mem_ofPred_eq, key]
  exact Mullin.hitTimeL_eq_some_congr h k

theorem isCoordStoppingTime_hitTimeR (k : ℕ) :
    IsCoordStoppingTime (fun Z : ℕ → Step => ((hitTimeR Z k).map (fun n : ℕ => (n : ℕ∞))).getD ⊤) := by
  intro n Z Z' h
  have key : ∀ W : ℕ → Step, ((hitTimeR W k).map (fun n : ℕ => (n : ℕ∞))).getD ⊤ = (n : ℕ∞) ↔
      hitTimeR W k = some n := by
    intro W
    cases hW : hitTimeR W k <;> simp [eq_comm]
  simp only [Set.mem_ofPred_eq, key]
  exact Mullin.hitTimeR_eq_some_congr h k

/-- The existence and the id of `x_k` are read at a stopping time. -/
theorem xVertex_stopped (k : ℤ) :
    ∃ (τ : (ℕ → Step) → ℕ∞) (f : List Step → ℕ), IsCoordStoppingTime τ ∧
      (∀ Z, (xVertex Z k).isSome ↔ τ Z ≠ ⊤) ∧
      ∀ Z a, xVertex Z k = some a → a.val = f (prefixList Z (τ Z).toNat) := by
  rcases k with j | j
  · by_cases hj : j = 0
    · subst hj
      refine ⟨fun _ => 0, fun _ => 0, fun n ω ω' _ => ?_, ?_, ?_⟩
      · simp
      · intro Z; simp [Mullin.xVertex_zero]
      · intro Z a ha
        simp [Mullin.xVertex_zero] at ha
        subst ha; rfl
    · refine ⟨_, fun xs => (MullinTriangulation.ofWalk xs).u, isCoordStoppingTime_hitTimeR j, ?_, ?_⟩
      · intro Z
        rw [Int.ofNat_eq_natCast, Mullin.xVertex_nat_isSome_iff Z hj]
        cases hZ : hitTimeR Z j <;> simp
      · intro Z a ha
        cases hZ : hitTimeR Z j with
        | none => simp [xVertex, hj, hZ] at ha
        | some n =>
          rw [Int.ofNat_eq_natCast, Mullin.xVertex_nat_eq Z hj hZ] at ha
          cases ha
          simp [Mullin.uVert_val]
  · refine ⟨_, fun xs => (MullinTriangulation.ofWalk xs).u, isCoordStoppingTime_hitTimeL (j + 1), ?_, ?_⟩
    · intro Z
      rw [Mullin.xVertex_negSucc_isSome_iff]
      cases hZ : hitTimeL Z (j + 1) <;> simp
    · intro Z a ha
      cases hZ : hitTimeL Z (j + 1) with
      | none => simp [xVertex, hZ] at ha
      | some n =>
        rw [Mullin.xVertex_negSucc_eq Z hZ] at ha
        cases ha
        simp [Mullin.uVert_val]

/-! ### Measurability -/

/-- the stage-`xs` value of the Busemann function at the vertex id `v` -/
noncomputable def stageValue (v : ℕ) (xs : List Step) : ℤ :=
  ((MullinVertex.dist xs v (MullinTriangulation.ofWalk xs).u).getD 0 : ℤ) -
    ((MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u).getD 0 : ℤ)

theorem measurableSet_good (k : ℤ) (j : ℕ) : MeasurableSet {ω | Good k j ω} := by
  obtain ⟨τ, f, hτ, hsome, hval⟩ := xVertex_stopped k
  have : {ω | Good k j ω} = ⋃ v : ℕ, ({ω | τ ω ≠ ⊤ ∧ f (prefixList ω (τ ω).toNat) = v} ∩
      {ω | srmTime j ω ≠ ⊤ ∧ (v = 0 ∨ (MullinTriangulation.ofWalk
        (prefixList ω (srmTime j ω).toNat)).vred[v]? = some true)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Good]
    constructor
    · rintro ⟨hT, a, ha, hv⟩
      have h1 : τ ω ≠ ⊤ := (hsome ω).1 (by simp [ha])
      exact ⟨a.val, ⟨h1, (hval ω a ha).symm⟩, hT, hv⟩
    · rintro ⟨v, ⟨h1, h2⟩, hT, hv⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((hsome ω).2 h1)
      have := hval ω a ha
      rw [h2] at this
      subst this
      exact ⟨hT, a, ha, hv⟩
  rw [this]
  exact MeasurableSet.iUnion fun v => (measurableSet_stopped hτ (fun xs => f xs = v)).inter
    (measurableSet_stopped (isCoordStoppingTime_srmTime j)
      (fun xs => v = 0 ∨ (MullinTriangulation.ofWalk xs).vred[v]? = some true))

theorem measurableSet_m1_eq (k : ℤ) (j : ℕ) : MeasurableSet {ω | m1 ω k = j} := by
  have : {ω | m1 ω k = j} = ({ω | Good k j ω} ∩ ⋂ i, ⋂ (_ : i < j), {ω | Good k i ω}ᶜ) ∪
      ({_ω | j = 0} ∩ ⋂ i, {ω | Good k i ω}ᶜ) := by
    ext ω
    simp [m1_eq_iff]
  rw [this]
  exact ((measurableSet_good k j).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => (measurableSet_good k i).compl)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun i => (measurableSet_good k i).compl))

theorem busemannFn_eq_stage {ω : ℕ → Step} {k : ℤ} {a : FutureVertex ω}
    (ha : xVertex ω k = some a) :
    busemannFn ω k = stageValue a.val (prefixList ω (srmTime (m1 ω k) ω).toNat) := by
  simp [busemannFn, ha, stageValue]

theorem measurable_busemannFn_apply (k : ℤ) : Measurable fun ω : ℕ → Step => busemannFn ω k := by
  obtain ⟨τ, f, hτ, hsome, hval⟩ := xVertex_stopped k
  refine measurable_to_countable' fun b => ?_
  have : (fun ω : ℕ → Step => busemannFn ω k) ⁻¹' {b} =
      (⋃ j : ℕ, ⋃ v : ℕ, ({ω | m1 ω k = j} ∩ {ω | τ ω ≠ ⊤ ∧ f (prefixList ω (τ ω).toNat) = v} ∩
        {ω | srmTime j ω ≠ ⊤ ∧ stageValue v (prefixList ω (srmTime j ω).toNat) = b})) ∪
      ({ω | τ ω = ⊤} ∩ {_ω | (0 : ℤ) = b}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hb
      by_cases h1 : τ ω = ⊤
      · right
        refine ⟨h1, ?_⟩
        have : xVertex ω k = none := by
          by_contra hne
          exact ((hsome ω).1 (Option.isSome_iff_ne_none.2 hne)) h1
        simpa [busemannFn, this] using hb
      · left
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((hsome ω).2 h1)
        refine ⟨m1 ω k, a.val, ⟨rfl, h1, (hval ω a ha).symm⟩, srmTime_m1_ne_top' ω k, ?_⟩
        rw [← busemannFn_eq_stage ha]; exact hb
    · rintro (⟨j, v, ⟨⟨hj, h1, h2⟩, hT, hb⟩⟩ | ⟨h1, hb⟩)
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((hsome ω).2 h1)
        have := hval ω a ha
        rw [h2] at this
        subst this
        subst hj
        rw [busemannFn_eq_stage ha]; exact hb
      · have : xVertex ω k = none := by
          by_contra hne
          exact ((hsome ω).1 (Option.isSome_iff_ne_none.2 hne)) h1
        simpa [busemannFn, this] using hb
  rw [this]
  refine (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun v => ?_).union
    (hτ.measurableSet_top.inter (MeasurableSet.const _))
  exact ((measurableSet_m1_eq k j).inter (measurableSet_stopped hτ (fun xs => f xs = v))).inter
    (measurableSet_stopped (isCoordStoppingTime_srmTime j) (fun xs => stageValue v xs = b))

theorem measurable_busemannFn : Measurable (fun ω : ℕ → Step => busemannFn ω) :=
  measurable_pi_iff.2 measurable_busemannFn_apply

end DirectedUST.Internal
