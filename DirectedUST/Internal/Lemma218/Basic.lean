module

public import DirectedUST.Internal.Prop35.Reversal
public import DirectedUST.Frozen.Boltzmann.IsA
public import DirectedUST.Frozen.Boltzmann.TauOf
public import DirectedUST.Frozen.Boltzmann.EEvent
public import DirectedUST.Frozen.Boltzmann.IsTauCandidate
public import DirectedUST.Frozen.Boltzmann.IsMinOver
public import DirectedUST.Frozen.Boltzmann.FirstPassage
public import DirectedUST.Frozen.Boltzmann.InstMeasurableSpaceListStep

/-!
# Lemma 2.18: walk-level facts

Deterministic facts on the walk `Z` used for the corrected Lemma 2.18 (erratum E1): the time
`τ` is the first `m + 1` such that step `m` is `n1` taken at a simultaneous weak running minimum
(`Hit`), the event `E_{ℓ,r}` is the union over `m` of the events `G ℓ r · m`, the first-passage
walks are those with `G ℓ r (extW w) |w|`, and `IsA` is expressed through `walkAt`.  Also the
cylinder probabilities `walkLaw (Cyl w) = 4^{-|w|}`.
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal.Lemma218

theorem walkAt_zero (Z : ℕ → Step) : walkAt Z 0 = (0, 0) := by
  simp [walkAt, prefixList, walkPos]

theorem walkAt_succ (Z : ℕ → Step) (n : ℕ) :
    walkAt Z (n + 1) =
      ((walkAt Z n).1 + (Z n).vec.1, (walkAt Z n).2 + (Z n).vec.2) := by
  rw [Prop35.walkAt_eq_sum, Prop35.walkAt_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ]

theorem walkAt_succ_fst (Z : ℕ → Step) (n : ℕ) :
    (walkAt Z (n + 1)).1 = (walkAt Z n).1 + (Z n).vec.1 := by rw [walkAt_succ]

theorem walkAt_succ_snd (Z : ℕ → Step) (n : ℕ) :
    (walkAt Z (n + 1)).2 = (walkAt Z n).2 + (Z n).vec.2 := by rw [walkAt_succ]

theorem prefixList_congr {Z Z' : ℕ → Step} {n : ℕ} (h : ∀ i < n, Z i = Z' i) :
    prefixList Z n = prefixList Z' n := by
  unfold prefixList
  exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem walkAt_congr {Z Z' : ℕ → Step} {n j : ℕ} (h : ∀ i < n, Z i = Z' i) (hj : j ≤ n) :
    walkAt Z j = walkAt Z' j := by
  unfold walkAt
  rw [prefixList_congr (n := j) fun i hi => h i (by omega)]

theorem prefixList_succ (Z : ℕ → Step) (n : ℕ) :
    prefixList Z (n + 1) = prefixList Z n ++ [Z n] := by
  simp [prefixList, List.range_succ]

theorem length_prefixList (Z : ℕ → Step) (n : ℕ) : (prefixList Z n).length = n := by
  simp [prefixList]

/-- The `i`-th letter of a prefix. -/
theorem prefixList_getD {Z : ℕ → Step} {n i : ℕ} {w : List Step} (h : prefixList Z n = w)
    (hi : i < n) : Z i = w.getD i Step.n1 := by
  subst h
  simp [prefixList, hi]

/-- Extension of a finite word by `n1` forever. -/
def extW (w : List Step) : ℕ → Step := fun i => w.getD i Step.n1

theorem prefixList_extW (w : List Step) : prefixList (extW w) w.length = w := by
  unfold prefixList extW
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [h1]

theorem extW_length (w : List Step) : extW w w.length = Step.n1 := by
  simp [extW]

theorem vec_fst_eq_neg_one {s : Step} (h : s.vec.1 = -1) : s = Step.n1 := by
  cases s <;> simp_all [Step.vec]

/-! ### Positions along a prefix -/

theorem walkPos_snoc (xs : List Step) (x : Step) :
    walkPos (xs ++ [x]) = walkPos xs ++
      [(((walkPos xs).getLastD (0, 0)).1 + x.vec.1,
        ((walkPos xs).getLastD (0, 0)).2 + x.vec.2)] := by
  unfold walkPos
  rw [List.scanl_append]
  simp [List.getLastD_eq_getLast?, List.getLast?_scanl]

theorem mem_walkPos_prefixList (Z : ℕ → Step) (m : ℕ) (p : ℤ × ℤ) :
    p ∈ walkPos (prefixList Z m) ↔ ∃ j ≤ m, walkAt Z j = p := by
  induction m with
  | zero => simp [prefixList, walkPos, walkAt_zero, eq_comm]
  | succ m ih =>
    rw [prefixList_succ, walkPos_snoc, List.mem_append, ih]
    have hw : walkAt Z m = (walkPos (prefixList Z m)).getLastD (0, 0) := rfl
    simp only [List.mem_singleton]
    rw [← hw, ← walkAt_succ]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨m + 1, le_rfl, h.symm⟩
    · rintro ⟨j, hj, h⟩
      by_cases hjm : j ≤ m
      · exact Or.inl ⟨j, hjm, h⟩
      · have : j = m + 1 := by omega
        subst this
        exact Or.inr h.symm

theorem isA_prefixList_iff (ℓ r m : ℕ) (Z : ℕ → Step) :
    IsA ℓ r (prefixList Z m) ↔ walkAt Z m = (-(ℓ : ℤ), -(r : ℤ)) ∧
      ∀ j ≤ m, -(ℓ : ℤ) ≤ (walkAt Z j).1 ∧ -(r : ℤ) ≤ (walkAt Z j).2 := by
  unfold IsA
  change walkAt Z m = _ ∧ _ ↔ _
  refine and_congr Iff.rfl ?_
  constructor
  · intro h j hj
    exact h _ ((mem_walkPos_prefixList Z m _).2 ⟨j, hj, rfl⟩)
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := (mem_walkPos_prefixList Z m p).1 hp
    exact h j hj

/-! ### Cylinders -/

/-- The cylinder of a finite word. -/
def Cyl (w : List Step) : Set (ℕ → Step) := {ω | prefixList ω w.length = w}

theorem mem_cyl {w : List Step} {ω : ℕ → Step} : ω ∈ Cyl w ↔ prefixList ω w.length = w := Iff.rfl

theorem depsBelow_cyl (w : List Step) : DepsBelow w.length (Cyl w) := by
  intro ω ω' h
  rw [mem_cyl, mem_cyl, prefixList_congr h]

theorem measurableSet_cyl (w : List Step) : MeasurableSet (Cyl w) :=
  Prop35.measurableSet_of_depsBelow (depsBelow_cyl w)

theorem cyl_append_singleton (w : List Step) (s : Step) :
    Cyl (w ++ [s]) = Cyl w ∩ shiftN w.length ⁻¹' {Z | Z 0 = s} := by
  ext ω
  simp only [mem_cyl, List.length_append, List.length_singleton, prefixList_succ, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_ofPred_eq, shiftN, add_zero]
  constructor
  · intro h
    have := List.append_inj h (by simp [length_prefixList])
    simpa using this
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem walkLaw_cyl (w : List Step) : walkLaw (Cyl w) = 4⁻¹ ^ w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    have : Cyl [] = Set.univ := by ext ω; simp [mem_cyl, prefixList]
    simp [this]
  | append_singleton w s ih =>
    rw [cyl_append_singleton, Prop35.walkLaw_inter_shift (depsBelow_cyl w)
      (show MeasurableSet {Z : ℕ → Step | Z 0 = s} from
        (measurableSet_singleton s).preimage (measurable_pi_apply 0)), ih,
      Prop35.walkLaw_eval_zero]
    simp [pow_succ]

end DirectedUST.Internal.Lemma218
