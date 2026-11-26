module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-!
# Blocks of coordinates of a finite product measure (packet T10)

For a probability measure `ν` on a finite discrete space `α` and
`μ = Measure.pi (fun _ : Fin M => ν)`:

* `blockAt i m h ω`: the block `ω_i, …, ω_{i+m-1}` of a configuration `ω : Fin M → α`;
* `map_blockAt`: the block marginal `μ.map (blockAt i m h) = Measure.pi (fun _ : Fin m => ν)`;
* `measure_inter_of_depOn`: events depending on disjoint sets of coordinates are independent;
* `measure_blocks`: for `N * K ≤ M`, the `N` consecutive blocks of length `K` lie in `A` with
  probability `(ν^K A)^N`.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory

section Coord

variable {α : Type*} [MeasurableSpace α]

/-- Coordinates of the product measure are independent. -/
theorem iIndepFun_piCoord (ν : Measure α) [IsProbabilityMeasure ν] (M : ℕ) :
    iIndepFun (fun (j : Fin M) (ω : Fin M → α) => ω j) (Measure.pi fun _ : Fin M => ν) := by
  have := iIndepFun_pi (μ := fun _ : Fin M => ν) (X := fun _ => (id : α → α))
    (fun _ => aemeasurable_id)
  simpa using this


/-- The block of `m` consecutive coordinates of `ω : Fin M → α` starting at `i`. -/
def blockAt {M : ℕ} (i m : ℕ) (h : i + m ≤ M) (ω : Fin M → α) : Fin m → α :=
  fun k => ω ⟨i + k, by omega⟩

/-- The block marginal of a product measure is the product measure on the block. -/
theorem map_blockAt (ν : Measure α) [IsProbabilityMeasure ν] {M : ℕ} (i m : ℕ)
    (h : i + m ≤ M) :
    (Measure.pi fun _ : Fin M => ν).map (blockAt i m h) = Measure.pi fun _ : Fin m => ν := by
  have hind := (iIndepFun_piCoord ν M).precomp
    (g := fun k : Fin m => (⟨i + k, by omega⟩ : Fin M)) (fun a b hab => by
      simpa [Fin.ext_iff] using hab)
  have hl : ∀ k : Fin m, HasLaw (fun ω : Fin M → α => ω ⟨i + k, by omega⟩) ν
      (Measure.pi fun _ : Fin M => ν) := fun k =>
    ⟨(measurable_pi_apply _).aemeasurable,
      (measurePreserving_eval (fun _ : Fin M => ν) ⟨i + k, by omega⟩).map_eq⟩
  exact (hind.hasLaw_pi (μ := fun _ : Fin m => ν) hl).map_eq

end Coord

section Generic

variable {α : Type*} [MeasurableSpace α] [Finite α] [DiscreteMeasurableSpace α]

theorem measurable_blockAt {M : ℕ} (i m : ℕ) (h : i + m ≤ M) :
    Measurable (blockAt (α := α) i m h) :=
  Measurable.of_discrete

/-- Event depending only on the coordinates in `S`. -/
def DepOn {M : ℕ} (S : Finset (Fin M)) (E : Set (Fin M → α)) : Prop :=
  ∀ ω ω' : Fin M → α, (∀ i ∈ S, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E)

/-- Events depending on disjoint sets of coordinates are independent under a product measure. -/
theorem measure_inter_of_depOn (ν : Measure α) [IsProbabilityMeasure ν] {M : ℕ}
    {S T : Finset (Fin M)} (hST : Disjoint S T) {E F : Set (Fin M → α)}
    (hE : DepOn S E) (hF : DepOn T F) :
    (Measure.pi fun _ : Fin M => ν) (E ∩ F) =
      (Measure.pi fun _ : Fin M => ν) E * (Measure.pi fun _ : Fin M => ν) F := by
  have hind := (iIndepFun_piCoord ν M).indepFun_finset S T hST (fun _ => measurable_pi_apply _)
  have e1 : E = (fun (a : Fin M → α) (i : S) => a i) ⁻¹'
      ((fun (a : Fin M → α) (i : S) => a i) '' E) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro h; exact ⟨ω, h, rfl⟩
    · rintro ⟨ω', h', he⟩
      exact (hE ω' ω (fun i hi => by simpa using congrFun he ⟨i, hi⟩)).mp h'
  have e2 : F = (fun (a : Fin M → α) (i : T) => a i) ⁻¹'
      ((fun (a : Fin M → α) (i : T) => a i) '' F) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro h; exact ⟨ω, h, rfl⟩
    · rintro ⟨ω', h', he⟩
      exact (hF ω' ω (fun i hi => by simpa using congrFun he ⟨i, hi⟩)).mp h'
  have := hind.measure_inter_preimage_eq_mul
    ((fun (a : Fin M → α) (i : S) => a i) '' E) ((fun (a : Fin M → α) (i : T) => a i) '' F)
    (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)
  rw [← e1, ← e2] at this
  exact this

theorem block_end_le {N K a : ℕ} (ha : a < N) : a * K + K ≤ N * K := by
  nlinarith

/-- `N` consecutive blocks of length `K` of a product measure all lie in `A` with probability
`(ν^K A)^N`. -/
theorem measure_blocks (ν : Measure α) [IsProbabilityMeasure ν] {M : ℕ} (N K : ℕ)
    (hNK : N * K ≤ M) (A : Set (Fin K → α)) :
    (Measure.pi fun _ : Fin M => ν)
        {ω | ∀ (a : ℕ) (ha : a < N),
          blockAt (a * K) K ((block_end_le ha).trans hNK) ω ∈ A} =
      ((Measure.pi fun _ : Fin K => ν) A) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hNK' : N * K ≤ M := le_trans (Nat.mul_le_mul_right K (Nat.le_succ N)) hNK
    have hblk : (Measure.pi fun _ : Fin M => ν)
        {ω | blockAt (N * K) K (le_trans (block_end_le (Nat.lt_succ_self N)) hNK) ω ∈ A} =
        (Measure.pi fun _ : Fin K => ν) A := by
      rw [← map_blockAt ν (N * K) K (le_trans (block_end_le (Nat.lt_succ_self N)) hNK),
        Measure.map_apply (measurable_blockAt _ _ _) MeasurableSet.of_discrete]
      rfl
    have hsplit : {ω : Fin M → α | ∀ (a : ℕ) (ha : a < N + 1),
        blockAt (a * K) K ((block_end_le ha).trans hNK) ω ∈ A} =
        {ω | ∀ (a : ℕ) (ha : a < N),
          blockAt (a * K) K ((block_end_le ha).trans hNK') ω ∈ A} ∩
        {ω | blockAt (N * K) K (le_trans (block_end_le (Nat.lt_succ_self N)) hNK) ω ∈ A} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨fun a ha => h a (Nat.lt_succ_of_lt ha), h N (Nat.lt_succ_self N)⟩
      · rintro ⟨h1, h2⟩ a ha
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | rfl
        · exact h1 a h
        · exact h2
    rw [hsplit, measure_inter_of_depOn ν (S := Finset.univ.filter fun i : Fin M => i.val < N * K)
      (T := Finset.univ.filter fun i : Fin M => N * K ≤ i.val ∧ i.val < N * K + K) ?_ ?_ ?_,
      ih hNK', hblk, pow_succ]
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      omega
    · intro ω ω' h
      simp only [Set.mem_ofPred_eq]
      refine forall_congr' fun a => forall_congr' fun ha => ?_
      have : blockAt (a * K) K ((block_end_le ha).trans hNK') ω =
          blockAt (a * K) K ((block_end_le ha).trans hNK') ω' := by
        funext k
        simp only [blockAt]
        apply h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := block_end_le (K := K) ha
        have := k.2
        omega
      rw [this]
    · intro ω ω' h
      simp only [Set.mem_ofPred_eq]
      have : blockAt (N * K) K (le_trans (block_end_le (Nat.lt_succ_self N)) hNK) ω =
          blockAt (N * K) K (le_trans (block_end_le (Nat.lt_succ_self N)) hNK) ω' := by
        funext k
        simp only [blockAt]
        apply h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := k.2
        omega
      rw [this]

end Generic

end DirectedUST.Internal.Thm110
