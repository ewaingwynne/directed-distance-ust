/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Infrastructure.Walk.StrongMarkov
public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Walk.InstMeasurableSingletonClassStep
public import DirectedUST.Frozen.Walk.InstFintypeStep

/-!
# Functions of the prefix read at a coordinate stopping time are measurable

For an `ℕ∞`-valued coordinate stopping time `τ` of the walk `ℕ → Step` (`{τ = n}` depends only on the
coordinates `< n`), an event `{τ ≠ ⊤ ∧ p (prefixList ω τ)}` is measurable for every predicate `p` on
lists (`measurableSet_stopped`), and `ω ↦ f (prefixList ω τ)` (default value on `{τ = ⊤}`) is
measurable for every countable-valued `f` (`measurable_stopped`).
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Infrastructure.Walk

namespace DirectedUST.Infrastructure.Walk

/-- The cell `{τ = n} ∩ {p (prefixList ω n)}` depends only on the first `n` coordinates. -/
theorem depsBelow_stopped_cell {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ)
    (p : List Step → Prop) (n : ℕ) :
    DepsBelow n ({ω | τ ω = n} ∩ {ω | p (prefixList ω n)}) := by
  intro ω ω' h
  have hp : prefixList ω n = prefixList ω' n := by
    unfold prefixList
    exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hp]
  exact and_congr (hτ n ω ω' h) Iff.rfl

/-- Events about the prefix read at a stopping time are measurable. -/
theorem measurableSet_stopped {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ)
    (p : List Step → Prop) :
    MeasurableSet {ω | τ ω ≠ ⊤ ∧ p (prefixList ω (τ ω).toNat)} := by
  have : {ω | τ ω ≠ ⊤ ∧ p (prefixList ω (τ ω).toNat)} =
      ⋃ n : ℕ, ({ω | τ ω = n} ∩ {ω | p (prefixList ω n)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨h, hp⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
      refine ⟨n, hn.symm, ?_⟩
      rw [← hn] at hp; simpa using hp
    · rintro ⟨n, h, hp⟩
      refine ⟨by rw [h]; exact ENat.natCast_ne_top n, ?_⟩
      rw [h]; simpa using hp
  rw [this]
  exact MeasurableSet.iUnion fun n => (depsBelow_stopped_cell hτ p n).measurableSet

/-- A function of the prefix read at a coordinate stopping time is measurable. -/
theorem measurable_stopped {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ) (f : List Step → β) (d : β) :
    Measurable fun ω => if τ ω = ⊤ then d else f (prefixList ω (τ ω).toNat) := by
  refine measurable_to_countable' fun b => ?_
  have : (fun ω => if τ ω = ⊤ then d else f (prefixList ω (τ ω).toNat)) ⁻¹' {b} =
      {ω | τ ω ≠ ⊤ ∧ f (prefixList ω (τ ω).toNat) = b} ∪ ({ω | τ ω = ⊤} ∩ {_ω | d = b}) := by
    ext ω
    by_cases h : τ ω = ⊤ <;> simp [h]
  rw [this]
  exact (measurableSet_stopped hτ (fun xs => f xs = b)).union
    (hτ.measurableSet_top.inter (MeasurableSet.const _))

end DirectedUST.Infrastructure.Walk
