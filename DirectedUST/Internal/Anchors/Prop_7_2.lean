/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import DirectedUST.Frozen.Probability.IsCouplingSeq
public import DirectedUST.Frozen.Probability.CompEvent
public import DirectedUST.Frozen.Anchors.Lemma_7_3
public import DirectedUST.Infrastructure.KMT.Planar
public import DirectedUST.Internal.Prop72.Assembly

/-!
# Provider for `DirectedUST.prop_7_2`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Prop_7_2.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The coupling is the planar KMT coupling `exists_kmt_coupling` (non-vacuity witness of
`IsCouplingSeq` and `KMTMoment`).  By the sealed `lemma_7_3` the good event `E^n(c)` has probability
`1 - O(n^{-p})` for `c ≥ c₀(p)`, and `compEvent_of_goodEvent` (`Prop72/Assembly.lean`, steps (1)-(4))
shows `E^n(c) ⊆ CompEvent n (c ^ 3)` for `n ≥ 3`, `c ≥ 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

/-- Proposition 7.2 (`paper.txt:L4506-4530`): there is a sequence of couplings of `Z|[0,n]`, `Z̃|[0,n]` and `B|[0,n]`
such that for every `p > 0` there is `c_du > 0` with `P_n[CompEvent] = 1 - O_n(n^{-p})`. -/
theorem prop_7_2 :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R ∧
      ∀ p : ℝ, 0 < p → ∃ c : ℝ, 0 < c ∧
        (fun n : ℕ => (P n).real {ω | ¬ CompEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := by
  obtain ⟨b₀, b₁, hb₀, Ω, hΩ, P, Z, S, L, R, hcoup, hkmt⟩ :=
    DirectedUST.Infrastructure.KMT.exists_kmt_coupling
  refine ⟨Ω, hΩ, P, Z, S, L, R, hcoup, fun p hp => ?_⟩
  obtain ⟨c₀, hc₀, hgood⟩ := DirectedUST.lemma_7_3 b₀ b₁ hb₀ p hp
  refine ⟨(max c₀ 1) ^ 3, by positivity, ?_⟩
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans
    (hgood P Z S L R hcoup hkmt (max c₀ 1) (le_max_left _ _))
  filter_upwards [eventually_ge_atTop 3] with n hn
  have := hcoup.prob n
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul]
  exact measureReal_mono fun ω hω hg => hω (compEvent_of_goodEvent hn (le_max_right _ _) hg)

end DirectedUST.Internal

end

end
