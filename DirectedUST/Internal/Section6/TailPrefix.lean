module

public import DirectedUST.Internal.Section6.TailFixed
public import DirectedUST.Internal.Section6.Submap

/-!
# The tail bound for the prefix map (packet S6-C, `sec6_tail_prefix`; AUTO-24)

`P[max_{i≤j≤n} sdp_{m_n}(u_i,u_j) ≥ C̃ n^{1/3}] ≤ c n⁵ exp(-c' C̃^{3/4})`: submap monotonicity
(`sdpE_prefix_u_le_sdpEnds_drop`), stationarity (`walkLaw_map_prefixList_drop`), the fixed-`k` bound
(`sec6_fixed_k`) and a union bound over at most `(n+1)²` pairs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin
open scoped ENNReal

namespace DirectedUST.Internal

/-- The pair event `{sdp_{(prefix j).drop i}(u_0, u_{j-i}) ≥ T}`. -/
def pairEvent (T : ℝ≥0∞) (p : ℕ × ℕ) : Set (ℕ → Step) :=
  {ω | T ≤ sdpEnds ((prefixList ω p.2).drop p.1)}

/-- Stationarity (6.15): the pair event has the law of the event for the prefix of size `j - i`. -/
theorem walkLaw_pairEvent (T : ℝ≥0∞) (p : ℕ × ℕ) :
    walkLaw (pairEvent T p) = walkLaw {ω | T ≤ sdpEnds (prefixList ω (p.2 - p.1))} := by
  have hm : ∀ i j : ℕ, Measurable (fun ω : ℕ → Step => (prefixList ω j).drop i) := fun i j =>
    (measurable_from_top (f := fun l : List Step => l.drop i)).comp (measurable_prefixList j)
  have h := walkLaw_map_prefixList_drop p.1 p.2
  have hG : MeasurableSet {l : List Step | T ≤ sdpEnds l} := MeasurableSpace.measurableSet_top
  have e1 := Measure.map_apply (μ := walkLaw) (hm p.1 p.2) hG
  have e2 := Measure.map_apply (μ := walkLaw) (measurable_prefixList (p.2 - p.1)) hG
  rw [h, e2] at e1
  exact e1.symm

theorem sdpE_self_u (xs : List Step) (i : Fin (xs.length + 1)) :
    sdpE (MullinVertex.u xs i) (MullinVertex.u xs i) = 0 := by simp [sdpE]

/-- **`sec6_tail_prefix`** (AUTO-24, paper (6.16)-(6.17)). -/
theorem sec6_tail_prefix : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ n : ℕ, 1 ≤ n → ∀ Ct : ℝ, 0 < Ct →
    walkLaw.real {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (Ct * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} ≤
      c * (n : ℝ) ^ 5 * Real.exp (-(c' * Ct ^ (3 / 4 : ℝ))) := by
  obtain ⟨c, c', hc, hc', hfix⟩ := sec6_fixed_k
  refine ⟨4 * c, c', by positivity, hc', ?_⟩
  intro n hn Ct hC
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set T := ENNReal.ofReal (Ct * (n : ℝ) ^ (1 / 3 : ℝ)) with hT
  set q : ℝ := c * (n : ℝ) ^ 3 * Real.exp (-(c' * Ct ^ (3 / 4 : ℝ))) with hq
  set S : Finset (ℕ × ℕ) := ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p => p.1 < p.2) with hS
  have hpos : 0 < Ct * (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  -- inclusion in the union
  have hinc : {ω : ℕ → Step | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        T ≤ sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} ⊆
      ⋃ p ∈ S, pairEvent T p := by
    intro ω ⟨i, j, hij, hge⟩
    have hjn : j.val ≤ n := by
      have := j.isLt; have h := prefixList_length ω n; omega
    have hlt : i.val < j.val := by
      rcases lt_or_eq_of_le (Fin.le_def.1 hij) with h | h
      · exact h
      · exfalso
        have : i = j := Fin.ext h
        subst this
        rw [sdpE_self_u] at hge
        exact absurd hge (not_le.2 (by rw [hT]; exact ENNReal.ofReal_pos.2 hpos))
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨(i.val, j.val), ?_, ?_⟩
    · simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, hlt⟩
    · exact hge.trans (sdpE_prefix_u_le_sdpEnds_drop ω n i j hij)
  have hbound : ∀ p ∈ S, walkLaw.real (pairEvent T p) ≤ q := by
    intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    set d := p.2 - p.1 with hd
    have hd1 : 1 ≤ d := by omega
    have hdn : d ≤ n := by omega
    have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
    rw [measureReal_def, walkLaw_pairEvent, ← measureReal_def]
    have hsub : {ω : ℕ → Step | T ≤ sdpEnds (prefixList ω d)} ⊆
        {ω | ENNReal.ofReal (Ct * (d : ℝ) ^ (1 / 3 : ℝ)) ≤ sdpEnds (prefixList ω d)} := by
      intro ω hω
      exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans hω
    refine (measureReal_mono hsub).trans ((hfix d hd1 Ct hC).trans ?_)
    rw [hq]
    gcongr
  have hcard : (S.card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have h1 : S.card ≤ (n + 1) * (n + 1) := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp
    have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    calc (S.card : ℝ) ≤ ((n + 1) * (n + 1) : ℕ) := by exact_mod_cast h1
      _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) := by push_cast; ring
      _ ≤ _ := h2
  have hqnn : 0 ≤ q := by positivity
  calc walkLaw.real {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        T ≤ sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)}
      ≤ walkLaw.real (⋃ p ∈ S, pairEvent T p) := measureReal_mono hinc (measure_ne_top _ _)
    _ ≤ ∑ p ∈ S, walkLaw.real (pairEvent T p) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ S, q := Finset.sum_le_sum hbound
    _ = S.card * q := by simp
    _ ≤ (4 * (n : ℝ) ^ 2) * q := by gcongr
    _ = 4 * c * (n : ℝ) ^ 5 * Real.exp (-(c' * Ct ^ (3 / 4 : ℝ))) := by rw [hq]; ring

end DirectedUST.Internal
