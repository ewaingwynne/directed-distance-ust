module

public import DirectedUST.Internal.Section3.Lemma34
public import DirectedUST.Infrastructure.Mullin.Infinite.Prefix
public import DirectedUST.Internal.Prop35.Reversal
public import Mathlib.Probability.BorelCantelli

/-!
# Almost sure existence of every level `-k` and of every vertex `x_k` (packet INF-A6)

Proof of the SOURCE_GAP node `eq:2.27#almost-sure` as far as Theorem 1.5 needs it (AUTO-18 (ii)):
almost surely both coordinates of the walk hit every level `-k`, hence every `x_k` exists.

Route (no recurrence theorem): by Lemma 3.4 the events `{exc j = [s]}` (`s = n1` for `L`, `s = n2` for
`R`) are independent of probability `1/4`; by the second Borel–Cantelli lemma infinitely many
occur; on such an event the coordinate at the simultaneous running minimum time `T_{j+1}` is one less
than at `T_j`, and it is never larger than at `T_j`; steps are in `{0, ±1}`, so every level is hit.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Internal.Prop35

namespace DirectedUST.Internal

/-! ### The walk position -/

theorem walkAt_zero_eq (Z : ℕ → Step) : walkAt Z 0 = (0, 0) := by
  simp [walkAt, prefixList, walkPos]

theorem walkAt_succ_eq (Z : ℕ → Step) (n : ℕ) :
    walkAt Z (n + 1) =
      ((walkAt Z n).1 + (Z n).vec.1, (walkAt Z n).2 + (Z n).vec.2) := by
  simp only [walkAt, DirectedUST.Mullin.prefixList_succ, walkPos]
  rw [List.scanl_append]
  simp [List.getLastD_eq_getLast?, List.getLast?_scanl]

/-! ### Deterministic part -/

theorem srmTime_data {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) (j : ℕ) :
    ∃ a b : ℕ, srmTime j Z = a ∧ srmTime (j + 1) Z = b ∧ a < b ∧ IsSimultaneousRunningMin Z b := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (hZ j)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (hZ (j + 1))
  refine ⟨a, b, ha.symm, hb.symm, ?_⟩
  have hne : nextSRM (srmTime j Z) Z ≠ ⊤ := by rw [← srmTime_succ_eq, ← hb]; exact ENat.natCast_ne_top b
  obtain ⟨m, hm, hlt, hS⟩ := nextSRM_spec hne
  rw [← srmTime_succ_eq, ← hb] at hm
  have : b = m := by exact_mod_cast hm
  subst this
  rw [← ha] at hlt
  exact ⟨by exact_mod_cast hlt, hS⟩

/-- A coordinate `π` of the walk at the times `T_j` is nonincreasing. -/
theorem level_succ_le (π : ℤ × ℤ → ℤ)
    (hmin : ∀ Z n, IsSimultaneousRunningMin Z n → ∀ j ≤ n, π (walkAt Z n) ≤ π (walkAt Z j))
    {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) (j : ℕ) :
    π (walkAt Z (srmTime (j + 1) Z).toNat) ≤ π (walkAt Z (srmTime j Z).toNat) := by
  obtain ⟨a, b, ha, hb, hab, hS⟩ := srmTime_data hZ j
  rw [ha, hb]
  simp only [ENat.toNat_natCast]
  exact hmin Z b hS a hab.le

/-- On `{exc j = [s0]}` the coordinate drops by one between `T_j` and `T_{j+1}`. -/
theorem level_succ_of_exc (π : ℤ × ℤ → ℤ) (d : Step → ℤ)
    (hπ : ∀ p : ℤ × ℤ, ∀ s : Step, π (p.1 + s.vec.1, p.2 + s.vec.2) = π p + d s)
    {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) (j : ℕ) (s0 : Step) (hs0 : d s0 = -1)
    (hexc : exc j Z = [s0]) :
    π (walkAt Z (srmTime (j + 1) Z).toNat) = π (walkAt Z (srmTime j Z).toNat) - 1 := by
  obtain ⟨a, b, ha, hb, hab, hS⟩ := srmTime_data hZ j
  rw [exc_eq_block_srmTime, ha, hb] at hexc
  have hba : ((b : ℕ∞) - (a : ℕ∞)).toNat = b - a := by
    rw [← ENat.natCast_sub, ENat.toNat_natCast]
  rw [hba] at hexc
  have hlen := congrArg List.length hexc
  simp only [List.length_map, List.length_range, List.length_singleton] at hlen
  have hb' : b = a + 1 := by omega
  subst hb'
  have hhead : Z a = s0 := by simpa using hexc
  rw [ha, hb]
  simp only [ENat.toNat_natCast]
  rw [walkAt_succ_eq, hπ, hhead, hs0]
  ring

/-- Discrete intermediate value: a coordinate with steps in `{0, ±1}` started at `0` that goes
below `-k` hits `-k`. -/
theorem exists_hit_of_le (π : ℤ × ℤ → ℤ) (d : Step → ℤ)
    (hπ : ∀ p : ℤ × ℤ, ∀ s : Step, π (p.1 + s.vec.1, p.2 + s.vec.2) = π p + d s)
    (hπ0 : π (0, 0) = 0) (hd : ∀ s, -1 ≤ d s) (Z : ℕ → Step) (k : ℕ)
    (h : ∃ n, π (walkAt Z n) ≤ -(k : ℤ)) : ∃ n, π (walkAt Z n) = -(k : ℤ) := by
  classical
  have hn := Nat.find_spec h
  cases hm : Nat.find h with
  | zero =>
    rw [hm] at hn
    rw [walkAt_zero_eq, hπ0] at hn
    refine ⟨0, ?_⟩
    rw [walkAt_zero_eq, hπ0]; omega
  | succ m =>
    rw [hm] at hn
    have hlt := Nat.find_min h (m := m) (by omega)
    refine ⟨m + 1, ?_⟩
    rw [walkAt_succ_eq, hπ] at *
    have := hd (Z m)
    omega

/-- Deterministic core: if infinitely many `j` have `exc j Z = [s0]` then every level is hit. -/
theorem exists_hit_of_frequently (π : ℤ × ℤ → ℤ) (d : Step → ℤ)
    (hmin : ∀ Z n, IsSimultaneousRunningMin Z n → ∀ j ≤ n, π (walkAt Z n) ≤ π (walkAt Z j))
    (hπ : ∀ p : ℤ × ℤ, ∀ s : Step, π (p.1 + s.vec.1, p.2 + s.vec.2) = π p + d s)
    (hπ0 : π (0, 0) = 0) (hd : ∀ s, -1 ≤ d s) (s0 : Step) (hs0 : d s0 = -1)
    {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) (hfreq : ∀ N, ∃ j ≥ N, exc j Z = [s0]) (k : ℕ) :
    ∃ n, π (walkAt Z n) = -(k : ℤ) := by
  have anti : ∀ i j, i ≤ j →
      π (walkAt Z (srmTime j Z).toNat) ≤ π (walkAt Z (srmTime i Z).toNat) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (level_succ_le π hmin hZ j).trans ih
  have key : ∀ k : ℕ, ∃ j, π (walkAt Z (srmTime j Z).toNat) ≤ -(k : ℤ) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [srmTime_zero, walkAt_zero_eq, hπ0]⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨j', hj', hex⟩ := hfreq j
      refine ⟨j' + 1, ?_⟩
      rw [level_succ_of_exc π d hπ hZ j' s0 hs0 hex]
      have := anti j j' hj'
      push_cast
      omega
  obtain ⟨j, hj⟩ := key k
  exact exists_hit_of_le π d hπ hπ0 hd Z k ⟨_, hj⟩

/-! ### Probabilistic part -/

/-- `Z 0 = s` makes time `1` the first simultaneous running minimum time. -/
theorem srmTime_one_of_isSRM {Z : ℕ → Step} (h : IsSimultaneousRunningMin Z 1) :
    srmTime 1 Z = 1 := by
  rw [srmTime_succ_eq, srmTime_zero]
  have := nextSRM_eq (t := 0) (Z := Z) (m := 1) h (by norm_num) (fun j hj _ => by
    exact_mod_cast (show 1 ≤ j from by exact_mod_cast hj))
  simpa using this

theorem exc_zero_of_isSRM {Z : ℕ → Step} (h : IsSimultaneousRunningMin Z 1) :
    exc 0 Z = [Z 0] := by
  rw [exc_eq_block_srmTime, srmTime_one_of_isSRM h, srmTime_zero]
  simp

theorem measurableSet_exc_singleton (j : ℕ) (s : Step) : MeasurableSet (exc j ⁻¹' {[s]}) :=
  measurable_exc j (measurableSet_singleton _)

theorem iIndepSet_exc_singleton (s : Step) : iIndepSet (fun j => exc j ⁻¹' {[s]}) walkLaw := by
  rw [iIndepSet_iff_meas_biInter (fun j => measurableSet_exc_singleton j s)]
  intro S
  exact iIndepFun_exc.measure_inter_preimage_eq_mul S
    (sets := fun _ => {[s]}) (fun i _ => MeasurableSpace.measurableSet_top)

/-- Borel–Cantelli: infinitely many excursions are `[s]`, provided `Z 0 = s` has an SRM at time 1. -/
theorem ae_frequently_exc_singleton (s : Step)
    (hs : ∀ Z : ℕ → Step, Z 0 = s → IsSimultaneousRunningMin Z 1) :
    ∀ᵐ Z ∂walkLaw, ∀ N, ∃ j ≥ N, exc j Z = [s] := by
  have hpos : walkLaw (exc 0 ⁻¹' {[s]}) ≠ 0 := by
    have hsub : {Z : ℕ → Step | Z 0 = s} ⊆ exc 0 ⁻¹' {[s]} := by
      intro Z hZ
      have := exc_zero_of_isSRM (hs Z hZ)
      simp [this, show Z 0 = s from hZ]
    have := measure_mono (μ := walkLaw) hsub
    rw [walkLaw_eval_zero] at this
    intro h0
    rw [h0] at this
    simp at this
  have hmeas : ∀ j, walkLaw (exc j ⁻¹' {[s]}) = walkLaw (exc 0 ⁻¹' {[s]}) := fun j =>
    (identDistrib_exc j).measure_mem_eq (measurableSet_singleton _)
  have hsum : ∑' j, walkLaw (exc j ⁻¹' {[s]}) = ⊤ := by
    simp_rw [hmeas]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have h1 := measure_limsup_eq_one (μ := walkLaw) (fun j => measurableSet_exc_singleton j s)
    (iIndepSet_exc_singleton s) hsum
  have hset : Filter.limsup (fun j => exc j ⁻¹' {[s]}) Filter.atTop =
      ⋂ N : ℕ, ⋃ j : ℕ, ⋃ _ : j ≥ N, exc j ⁻¹' {[s]} := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
  have hm : MeasurableSet (Filter.limsup (fun j => exc j ⁻¹' {[s]}) Filter.atTop) := by
    rw [hset]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => measurableSet_exc_singleton j s
  have h2 : ∀ᵐ Z ∂walkLaw, Z ∈ Filter.limsup (fun j => exc j ⁻¹' {[s]}) Filter.atTop := by
    have := (prob_compl_eq_zero_iff hm).2 h1
    exact this
  filter_upwards [h2] with Z hZ N
  rw [hset] at hZ
  simp only [Set.mem_iInter, Set.mem_iUnion] at hZ
  obtain ⟨j, hj, hjZ⟩ := hZ N
  exact ⟨j, hj, hjZ⟩

/-! ### Instances: `L` with `n1`, `R` with `n2` -/

theorem isSRM_one_of_n1 {Z : ℕ → Step} (h : Z 0 = Step.n1) : IsSimultaneousRunningMin Z 1 := by
  refine ⟨le_rfl, fun j hj => ?_⟩
  have h1 : walkAt Z 1 = (-1, 0) := by
    rw [walkAt_succ_eq, walkAt_zero_eq, h]; simp [Step.vec]
  interval_cases j
  · rw [h1, walkAt_zero_eq]; simp
  · simp

theorem isSRM_one_of_n2 {Z : ℕ → Step} (h : Z 0 = Step.n2) : IsSimultaneousRunningMin Z 1 := by
  refine ⟨le_rfl, fun j hj => ?_⟩
  have h1 : walkAt Z 1 = (0, -1) := by
    rw [walkAt_succ_eq, walkAt_zero_eq, h]; simp [Step.vec]
  interval_cases j
  · rw [h1, walkAt_zero_eq]; simp
  · simp

/-- **`ae_hit`**: almost surely every level `-k` is hit by `L` and by `R`. -/
theorem ae_hit : ∀ᵐ Z ∂walkLaw, ∀ k : ℕ,
    (∃ n, (walkAt Z n).1 = -(k : ℤ)) ∧ (∃ n, (walkAt Z n).2 = -(k : ℤ)) := by
  have hfin : ∀ᵐ Z ∂walkLaw, ∀ j, srmTime j Z ≠ ⊤ := ae_all_iff.2 ae_srmTime_ne_top
  filter_upwards [hfin, ae_frequently_exc_singleton Step.n1 (fun _ h => isSRM_one_of_n1 h),
    ae_frequently_exc_singleton Step.n2 (fun _ h => isSRM_one_of_n2 h)] with Z hZ h1 h2 k
  refine ⟨?_, ?_⟩
  · refine exists_hit_of_frequently Prod.fst (fun s => s.vec.1)
      (fun Z n hn j hj => (hn.2 j hj).1) (fun p s => rfl) rfl
      (fun s => by cases s <;> simp [Step.vec]) Step.n1 rfl hZ h1 k
  · refine exists_hit_of_frequently Prod.snd (fun s => s.vec.2)
      (fun Z n hn j hj => (hn.2 j hj).2) (fun p s => rfl) rfl
      (fun s => by cases s <;> simp [Step.vec]) Step.n2 rfl hZ h2 k

/-- Almost surely every vertex `x_k`, `k ∈ ℤ`, of the infinite map exists. -/
theorem ae_xVertex_isSome : ∀ᵐ Z ∂walkLaw, ∀ k : ℤ, (xVertex Z k).isSome := by
  filter_upwards [ae_hit] with Z hZ k
  rw [xVertex_isSome_iff]
  rcases lt_trichotomy k 0 with hk | hk | hk
  · right; right
    refine ⟨hk, ?_⟩
    rw [Option.isSome_iff_ne_none, Ne, hitTimeL_eq_none_iff]
    push Not
    obtain ⟨n, hn⟩ := (hZ (-k).toNat).1
    exact ⟨n, hn⟩
  · left; exact hk
  · right; left
    refine ⟨hk, ?_⟩
    rw [Option.isSome_iff_ne_none, Ne, hitTimeR_eq_none_iff]
    push Not
    obtain ⟨n, hn⟩ := (hZ k.toNat).2
    exact ⟨n, hn⟩

end DirectedUST.Internal

end
