module

public import DirectedUST.Internal.Lemma218.Tau
public import DirectedUST.Frozen.Boltzmann.BoltzC
public import DirectedUST.Frozen.Boltzmann.BoltzmannLaw
public import DirectedUST.Frozen.Boltzmann.BoltzmannLawFirst
public import DirectedUST.Frozen.Boltzmann.FirstPassageWeight
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
public import Mathlib.Probability.ConditionalProbability

/-!
# Lemma 2.18: measurability, the decomposition of `E_{ℓ,r}`, and the restricted statement

`E_{ℓ,r}` is the disjoint union over first-passage walks `w` of the cylinders of `w ++ [n1]`
(`Tau.lean`), so `P[E_{ℓ,r}] = 4⁻¹ ∑_w 4^{-|w|}` and the conditional law of `Z|[0,τ-1]` is the
normalised first-passage weight.  The set `FirstPassage ℓ r` is nonempty (explicit walk).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal.Lemma218

/-! ### Measurability -/

theorem depsBelow_tau_eq (n : ℕ) : DepsBelow n {ω | tauOf ω = (n : ℕ∞)} := by
  cases n with
  | zero =>
    intro ω ω' _
    exact ⟨fun h => absurd h (tauOf_ne_zero _), fun h => absurd h (tauOf_ne_zero _)⟩
  | succ m =>
    intro ω ω' h
    simp only [Set.mem_ofPred_eq]
    rw [tauOf_succ_iff, tauOf_succ_iff]
    exact first_congr (fun i hi => h i (by omega))

theorem measurableSet_tau_eq (n : ℕ) : MeasurableSet {ω | tauOf ω = (n : ℕ∞)} :=
  Prop35.measurableSet_of_depsBelow (depsBelow_tau_eq n)

theorem measurableSet_tau_top : MeasurableSet {ω | tauOf ω = ⊤} := by
  have : {ω | tauOf ω = ⊤} = (⋃ n : ℕ, {ω | tauOf ω = (n : ℕ∞)})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro h n hn
      rw [h] at hn
      exact ENat.natCast_ne_top n hn.symm
    · intro h
      by_contra hne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
      exact h n hn.symm
  rw [this]
  exact (MeasurableSet.iUnion measurableSet_tau_eq).compl

theorem measurableSet_prefix_eq (k : ℕ) (w : List Step) :
    MeasurableSet {ω : ℕ → Step | prefixList ω k = w} := by
  by_cases h : w.length = k
  · subst h
    exact measurableSet_cyl w
  · have : {ω : ℕ → Step | prefixList ω k = w} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hh
      apply h
      rw [← hh, length_prefixList]
    rw [this]
    exact MeasurableSet.empty

theorem measurable_fpre : Measurable fpre := by
  refine measurable_to_countable' fun w => ?_
  have : fpre ⁻¹' {w} =
      (⋃ n : ℕ, {ω | tauOf ω = (n : ℕ∞)} ∩ {ω | prefixList ω (n - 1) = w}) ∪
        ({ω | tauOf ω = ⊤} ∩ {ω | prefixList ω 0 = w}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    unfold fpre
    by_cases htop : tauOf ω = ⊤
    · simp [htop]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
      have hn' : tauOf ω = (n : ℕ∞) := hn.symm
      simp only [hn', ENat.toNat_natCast]
      constructor
      · intro h
        exact Or.inl ⟨n, rfl, h⟩
      · rintro (⟨k, hk, h⟩ | ⟨h, _⟩)
        · have : k = n := ENat.natCast_inj.1 (hk.symm.trans rfl)
          subst this
          exact h
        · exact absurd h (ENat.natCast_ne_top n)
  rw [this]
  exact (MeasurableSet.iUnion fun n =>
    (measurableSet_tau_eq n).inter (measurableSet_prefix_eq _ w)).union
    (measurableSet_tau_top.inter (measurableSet_prefix_eq _ w))

/-! ### The decomposition of `E_{ℓ,r}` -/

theorem measurableSet_inter_fpre (ℓ r : ℕ) (w : List Step) :
    MeasurableSet (EEvent ℓ r ∩ fpre ⁻¹' {w}) := by
  by_cases hw : w ∈ FirstPassage ℓ r
  · rw [inter_fpre_of_mem hw]
    exact measurableSet_cyl _
  · rw [inter_fpre_of_not_mem hw]
    exact MeasurableSet.empty

theorem eEvent_eq_iUnion (ℓ r : ℕ) : EEvent ℓ r = ⋃ w : List Step, EEvent ℓ r ∩ fpre ⁻¹' {w} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨fpre ω, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

theorem measurableSet_eEvent (ℓ r : ℕ) : MeasurableSet (EEvent ℓ r) := by
  rw [eEvent_eq_iUnion]
  exact MeasurableSet.iUnion (measurableSet_inter_fpre ℓ r)

theorem walkLaw_inter_fpre (ℓ r : ℕ) (w : List Step) :
    walkLaw (EEvent ℓ r ∩ fpre ⁻¹' {w}) = 4⁻¹ * firstPassageWeight ℓ r w := by
  by_cases hw : w ∈ FirstPassage ℓ r
  · rw [inter_fpre_of_mem hw, walkLaw_cyl]
    simp [firstPassageWeight, hw, pow_succ, mul_comm]
  · rw [inter_fpre_of_not_mem hw]
    simp [firstPassageWeight, hw]

theorem walkLaw_eEvent (ℓ r : ℕ) :
    walkLaw (EEvent ℓ r) = 4⁻¹ * ∑' w : List Step, firstPassageWeight ℓ r w := by
  conv_lhs => rw [eEvent_eq_iUnion]
  rw [measure_iUnion, ← ENNReal.tsum_mul_left]
  · exact tsum_congr (walkLaw_inter_fpre ℓ r)
  · intro w w' hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    exact (Set.mem_singleton_iff.1 h1.2).symm.trans (Set.mem_singleton_iff.1 h2.2)
  · exact measurableSet_inter_fpre ℓ r

theorem four_mul_walkLaw_eEvent (ℓ r : ℕ) :
    4 * walkLaw (EEvent ℓ r) = ∑' w : List Step, firstPassageWeight ℓ r w := by
  rw [walkLaw_eEvent, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-! ### A first-passage walk exists -/

/-- An explicit walk: `e2`, then `ℓ` steps `n1`, then `r + 1` steps `n2`, then `n1`. -/
def wit (ℓ r : ℕ) : ℕ → Step := fun i =>
  if i = 0 then Step.e2 else if ℓ < i ∧ i ≤ ℓ + r + 1 then Step.n2 else Step.n1

theorem wit_pos (ℓ r : ℕ) : ∀ j ≤ ℓ + r + 2,
    (walkAt (wit ℓ r) j).1 = -((min (j - 1) ℓ : ℕ) : ℤ) ∧
      (walkAt (wit ℓ r) j).2 = if j = 0 then 0 else 1 - ((j - 1 - ℓ : ℕ) : ℤ) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [walkAt_zero]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [walkAt_succ_fst, walkAt_succ_snd, h1, h2]
    by_cases hj0 : j = 0
    · subst hj0
      simp [wit, Step.vec]
    · by_cases hc : ℓ < j ∧ j ≤ ℓ + r + 1
      · have : wit ℓ r j = Step.n2 := by simp [wit, hj0, hc]
        rw [this]
        simp only [Step.vec, hj0, ite_false, Nat.add_one_ne_zero]
        constructor <;> omega
      · have : wit ℓ r j = Step.n1 := by simp [wit, hj0, hc]
        rw [this]
        simp only [Step.vec, hj0, ite_false, Nat.add_one_ne_zero]
        rw [not_and_or] at hc
        constructor <;> omega

theorem g_wit (ℓ r : ℕ) : G ℓ r (wit ℓ r) (ℓ + r + 2) := by
  have hP := wit_pos ℓ r
  have hstep : ∀ k, k < ℓ + r + 2 → wit ℓ r k = Step.n1 → 1 ≤ k ∧ k ≤ ℓ := by
    intro k hk h
    by_contra hc
    unfold wit at h
    split_ifs at h
    omega
  refine ⟨⟨⟨?_, fun j hj => ?_⟩, fun k hk hH => ?_⟩, ?_⟩
  · simp [wit]
  · obtain ⟨a1, a2⟩ := hP j hj
    obtain ⟨b1, b2⟩ := hP (ℓ + r + 2) le_rfl
    have hm0 : ℓ + r + 2 ≠ 0 := by omega
    rw [a1, a2, b1, b2]
    simp only [hm0, ite_false]
    constructor
    · omega
    · by_cases hj0 : j = 0
      · simp only [hj0, ite_true]; omega
      · simp only [hj0, ite_false]; omega
  · obtain ⟨hk1, hk2⟩ := hstep k hk hH.1
    have := (hH.2 0 (Nat.zero_le _)).2
    obtain ⟨a1, a2⟩ := hP k (by omega)
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ite_false] at a2
    rw [a2, walkAt_zero] at this
    simp at this
    omega
  · obtain ⟨b1, b2⟩ := hP (ℓ + r + 2) le_rfl
    refine Prod.ext ?_ ?_
    · rw [b1]; simp; omega
    · rw [b2]; simp; omega

theorem prefixList_mem_firstPassage {ℓ r : ℕ} {ω : ℕ → Step} {m : ℕ} (h : G ℓ r ω m) :
    prefixList ω m ∈ FirstPassage ℓ r :=
  ⟨ω, mem_eEvent_of_g h, by rw [length_prefixList]; exact tauOf_of_g h, by
    rw [length_prefixList]⟩

theorem firstPassage_nonempty (ℓ r : ℕ) : ∃ w, w ∈ FirstPassage ℓ r :=
  ⟨_, prefixList_mem_firstPassage (g_wit ℓ r)⟩

theorem tsum_firstPassageWeight_ne_zero (ℓ r : ℕ) : ∑' w, firstPassageWeight ℓ r w ≠ 0 := by
  obtain ⟨w, hw⟩ := firstPassage_nonempty ℓ r
  refine ne_of_gt (lt_of_lt_of_le ?_ (le_tsum _ w))
  simp only [firstPassageWeight, hw, ite_true]
  exact ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num)) _

theorem walkLaw_eEvent_ne_zero (ℓ r : ℕ) : walkLaw (EEvent ℓ r) ≠ 0 := by
  rw [walkLaw_eEvent]
  exact mul_ne_zero (by norm_num) (tsum_firstPassageWeight_ne_zero ℓ r)

theorem tsum_firstPassageWeight_ne_top (ℓ r : ℕ) : ∑' w, firstPassageWeight ℓ r w ≠ ⊤ := by
  rw [← four_mul_walkLaw_eEvent]
  exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)

/-! ### The conditional law -/

theorem boltzmannLawFirst_singleton (ℓ r : ℕ) (w : List Step) :
    boltzmannLawFirst ℓ r {w} = (∑' w' : List Step, firstPassageWeight ℓ r w')⁻¹ *
      firstPassageWeight ℓ r w := by
  unfold boltzmannLawFirst
  rw [Measure.smul_apply, Measure.sum_apply _ (measurableSet_singleton w), smul_eq_mul]
  congr 1
  rw [tsum_eq_single w]
  · simp
  · intro w' hw'
    simp [hw'.symm]

/-- The restricted statement of Lemma 2.18 (candidate (B)), in the form used by both anchors. -/
theorem restricted_core (ℓ r : ℕ) :
    walkLaw (EEvent ℓ r) ≠ 0 ∧
    ((cond walkLaw (EEvent ℓ r)).map (fun ω => prefixList ω ((tauOf ω).toNat - 1)) =
      boltzmannLawFirst ℓ r) ∧
    4 * walkLaw (EEvent ℓ r) = ∑' w : List Step, firstPassageWeight ℓ r w := by
  refine ⟨walkLaw_eEvent_ne_zero ℓ r, ?_, four_mul_walkLaw_eEvent ℓ r⟩
  have hS0 := tsum_firstPassageWeight_ne_zero ℓ r
  have hST := tsum_firstPassageWeight_ne_top ℓ r
  refine Measure.ext_of_singleton fun w => ?_
  change (Measure.map fpre (cond walkLaw (EEvent ℓ r))) {w} = _
  rw [Measure.map_apply measurable_fpre (measurableSet_singleton w),
    cond_apply (measurableSet_eEvent ℓ r), walkLaw_inter_fpre, walkLaw_eEvent,
    boltzmannLawFirst_singleton, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    inv_inv]
  have h4 : (4 : ℝ≥0∞)⁻¹⁻¹ * (4⁻¹) = 1 := by
    rw [inv_inv]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc (4 : ℝ≥0∞) * (∑' w' : List Step, firstPassageWeight ℓ r w')⁻¹ *
        (4⁻¹ * firstPassageWeight ℓ r w)
      = (4 * 4⁻¹) * ((∑' w' : List Step, firstPassageWeight ℓ r w')⁻¹ *
        firstPassageWeight ℓ r w) := by ring
    _ = _ := by
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

end DirectedUST.Internal.Lemma218
