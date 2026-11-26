module

public import DirectedUST.Internal.Section6.ClassesSdp
public import DirectedUST.Internal.Prop35.Reversal
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Probability.UniformStep

/-!
# The class-counting bound for the walk law (packet S6-A, `E_k_le`)

* `walkLaw_prefix_apply`: the law of the first `k` steps of `walkLaw` is the counting measure
  `|A| 4^{-k}` on `Fin k → Step`.
* `walkLaw_srm_ge`: `P[k ∈ S] ≥ 1/(k+2)` for `k ≥ 1` (the quantitative form of Prop 3.5's ballot count).
* `E_k_le_strong`, `E_k_le`: for an event `E_k` on the first `k` steps that is a union of
  unmarked-isomorphism classes, `P[E_k] ≤ (k+1)² P[E_k ∩ {k ∈ S}] ≤ (k+1)²(k+2) P[E_k ∩ {k ∈ S}]`.
* `sdp_event_le`: the same for `E_k = {sdp(u_0,u_k) ≥ T}`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin MeasureTheory DirectedUST.Infrastructure.Walk
open scoped ENNReal

theorem prefixList_eq_ofFn (ω : ℕ → Step) (k : ℕ) :
    prefixList ω k = List.ofFn (prefixFn k ω) := by
  apply List.ext_getElem
  · simp [prefixList]
  · intro i h1 h2
    simp [prefixList, prefixFn]

theorem walkLaw_prefix_singleton (k : ℕ) (w : Fin k → Step) :
    walkLaw {ω | prefixFn k ω = w} = (4⁻¹ : ℝ≥0∞) ^ k := by
  have e : {ω : ℕ → Step | prefixFn k ω = w} =
      Set.pi (↑(Finset.range k)) (fun i => {if h : i < k then w ⟨i, h⟩ else Step.e1}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
      Set.mem_singleton_iff]
    constructor
    · intro h i hi
      simp only [hi, dite_true]
      exact congrFun h ⟨i, hi⟩
    · intro h
      funext i
      have := h i i.2
      simp only [i.2, dite_true] at this
      exact this
  unfold walkLaw
  rw [e, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.singleton _)]
  simp [uniformStep_singleton]

theorem walkLaw_prefix_apply (k : ℕ) (A : Set (Fin k → Step)) :
    walkLaw {ω | prefixFn k ω ∈ A} = (A.ncard : ℝ≥0∞) * (4⁻¹ : ℝ≥0∞) ^ k := by
  have hm : Measurable (prefixFn (α := Step) k) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  have hf : A.Finite := A.toFinite
  have : {ω : ℕ → Step | prefixFn k ω ∈ A} = prefixFn k ⁻¹' (↑hf.toFinset) := by
    ext ω; simp
  rw [this, ← sum_measure_preimage_singleton hf.toFinset
    (fun y _ => hm (MeasurableSet.singleton y))]
  simp only [Set.preimage, Set.mem_singleton_iff, walkLaw_prefix_singleton, Finset.sum_const,
    nsmul_eq_mul]
  rw [Set.ncard_eq_toFinset_card A hf]

/-- `P[k ∈ S] ≥ 1/(k+2)` for `k ≥ 1` (ballot count of the proof of Proposition 3.5). -/
theorem walkLaw_srm_ge {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ walkLaw {Z | IsSimultaneousRunningMin Z k} * ((k : ℝ≥0∞) + 2) := by
  have : {Z : ℕ → Step | IsSimultaneousRunningMin Z k} = Prop35.SufLE k 0 0 := by
    ext Z; simp only [Set.mem_ofPred_eq]; rw [Prop35.isSRM_iff]; simp [hk]
  rw [this]
  exact Prop35.one_le_walkLaw_sufLE k

theorem walkLaw_srm_ge' {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ≥0∞) + 2)⁻¹ ≤ walkLaw {Z | IsSimultaneousRunningMin Z k} := by
  have h := walkLaw_srm_ge hk
  have h0 : ((k : ℝ≥0∞) + 2) ≠ 0 := by positivity
  have ht : ((k : ℝ≥0∞) + 2) ≠ ⊤ := by simp
  calc ((k : ℝ≥0∞) + 2)⁻¹ = 1 * ((k : ℝ≥0∞) + 2)⁻¹ := (one_mul _).symm
    _ ≤ walkLaw {Z | IsSimultaneousRunningMin Z k} * ((k : ℝ≥0∞) + 2) *
        ((k : ℝ≥0∞) + 2)⁻¹ := by
        gcongr
    _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one]

/-- The class-counting bound for `E_k = {prefixList ω k ∈ F}` with `F` a union of unmarked
isomorphism classes of walks of length `k`: `P[E_k] ≤ (k+1)² P[E_k ∩ {k ∈ S}]`. -/
theorem E_k_le_strong {k : ℕ} (hk : 1 ≤ k) (F : Set (List Step))
    (hF : ∀ xs ys : List Step, xs.length = k → ys.length = k →
      (mullinMap xs).UnmarkedIso (mullinMap ys) → (xs ∈ F ↔ ys ∈ F)) :
    walkLaw {ω | prefixList ω k ∈ F} ≤
      (((k : ℝ≥0∞) + 1) ^ 2) * walkLaw ({ω | prefixList ω k ∈ F} ∩
        {ω | IsSimultaneousRunningMin ω k}) := by
  set A : Set (Fin k → Step) := {w | List.ofFn w ∈ F} with hA
  have hAinv : ClassInvariant A := fun w w' h => hF _ _ (by simp) (by simp) h
  have e1 : {ω : ℕ → Step | prefixList ω k ∈ F} = {ω | prefixFn k ω ∈ A} := by
    ext ω; simp [hA, prefixList_eq_ofFn]
  have e2 : {ω : ℕ → Step | prefixList ω k ∈ F} ∩ {ω | IsSimultaneousRunningMin ω k} =
      {ω | prefixFn k ω ∈ A ∩ CutSet k} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hA, CutSet, prefixList_eq_ofFn]
    rw [← cut_iff_srm ω hk, prefixList_eq_ofFn]
  rw [e2, e1, walkLaw_prefix_apply, walkLaw_prefix_apply]
  have h := ncard_le_of_classInvariant hAinv
  have h' : (A.ncard : ℝ≥0∞) ≤ (((k : ℝ≥0∞) + 1) ^ 2) * ((A ∩ CutSet k).ncard : ℝ≥0∞) := by
    exact_mod_cast h
  calc (A.ncard : ℝ≥0∞) * (4⁻¹ : ℝ≥0∞) ^ k
      ≤ (((k : ℝ≥0∞) + 1) ^ 2) * ((A ∩ CutSet k).ncard : ℝ≥0∞) * (4⁻¹ : ℝ≥0∞) ^ k := by gcongr
    _ = _ := by ring

/-- **`E_k_le`** (design form): `P[E_k] ≤ (k+1)²(k+2) P[E_k ∩ {k ∈ S}]`. -/
theorem E_k_le {k : ℕ} (hk : 1 ≤ k) (F : Set (List Step))
    (hF : ∀ xs ys : List Step, xs.length = k → ys.length = k →
      (mullinMap xs).UnmarkedIso (mullinMap ys) → (xs ∈ F ↔ ys ∈ F)) :
    walkLaw {ω | prefixList ω k ∈ F} ≤
      (((k : ℝ≥0∞) + 1) ^ 2 * ((k : ℝ≥0∞) + 2)) * walkLaw ({ω | prefixList ω k ∈ F} ∩
        {ω | IsSimultaneousRunningMin ω k}) := by
  refine (E_k_le_strong hk F hF).trans ?_
  have h2 : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) + 2 := by
    calc (1 : ℝ≥0∞) ≤ 2 := by norm_num
      _ ≤ _ := le_add_self
  refine mul_le_mul_left ?_ _
  calc (((k : ℝ≥0∞) + 1) ^ 2) = (((k : ℝ≥0∞) + 1) ^ 2) * 1 := (mul_one _).symm
    _ ≤ (((k : ℝ≥0∞) + 1) ^ 2) * ((k : ℝ≥0∞) + 2) := by gcongr

/-- The class-counting bound for the events `{sdp(u_0, u_k) ≥ T}` consumed by the tail estimates. -/
theorem sdp_event_le {k : ℕ} (hk : 1 ≤ k) (T : ℝ≥0∞) :
    walkLaw {ω | T ≤ sdpEnds (prefixList ω k)} ≤
      (((k : ℝ≥0∞) + 1) ^ 2) * walkLaw ({ω | T ≤ sdpEnds (prefixList ω k)} ∩
        {ω | IsSimultaneousRunningMin ω k}) :=
  E_k_le_strong hk {xs | T ≤ sdpEnds xs} (fun xs ys _ _ h => by
    simp only [Set.mem_ofPred_eq]; rw [sdp_class_invariant h])

/-- Non-vacuity: the `sdp(u_0,u_k) ≥ T` events are unions of classes (`sdp_class_invariant`). -/
theorem classInvariant_sdp_event (k : ℕ) (T : ℝ≥0∞) :
    ClassInvariant {w : Fin k → Step | T ≤ sdpEnds (List.ofFn w)} := fun w w' h => by
  simp only [Set.mem_ofPred_eq]; rw [sdp_class_invariant h]

theorem sdp_event_le_design {k : ℕ} (hk : 1 ≤ k) (T : ℝ≥0∞) :
    walkLaw {ω | T ≤ sdpEnds (prefixList ω k)} ≤
      (((k : ℝ≥0∞) + 1) ^ 2 * ((k : ℝ≥0∞) + 2)) * walkLaw ({ω | T ≤ sdpEnds (prefixList ω k)} ∩
        {ω | IsSimultaneousRunningMin ω k}) :=
  E_k_le hk {xs | T ≤ sdpEnds xs} (fun xs ys _ _ h => by
    simp only [Set.mem_ofPred_eq]; rw [sdp_class_invariant h])

end DirectedUST.Internal
