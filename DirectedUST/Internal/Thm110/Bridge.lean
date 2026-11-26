module

public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.MullinMap.MullinVertex
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex
public import DirectedUST.Frozen.MullinMap.MullinVertex_u
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Walk.InstMeasurableSingletonClassStep
public import DirectedUST.Frozen.Walk.InstFintypeStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureUniformStep
public import DirectedUST.Frozen.Probability.UniformWalk
public import DirectedUST.Frozen.Probability.SdpE
public import DirectedUST.Frozen.Probability.CompEvent
public import DirectedUST.Infrastructure.Walk.IIDShift

/-!
# Deterministic bridges for Theorems 1.10 and 1.12 (packet T3)

* `walkLaw_map_prefix`: the first `m` steps of `walkLaw` have law `uniformWalk m`.
* `real_ofFn_event`: for `Z` with law `uniformWalk m` under `P`, the probability of a list event of
  `List.ofFn (Z ω)` equals the `walkLaw`-probability of the same event of `prefixList ω m`.
* `sdp_G_le`, `sdp_IMS_le` ((7.23)): on `CompEvent` and the second inequality of Proposition 7.1,
  `sdp_{G_{0,m}}(1, m)` and `sdp_{IMS_{0,m}}(1, m)` are at most
  `c (log m)^3 * (c₇₁ log m * (sdp(u_0, u_m) + 1))`.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory Filter Asymptotics DirectedUST DirectedUST.Infrastructure.Walk
open scoped ENNReal NNReal Topology

/-- The first `m` steps of the walk law have the law `uniformWalk m`. -/
theorem walkLaw_map_prefix (m : ℕ) : walkLaw.map (prefixFn (α := Step) m) = uniformWalk m := by
  have hm : Measurable (prefixFn (α := Step) m) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set Step := fun j => if h : j < m then s ⟨j, h⟩ else Set.univ
  have e : prefixFn (α := Step) m ⁻¹' (Set.univ.pi s) = Set.pi (↑(Finset.range m)) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio, prefixFn, t]
    constructor
    · intro h j hj
      simpa [hj] using h ⟨j, hj⟩
    · intro h i
      simpa using h i.1 i.2
  rw [e, walkLaw, Measure.infinitePi_pi _ (fun j _ => by
    by_cases h : j < m <;> simp [t, h])]
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [t]

/-- `prefixList ω m` is `List.ofFn` of `prefixFn m ω`. -/
theorem prefixList_eq_ofFn_prefixFn (ω : ℕ → Step) (m : ℕ) :
    prefixList ω m = List.ofFn (prefixFn m ω) := by
  apply List.ext_getElem
  · simp [prefixList]
  · intro i h1 h2
    simp [prefixList, prefixFn]

/-- Transfer of a list event along the coupling: if `Z` has law `uniformWalk m` under `P`, then
`P[Q (ofFn Z)] = walkLaw[Q (prefixList · m)]`. -/
theorem real_ofFn_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {Z : Ω → Fin m → Step} (hZ : HasLaw Z (uniformWalk m) P) (Q : List Step → Prop) :
    P.real {ω | Q (List.ofFn (Z ω))} = walkLaw.real {ω | Q (prefixList ω m)} := by
  have hA : MeasurableSet {z : Fin m → Step | Q (List.ofFn z)} := (Set.toFinite _).measurableSet
  have hm : Measurable (prefixFn (α := Step) m) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  have h1 : P {ω | Q (List.ofFn (Z ω))} = uniformWalk m {z | Q (List.ofFn z)} := by
    rw [← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable hA]; rfl
  have h2 : walkLaw {ω | Q (prefixList ω m)} = uniformWalk m {z | Q (List.ofFn z)} := by
    rw [← walkLaw_map_prefix m, Measure.map_apply hm hA]
    simp only [prefixList_eq_ofFn_prefixFn]; rfl
  simp only [Measure.real, h1, h2]

/-- Re-indexing of a bound for `MatedVertex xs 0 xs.length` to `MatedVertex xs 0 n`. -/
theorem sdpE_le_of_length_eq {xs : List Step} {n : ℕ} (h : xs.length = n) {B : ℝ≥0∞}
    (H : ∀ a b : MatedVertex xs 0 xs.length, a.val = 1 → b.val = xs.length → sdpE a b ≤ B)
    (a b : MatedVertex xs 0 n) (ha : a.val = 1) (hb : b.val = n) : sdpE a b ≤ B := by
  subst h
  exact H a b ha hb

/-- (7.23) for `G_{0,m}`: on `CompEvent` and the second inequality of Proposition 7.1 (for the
walk `List.ofFn z`, constant `c₇₁`),
`sdp_{G_{0,m}}(1, m) ≤ c (log m)^3 (c₇₁ log m (sdp(u_0,u_m) + 1))`. -/
theorem sdp_G_le {m : ℕ} (hm : 2 ≤ m) {c c₇₁ : ℝ} {z : Fin m → Step} {s : Fin m → Bool × Bool}
    {bl br : ℝ≥0 → ℝ} (hc : CompEvent m c z s bl br)
    (h71 : ∀ a b : MatedVertex (List.ofFn z) 0 (List.ofFn z).length,
      a.val = 1 → b.val = (List.ofFn z).length →
        sdpE a b ≤ ENNReal.ofReal (c₇₁ * Real.log m) *
          (sdpE (MullinVertex.u (List.ofFn z) 0)
            (MullinVertex.u (List.ofFn z) (Fin.last (List.ofFn z).length)) + 1))
    (a b : MatedVertex (List.ofFn z) 0 m) (ha : a.val = 1) (hb : b.val = m) :
    sdpE (a.toMatedCRT (fun t => bl t.toNNReal) (fun t => br t.toNNReal))
        (b.toMatedCRT (fun t => bl t.toNNReal) (fun t => br t.toNNReal)) ≤
      ENNReal.ofReal (c * (Real.log m) ^ 3) * (ENNReal.ofReal (c₇₁ * Real.log m) *
        (sdpE (MullinVertex.u (List.ofFn z) 0)
          (MullinVertex.u (List.ofFn z) (Fin.last (List.ofFn z).length)) + 1)) := by
  have hab : a.val < b.val := by rw [ha, hb]; exact_mod_cast hm
  refine (hc a b hab).2.2.trans ?_
  gcongr
  exact sdpE_le_of_length_eq (List.length_ofFn) h71 a b ha hb

/-- (7.23) for `IMS_{0,m}`: the same bound for the open meandric system of the sign walks of `s`. -/
theorem sdp_IMS_le {m : ℕ} (hm : 2 ≤ m) {c c₇₁ : ℝ} {z : Fin m → Step} {s : Fin m → Bool × Bool}
    {bl br : ℝ≥0 → ℝ} (hc : CompEvent m c z s bl br)
    (h71 : ∀ a b : MatedVertex (List.ofFn z) 0 (List.ofFn z).length,
      a.val = 1 → b.val = (List.ofFn z).length →
        sdpE a b ≤ ENNReal.ofReal (c₇₁ * Real.log m) *
          (sdpE (MullinVertex.u (List.ofFn z) 0)
            (MullinVertex.u (List.ofFn z) (Fin.last (List.ofFn z).length)) + 1))
    (a b : MatedVertex (List.ofFn z) 0 m) (ha : a.val = 1) (hb : b.val = m) :
    sdpE (a.toOpenMeandric (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2)))
        (b.toOpenMeandric (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2))) ≤
      ENNReal.ofReal (c * (Real.log m) ^ 3) * (ENNReal.ofReal (c₇₁ * Real.log m) *
        (sdpE (MullinVertex.u (List.ofFn z) 0)
          (MullinVertex.u (List.ofFn z) (Fin.last (List.ofFn z).length)) + 1)) := by
  have hab : a.val < b.val := by rw [ha, hb]; exact_mod_cast hm
  refine (hc a b hab).1.2.trans ?_
  gcongr
  exact sdpE_le_of_length_eq (List.length_ofFn) h71 a b ha hb

end DirectedUST.Internal.Thm110
