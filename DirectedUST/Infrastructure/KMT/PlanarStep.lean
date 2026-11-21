module

public import DirectedUST.Infrastructure.KMT.Rademacher
public import DirectedUST.Frozen.Probability.UniformWalk
public import DirectedUST.Frozen.Probability.UniformSignPair
public import DirectedUST.Frozen.Probability.KMTMoment
public import DirectedUST.Frozen.Probability.SignWalk
public import DirectedUST.Frozen.Probability.Eucl
public import DirectedUST.Frozen.Walk.InstFintypeStep
public import DirectedUST.Frozen.Walk.InstMeasurableSingletonClassStep
public import DirectedUST.Frozen.Walk.Step_vec
public import DirectedUST.Frozen.Walk.ListWalkAt

/-!
# Planar KMT couplings, part 1: the step bijection, the laws, and the deterministic estimates

Ingredients of `exists_kmt_coupling` (K15) that involve no Brownian motion.

* `stepOf`: the bijection `Bool × Bool ≃ Step`, `(+,+) ↦ (1,0)`, `(+,−) ↦ (0,1)`, `(−,+) ↦ (0,−1)`,
  `(−,−) ↦ (−1,0)`, so that the `L + R` and `L − R` coordinates of the `ℤ²`-walk are the two sign walks
  (`stepOf_vec`).
* `uniformStep_eq_map`, `uniformSignPair_eq`, `hasLaw_stepWalk`, `hasLaw_signPairs`: two independent uniform
  `±1` step sequences give the laws `uniformWalk n` and `pi uniformSignPair`.
* `listWalkAt_ofFn`, `signWalk_eq_walkSum`: the frozen walk positions as finite sums.
* `eucl_rot_le`, `eucl_sign_le`, `exp_iSup_le`: the pointwise estimates that reduce the planar
  exponential moment to two one-dimensional ones.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

def stepOf : Bool × Bool → Step
  | (true, true) => .e1
  | (true, false) => .e2
  | (false, true) => .n2
  | (false, false) => .n1

theorem uniformOn_univ_singleton_enn {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω] (a : Ω) :
    (uniformOn (Set.univ : Set Ω)) {a} = (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ]
  simp [div_eq_mul_inv]

theorem uniformSignPair_eq : uniformSignPair = uniformBool.prod uniformBool := by
  refine Measure.ext_iff_singleton.2 fun a => ?_
  rw [uniformSignPair, uniformOn_univ_singleton_enn]
  obtain ⟨x, y⟩ := a
  rw [show ({(x, y)} : Set (Bool × Bool)) = {x} ×ˢ {y} by simp, Measure.prod_prod, uniformBool,
    uniformOn_univ_singleton_enn, uniformOn_univ_singleton_enn]
  simp
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

theorem stepOf_bijective : Function.Bijective stepOf := by
  decide

theorem uniformStep_eq_map : uniformStep = (uniformBool.prod uniformBool).map stepOf := by
  refine Measure.ext_iff_singleton.2 fun a => ?_
  rw [uniformStep, uniformOn_univ_singleton_enn, Measure.map_apply (measurable_of_finite _)
    (measurableSet_singleton _)]
  obtain ⟨p, hp⟩ := stepOf_bijective.2 a
  have : stepOf ⁻¹' {a} = {p} := by
    ext q; simp [← hp, stepOf_bijective.1.eq_iff]
  rw [this, show ({p} : Set (Bool × Bool)) = {p.1} ×ˢ {p.2} by simp, Measure.prod_prod, uniformBool,
    uniformOn_univ_singleton_enn, uniformOn_univ_singleton_enn]
  simp
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num
  rfl

theorem map_zip_pi (n : ℕ) :
    ((Measure.pi fun _ : Fin n => uniformBool).prod (Measure.pi fun _ : Fin n => uniformBool)).map
        (fun p : (Fin n → Bool) × (Fin n → Bool) => fun i => (p.1 i, p.2 i)) =
      Measure.pi fun _ : Fin n => uniformBool.prod uniformBool := by
  have h := (measurePreserving_arrowProdEquivProdArrow Bool Bool (Fin n)
    (fun _ => uniformBool) (fun _ => uniformBool)).symm
  exact h.map_eq

theorem map_zip_step (n : ℕ) :
    ((Measure.pi fun _ : Fin n => uniformBool).prod (Measure.pi fun _ : Fin n => uniformBool)).map
        (fun p : (Fin n → Bool) × (Fin n → Bool) => fun i => stepOf (p.1 i, p.2 i)) =
      uniformWalk n := by
  have hm : Measurable (fun p : (Fin n → Bool) × (Fin n → Bool) => fun i => (p.1 i, p.2 i)) := by
    fun_prop
  have : (fun p : (Fin n → Bool) × (Fin n → Bool) => fun i => stepOf (p.1 i, p.2 i)) =
      (fun w : Fin n → Bool × Bool => fun i => stepOf (w i)) ∘
        (fun p : (Fin n → Bool) × (Fin n → Bool) => fun i => (p.1 i, p.2 i)) := rfl
  rw [this, ← Measure.map_map (by fun_prop) hm, map_zip_pi, uniformWalk, uniformStep_eq_map]
  exact Measure.pi_map_pi (f := fun _ => stepOf) (fun _ => (measurable_of_finite _).aemeasurable)

theorem hasLaw_stepWalk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {dU dV : Ω → Fin n → Bool}
    (h : HasLaw (fun ω => (dU ω, dV ω))
      ((Measure.pi fun _ : Fin n => uniformBool).prod (Measure.pi fun _ : Fin n => uniformBool)) P) :
    HasLaw (fun ω i => stepOf (dU ω i, dV ω i)) (uniformWalk n) P := by
  have := (show HasLaw (fun p : (Fin n → Bool) × (Fin n → Bool) => fun i => stepOf (p.1 i, p.2 i))
    (uniformWalk n) ((Measure.pi fun _ : Fin n => uniformBool).prod
      (Measure.pi fun _ : Fin n => uniformBool)) from
    ⟨by fun_prop, (map_zip_step n).symm ▸ rfl⟩).comp h
  exact this

theorem hasLaw_signPairs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {dU dV : Ω → Fin n → Bool}
    (h : HasLaw (fun ω => (dU ω, dV ω))
      ((Measure.pi fun _ : Fin n => uniformBool).prod (Measure.pi fun _ : Fin n => uniformBool)) P) :
    HasLaw (fun ω i => (dU ω i, dV ω i)) (Measure.pi fun _ : Fin n => uniformSignPair) P := by
  have := (show HasLaw (fun p : (Fin n → Bool) × (Fin n → Bool) => fun i => (p.1 i, p.2 i))
    (Measure.pi fun _ : Fin n => uniformSignPair) ((Measure.pi fun _ : Fin n => uniformBool).prod
      (Measure.pi fun _ : Fin n => uniformBool)) from
    ⟨by fun_prop, by rw [map_zip_pi, uniformSignPair_eq]⟩).comp h
  exact this

theorem walkPos_getLastD (init d : ℤ × ℤ) (l : List Step) :
    (l.scanl (fun p x => (p.1 + x.vec.1, p.2 + x.vec.2)) init).getLastD d =
      (init.1 + (l.map fun x => x.vec.1).sum, init.2 + (l.map fun x => x.vec.2).sum) := by
  induction l generalizing init d with
  | nil => simp
  | cons x l ih =>
    rw [List.scanl_cons, List.getLastD_cons, ih]
    simp [add_assoc]

theorem listWalkAt_ofFn {n : ℕ} (z : Fin n → Step) (j : ℕ) :
    listWalkAt (List.ofFn z) j =
      (∑ i : Fin n with i.val < j, (z i).vec.1, ∑ i : Fin n with i.val < j, (z i).vec.2) := by
  unfold listWalkAt walkPos
  rw [walkPos_getLastD (0, 0) (0, 0)]
  have h1 := List.sum_take_ofFn (fun i => (z i).vec.1) j
  have h2 := List.sum_take_ofFn (fun i => (z i).vec.2) j
  simp only [List.map_take, List.map_ofFn] at *
  simp [← h1, ← h2, Function.comp_def]

theorem stepOf_vec (a b : Bool) :
    (stepOf (a, b)).vec.1 + (stepOf (a, b)).vec.2 = sgn a ∧
      (stepOf (a, b)).vec.1 - (stepOf (a, b)).vec.2 = sgn b := by
  cases a <;> cases b <;> simp [stepOf, Step.vec, sgn]

theorem signWalk_eq_walkSum {n : ℕ} (ε : Fin n → Bool) (j : ℕ) :
    signWalk ε (j : ℤ) = walkSum ε j := by
  unfold signWalk walkSum
  refine Finset.sum_congr (by ext; simp) fun i _ => ?_
  cases ε i <;> simp [sgn]

theorem eucl_rot_le (x y wU wV L R U V : ℝ) (hwU : wU = x + y) (hwV : wV = x - y)
    (hU : U = (L + R) / Real.sqrt 2) (hV : V = (L - R) / Real.sqrt 2) :
    eucl (Real.sqrt 2 * x, Real.sqrt 2 * y) (L, R) ≤ |wU - U| + |wV - V| := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have h3 : Real.sqrt 2 ^ 2 = 2 := by rw [sq]; exact h2
  unfold eucl
  rw [Real.sqrt_le_left (by positivity)]
  have e1 : Real.sqrt 2 * x - L = ((wU - U) + (wV - V)) / Real.sqrt 2 := by
    rw [hwU, hwV, hU, hV]; field_simp; rw [h3]; ring
  have e2 : Real.sqrt 2 * y - R = ((wU - U) - (wV - V)) / Real.sqrt 2 := by
    rw [hwU, hwV, hU, hV]; field_simp; rw [h3]; ring
  simp only
  rw [e1, e2, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  have := sq_abs (wU - U)
  have := sq_abs (wV - V)
  nlinarith [abs_nonneg (wU - U), abs_nonneg (wV - V)]

theorem eucl_sign_le (a b L R : ℝ) : eucl (a, b) (L, R) ≤ |a - L| + |b - R| := by
  unfold eucl
  rw [Real.sqrt_le_left (by positivity)]
  have := sq_abs (a - L)
  have := sq_abs (b - R)
  nlinarith [abs_nonneg (a - L), abs_nonneg (b - R)]

theorem exp_iSup_le {n : ℕ} {b : ℝ} (hb : 0 < b) (f g h : Fin (n + 1) → ℝ)
    (hfgh : ∀ j, f j ≤ g j + h j) :
    Real.exp (b * ⨆ j, f j) ≤ Real.exp (2 * b * ⨆ j, g j) + Real.exp (2 * b * ⨆ j, h j) := by
  have hle : (⨆ j, f j) ≤ (⨆ j, g j) + ⨆ j, h j :=
    ciSup_le fun j => (hfgh j).trans
      (add_le_add (le_ciSup (Set.finite_range _).bddAbove j) (le_ciSup (Set.finite_range _).bddAbove j))
  calc Real.exp (b * ⨆ j, f j) ≤ Real.exp (b * ((⨆ j, g j) + ⨆ j, h j)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hb.le)
    _ = Real.exp (b * ⨆ j, g j) * Real.exp (b * ⨆ j, h j) := by rw [mul_add, Real.exp_add]
    _ ≤ Real.exp (2 * b * ⨆ j, g j) + Real.exp (2 * b * ⨆ j, h j) := by
        have e1 : Real.exp (2 * b * ⨆ j, g j) = Real.exp (b * ⨆ j, g j) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have e2 : Real.exp (2 * b * ⨆ j, h j) = Real.exp (b * ⨆ j, h j) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [e1, e2]
        nlinarith [sq_nonneg (Real.exp (b * ⨆ j, g j) - Real.exp (b * ⨆ j, h j)),
          sq_nonneg (Real.exp (b * ⨆ j, g j)), sq_nonneg (Real.exp (b * ⨆ j, h j))]

end

end DirectedUST.Infrastructure.KMT
