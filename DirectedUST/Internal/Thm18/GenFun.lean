module

public import Mathlib

/-!
# Thm 1.8, analytic core, part 1: `AnalyticData`, generating functions, (5.14)

The `Prop` package `AnalyticData f g` collects everything the proof of Theorem 1.8 uses about the two
probability mass functions `f(x) = P[B(0) - B(-1) = x]`, `g(y) = P[B(1) - B(0) = y]` on `ℤ`.
Its non-vacuity for the real objects `(fpm, gpm)` is the named lemma of the assembly packet T18
(hard rule 3); no toy instance is provided here.

We define the generating functions `genFun p θ = Σ p(x) e^{iθx}` (so `F = genFun f`, `G = genFun g`), the
negative parts `negGen`, `cFun`, and `Rgen` (the function `R` of (5.19)), and prove from the recursion
(5.13) (summed over `y`, resp. over `x`, i.e. the specialisations `s = 0`, `t = 0` of (5.14)) the two
quadratic equations (5.20):
`F² + (R - 2) F + 1 = 0` and `G² - (R + 2) G + 1 = 0` (`F_eq`, `G_eq`).
-/

@[expose] public section

open scoped ComplexConjugate Topology
open Filter Asymptotics

namespace DirectedUST.Internal

/-- weighted exponential `e^{i θ x}` -/
noncomputable def expI (θ : ℝ) (x : ℤ) : ℂ := Complex.exp ((θ * x : ℝ) * Complex.I)

theorem norm_expI (θ : ℝ) (x : ℤ) : ‖expI θ x‖ = 1 := by
  unfold expI; exact Complex.norm_exp_ofReal_mul_I _

/-- generating function `Σ p(x) e^{iθx}` -/
noncomputable def genFun (p : ℤ → ℝ) (θ : ℝ) : ℂ := ∑' x : ℤ, (p x : ℂ) * expI θ x

theorem summable_norm_genFun (p : ℤ → ℝ) (hp : Summable p) (θ : ℝ) :
    Summable fun x : ℤ => ‖(p x : ℂ) * expI θ x‖ := by
  simpa [norm_mul, norm_expI] using hp.abs

theorem summable_genFun (p : ℤ → ℝ) (hp : Summable p) (θ : ℝ) :
    Summable fun x : ℤ => (p x : ℂ) * expI θ x :=
  (summable_norm_genFun p hp θ).of_norm

/-- convolution of two absolutely summable families, with a shift. -/
theorem conv_hasSum {R : Type*} [NormedRing R] [CompleteSpace R] (p q : ℤ → R)
    (hp : Summable fun z => ‖p z‖) (hq : Summable fun z => ‖q z‖) (k : ℤ) :
    HasSum (fun x : ℤ => ∑' z : ℤ, p z * q (x - z - k)) ((∑' z, p z) * ∑' z, q z) := by
  have hs : Summable fun r : ℤ × ℤ => p r.1 * q r.2 := summable_mul_of_summable_norm hp hq
  let E : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun r => (r.2, r.1 - r.2 - k)
      invFun := fun r => (r.2 + r.1 + k, r.1)
      left_inv := fun r => Prod.ext (by simp; omega) (by simp)
      right_inv := fun r => Prod.ext (by simp) (by simp; omega) }
  have hs2 : Summable fun r : ℤ × ℤ => p (E r).1 * q (E r).2 :=
    (E.summable_iff (f := fun r : ℤ × ℤ => p r.1 * q r.2)).2 hs
  have htot : ∑' r : ℤ × ℤ, p (E r).1 * q (E r).2 = (∑' z, p z) * ∑' z, q z := by
    rw [E.tsum_eq (fun r : ℤ × ℤ => p r.1 * q r.2)]
    exact (tsum_mul_tsum_of_summable_norm hp hq).symm
  have := hs2.hasSum.prod_fiberwise (g := fun x : ℤ => ∑' z : ℤ, p z * q (x - z - k))
    (fun x => by
      have hx : Summable fun z : ℤ => p z * q (x - z - k) := by
        simpa [E] using hs2.prod_factor x
      simpa [E] using hx.hasSum)
  rwa [htot] at this

theorem expI_add (θ : ℝ) (a b : ℤ) : expI θ (a + b) = expI θ a * expI θ b := by
  unfold expI; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem expI_zero_arg (x : ℤ) : expI 0 x = 1 := by simp [expI]

@[simp] theorem expI_at_zero (θ : ℝ) : expI θ 0 = 1 := by simp [expI]

/-- weighted convolution identity. -/
theorem conv_weighted (p q : ℤ → ℝ) (hp : Summable p) (hq : Summable q) (θ : ℝ) (k : ℤ) :
    HasSum (fun x : ℤ => ((∑' z : ℤ, p z * q (x - z - k) : ℝ) : ℂ) * expI θ x)
      (expI θ k * genFun p θ * genFun q θ) := by
  have h := conv_hasSum (fun z => (p z : ℂ) * expI θ z) (fun z => (q z : ℂ) * expI θ z)
    (summable_norm_genFun p hp θ) (summable_norm_genFun q hq θ) k
  have h2 := h.mul_left (expI θ k)
  have e : ∀ x : ℤ, expI θ k * ∑' z : ℤ, ((p z : ℂ) * expI θ z) * ((q (x - z - k) : ℂ) * expI θ (x - z - k))
      = ((∑' z : ℤ, p z * q (x - z - k) : ℝ) : ℂ) * expI θ x := by
    intro x
    rw [Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun z => ?_
    have : expI θ x = expI θ z * expI θ (x - z - k) * expI θ k := by
      rw [← expI_add, ← expI_add]; congr 1; ring
    rw [this]; push_cast; ring
  simp only [e] at h2
  convert h2 using 1
  unfold genFun; ring


/-- The recursion (5.13) of Lemma 5.2 for the pmfs `f`, `g` (to be proved for the real laws in the
packet that proves Lemma 5.2; here it is only the shape of the hypothesis of `AnalyticData`). -/
def Rec513 (f g : ℤ → ℝ) : Prop := ∀ x y : ℤ,
  4 * f x * g y = (if x = 1 then g (y + 1) else 0) + (if y = 0 then f x else 0) +
    f x * (f 0 * g y + f 1 * g (y - 1)) +
    g (y + 1) * ∑' z : ℤ, (if z ≤ -1 then f z * f (x - z - 1) else 0) +
    g (y + 1) * ∑' z : ℤ, (if z ≤ -1 then g z * f (x - z - 1) else 0) +
    f x * ∑' z : ℤ, (if 0 ≤ z then g z * g (y - z) else 0)

/-- The hypotheses of the analytic core of Theorem 1.8: everything the proof of Thm 1.8 uses about the
pmfs `f(x) = P[B(0) - B(-1) = x]` and `g(y) = P[B(1) - B(0) = y]`: nonnegativity, total mass `1`,
`f = 0` on `x > 1`, an exponential lower tail of `g`, the recursion (5.13), finite first moments, and
`g(y) > 0` for some `y ≤ -2`.

This is a `Prop` package.  Its non-vacuity for the real objects `(fpm, gpm)` is the named lemma
`AnalyticData fpm gpm` proved in the assembly packet T18 (hard rule 3), from Lemmas 5.2, 5.3, 5.5 and
Thm 1.7 (3), (4); no toy instance is provided here. -/
structure AnalyticData (f g : ℤ → ℝ) : Prop where
  f_nonneg : ∀ x, 0 ≤ f x
  g_nonneg : ∀ y, 0 ≤ g y
  f_sum : HasSum f 1
  g_sum : HasSum g 1
  f_supp : ∀ x, 1 < x → f x = 0
  g_low : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∑' y : ℤ, (if y ≤ -(n : ℤ) then g y else 0) ≤ Real.exp (-(c * n))
  recursion : Rec513 f g
  f_mean : Summable fun x : ℤ => |(x : ℝ)| * f x
  g_mean : Summable fun y : ℤ => |(y : ℝ)| * g y
  g_deep : ∃ y : ℤ, y ≤ -2 ∧ 0 < g y

/-- the part of `p` supported on `y ≤ -1` -/
def lowPart (p : ℤ → ℝ) (y : ℤ) : ℝ := if y ≤ -1 then p y else 0
/-- the part of `p` supported on `0 ≤ y` -/
def highPart (p : ℤ → ℝ) (y : ℤ) : ℝ := if 0 ≤ y then p y else 0

/-- `G^-(θ) = Σ_{y ≤ -1} p(y) e^{iθy}` -/
noncomputable def negGen (p : ℤ → ℝ) (θ : ℝ) : ℂ := genFun (lowPart p) θ
/-- `c(θ) = f 0 + f 1 e^{iθ}` -/
noncomputable def cFun (f : ℤ → ℝ) (θ : ℝ) : ℂ := (f 0 : ℂ) + (f 1 : ℂ) * expI θ 1
/-- the function `R` of (5.19). -/
noncomputable def Rgen (f g : ℤ → ℝ) (θ : ℝ) : ℂ :=
  expI θ (-1) * cFun f 0 - cFun f θ - expI θ (-1) * negGen g 0 + negGen g θ
    - 2 * expI θ (-1) + 2

theorem summable_lowPart {p : ℤ → ℝ} (hp : Summable p) : Summable (lowPart p) :=
  Summable.of_norm_bounded hp.norm (fun y => by unfold lowPart; split_ifs <;> simp)

theorem summable_highPart {p : ℤ → ℝ} (hp : Summable p) : Summable (highPart p) :=
  Summable.of_norm_bounded hp.norm (fun y => by unfold highPart; split_ifs <;> simp)

theorem lowPart_add_highPart (p : ℤ → ℝ) (y : ℤ) : lowPart p y + highPart p y = p y := by
  unfold lowPart highPart
  by_cases h : y ≤ -1
  · simp [h, show ¬ (0 ≤ y) by omega]
  · simp [h, show 0 ≤ y by omega]

theorem tsum_low_add_high {p : ℤ → ℝ} (hp : Summable p) :
    (∑' y, lowPart p y) + ∑' y, highPart p y = ∑' y, p y := by
  rw [← (summable_lowPart hp).tsum_add (summable_highPart hp)]
  exact tsum_congr (lowPart_add_highPart p)

theorem genFun_split {p : ℤ → ℝ} (hp : Summable p) (θ : ℝ) :
    genFun p θ = genFun (lowPart p) θ + genFun (highPart p) θ := by
  unfold genFun
  rw [← (summable_genFun _ (summable_lowPart hp) θ).tsum_add (summable_genFun _ (summable_highPart hp) θ)]
  refine tsum_congr fun y => ?_
  rw [← add_mul, ← Complex.ofReal_add, lowPart_add_highPart]

theorem hasSum_shift (p : ℤ → ℝ) (hp : Summable p) (θ : ℝ) (k : ℤ) :
    HasSum (fun y : ℤ => (p (y + k) : ℂ) * expI θ y) (expI θ (-k) * genFun p θ) := by
  have h := ((summable_genFun p hp θ).hasSum)
  have h2 := ((Equiv.addRight k).hasSum_iff (f := fun x : ℤ => (p x : ℂ) * expI θ x)).2 h
  have h3 := h2.mul_left (expI θ (-k))
  have e : genFun p θ = ∑' x : ℤ, (p x : ℂ) * expI θ x := rfl
  rw [e]
  convert h3 using 1
  funext y
  simp only [Function.comp, Equiv.coe_addRight]
  rw [← mul_assoc, mul_comm (expI θ (-k)), mul_assoc, ← expI_add]
  simp


/-- the first convolution sum of the recursion (5.13) -/
noncomputable def convA (f : ℤ → ℝ) (x : ℤ) : ℝ := ∑' z : ℤ, if z ≤ -1 then f z * f (x - z - 1) else 0
/-- the second convolution sum of the recursion (5.13) -/
noncomputable def convB (f g : ℤ → ℝ) (x : ℤ) : ℝ := ∑' z : ℤ, if z ≤ -1 then g z * f (x - z - 1) else 0
/-- the third convolution sum of the recursion (5.13) -/
noncomputable def convC (g : ℤ → ℝ) (y : ℤ) : ℝ := ∑' z : ℤ, if 0 ≤ z then g z * g (y - z) else 0

theorem convA_eq (f : ℤ → ℝ) (x : ℤ) : convA f x = ∑' z, lowPart f z * f (x - z - 1) := by
  unfold convA lowPart; exact tsum_congr fun z => by split_ifs <;> simp

theorem convB_eq (f g : ℤ → ℝ) (x : ℤ) : convB f g x = ∑' z, lowPart g z * f (x - z - 1) := by
  unfold convB lowPart; exact tsum_congr fun z => by split_ifs <;> simp

theorem convC_eq (g : ℤ → ℝ) (y : ℤ) : convC g y = ∑' z, highPart g z * g (y - z - 0) := by
  unfold convC highPart; exact tsum_congr fun z => by split_ifs <;> simp

section
variable {f g : ℤ → ℝ}

theorem hasSum_convA (hf : Summable f) :
    HasSum (convA f) ((∑' z, lowPart f z) * ∑' z, f z) := by
  have := conv_hasSum (lowPart f) f (summable_lowPart hf).norm hf.norm 1
  rwa [show convA f = _ from funext (convA_eq f)]

theorem hasSum_convB (hf : Summable f) (hg : Summable g) :
    HasSum (convB f g) ((∑' z, lowPart g z) * ∑' z, f z) := by
  have := conv_hasSum (lowPart g) f (summable_lowPart hg).norm hf.norm 1
  rwa [show convB f g = _ from funext (convB_eq f g)]

theorem hasSum_convC (hg : Summable g) :
    HasSum (convC g) ((∑' z, highPart g z) * ∑' z, g z) := by
  have := conv_hasSum (highPart g) g (summable_highPart hg).norm hg.norm 0
  rwa [show convC g = _ from funext (convC_eq g)]

theorem hasSum_shift_real (p : ℤ → ℝ) (a : ℝ) (hp : HasSum p a) (k : ℤ) :
    HasSum (fun y : ℤ => p (y + k)) a :=
  ((Equiv.addRight k).hasSum_iff (f := p)).2 hp

theorem rec_sum_y (h : AnalyticData f g) (x : ℤ) :
    4 * f x = (if x = 1 then 1 else 0) + f x + f x * (f 0 + f 1) + convA f x + convB f g x
      + f x * ∑' z, highPart g z := by
  have hg1 := h.g_sum
  have hgs : HasSum (fun y : ℤ => g (y + 1)) 1 := hasSum_shift_real g 1 hg1 1
  have hgm : HasSum (fun y : ℤ => g (y - 1)) 1 := by
    simpa [sub_eq_add_neg] using hasSum_shift_real g 1 hg1 (-1)
  have t1 : HasSum (fun y : ℤ => if x = 1 then g (y + 1) else 0) (if x = 1 then 1 else 0) := by
    split_ifs
    · exact hgs
    · exact hasSum_zero
  have t2 : HasSum (fun y : ℤ => if y = 0 then f x else 0) (f x) := hasSum_ite_eq 0 (f x)
  have t3 : HasSum (fun y : ℤ => f x * (f 0 * g y + f 1 * g (y - 1))) (f x * (f 0 + f 1)) := by
    have := (((hg1.mul_left (f 0)).add (hgm.mul_left (f 1))).mul_left (f x))
    simpa using this
  have t4 := hgs.mul_right (convA f x)
  have t5 := hgs.mul_right (convB f g x)
  have t6 : HasSum (fun y : ℤ => f x * convC g y) (f x * ∑' z, highPart g z) := by
    have := (hasSum_convC h.g_sum.summable).mul_left (f x)
    rwa [h.g_sum.tsum_eq, mul_one] at this
  have hsum := ((((t1.add t2).add t3).add t4).add t5).add t6
  have hL : HasSum (fun y : ℤ => 4 * f x * g y) (4 * f x * 1) := hg1.mul_left _
  rw [show (fun y : ℤ => 4 * f x * g y) = _ from funext fun y => h.recursion x y] at hL
  have := hL.unique hsum
  simp only [one_mul, mul_one] at this ⊢
  rw [this]

theorem rec_sum_x (h : AnalyticData f g) (y : ℤ) :
    4 * g y = g (y + 1) + (if y = 0 then 1 else 0) + (f 0 * g y + f 1 * g (y - 1))
      + g (y + 1) * ∑' z, lowPart f z + g (y + 1) * ∑' z, lowPart g z + convC g y := by
  have hf1 := h.f_sum
  have t1 : HasSum (fun x : ℤ => if x = 1 then g (y + 1) else 0) (g (y + 1)) :=
    hasSum_ite_eq 1 (g (y + 1))
  have t2 : HasSum (fun x : ℤ => if y = 0 then f x else 0) (if y = 0 then 1 else 0) := by
    split_ifs
    · exact hf1
    · exact hasSum_zero
  have t3 : HasSum (fun x : ℤ => f x * (f 0 * g y + f 1 * g (y - 1))) (f 0 * g y + f 1 * g (y - 1)) := by
    simpa using hf1.mul_right (f 0 * g y + f 1 * g (y - 1))
  have t4 : HasSum (fun x : ℤ => g (y + 1) * convA f x) (g (y + 1) * ∑' z, lowPart f z) := by
    have := (hasSum_convA h.f_sum.summable).mul_left (g (y + 1))
    rwa [h.f_sum.tsum_eq, mul_one] at this
  have t5 : HasSum (fun x : ℤ => g (y + 1) * convB f g x) (g (y + 1) * ∑' z, lowPart g z) := by
    have := (hasSum_convB h.f_sum.summable h.g_sum.summable).mul_left (g (y + 1))
    rwa [h.f_sum.tsum_eq, mul_one] at this
  have t6 : HasSum (fun x : ℤ => f x * convC g y) (convC g y) := by
    simpa using hf1.mul_right (convC g y)
  have hsum := ((((t1.add t2).add t3).add t4).add t5).add t6
  have hL : HasSum (fun x : ℤ => 4 * f x * g y) (4 * 1 * g y) := hf1.mul_left 4 |>.mul_right (g y)
  rw [show (fun x : ℤ => 4 * f x * g y) = _ from funext fun x => h.recursion x y] at hL
  have := hL.unique hsum
  simp only [mul_one] at this ⊢
  rw [this]

theorem genFun_zero (p : ℤ → ℝ) : genFun p 0 = ((∑' x, p x : ℝ) : ℂ) := by
  unfold genFun; rw [Complex.ofReal_tsum]; exact tsum_congr fun x => by simp [expI_zero_arg]

theorem genFun_highPart_f (h : AnalyticData f g) (θ : ℝ) :
    genFun (highPart f) θ = cFun f θ := by
  unfold genFun cFun
  have hpt : ∀ x : ℤ, ((highPart f x : ℝ) : ℂ) * expI θ x
      = (if x = 0 then (f 0 : ℂ) else 0) + (if x = 1 then (f 1 : ℂ) * expI θ 1 else 0) := by
    intro x
    unfold highPart
    by_cases h0 : x = 0
    · subst h0; simp
    by_cases h1 : x = 1
    · subst h1; simp
    · have : x ≥ 2 ∨ x < 0 := by omega
      rcases this with h2 | h2
      · simp [h0, h1, h.f_supp x (by omega)]
      · simp [h0, h1, show ¬ (0 ≤ x) by omega]
  rw [tsum_congr hpt]
  exact ((hasSum_ite_eq (0 : ℤ) (f 0 : ℂ)).add (hasSum_ite_eq (1 : ℤ) ((f 1 : ℂ) * expI θ 1))).tsum_eq

theorem genFun_f_split (h : AnalyticData f g) (θ : ℝ) :
    genFun f θ = negGen f θ + cFun f θ := by
  rw [genFun_split h.f_sum.summable, genFun_highPart_f h]; rfl

theorem cFun_zero (f : ℤ → ℝ) : cFun f 0 = ((f 0 + f 1 : ℝ) : ℂ) := by
  simp [cFun, expI_zero_arg]

theorem expI_mul_neg (θ : ℝ) : expI θ 1 * expI θ (-1) = 1 := by
  rw [← expI_add]; simp

theorem tsum_low_f (h : AnalyticData f g) :
    ((∑' z, lowPart f z : ℝ) : ℂ) = 1 - cFun f 0 := by
  have := genFun_f_split h 0
  rw [genFun_zero, h.f_sum.tsum_eq] at this
  unfold negGen at this
  rw [genFun_zero] at this
  rw [eq_sub_iff_add_eq]; simpa using this.symm

theorem tsum_high_g (h : AnalyticData f g) :
    ∑' z, highPart g z = 1 - ∑' z, lowPart g z := by
  have := tsum_low_add_high h.g_sum.summable
  rw [h.g_sum.tsum_eq] at this; linarith

theorem hasSum_cast {f f' : ℤ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ x, f x = f' x) : HasSum f' a := by
  rwa [show f' = f from (funext e).symm]

theorem F_identity (h : AnalyticData f g) (t : ℝ) :
    4 * genFun f t = expI t 1 + genFun f t + genFun f t * cFun f 0 + expI t 1 * negGen f t * genFun f t
      + expI t 1 * negGen g t * genFun f t + genFun f t * ((∑' z, highPart g z : ℝ) : ℂ) := by
  have hf := (summable_genFun f h.f_sum.summable t).hasSum
  have s2 : HasSum (fun x : ℤ => (f x : ℂ) * expI t x) (genFun f t) := hf
  have s1 : HasSum (fun x : ℤ => (((if x = 1 then 1 else 0 : ℝ) : ℂ)) * expI t x) (expI t 1) := by
    refine hasSum_cast (hasSum_ite_eq (1 : ℤ) (expI t 1)) fun x => ?_
    by_cases hx : x = 1 <;> simp [hx]
  have s3 : HasSum (fun x : ℤ => ((f x * (f 0 + f 1) : ℝ) : ℂ) * expI t x)
      (genFun f t * cFun f 0) := by
    rw [cFun_zero]
    refine hasSum_cast (s2.mul_right ((f 0 + f 1 : ℝ) : ℂ)) fun x => ?_
    push_cast; ring
  have s4 : HasSum (fun x : ℤ => ((convA f x : ℝ) : ℂ) * expI t x)
      (expI t 1 * negGen f t * genFun f t) := by
    have := conv_weighted (lowPart f) f (summable_lowPart h.f_sum.summable) h.f_sum.summable t 1
    exact hasSum_cast this fun x => by rw [convA_eq]
  have s5 : HasSum (fun x : ℤ => ((convB f g x : ℝ) : ℂ) * expI t x)
      (expI t 1 * negGen g t * genFun f t) := by
    have := conv_weighted (lowPart g) f (summable_lowPart h.g_sum.summable) h.f_sum.summable t 1
    exact hasSum_cast this fun x => by rw [convB_eq]
  have s6 : HasSum (fun x : ℤ => ((f x * ∑' z, highPart g z : ℝ) : ℂ) * expI t x)
      (genFun f t * ((∑' z, highPart g z : ℝ) : ℂ)) := by
    refine hasSum_cast (s2.mul_right (((∑' z, highPart g z : ℝ) : ℂ))) fun x => ?_
    push_cast; ring
  have hsum := ((((s1.add s2).add s3).add s4).add s5).add s6
  have hL : HasSum (fun x : ℤ => ((4 * f x : ℝ) : ℂ) * expI t x) (4 * genFun f t) := by
    refine hasSum_cast (s2.mul_left 4) fun x => ?_
    push_cast; ring
  refine hL.unique (hasSum_cast hsum fun x => ?_)
  rw [rec_sum_y h x]; push_cast; ring

theorem G_identity (h : AnalyticData f g) (s : ℝ) :
    4 * genFun g s = expI s (-1) * genFun g s + 1 + cFun f s * genFun g s
      + expI s (-1) * ((∑' z, lowPart f z : ℝ) : ℂ) * genFun g s
      + expI s (-1) * ((∑' z, lowPart g z : ℝ) : ℂ) * genFun g s
      + genFun (highPart g) s * genFun g s := by
  have hg := h.g_sum.summable
  have hgg := (summable_genFun g hg s).hasSum
  have u1 : HasSum (fun y : ℤ => (g (y + 1) : ℂ) * expI s y) (expI s (-1) * genFun g s) := by
    simpa using hasSum_shift g hg s 1
  have u2 : HasSum (fun y : ℤ => ((if y = 0 then 1 else 0 : ℝ) : ℂ) * expI s y) 1 := by
    refine hasSum_cast (hasSum_ite_eq (0 : ℤ) (1 : ℂ)) fun y => ?_
    by_cases hy : y = 0 <;> simp [hy]
  have u3 : HasSum (fun y : ℤ => ((f 0 * g y + f 1 * g (y - 1) : ℝ) : ℂ) * expI s y)
      (cFun f s * genFun g s) := by
    have h1 := hasSum_shift g hg s (-1)
    have h2 := (hgg.mul_left (f 0 : ℂ)).add (h1.mul_left (f 1 : ℂ))
    have e : (f 0 : ℂ) * ∑' b : ℤ, (g b : ℂ) * expI s b + (f 1 : ℂ) * (expI s (- -1) * genFun g s)
        = cFun f s * genFun g s := by
      simp only [cFun, neg_neg]; unfold genFun; ring
    rw [e] at h2
    refine hasSum_cast h2 fun y => ?_
    push_cast; simp only [sub_eq_add_neg]; ring
  have u4 : HasSum (fun y : ℤ => ((g (y + 1) * ∑' z, lowPart f z : ℝ) : ℂ) * expI s y)
      (((∑' z, lowPart f z : ℝ) : ℂ) * (expI s (-1) * genFun g s)) := by
    refine hasSum_cast (u1.mul_left (((∑' z, lowPart f z : ℝ)) : ℂ)) fun y => ?_
    push_cast; ring
  have u5 : HasSum (fun y : ℤ => ((g (y + 1) * ∑' z, lowPart g z : ℝ) : ℂ) * expI s y)
      (((∑' z, lowPart g z : ℝ) : ℂ) * (expI s (-1) * genFun g s)) := by
    refine hasSum_cast (u1.mul_left (((∑' z, lowPart g z : ℝ)) : ℂ)) fun y => ?_
    push_cast; ring
  have u6 : HasSum (fun y : ℤ => ((convC g y : ℝ) : ℂ) * expI s y)
      (genFun (highPart g) s * genFun g s) := by
    have := conv_weighted (highPart g) g (summable_highPart hg) hg s 0
    rw [expI_at_zero, one_mul] at this
    exact hasSum_cast this fun y => by rw [convC_eq]
  have hsum := ((((u1.add u2).add u3).add u4).add u5).add u6
  have hL : HasSum (fun y : ℤ => ((4 * g y : ℝ) : ℂ) * expI s y) (4 * genFun g s) := by
    refine hasSum_cast (hgg.mul_left 4) fun y => ?_
    push_cast; ring
  have := hL.unique (hasSum_cast hsum fun y => ?_)
  · linear_combination this
  · rw [rec_sum_x h y]; push_cast; ring

theorem F_eq (h : AnalyticData f g) (t : ℝ) :
    genFun f t ^ 2 + (Rgen f g t - 2) * genFun f t + 1 = 0 := by
  have hid := F_identity h t
  have hsplit := genFun_f_split h t
  have hhi : ((∑' z, highPart g z : ℝ) : ℂ) = 1 - negGen g 0 := by
    rw [tsum_high_g h]; unfold negGen; rw [genFun_zero]; push_cast; ring
  rw [hhi] at hid
  have hneg : negGen f t = genFun f t - cFun f t := by rw [hsplit]; ring
  rw [hneg] at hid
  have hE := expI_mul_neg t
  unfold Rgen
  linear_combination (-(expI t (-1))) * hid - (1 + (genFun f t - cFun f t) * genFun f t
    + negGen g t * genFun f t) * hE

theorem G_eq (h : AnalyticData f g) (s : ℝ) :
    genFun g s ^ 2 - (Rgen f g s + 2) * genFun g s + 1 = 0 := by
  have hid := G_identity h s
  have hsplit := genFun_split h.g_sum.summable s
  have ha := tsum_low_f h
  have hb : ((∑' z, lowPart g z : ℝ) : ℂ) = negGen g 0 := by unfold negGen; rw [genFun_zero]
  rw [ha, hb] at hid
  have hH : genFun (highPart g) s = genFun g s - negGen g s := by rw [hsplit]; unfold negGen; ring
  rw [hH] at hid
  unfold Rgen
  rw [cFun_zero] at hid ⊢
  linear_combination (-1) * hid

end

end DirectedUST.Internal
