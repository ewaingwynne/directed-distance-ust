module

public import DirectedUST.Frozen.Probability.UniformSignPair
public import DirectedUST.Frozen.Probability.SignWalk
public import DirectedUST.Infrastructure.Walk.DyckSign
public import DirectedUST.Internal.Thm110.SignPi

/-!
# The sign-pair model of Theorem 1.10 (packet T10)

`SignPair m = Fin m → Bool × Bool` with the product law `signMeasure m` of the coupling's `S m`:
`signMeasure_apply`, the event `DyckPair n` that both coordinate walks are Dyck sign vectors, and
the polynomial lower bound `dyckPair_prob_lower` for its probability.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mated
open scoped ENNReal

/-- The sign pairs `(±1, ±1)` of `m` steps. -/
abbrev SignPair (m : ℕ) : Type := Fin m → Bool × Bool

/-- The law of the coupling's `S m`: i.i.d. uniform sign pairs. -/
def signMeasure (m : ℕ) : Measure (SignPair m) :=
  Measure.pi fun _ : Fin m => uniformSignPair

theorem uniformSignPair_singleton (x : Bool × Bool) : uniformSignPair {x} = 4⁻¹ := by
  rw [uniformSignPair, uniformOn_univ, Measure.count_singleton]
  simp [Fintype.card_prod]

instance : IsProbabilityMeasure uniformSignPair := by
  refine ⟨?_⟩
  rw [uniformSignPair, uniformOn_univ, Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool, Nat.reduceMul,
    Nat.cast_ofNat, ENat.toENNReal_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

instance (m : ℕ) : IsProbabilityMeasure (signMeasure m) := by
  unfold signMeasure; infer_instance

theorem signMeasure_apply (m : ℕ) (A : Set (SignPair m)) :
    signMeasure m A = (A.ncard : ℝ≥0∞) * 4⁻¹ ^ m := by
  have hA : A.Finite := Set.toFinite A
  conv_lhs => rw [← hA.coe_toFinset, ← sum_measure_singleton]
  have : ∀ x ∈ hA.toFinset, signMeasure m {x} = 4⁻¹ ^ m := fun x _ => by
    rw [signMeasure, Measure.pi_singleton]
    simp [uniformSignPair_singleton]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card A hA]

/-- Both coordinate walks of the sign pair are Dyck sign vectors. -/
def DyckPair (n : ℕ) : Set (SignPair (2 * n)) :=
  {s | IsDyckSign (fun i => (s i).1) ∧ IsDyckSign (fun i => (s i).2)}

/-- `DyckPair n` is the product of two copies of `DyckSign n`. -/
def dyckPairEquiv (n : ℕ) : DyckPair n ≃ DyckSign n × DyckSign n where
  toFun s := (⟨fun i => (s.1 i).1, s.2.1⟩, ⟨fun i => (s.1 i).2, s.2.2⟩)
  invFun p := ⟨fun i => (p.1.1 i, p.2.1 i), p.1.2, p.2.2⟩
  left_inv s := by ext i <;> rfl
  right_inv p := by rfl

theorem ncard_dyckPair (n : ℕ) : (DyckPair n).ncard = catalan n ^ 2 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (dyckPairEquiv n), Nat.card_prod, card_dyckSign,
    sq]

theorem signMeasure_dyckPair (n : ℕ) :
    signMeasure (2 * n) (DyckPair n) = ENNReal.ofReal (((catalan n : ℝ) / 4 ^ n) ^ 2) := by
  rw [signMeasure_apply, ncard_dyckPair]
  have h4 : ((catalan n ^ 2 : ℕ) : ℝ≥0∞) * 4⁻¹ ^ (2 * n) =
      ENNReal.ofReal (((catalan n : ℝ) / 4 ^ n) ^ 2) := by
    have : (((catalan n : ℝ) / 4 ^ n) ^ 2) =
        ((catalan n ^ 2 : ℕ) : ℝ) * (4⁻¹) ^ (2 * n) := by
      rw [div_pow, ← pow_mul, mul_comm n 2]
      push_cast
      rw [inv_pow, div_eq_mul_inv]
    rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  exact h4

/-- The probability that both walks are Dyck is at least `((2n+1)(n+1))⁻²`. -/
theorem dyckPair_prob_lower (n : ℕ) :
    ENNReal.ofReal ((1 / (((2 * n + 1) * (n + 1) : ℕ) : ℝ)) ^ 2) ≤
      signMeasure (2 * n) (DyckPair n) := by
  rw [signMeasure_dyckPair]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (catalan_div_pow_ge n) 2)

end DirectedUST.Internal.Thm110
