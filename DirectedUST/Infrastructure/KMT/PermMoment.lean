module

public import DirectedUST.Infrastructure.KMT.Rademacher
public import DirectedUST.Infrastructure.KMT.TusnadyTop

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Chatterjee's Lemma 3.4: the exchangeable-pair moment bound (KM1, part 4)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, Lemma 3.4
(`\label{momentbd}`).

For `e : Fin n → Bool`, a uniformly random permutation `π` and `W_k = S_k - k S_n / n` (with
`S_k = ∑_{ℓ < k} ε_{π(ℓ)}`), `E exp(θ W_k/√k) ≤ exp θ²` for every `θ` and `1 ≤ k ≤ n`
(`integral_exp_permW_le`).  The proof follows the source: `W_k = (1/n) ∑_{i<k≤j} (ε_{π i} - ε_{π j})`
(`permW_eq_sum_pairs`), the exchangeable pair `π ∘ (i j)` (`abs_sum_mul_exp_le`,
`abs_exp_sub_exp_le`), the differential inequality `|m'| ≤ 2|θ| m` and Gronwall.

* `instMeasurableSpacePermFin`: the measurable space `⊤` on `Equiv.Perm (Fin n)`.
* `permW`, `pairD`, `pairFlip`, `pairs`: the combinatorial data, shared with Thm 3.2.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- The measurable space `⊤` on the permutations of `Fin n` (finite, discrete). -/
instance instMeasurableSpacePermFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

instance instDiscretePermFin (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

example (n : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin n)) := inferInstance
example (n : ℕ) : StandardBorelSpace (Equiv.Perm (Fin n)) := inferInstance
example (n : ℕ) : Nonempty (Equiv.Perm (Fin n)) := inferInstance

section PermStructure

variable {n : ℕ}

/-- The steps with index `< k`. -/
def lo (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < k

/-- The steps with index `≥ k`. -/
def hi (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => k ≤ i.val

theorem card_lo {k : ℕ} (hk : k ≤ n) : (lo n k).card = k := by
  unfold lo
  rw [Fin.card_filter_val_lt]
  exact min_eq_right hk

theorem card_hi {k : ℕ} (hk : k ≤ n) : (hi n k).card = n - k := by
  have h : (lo n k).card + (hi n k).card = n := by
    unfold lo hi
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i : Fin n => i.val < k)
    simpa [not_lt] using this
  rw [card_lo hk] at h
  omega

theorem sum_lo_add_sum_hi (k : ℕ) (f : Fin n → ℝ) : ∑ i ∈ lo n k, f i + ∑ i ∈ hi n k, f i = ∑ i, f i := by
  unfold lo hi
  have := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => i.val < k) f
  simpa [not_lt] using this

/-- `S_k - k S_n / n` for the permuted sequence. -/
noncomputable def permW (e : Fin n → Bool) (k : ℕ) (π : Equiv.Perm (Fin n)) : ℝ :=
  (walkSum (fun j => e (π j)) k : ℝ) - k * (walkSum e n : ℝ) / n

theorem walkSum_cast (b : Fin n → Bool) (k : ℕ) :
    (walkSum b k : ℝ) = ∑ j ∈ lo n k, ((sgn (b j) : ℤ) : ℝ) := by
  unfold walkSum lo
  push_cast
  rfl

theorem sum_sgn_perm (e : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    ∑ j, ((sgn (e (π j)) : ℤ) : ℝ) = (walkSum e n : ℝ) := by
  rw [walkSum_univ]
  push_cast
  exact Equiv.sum_comp π (fun j => ((sgn (e j) : ℤ) : ℝ))

/-- The signed difference of the steps in positions `i < k ≤ j`, halved. -/
noncomputable def pairD (e : Fin n → Bool) (p : Fin n × Fin n) (π : Equiv.Perm (Fin n)) : ℝ :=
  (((sgn (e (π p.1)) : ℤ) : ℝ) - ((sgn (e (π p.2)) : ℤ) : ℝ)) / 2

/-- The transposition move. -/
def pairFlip (p : Fin n × Fin n) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π * Equiv.swap p.1 p.2

/-- The index set of the pairs `(i, j)`, `i < k ≤ j`. -/
def pairs (n k : ℕ) : Finset (Fin n × Fin n) := lo n k ×ˢ hi n k

theorem sum_pairs {k : ℕ} (f : Fin n × Fin n → ℝ) :
    ∑ p : ↥(pairs n k), f p.1 = ∑ i ∈ lo n k, ∑ j ∈ hi n k, f (i, j) := by
  rw [Finset.sum_coe_sort (pairs n k) f, pairs, Finset.sum_product]

theorem permW_eq_sum_pairs (e : Fin n → Bool) {k : ℕ} (hk : k ≤ n) (hn : 0 < n)
    (π : Equiv.Perm (Fin n)) :
    permW e k π = ∑ p : ↥(pairs n k), (2 / (n : ℝ)) * pairD e p.1 π := by
  rw [sum_pairs (fun p => (2 / (n : ℝ)) * pairD e p π)]
  simp only [pairD]
  have h1 : ∀ i j : Fin n, 2 / (n : ℝ) * ((((sgn (e (π i)) : ℤ) : ℝ) - ((sgn (e (π j)) : ℤ) : ℝ)) / 2)
      = (1 / n) * (((sgn (e (π i)) : ℤ) : ℝ) - ((sgn (e (π j)) : ℤ) : ℝ)) := fun i j => by ring
  simp only [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_hi hk,
    card_lo hk]
  have hsum := sum_lo_add_sum_hi k (fun j => ((sgn (e (π j)) : ℤ) : ℝ))
  rw [sum_sgn_perm] at hsum
  rw [permW, walkSum_cast]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hkn : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hk]
  rw [hkn]
  have : ∑ j ∈ hi n k, ((sgn (e (π j)) : ℤ) : ℝ) =
      (walkSum e n : ℝ) - ∑ j ∈ lo n k, ((sgn (e (π j)) : ℤ) : ℝ) := by linarith
  rw [this]
  field_simp
  ring

end PermStructure

section PermMoves

variable {n : ℕ}

theorem pairD_cases (e : Fin n → Bool) (p : Fin n × Fin n) (π : Equiv.Perm (Fin n)) :
    pairD e p π = 0 ∨ pairD e p π = 1 ∨ pairD e p π = -1 := by
  unfold pairD
  cases e (π p.1) <;> cases e (π p.2) <;> simp <;> norm_num

theorem pairFlip_involutive (p : Fin n × Fin n) : Function.Involutive (pairFlip p) := by
  intro π
  simp [pairFlip, mul_assoc]

theorem pairD_flip (e : Fin n → Bool) {p : Fin n × Fin n} (hp : p.1 ≠ p.2)
    (π : Equiv.Perm (Fin n)) : pairD e p (pairFlip p π) = -pairD e p π := by
  simp only [pairD, pairFlip, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

theorem permW_flip (e : Fin n → Bool) {k : ℕ} {p : Fin n × Fin n} (hp : p ∈ pairs n k)
    (π : Equiv.Perm (Fin n)) :
    permW e k (pairFlip p π) = permW e k π - 2 * pairD e p π := by
  have h1 : p.1 ∈ lo n k := (Finset.mem_product.1 hp).1
  have h2 : p.2 ∈ hi n k := (Finset.mem_product.1 hp).2
  have hne : p.1 ≠ p.2 := by
    intro h
    have a : p.1.val < k := by simpa [lo] using h1
    have b : k ≤ p.2.val := by simpa [hi] using h2
    rw [h] at a
    omega
  have key : ∀ l ∈ lo n k, ((sgn (e ((pairFlip p π) l)) : ℤ) : ℝ) =
      ((sgn (e (π l)) : ℤ) : ℝ) + if l = p.1 then
        (((sgn (e (π p.2)) : ℤ) : ℝ) - ((sgn (e (π p.1)) : ℤ) : ℝ)) else 0 := by
    intro l hl
    have hl' : l.val < k := by simpa [lo] using hl
    have hj : k ≤ p.2.val := by simpa [hi] using h2
    have hlj : l ≠ p.2 := fun h => by rw [h] at hl'; omega
    by_cases hli : l = p.1
    · subst hli
      simp [pairFlip, Equiv.swap_apply_left]
    · simp [pairFlip, Equiv.swap_apply_of_ne_of_ne hli hlj, hli]
  unfold permW
  rw [walkSum_cast (fun j => e ((pairFlip p π) j)) k, walkSum_cast (fun j => e (π j)) k,
    Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq' (lo n k) p.1, if_pos h1]
  simp only [pairD]
  ring

end PermMoves

section Exch

theorem sinh_le_mul_cosh {a : ℝ} (ha : 0 ≤ a) : Real.sinh a ≤ a * Real.cosh a := by
  have hmono : MonotoneOn (fun x : ℝ => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    have : deriv (fun x : ℝ => x * Real.cosh x - Real.sinh x) x = x * Real.sinh x := by
      have h : HasDerivAt (fun x : ℝ => x * Real.cosh x - Real.sinh x)
          (1 * Real.cosh x + x * Real.sinh x - Real.cosh x) x :=
        ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      rw [h.deriv]; ring
    rw [this]
    exact mul_nonneg hx0.le (Real.sinh_nonneg_iff.2 hx0.le)
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha) ha
  simp at this
  linarith

theorem abs_sinh_le_abs_mul_cosh (a : ℝ) : |Real.sinh a| ≤ |a| * Real.cosh a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, abs_of_nonneg (Real.sinh_nonneg_iff.2 ha)]
    exact sinh_le_mul_cosh ha
  · rw [abs_of_nonpos ha, abs_of_nonpos (Real.sinh_nonpos_iff.2 ha)]
    have := sinh_le_mul_cosh (neg_nonneg.2 ha)
    simpa using this

theorem abs_exp_sub_exp_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ (1 / 2) * |x - y| * (Real.exp x + Real.exp y) := by
  set a : ℝ := (x - y) / 2 with ha
  set c : ℝ := (x + y) / 2 with hc
  have hx : Real.exp x = Real.exp c * Real.exp a := by rw [← Real.exp_add]; congr 1; rw [ha, hc]; ring
  have hy : Real.exp y = Real.exp c * Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; rw [ha, hc]; ring
  have h1 : Real.exp x - Real.exp y = 2 * Real.exp c * Real.sinh a := by
    rw [hx, hy, Real.sinh_eq]; ring
  have h2 : Real.exp x + Real.exp y = 2 * Real.exp c * Real.cosh a := by
    rw [hx, hy, Real.cosh_eq]; ring
  have h3 : |x - y| = 2 * |a| := by rw [ha, abs_div]; simp; ring
  rw [h1, h2, h3, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp c)]
  have := abs_sinh_le_abs_mul_cosh a
  nlinarith [Real.exp_pos c]

/-- The exchangeable-pair estimate of Chatterjee's Lemma 3.4: an involution `ι` of a finite set
flipping the sign of `D` (`|D| ≤ 1`) and moving `y` by `-2 λ D`. -/
theorem abs_sum_mul_exp_le {A : Type*} [Fintype A] (ι : A → A) (hι : Function.Involutive ι)
    (D y : A → ℝ) (lam : ℝ) (hD : ∀ a, |D a| ≤ 1) (hDι : ∀ a, D (ι a) = -D a)
    (hy : ∀ a, y (ι a) = y a - 2 * lam * D a) :
    |∑ a, D a * Real.exp (y a)| ≤ |lam| * ∑ a, Real.exp (y a) := by
  have hsum : ∀ f : A → ℝ, ∑ a, f a = ∑ a, f (ι a) := fun f =>
    (Equiv.sum_comp (Function.Involutive.toPerm ι hι) f).symm
  have h1 : ∑ a, D a * Real.exp (y a) = (1 / 2) * ∑ a, D a * (Real.exp (y a) - Real.exp (y (ι a))) := by
    have : ∑ a, D a * Real.exp (y a) = - ∑ a, D a * Real.exp (y (ι a)) := by
      rw [hsum (fun a => D a * Real.exp (y a))]
      simp only [hDι, neg_mul, Finset.sum_neg_distrib]
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2 : |∑ a, D a * (Real.exp (y a) - Real.exp (y (ι a)))| ≤
      ∑ a, |lam| * (Real.exp (y a) + Real.exp (y (ι a))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    have h3 := abs_exp_sub_exp_le (y a) (y (ι a))
    have h4 : |y a - y (ι a)| = 2 * |lam| * |D a| := by
      rw [hy a, show y a - (y a - 2 * lam * D a) = 2 * lam * D a by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h4] at h3
    have hDa := hD a
    have hDa0 := abs_nonneg (D a)
    have hpos : 0 ≤ Real.exp (y a) + Real.exp (y (ι a)) := by positivity
    calc |D a| * |Real.exp (y a) - Real.exp (y (ι a))|
        ≤ |D a| * ((1 / 2) * (2 * |lam| * |D a|) * (Real.exp (y a) + Real.exp (y (ι a)))) :=
          mul_le_mul_of_nonneg_left h3 hDa0
      _ = |lam| * (|D a| ^ 2) * (Real.exp (y a) + Real.exp (y (ι a))) := by ring
      _ ≤ |lam| * 1 * (Real.exp (y a) + Real.exp (y (ι a))) := by
          gcongr
          nlinarith
      _ = _ := by ring
  have h5 : ∑ a, |lam| * (Real.exp (y a) + Real.exp (y (ι a))) = 2 * (|lam| * ∑ a, Real.exp (y a)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hsum (fun a => Real.exp (y a))]; ring
  linarith

end Exch

section Lemma34

variable {n : ℕ}

/-- The exchangeable-pair estimate (display `mprime` of Chatterjee's proof of Lemma 3.4). -/
theorem abs_sum_permW_mul_exp_le (e : Fin n → Bool) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (θ : ℝ) :
    |∑ π : Equiv.Perm (Fin n), (permW e k π / √k) * Real.exp (θ * permW e k π / √k)| ≤
      2 * |θ| * ∑ π : Equiv.Perm (Fin n), Real.exp (θ * permW e k π / √k) := by
  have hn : 0 < n := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsk2 : √(k : ℝ) * √(k : ℝ) = k := Real.mul_self_sqrt hk0.le
  set M : ℝ := ∑ π : Equiv.Perm (Fin n), Real.exp (θ * permW e k π / √k) with hM
  have hpair : ∀ p : ↥(pairs n k), |∑ π : Equiv.Perm (Fin n),
      pairD e p.1 π * Real.exp (θ * permW e k π / √k)| ≤ |θ / √k| * M := by
    intro p
    have hp := p.2
    have hne : p.1.1 ≠ p.1.2 := by
      intro h
      have a : p.1.1.val < k := by simpa [lo] using (Finset.mem_product.1 hp).1
      have b : k ≤ p.1.2.val := by simpa [hi] using (Finset.mem_product.1 hp).2
      rw [h] at a
      omega
    refine abs_sum_mul_exp_le (pairFlip p.1) (pairFlip_involutive p.1) (pairD e p.1)
      (fun π => θ * permW e k π / √k) (θ / √k) (fun π => ?_) (fun π => pairD_flip e hne π)
      (fun π => ?_)
    · rcases pairD_cases e p.1 π with h | h | h <;> simp [h]
    · simp only [permW_flip e hp π]
      field_simp
  have h1 : ∀ π : Equiv.Perm (Fin n), permW e k π * Real.exp (θ * permW e k π / √k) =
      ∑ p : ↥(pairs n k), (2 / (n : ℝ)) * (pairD e p.1 π * Real.exp (θ * permW e k π / √k)) := by
    intro π
    rw [permW_eq_sum_pairs e hkn hn π, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hsum : ∑ π : Equiv.Perm (Fin n), permW e k π * Real.exp (θ * permW e k π / √k) =
      ∑ p : ↥(pairs n k), (2 / (n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        pairD e p.1 π * Real.exp (θ * permW e k π / √k) := by
    simp only [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
  have hcard : (Fintype.card ↥(pairs n k) : ℝ) = (k : ℝ) * ((n : ℝ) - k) := by
    rw [Fintype.card_coe, pairs, Finset.card_product, card_lo hkn, card_hi hkn, Nat.cast_mul,
      Nat.cast_sub hkn]
  have hB : |∑ π : Equiv.Perm (Fin n), permW e k π * Real.exp (θ * permW e k π / √k)| ≤
      (k : ℝ) * ((n : ℝ) - k) * ((2 / n) * (|θ| / √k) * M) := by
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ p : ↥(pairs n k), |(2 / (n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        pairD e p.1 π * Real.exp (θ * permW e k π / √k)| ≤ (2 / n) * (|θ| / √k) * M := by
      intro p
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / n)]
      have := hpair p
      rw [abs_div, abs_of_pos hsk] at this
      calc 2 / (n : ℝ) * |∑ π : Equiv.Perm (Fin n),
            pairD e p.1 π * Real.exp (θ * permW e k π / √k)| ≤ 2 / (n : ℝ) * (|θ| / √k * M) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun p _ => this p).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hrw : ∑ π : Equiv.Perm (Fin n), (permW e k π / √k) * Real.exp (θ * permW e k π / √k) =
      (∑ π : Equiv.Perm (Fin n), permW e k π * Real.exp (θ * permW e k π / √k)) / √k := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun π _ => by ring
  rw [hrw, abs_div, abs_of_pos hsk, div_le_iff₀ hsk]
  refine hB.trans ?_
  have hMnn : 0 ≤ M := Finset.sum_nonneg fun π _ => (Real.exp_pos _).le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hks : (k : ℝ) / √k = √k := by rw [div_eq_iff hsk.ne', hsk2]
  have e1 : (k : ℝ) * ((n : ℝ) - k) * ((2 / n) * (|θ| / √k) * M) =
      ((k : ℝ) / √k) * (2 * |θ| * M) * (((n : ℝ) - k) / n) := by
    field_simp
  rw [e1, hks]
  have : ((n : ℝ) - k) / n ≤ 1 := by rw [div_le_one hn0]; linarith
  have h2 : 0 ≤ 2 * |θ| * M := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h2, hsk]

end Lemma34

section Lemma34b

variable {n : ℕ}

/-- **Chatterjee, Lemma 3.4**, summed form: `∑_π exp(θ W_k(π)/√k) ≤ n! exp(θ²)`. -/
theorem sum_exp_permW_le (e : Fin n → Bool) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (θ : ℝ) :
    ∑ π : Equiv.Perm (Fin n), Real.exp (θ * permW e k π / √k) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp (θ ^ 2) := by
  set x : Equiv.Perm (Fin n) → ℝ := fun π => permW e k π / √k with hx
  set M : ℝ → ℝ := fun t => ∑ π : Equiv.Perm (Fin n), Real.exp (t * x π) with hM
  set D : ℝ → ℝ := fun t => ∑ π : Equiv.Perm (Fin n), x π * Real.exp (t * x π) with hD
  have hMd : ∀ t, HasDerivAt M (D t) t := by
    intro t
    refine HasDerivAt.fun_sum fun π _ => ?_
    have := ((hasDerivAt_id t).mul_const (x π)).exp
    simpa [mul_comm] using this
  have hDb : ∀ t, |D t| ≤ 2 * |t| * M t := by
    intro t
    have := abs_sum_permW_mul_exp_le e hk1 hkn t
    simp only [hD, hM, hx, mul_div_assoc] at this ⊢
    exact this
  have hM0 : M 0 = Fintype.card (Equiv.Perm (Fin n)) := by simp [hM]
  have hMnn : ∀ t, 0 ≤ M t := fun t => Finset.sum_nonneg fun π _ => (Real.exp_pos _).le
  set g : ℝ → ℝ := fun t => M t * Real.exp (-t ^ 2) with hg
  have hgd : ∀ t, HasDerivAt g (D t * Real.exp (-t ^ 2) + M t * (Real.exp (-t ^ 2) * (-(2 * t)))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-t ^ 2) * (-(2 * t))) t := by
      have := ((hasDerivAt_pow 2 t).neg).exp
      simpa using this
    exact (hMd t).mul h1
  have hg0 : g 0 = Fintype.card (Equiv.Perm (Fin n)) := by simp [hg, hM0]
  have hfin : M θ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp (θ ^ 2) := by
    have key : g θ ≤ g 0 := by
      rcases le_total 0 θ with hθ | hθ
      · have hanti : AntitoneOn g (Set.Ici 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
            (fun t _ => (hgd t).continuousAt.continuousWithinAt)
            (fun t _ => (hgd t).differentiableAt.differentiableWithinAt) ?_
          intro t ht
          rw [interior_Ici] at ht
          have ht0 : 0 < t := ht
          rw [(hgd t).deriv]
          have h1 := hDb t
          rw [abs_of_pos ht0] at h1
          have h2 := (abs_le.1 (h1.trans (le_refl _))).2
          have h3 := Real.exp_pos (-t ^ 2)
          nlinarith [mul_le_mul_of_nonneg_right h2 h3.le]
        exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hθ) hθ
      · have hmono : MonotoneOn g (Set.Iic 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
            (fun t _ => (hgd t).continuousAt.continuousWithinAt)
            (fun t _ => (hgd t).differentiableAt.differentiableWithinAt) ?_
          intro t ht
          rw [interior_Iic] at ht
          have ht0 : t < 0 := ht
          rw [(hgd t).deriv]
          have h1 := hDb t
          rw [abs_of_neg ht0] at h1
          have h2 := (abs_le.1 h1).1
          have h3 := Real.exp_pos (-t ^ 2)
          nlinarith [mul_le_mul_of_nonneg_right h2 h3.le]
        exact hmono (Set.mem_Iic.2 hθ) (Set.mem_Iic.2 le_rfl) hθ
    rw [hg0] at key
    simp only [hg] at key
    have h3 := Real.exp_pos (θ ^ 2)
    have : M θ = (M θ * Real.exp (-θ ^ 2)) * Real.exp (θ ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    rw [this]
    exact mul_le_mul_of_nonneg_right key h3.le
  simpa [hM, hx, mul_div_assoc] using hfin

theorem integral_exp_permW_le (e : Fin n → Bool) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (θ : ℝ) :
    ∫ π, Real.exp (θ * permW e k π / √k) ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) ≤
      Real.exp (θ ^ 2) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [uniformOn_univ_real_singleton, smul_eq_mul]
  rw [← Finset.mul_sum]
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  have := sum_exp_permW_le e hk1 hkn θ
  rw [inv_mul_le_iff₀ hc]
  exact this

end Lemma34b

end

end DirectedUST.Infrastructure.KMT
