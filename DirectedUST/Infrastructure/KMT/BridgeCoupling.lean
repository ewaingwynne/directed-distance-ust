module

public import DirectedUST.Infrastructure.KMT.BridgeAux
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chatterjee's Theorem 4.1: coupling a pinned walk with a Brownian bridge (KM3)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, §4 (the induction
step, Thm 4.1 `\label{maincoupling}` with the constants `\eqref{consts}`).

* `BridgeCouplingAt C K l0 n a`: the conclusion of Thm 4.1 at `(n, a)`: a probability measure `ρ`
  on `(Fin (n+1) → ℤ) × (Fin (n+1) → ℝ)` whose first marginal is uniform on the pinned walks
  `𝓐^n_a`, whose second marginal is the centered Gaussian bridge law (`IsBridgeLaw`), with
  `∫ exp(λ walkDev) dρ ≤ exp(C log n + K λ² a²/n)` for `0 < λ < l0`.
* `exists_psi`: the Thm 3.2 coupling (`tusnady_cond`) of `S_k` with `N(0, k(n-k)/n)`, packaged as a
  law `ψ` on `ℤ × ℝ` (`S_k` is the middle value, uniform on the walks, Lemma 3.5 for `S_k` and for
  the tail `S_n - S_k`).
* `glue_bound`: the exponential bound of the glued measure (`walkDev_glue_le`, Cauchy–Schwarz,
  Lemma 3.5, Thm 3.2).
* `bridge_step`: the induction step `n/3 ≤ k ≤ 2n/3` (steps 1–3 of the source proof): the glued
  coupling has the right marginals (`Glue.glueMeasure`, `map_concat_pinned`, `isBridgeLaw_glue`).
* `bridgeCoupling_one`, `bridgeCoupling_two`: the base cases `n = 1, 2` by independent coupling.
* `bridge_coupling`: **Thm 4.1**, with `C = 6`, `K = 8c`, `λ₀ = min(θ₀/2, 1/(24c))` where
  `c, θ₀` are the constants of `tusnady_cond` (the source's `\eqref{consts}` up to the harmless
  replacement of `α₀ = 1/36`, `C ≥ (1 + log 2)/log(3/2)` by explicit values).
* `bridge_coupling_perm`: the first marginal as the walk of a uniformly permuted `±1` sequence.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

theorem exists_seq_of_allowed {n : ℕ} {a : ℤ} (ha : IsAllowed n a) :
    ∃ e : Fin n → Bool, walkSum e n = a := by
  obtain ⟨w, hw⟩ := ha
  obtain ⟨e, he, -⟩ := isPinnedWalk_iff.1 hw
  exact ⟨e, he⟩

/-- The interface between `tusnady_cond` and the induction step: the joint law `ψ` of
`(S_k, Z)` for the Thm 3.2 coupling. -/
theorem exists_psi {c θ₀ : ℝ}
    (htus : ∀ (n : ℕ) (e : Fin n → Bool) (k : ℕ),
      3 ≤ n → n ≤ 3 * k → 3 * k ≤ 2 * n →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (π : Ω → Equiv.Perm (Fin n))
        (Z : Ω → ℝ),
        IsProbabilityMeasure P ∧
        HasLaw π (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) P ∧
        HasLaw Z (gaussianReal 0 (((k : ℝ) * (n - k) / n).toNNReal)) P ∧
        ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |(walkSum (fun j => e (π ω j)) k : ℝ) -
              (k : ℝ) * (walkSum e n) / n - Z ω|)) ∂P ≤
            ENNReal.ofReal (Real.exp (1 + c * θ ^ 2 * (walkSum e n : ℝ) ^ 2 / n)))
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : n ≤ 3 * k) (hk2 : 3 * k ≤ 2 * n) {a : ℤ}
    (ha : IsAllowed n a) :
    ∃ ψ : Measure (ℤ × ℝ), IsProbabilityMeasure ψ ∧
      ψ.map Prod.fst = (uniformOn (pinnedWalks n a)).map (cutVal (by omega : k ≤ n)) ∧
      ψ.map Prod.snd = gaussianReal 0 (((k : ℝ) * (n - k) / n).toNNReal) ∧
      (∀ᵐ x ∂ψ, IsAllowed k x.1 ∧ IsAllowed (n - k) (a - x.1)) ∧
      (∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∫⁻ x, ENNReal.ofReal (Real.exp (θ * |(x.1 : ℝ) - (k : ℝ) * a / n - x.2|)) ∂ψ ≤
          ENNReal.ofReal (Real.exp (1 + c * θ ^ 2 * (a : ℝ) ^ 2 / n))) ∧
      (∀ α : ℝ, 0 ≤ α → α ≤ 1 / 36 →
        ∫⁻ x, ENNReal.ofReal (Real.exp (α * (x.1 : ℝ) ^ 2 / k)) ∂ψ ≤
          ENNReal.ofReal (Real.exp (1 + 3 * α * (a : ℝ) ^ 2 / (4 * n)))) ∧
      (∀ α : ℝ, 0 ≤ α → α ≤ 1 / 36 →
        ∫⁻ x, ENNReal.ofReal (Real.exp (α * ((a : ℝ) - x.1) ^ 2 / ((n - k : ℕ) : ℝ))) ∂ψ ≤
          ENNReal.ofReal (Real.exp (1 + 3 * α * (a : ℝ) ^ 2 / (4 * n)))) := by
  obtain ⟨e, he⟩ := exists_seq_of_allowed ha
  obtain ⟨Ω, mΩ, P, π, Z, hP, hπ, hZ, hbd⟩ := htus n e k hn hk1 hk2
  have hkn : k ≤ n := by omega
  set Sf : Equiv.Perm (Fin n) → ℤ := fun σ => walkSum (fun j => e (σ j)) k with hSf
  have hSm : Measurable Sf := Measurable.of_discrete
  have hSπ : AEMeasurable (fun ω => Sf (π ω)) P := hSm.comp_aemeasurable hπ.aemeasurable
  have hSZ : AEMeasurable (fun ω => (Sf (π ω), Z ω)) P := hSπ.prodMk hZ.aemeasurable
  haveI := hP
  have hlaw : P.map π = uniformOn (Set.univ : Set (Equiv.Perm (Fin n))) := hπ.map_eq
  have hcomp : ∀ F : Equiv.Perm (Fin n) → ℝ≥0∞, ∫⁻ ω, F (π ω) ∂P =
      ∫⁻ σ, F σ ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) := by
    intro F
    rw [← hlaw, lintegral_map' (measurable_of_countable F).aemeasurable hπ.aemeasurable]
  have hmapS : P.map (fun ω => Sf (π ω)) = (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map Sf := by
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hSm.aemeasurable hπ.aemeasurable]
    rfl
  refine ⟨P.map (fun ω => (Sf (π ω), Z ω)), inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hSZ]
    show P.map (fun ω => Sf (π ω)) = _
    rw [hmapS, ← map_walkOf_perm e he,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hSZ]
    exact hZ.map_eq
  · -- allowed
    have hmeasSet : MeasurableSet {x : ℤ × ℝ | IsAllowed k x.1 ∧ IsAllowed (n - k) (a - x.1)} :=
      (MeasurableSet.of_discrete (s := {s : ℤ | IsAllowed k s ∧ IsAllowed (n - k) (a - s)})).preimage
        measurable_fst
    rw [ae_map_iff hSZ hmeasSet]
    refine Filter.Eventually.of_forall fun ω => ?_
    have hpin : IsPinnedWalk n a (walkOf fun j => e (π ω j)) := by
      have := walkOf_isPinned fun j => e (π ω j)
      rwa [walkSum_perm, he] at this
    have h1 := isPinned_left hkn hpin
    have h2 := isPinned_right hkn hpin
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  · intro θ hθ0 hθ
    have hF : Measurable fun x : ℤ × ℝ =>
        ENNReal.ofReal (Real.exp (θ * |(x.1 : ℝ) - (k : ℝ) * a / n - x.2|)) := by
      have h1 : Measurable fun x : ℤ × ℝ => ((x.1 : ℤ) : ℝ) :=
        (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp measurable_fst
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        (continuous_abs.measurable.comp ((h1.sub measurable_const).sub measurable_snd))))
    rw [lintegral_map' hF.aemeasurable hSZ]
    have := hbd θ hθ0 hθ
    rw [he] at this
    exact this
  · intro α hα0 hα
    have hF : Measurable fun x : ℤ × ℝ => ENNReal.ofReal (Real.exp (α * (x.1 : ℝ) ^ 2 / k)) := by
      have h1 : Measurable fun x : ℤ × ℝ => ((x.1 : ℤ) : ℝ) :=
        (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp measurable_fst
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul (h1.pow_const 2)).div_const _))
    rw [lintegral_map' hF.aemeasurable hSZ]
    have := hcomp (fun σ => ENNReal.ofReal (Real.exp (α * (Sf σ : ℝ) ^ 2 / k)))
    rw [this]
    have h35 := lintegral_exp_sq_walk_perm_le e hk2 hα0 hα
    rw [he] at h35
    exact h35
  · intro α hα0 hα
    have hF : Measurable fun x : ℤ × ℝ =>
        ENNReal.ofReal (Real.exp (α * ((a : ℝ) - x.1) ^ 2 / ((n - k : ℕ) : ℝ))) := by
      have h1 : Measurable fun x : ℤ × ℝ => ((x.1 : ℤ) : ℝ) :=
        (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp measurable_fst
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul ((measurable_const.sub h1).pow_const 2)).div_const _))
    rw [lintegral_map' hF.aemeasurable hSZ]
    have := hcomp (fun σ => ENNReal.ofReal (Real.exp (α * ((a : ℝ) - (Sf σ : ℝ)) ^ 2 /
      ((n - k : ℕ) : ℝ))))
    rw [this]
    have h35 := lintegral_exp_sq_walk_perm_tail_le e hk1 hkn hα0 hα
    rw [he] at h35
    exact h35

/-- One side of the induction step: Cauchy–Schwarz, Lemma 3.5 and Thm 3.2 combined. -/
theorem side_estimate {ψ : Measure (ℤ × ℝ)} {T : ℤ × ℝ → ℝ} {σ : ℤ → ℝ} {B : ℤ → ℝ≥0∞}
    {lam C K c m n a2 : ℝ} (hK : K = 8 * c) (hT : Measurable T) (hσ : Measurable σ)
    (hA : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * (lam * T x))) ∂ψ ≤
      ENNReal.ofReal (Real.exp (1 + c * (2 * lam) ^ 2 * a2 / n)))
    (hS : ∫⁻ x, ENNReal.ofReal (Real.exp ((2 * K * lam ^ 2) * σ x.1 ^ 2 / m)) ∂ψ ≤
      ENNReal.ofReal (Real.exp (1 + 3 * (2 * K * lam ^ 2) * a2 / (4 * n))))
    (hB : ∀ᵐ x ∂ψ, B x.1 ≤
      ENNReal.ofReal (Real.exp (C * Real.log m + K * lam ^ 2 * σ x.1 ^ 2 / m))) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * T x)) * B x.1 ∂ψ ≤
      ENNReal.ofReal (Real.exp (1 + C * Real.log m + K * lam ^ 2 * a2 / n)) := by
  set g : ℤ × ℝ → ℝ := fun x => C * Real.log m + K * lam ^ 2 * σ x.1 ^ 2 / m with hg
  have hgm : Measurable g := by
    have : Measurable fun x : ℤ × ℝ => σ x.1 := hσ.comp measurable_fst
    exact measurable_const.add ((measurable_const.mul (this.pow_const 2)).div_const _)
  have hfm : Measurable fun x : ℤ × ℝ => lam * T x := measurable_const.mul hT
  have hB' : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * g x)) ∂ψ ≤
      ENNReal.ofReal (Real.exp (2 * C * Real.log m + 1 + 3 * (2 * K * lam ^ 2) * a2 / (4 * n))) := by
    have e : ∀ x, ENNReal.ofReal (Real.exp (2 * g x)) =
        ENNReal.ofReal (Real.exp (2 * C * Real.log m)) *
          ENNReal.ofReal (Real.exp ((2 * K * lam ^ 2) * σ x.1 ^ 2 / m)) := fun x => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hg]
      congr 2; ring
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (Real.exp (2 * C * Real.log m)) *
          ENNReal.ofReal (Real.exp (1 + 3 * (2 * K * lam ^ 2) * a2 / (4 * n))) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
  have hcs := lintegral_exp_add_le ψ hfm hgm hA hB'
  refine le_trans ?_ (le_trans hcs (le_of_eq ?_))
  · calc ∫⁻ x, ENNReal.ofReal (Real.exp (lam * T x)) * B x.1 ∂ψ
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lam * T x)) * ENNReal.ofReal (Real.exp (g x)) ∂ψ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hB] with x hx
          gcongr
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (lam * T x + g x)) ∂ψ := by
          refine lintegral_congr fun x => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  · congr 2
    rw [hK]; ring

theorem log_le_log_sub {m n : ℕ} (hm : 0 < m) (h : 3 * m ≤ 2 * n) :
    Real.log m ≤ Real.log n - Real.log (3 / 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h' : (3 : ℝ) * m ≤ 2 * n := by exact_mod_cast h
  have : Real.log m + Real.log (3 / 2) ≤ Real.log n := by
    rw [← Real.log_mul hm0.ne' (by norm_num)]
    apply Real.log_le_log (by positivity)
    linarith
  linarith

theorem combine_exp {C X L1 L2 Ln : ℝ} (hC : 0 ≤ C) (hC1 : 1 + Real.log 2 ≤ C * Real.log (3 / 2))
    (h1 : L1 ≤ Ln - Real.log (3 / 2)) (h2 : L2 ≤ Ln - Real.log (3 / 2)) :
    ENNReal.ofReal (Real.exp (1 + C * L1 + X)) + ENNReal.ofReal (Real.exp (1 + C * L2 + X)) ≤
      ENNReal.ofReal (Real.exp (C * Ln + X)) := by
  have e1 : Real.exp (1 + C * L1 + X) ≤ Real.exp (1 + C * (Ln - Real.log (3 / 2)) + X) :=
    Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp (1 + C * L2 + X) ≤ Real.exp (1 + C * (Ln - Real.log (3 / 2)) + X) :=
    Real.exp_le_exp.2 (by nlinarith)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have e3 : 2 * Real.exp (1 + C * (Ln - Real.log (3 / 2)) + X) ≤ Real.exp (C * Ln + X) := by
    have h2 : 2 * Real.exp (1 + C * (Ln - Real.log (3 / 2)) + X) =
        Real.exp (Real.log 2 + (1 + C * (Ln - Real.log (3 / 2)) + X)) := by
      rw [Real.exp_add (Real.log 2), Real.exp_log (by norm_num)]
    rw [h2]
    apply Real.exp_le_exp.2
    nlinarith
  linarith

theorem measurable_walkDev_joint (n : ℕ) :
    Measurable (fun r : ℤ × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) => walkDev n r.1 r.2) := by
  have e : (fun r : ℤ × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) => walkDev n r.1 r.2) =
      Finset.univ.sup' Finset.univ_nonempty
      (fun (i : Fin (n + 1)) (r : ℤ × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ))) =>
        |(r.2.1 i : ℝ) - (i.val : ℝ) * (r.1 : ℝ) / n - r.2.2 i|) := by
    funext r; simp [walkDev, Finset.sup'_apply]
  rw [e]
  refine Finset.measurable_sup' _ fun i _ => ?_
  have h1 : Measurable fun r : ℤ × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) => ((r.2.1 i : ℤ) : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun r : ℤ × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) => ((r.1 : ℤ) : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp measurable_fst
  have h3 : Measurable fun r : ℤ × ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) => r.2.2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact continuous_abs.measurable.comp
    ((h1.sub ((measurable_const.mul h2).div_const _)).sub h3)

theorem measurable_glueVec (n k : ℕ) : Measurable (glueVec n k) := by
  obtain ⟨A, hA⟩ := glueVec_linear n k
  have : glueVec n k = ⇑A := (funext hA).symm
  rw [this]; exact A.measurable

/-- The sample space of the glued coupling: `((s, z), ((w, v), (w', v')))`. -/
abbrev GluePt (n k : ℕ) : Type :=
  (ℤ × ℝ) × (((Fin (k + 1) → ℤ) × (Fin (k + 1) → ℝ)) ×
    ((Fin (n - k + 1) → ℤ) × (Fin (n - k + 1) → ℝ)))

/-- The glued walk and glued bridge. -/
noncomputable def gluePath {n k : ℕ} (hk : k < n) (q : GluePt n k) :
    (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ) :=
  (concatWalk hk.le q.2.1.1 q.1.1 q.2.2.1, glueVec n k (q.1.2, (q.2.1.2, q.2.2.2)))

theorem measurable_gluePath {n k : ℕ} (hk : k < n) : Measurable (gluePath hk) := by
  refine Measurable.prodMk ?_ ?_
  · have h1 : Measurable fun q : GluePt n k => (q.2.1.1, q.1.1, q.2.2.1) := by fun_prop
    exact (measurable_of_countable (fun t : (Fin (k + 1) → ℤ) × ℤ × (Fin (n - k + 1) → ℤ) =>
      concatWalk hk.le t.1 t.2.1 t.2.2)).comp h1
  · have h1 : Measurable fun q : GluePt n k => (q.1.2, (q.2.1.2, q.2.2.2)) := by fun_prop
    exact (measurable_glueVec n k).comp h1

theorem exp_walkDev_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {lam : ℝ} (hlam : 0 < lam) (a : ℤ)
    (q : GluePt n k) :
    ENNReal.ofReal (Real.exp (lam * walkDev n a (gluePath hkn q))) ≤
      ENNReal.ofReal (Real.exp (lam * walkDev k q.1.1 q.2.1)) *
          ENNReal.ofReal (Real.exp (lam * |(q.1.1 : ℝ) - (k : ℝ) * a / n - q.1.2|)) +
        ENNReal.ofReal (Real.exp (lam * walkDev (n - k) (a - q.1.1) q.2.2)) *
          ENNReal.ofReal (Real.exp (lam * |(q.1.1 : ℝ) - (k : ℝ) * a / n - q.1.2|)) := by
  have h := walkDev_glue_le hk1 hkn a q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2
  set TL := walkDev k q.1.1 q.2.1
  set TR := walkDev (n - k) (a - q.1.1) q.2.2
  set T := |(q.1.1 : ℝ) - (k : ℝ) * a / n - q.1.2|
  have h' : walkDev n a (gluePath hkn q) ≤ max TL TR + T := h
  have h2 : Real.exp (lam * walkDev n a (gluePath hkn q)) ≤
      Real.exp (lam * TL) * Real.exp (lam * T) + Real.exp (lam * TR) * Real.exp (lam * T) := by
    have h3 : lam * walkDev n a (gluePath hkn q) ≤ lam * (max TL TR + T) :=
      mul_le_mul_of_nonneg_left h' hlam.le
    refine (Real.exp_le_exp.2 h3).trans ?_
    rcases le_total TL TR with hh | hh
    · rw [max_eq_right hh, mul_add, Real.exp_add]
      have := mul_nonneg (Real.exp_pos (lam * TL)).le (Real.exp_pos (lam * T)).le
      linarith
    · rw [max_eq_left hh, mul_add, Real.exp_add]
      have := mul_nonneg (Real.exp_pos (lam * TR)).le (Real.exp_pos (lam * T)).le
      linarith
  calc _ ≤ ENNReal.ofReal (Real.exp (lam * TL) * Real.exp (lam * T) +
          Real.exp (lam * TR) * Real.exp (lam * T)) := ENNReal.ofReal_le_ofReal h2
    _ = _ := by
      rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem glue_bound {c θ₀ C K lam : ℝ} (hK : K = 8 * c) (hC0 : 0 ≤ C)
    (hC : 1 + Real.log 2 ≤ C * Real.log (3 / 2))
    {n k : ℕ} (hk1 : n ≤ 3 * k) (hk2 : 3 * k ≤ 2 * n) (hkn : k < n) {a : ℤ}
    (hlam0 : 0 < lam) (hlamθ : 2 * lam ≤ θ₀) (hα0 : 0 ≤ 2 * K * lam ^ 2)
    (hα : 2 * K * lam ^ 2 ≤ 1 / 36)
    (ψ : Measure (ℤ × ℝ)) [IsProbabilityMeasure ψ]
    (κ : ℤ → Measure ((Fin (k + 1) → ℤ) × (Fin (k + 1) → ℝ)))
    (κ' : ℤ → Measure ((Fin (n - k + 1) → ℤ) × (Fin (n - k + 1) → ℝ)))
    [∀ s, IsProbabilityMeasure (κ s)] [∀ s, IsProbabilityMeasure (κ' s)]
    (hψT : ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∫⁻ x, ENNReal.ofReal (Real.exp (θ * |(x.1 : ℝ) - (k : ℝ) * a / n - x.2|)) ∂ψ ≤
          ENNReal.ofReal (Real.exp (1 + c * θ ^ 2 * (a : ℝ) ^ 2 / n)))
    (hψL : ∀ α : ℝ, 0 ≤ α → α ≤ 1 / 36 →
        ∫⁻ x, ENNReal.ofReal (Real.exp (α * (x.1 : ℝ) ^ 2 / k)) ∂ψ ≤
          ENNReal.ofReal (Real.exp (1 + 3 * α * (a : ℝ) ^ 2 / (4 * n))))
    (hψR : ∀ α : ℝ, 0 ≤ α → α ≤ 1 / 36 →
        ∫⁻ x, ENNReal.ofReal (Real.exp (α * ((a : ℝ) - x.1) ^ 2 / ((n - k : ℕ) : ℝ))) ∂ψ ≤
          ENNReal.ofReal (Real.exp (1 + 3 * α * (a : ℝ) ^ 2 / (4 * n))))
    (hBL : ∀ᵐ x ∂ψ, ∫⁻ u, ENNReal.ofReal (Real.exp (lam * walkDev k x.1 u)) ∂(κ x.1) ≤
        ENNReal.ofReal (Real.exp (C * Real.log k + K * lam ^ 2 * (x.1 : ℝ) ^ 2 / k)))
    (hBR : ∀ᵐ x ∂ψ, ∫⁻ u, ENNReal.ofReal (Real.exp (lam * walkDev (n - k) (a - x.1) u)) ∂(κ' x.1) ≤
        ENNReal.ofReal (Real.exp (C * Real.log ((n - k : ℕ) : ℝ) +
          K * lam ^ 2 * ((a : ℝ) - x.1) ^ 2 / ((n - k : ℕ) : ℝ)))) :
    ∫⁻ q, ENNReal.ofReal (Real.exp (lam * walkDev n a (gluePath hkn q)))
        ∂(Glue.glueMeasure ψ κ κ') ≤
      ENNReal.ofReal (Real.exp (C * Real.log n + K * lam ^ 2 * (a : ℝ) ^ 2 / n)) := by
  have hk1' : 1 ≤ k := by omega
  set T : ℤ × ℝ → ℝ := fun x => |(x.1 : ℝ) - (k : ℝ) * a / n - x.2| with hT
  have hint : Measurable fun x : ℤ × ℝ => ((x.1 : ℤ) : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp measurable_fst
  have hTm : Measurable T :=
    continuous_abs.measurable.comp ((hint.sub measurable_const).sub measurable_snd)
  set fL : GluePt n k → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (lam * walkDev k q.1.1 q.2.1)) *
      ENNReal.ofReal (Real.exp (lam * T q.1)) with hfL
  set fR : GluePt n k → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (lam * walkDev (n - k) (a - q.1.1) q.2.2)) *
      ENNReal.ofReal (Real.exp (lam * T q.1)) with hfR
  have hTq : Measurable fun q : GluePt n k => T q.1 := hTm.comp measurable_fst
  have hfLm : Measurable fL := by
    have hh : Measurable fun q : GluePt n k => (q.1.1, q.2.1) := by fun_prop
    have h1' := (measurable_walkDev_joint k).comp hh
    have h1 : Measurable fun q : GluePt n k => walkDev k q.1.1 q.2.1 := h1'
    exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul h1))).mul
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hTq)))
  have hfRm : Measurable fR := by
    have hh : Measurable fun q : GluePt n k => (a - q.1.1, q.2.2) := by fun_prop
    have h1' := (measurable_walkDev_joint (n - k)).comp hh
    have h1 : Measurable fun q : GluePt n k => walkDev (n - k) (a - q.1.1) q.2.2 := h1'
    exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul h1))).mul
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hTq)))
  have hpt : ∀ q, ENNReal.ofReal (Real.exp (lam * walkDev n a (gluePath hkn q))) ≤ fL q + fR q :=
    fun q => exp_walkDev_le hk1' hkn hlam0 a q
  have hA : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * (lam * T x))) ∂ψ ≤
      ENNReal.ofReal (Real.exp (1 + c * (2 * lam) ^ 2 * (a : ℝ) ^ 2 / n)) := by
    have := hψT (2 * lam) (by linarith) hlamθ
    simpa only [hT, ← mul_assoc] using this
  have hIL : ∫⁻ q, fL q ∂(Glue.glueMeasure ψ κ κ') ≤
      ENNReal.ofReal (Real.exp (1 + C * Real.log k + K * lam ^ 2 * (a : ℝ) ^ 2 / n)) := by
    rw [Glue.lintegral_glueMeasure ψ κ κ' hfLm]
    have e : ∀ x : ℤ × ℝ, ∫⁻ u, ∫⁻ v, fL (x, (u, v)) ∂(κ' x.1) ∂(κ x.1) =
        ENNReal.ofReal (Real.exp (lam * T x)) *
          ∫⁻ u, ENNReal.ofReal (Real.exp (lam * walkDev k x.1 u)) ∂(κ x.1) := by
      intro x
      have hm : Measurable fun u : (Fin (k + 1) → ℤ) × (Fin (k + 1) → ℝ) =>
          ENNReal.ofReal (Real.exp (lam * walkDev k x.1 u)) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_walkDev k x.1)))
      simp only [hfL, lintegral_const, measure_univ, mul_one]
      rw [lintegral_mul_const _ hm, mul_comm]
    simp only [e]
    refine side_estimate (T := T) (σ := fun s : ℤ => (s : ℝ)) (B := fun s =>
      ∫⁻ u, ENNReal.ofReal (Real.exp (lam * walkDev k s u)) ∂(κ s)) (m := (k : ℝ)) hK hTm
      (measurable_of_countable _) hA ?_ hBL
    exact hψL _ hα0 hα
  have hIR : ∫⁻ q, fR q ∂(Glue.glueMeasure ψ κ κ') ≤
      ENNReal.ofReal (Real.exp (1 + C * Real.log ((n - k : ℕ) : ℝ) +
        K * lam ^ 2 * (a : ℝ) ^ 2 / n)) := by
    rw [Glue.lintegral_glueMeasure ψ κ κ' hfRm]
    have e : ∀ x : ℤ × ℝ, ∫⁻ u, ∫⁻ v, fR (x, (u, v)) ∂(κ' x.1) ∂(κ x.1) =
        ENNReal.ofReal (Real.exp (lam * T x)) *
          ∫⁻ v, ENNReal.ofReal (Real.exp (lam * walkDev (n - k) (a - x.1) v)) ∂(κ' x.1) := by
      intro x
      have hm : Measurable fun v : (Fin (n - k + 1) → ℤ) × (Fin (n - k + 1) → ℝ) =>
          ENNReal.ofReal (Real.exp (lam * walkDev (n - k) (a - x.1) v)) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_walkDev (n - k) (a - x.1))))
      simp only [hfR, lintegral_const, measure_univ, mul_one]
      rw [lintegral_mul_const _ hm, mul_comm]
    simp only [e]
    refine side_estimate (T := T) (σ := fun s : ℤ => (a : ℝ) - (s : ℝ)) (B := fun s =>
      ∫⁻ v, ENNReal.ofReal (Real.exp (lam * walkDev (n - k) (a - s) v)) ∂(κ' s))
      (m := ((n - k : ℕ) : ℝ)) hK hTm
      (measurable_const.sub (measurable_of_countable (fun z : ℤ => (z : ℝ)))) hA ?_ hBR
    exact hψR _ hα0 hα
  have hcomb := combine_exp (X := K * lam ^ 2 * (a : ℝ) ^ 2 / n) (L1 := Real.log k)
    (L2 := Real.log ((n - k : ℕ) : ℝ)) (Ln := Real.log n) hC0 hC
    (log_le_log_sub (by omega) hk2) (log_le_log_sub (by omega) (by omega))
  calc ∫⁻ q, ENNReal.ofReal (Real.exp (lam * walkDev n a (gluePath hkn q)))
        ∂(Glue.glueMeasure ψ κ κ')
      ≤ ∫⁻ q, (fL q + fR q) ∂(Glue.glueMeasure ψ κ κ') := lintegral_mono hpt
    _ = ∫⁻ q, fL q ∂(Glue.glueMeasure ψ κ κ') + ∫⁻ q, fR q ∂(Glue.glueMeasure ψ κ κ') :=
        lintegral_add_left hfLm _
    _ ≤ _ := (add_le_add hIL hIR).trans hcomb

/-- The coupling statement `Q_n(a)` of Chatterjee's Thm 4.1 for fixed constants. -/
def BridgeCouplingAt (C K l0 : ℝ) (n : ℕ) (a : ℤ) : Prop :=
  ∃ ρ : Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)), IsProbabilityMeasure ρ ∧
    ρ.map Prod.fst = uniformOn (pinnedWalks n a) ∧ IsBridgeLaw n (ρ.map Prod.snd) ∧
    ∀ lam : ℝ, 0 < lam → lam < l0 →
      ∫⁻ p, ENNReal.ofReal (Real.exp (lam * walkDev n a p)) ∂ρ ≤
        ENNReal.ofReal (Real.exp (C * Real.log n + K * lam ^ 2 * (a : ℝ) ^ 2 / n))

theorem bridge_step {c θ₀ C K l0 : ℝ} (hc : 1 < c)
    (htus : ∀ (n : ℕ) (e : Fin n → Bool) (k : ℕ),
      3 ≤ n → n ≤ 3 * k → 3 * k ≤ 2 * n →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (π : Ω → Equiv.Perm (Fin n))
        (Z : Ω → ℝ),
        IsProbabilityMeasure P ∧
        HasLaw π (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) P ∧
        HasLaw Z (gaussianReal 0 (((k : ℝ) * (n - k) / n).toNNReal)) P ∧
        ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |(walkSum (fun j => e (π ω j)) k : ℝ) -
              (k : ℝ) * (walkSum e n) / n - Z ω|)) ∂P ≤
            ENNReal.ofReal (Real.exp (1 + c * θ ^ 2 * (walkSum e n : ℝ) ^ 2 / n)))
    (hK : K = 8 * c) (hl0 : l0 ≤ θ₀ / 2) (hl0c : l0 ≤ 1 / (24 * c))
    (hC : 1 + Real.log 2 ≤ C * Real.log (3 / 2))
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : n ≤ 3 * k) (hk2 : 3 * k ≤ 2 * n) {a : ℤ} (ha : IsAllowed n a)
    (hL : ∀ s, IsAllowed k s → BridgeCouplingAt C K l0 k s)
    (hR : ∀ s, IsAllowed (n - k) s → BridgeCouplingAt C K l0 (n - k) s) :
    BridgeCouplingAt C K l0 n a := by
  classical
  have hkn : k < n := by omega
  have hk1' : 1 ≤ k := by omega
  obtain ⟨ψ, hψP, hψfst, hψsnd, hψae, hψT, hψL, hψR⟩ := exists_psi htus hn hk1 hk2 ha
  unfold BridgeCouplingAt at hL hR
  choose! ρL hρL using hL
  choose! ρR hρR using hR
  set κ : ℤ → Measure ((Fin (k + 1) → ℤ) × (Fin (k + 1) → ℝ)) := fun s =>
    if IsAllowed k s then ρL s else Measure.dirac (0, 0) with hκ
  set κ' : ℤ → Measure ((Fin (n - k + 1) → ℤ) × (Fin (n - k + 1) → ℝ)) := fun s =>
    if IsAllowed (n - k) (a - s) then ρR (a - s) else Measure.dirac (0, 0) with hκ'
  have hκP : ∀ s, IsProbabilityMeasure (κ s) := by
    intro s
    by_cases h : IsAllowed k s
    · simp only [hκ, h, ↓reduceIte]; exact (hρL s h).1
    · simp only [hκ, h, ↓reduceIte]; infer_instance
  have hκ'P : ∀ s, IsProbabilityMeasure (κ' s) := by
    intro s
    by_cases h : IsAllowed (n - k) (a - s)
    · simp only [hκ', h, ↓reduceIte]; exact (hρR (a - s) h).1
    · simp only [hκ', h, ↓reduceIte]; infer_instance
  haveI := hκP
  haveI := hκ'P
  haveI := hψP
  set γ := Glue.glueMeasure ψ κ κ' with hγ
  set F := gluePath hkn with hF
  have hFm : Measurable F := measurable_gluePath hkn
  have hgood : ∀ᵐ s ∂(ψ.map Prod.fst), IsAllowed k s ∧ IsAllowed (n - k) (a - s) := by
    rw [ae_map_iff measurable_fst.aemeasurable
      (MeasurableSet.of_discrete (s := {s : ℤ | IsAllowed k s ∧ IsAllowed (n - k) (a - s)}))]
    exact hψae
  refine ⟨γ.map F, inferInstance, ?_, ?_, ?_⟩
  · -- first marginal
    have e1 : (Prod.fst : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ) → _) ∘ F =
        (fun p : ℤ × ((Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ)) =>
          concatWalk hkn.le p.2.1 p.1 p.2.2) ∘ (fun q => (q.1.1, q.2.1.1, q.2.2.1)) := rfl
    have hpart : Measurable fun q : (ℤ × ℝ) × (((Fin (k + 1) → ℤ) × (Fin (k + 1) → ℝ)) ×
          ((Fin (n - k + 1) → ℤ) × (Fin (n - k + 1) → ℝ))) =>
          (q.1.1, q.2.1.1, q.2.2.1) := by fun_prop
    rw [Measure.map_map measurable_fst hFm, e1,
      ← Measure.map_map (measurable_of_countable _) hpart, hγ, Glue.glueMeasure_map_fst_part, hψfst]
    refine map_concat_pinned hkn (Glue.fstKernel κ κ') ?_
    rw [← hψfst]
    filter_upwards [hgood] with s hs
    have h1 : κ s = ρL s := by simp only [hκ, hs.1, ↓reduceIte]
    have h2 : κ' s = ρR (a - s) := by simp only [hκ', hs.2, ↓reduceIte]
    show ((κ s).map Prod.fst).prod ((κ' s).map Prod.fst) = _
    rw [h1, h2, (hρL s hs.1).2.1, (hρR (a - s) hs.2).2.1]
  · -- second marginal
    obtain ⟨x₀, hx₀⟩ := hψae.exists
    have hbL : IsBridgeLaw k ((ρL x₀.1).map Prod.snd) := (hρL x₀.1 hx₀.1).2.2.1
    have hbR : IsBridgeLaw (n - k) ((ρR (a - x₀.1)).map Prod.snd) := (hρR (a - x₀.1) hx₀.2).2.2.1
    have := hbL.1
    have := hbR.1
    have hae : ∀ᵐ x ∂ψ, (κ x.1).map Prod.snd = (ρL x₀.1).map Prod.snd ∧
        (κ' x.1).map Prod.snd = (ρR (a - x₀.1)).map Prod.snd := by
      filter_upwards [hψae] with x hx
      have h1 : κ x.1 = ρL x.1 := by simp only [hκ, hx.1, ↓reduceIte]
      have h2 : κ' x.1 = ρR (a - x.1) := by simp only [hκ', hx.2, ↓reduceIte]
      rw [h1, h2]
      exact ⟨IsBridgeLaw.unique (hρL x.1 hx.1).2.2.1 hbL,
        IsBridgeLaw.unique (hρR (a - x.1) hx.2).2.2.1 hbR⟩
    have e2 : (Prod.snd : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ) → _) ∘ F =
        glueVec n k ∘ (fun q => (q.1.2, q.2.1.2, q.2.2.2)) := rfl
    have hpart : Measurable fun q : (ℤ × ℝ) × (((Fin (k + 1) → ℤ) × (Fin (k + 1) → ℝ)) ×
          ((Fin (n - k + 1) → ℤ) × (Fin (n - k + 1) → ℝ))) =>
          (q.1.2, q.2.1.2, q.2.2.2) := by fun_prop
    rw [Measure.map_map measurable_snd hFm, e2, ← Measure.map_map (measurable_glueVec n k) hpart,
      hγ, Glue.glueMeasure_map_snd_part ψ κ κ' _ _ hae, hψsnd]
    exact isBridgeLaw_glue hk1' hkn hbL hbR
  · intro lam hlam0 hlaml
    have hΦ : Measurable fun p : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ) =>
        ENNReal.ofReal (Real.exp (lam * walkDev n a p)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_walkDev n a)))
    rw [lintegral_map hΦ hFm]
    have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hC0 : 0 ≤ C := by
      by_contra hneg
      have hneg' := not_le.1 hneg
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      nlinarith
    have hlamθ : 2 * lam ≤ θ₀ := by linarith
    have hKpos : 0 < K := by rw [hK]; linarith
    have hα0 : 0 ≤ 2 * K * lam ^ 2 := by positivity
    have hα : 2 * K * lam ^ 2 ≤ 1 / 36 := by
      have h2 : lam * (24 * c) ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 24 * c)).1 (by linarith : lam ≤ 1 / (24 * c))
        exact this
      have h3 : (24 * c * lam) ^ 2 ≤ 1 := by
        have h4 : 0 ≤ 24 * c * lam := by positivity
        nlinarith
      rw [hK]
      have h5 : c * lam ^ 2 ≤ c ^ 2 * lam ^ 2 := by
        have : c ≤ c ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
      nlinarith
    have hBL : ∀ᵐ x ∂ψ, ∫⁻ u, ENNReal.ofReal (Real.exp (lam * walkDev k x.1 u)) ∂(κ x.1) ≤
        ENNReal.ofReal (Real.exp (C * Real.log k + K * lam ^ 2 * (x.1 : ℝ) ^ 2 / k)) := by
      filter_upwards [hψae] with x hx
      have h1 : κ x.1 = ρL x.1 := by simp only [hκ, hx.1, ↓reduceIte]
      rw [h1]
      exact (hρL x.1 hx.1).2.2.2 lam hlam0 hlaml
    have hBR : ∀ᵐ x ∂ψ, ∫⁻ u, ENNReal.ofReal (Real.exp (lam * walkDev (n - k) (a - x.1) u))
        ∂(κ' x.1) ≤ ENNReal.ofReal (Real.exp (C * Real.log ((n - k : ℕ) : ℝ) +
          K * lam ^ 2 * ((a : ℝ) - x.1) ^ 2 / ((n - k : ℕ) : ℝ))) := by
      filter_upwards [hψae] with x hx
      have h1 : κ' x.1 = ρR (a - x.1) := by simp only [hκ', hx.2, ↓reduceIte]
      rw [h1]
      have := (hρR (a - x.1) hx.2).2.2.2 lam hlam0 hlaml
      simpa [Int.cast_sub] using this
    exact glue_bound hK hC0 hC hk1 hk2 hkn hlam0 hlamθ hα0 hα ψ κ κ' hψT hψL hψR hBL hBR


section Base

theorem ae_mem_uniformOn_finset {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (A : Finset X) : ∀ᵐ x ∂(uniformOn (↑A : Set X)), x ∈ A := by
  classical
  rw [ae_iff]
  have : {x | ¬ x ∈ A} = ((↑A : Set X))ᶜ := by ext x; simp
  rw [this, uniformOn_eq_zero_iff A.finite_toSet]
  ext x; simp

theorem ae_prod_fst_mem {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) [SFinite μ] [SFinite ν] {s : Set X} (h : ∀ᵐ x ∂μ, x ∈ s) : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ s := by
  have : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ s := by
    rw [ae_iff]
    have e : {p : X × Y | ¬ p.1 ∈ s} = sᶜ ×ˢ Set.univ := by ext p; simp
    rw [e, Measure.prod_prod]
    have : μ sᶜ = 0 := ae_iff.1 h
    simp [this]
  exact this

theorem lintegral_prod_uniform_le {W V : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace V] (A : Finset W) (hA : A.Nonempty) (ν : Measure V) [IsProbabilityMeasure ν]
    {Φ : W × V → ℝ≥0∞} {G : V → ℝ≥0∞} (hG : Measurable G) (h : ∀ w ∈ A, ∀ v, Φ (w, v) ≤ G v) :
    ∫⁻ p, Φ p ∂((uniformOn (↑A : Set W)).prod ν) ≤ ∫⁻ v, G v ∂ν := by
  classical
  haveI : IsProbabilityMeasure (uniformOn (↑A : Set W)) :=
    isProbabilityMeasure_uniformOn A.finite_toSet (by simpa using hA)
  have hae : ∀ᵐ p ∂((uniformOn (↑A : Set W)).prod ν), p.1 ∈ A :=
    ae_prod_fst_mem _ _ (ae_mem_uniformOn_finset A)
  calc ∫⁻ p, Φ p ∂((uniformOn (↑A : Set W)).prod ν)
      ≤ ∫⁻ p, G p.2 ∂((uniformOn (↑A : Set W)).prod ν) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with p hp
        exact h p.1 hp p.2
    _ = ∫⁻ v, G v ∂ν := by
        rw [← lintegral_map hG measurable_snd, Measure.map_snd_prod]; simp

/-- Base case `n = 1` (independent coupling). -/
theorem bridgeCoupling_one {C K l0 : ℝ} (hK : 0 ≤ K) {a : ℤ} (ha : IsAllowed 1 a) :
    BridgeCouplingAt C K l0 1 a := by
  classical
  unfold BridgeCouplingAt
  have hne : (pinnedFinset 1 a).Nonempty := by
    obtain ⟨w, hw⟩ := ha
    exact ⟨w, mem_pinnedFinset.2 hw⟩
  have hP : IsProbabilityMeasure (uniformOn (↑(pinnedFinset 1 a) : Set (Fin 2 → ℤ))) :=
    isProbabilityMeasure_uniformOn (Finset.finite_toSet _) (by simpa using hne)
  rw [pinnedWalks_eq_coe]
  refine ⟨(uniformOn (↑(pinnedFinset 1 a) : Set (Fin 2 → ℤ))).prod
    (Measure.dirac (0 : Fin 2 → ℝ)), inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_fst_prod]; simp
  · rw [Measure.map_snd_prod]; simpa using isBridgeLaw_one
  · intro lam hlam0 _
    have hG : Measurable fun v : Fin 2 → ℝ => ENNReal.ofReal (Real.exp (lam * (|v 0| + |v 1|))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))
    refine (lintegral_prod_uniform_le (pinnedFinset 1 a) hne (Measure.dirac (0 : Fin 2 → ℝ))
      (G := fun v : Fin 2 → ℝ => ENNReal.ofReal (Real.exp (lam * (|v 0| + |v 1|)))) hG ?_).trans ?_
    · intro w hw v
      have hpin := mem_pinnedFinset.1 hw
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hlam0.le
      rw [walkDev_le_iff]
      intro i
      fin_cases i
      · have h0 := hpin.1
        simp [h0]
      · have h1 : w 1 = a := hpin.2.1
        simp [h1]
    · rw [lintegral_dirac' _ hG]
      simp only [Pi.zero_apply, abs_zero, add_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_exp
      simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, div_one]
      have : 0 ≤ lam ^ 2 * (a : ℝ) ^ 2 := by positivity
      nlinarith

theorem lintegral_ofReal_exp_mul_gaussianReal' (v : ℝ≥0) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(gaussianReal 0 v) =
      ENNReal.ofReal (Real.exp (v * t ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  congr 1
  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) t
  simpa [mgf] using this

/-- Base case `n = 2` (independent coupling). -/
theorem bridgeCoupling_two {C K l0 : ℝ} (hK : 0 ≤ K) (hl0 : l0 ≤ 1) (hC : 6 ≤ C) {a : ℤ}
    (ha : IsAllowed 2 a) : BridgeCouplingAt C K l0 2 a := by
  classical
  unfold BridgeCouplingAt
  have hne : (pinnedFinset 2 a).Nonempty := by
    obtain ⟨w, hw⟩ := ha
    exact ⟨w, mem_pinnedFinset.2 hw⟩
  have hP : IsProbabilityMeasure (uniformOn (↑(pinnedFinset 2 a) : Set (Fin 3 → ℤ))) :=
    isProbabilityMeasure_uniformOn (Finset.finite_toSet _) (by simpa using hne)
  haveI : IsProbabilityMeasure bridgeLawTwo := by
    have := isBridgeLaw_two.1
    infer_instance
  rw [pinnedWalks_eq_coe]
  refine ⟨(uniformOn (↑(pinnedFinset 2 a) : Set (Fin 3 → ℤ))).prod bridgeLawTwo, inferInstance,
    ?_, ?_, ?_⟩
  · rw [Measure.map_fst_prod]; simp
  · rw [Measure.map_snd_prod]; simpa using isBridgeLaw_two
  · intro lam hlam0 hlaml
    have hlam1 : lam ≤ 1 := by linarith
    set G : (Fin 3 → ℝ) → ℝ≥0∞ := fun v =>
      ENNReal.ofReal (Real.exp (lam * (1 + (|v 0| + |v 1| + |v 2|)))) with hG
    have hGm : Measurable G :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))
    refine (lintegral_prod_uniform_le (pinnedFinset 2 a) hne bridgeLawTwo hGm ?_).trans ?_
    · intro w hw v
      have hpin := mem_pinnedFinset.1 hw
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hlam0.le
      have h0 := hpin.1
      have h2 : w 2 = a := hpin.2.1
      have s0 := hpin.2.2 0
      have s1 := hpin.2.2 1
      have e0 : (0 : Fin 2).succ = 1 := rfl
      have e1 : (0 : Fin 2).castSucc = 0 := rfl
      have e2 : (1 : Fin 2).succ = 2 := rfl
      have e3 : (1 : Fin 2).castSucc = 1 := rfl
      rw [e0, e1, h0, sub_zero] at s0
      rw [e2, e3, h2] at s1
      have hw1 : |(w 1 : ℝ)| ≤ 1 := by
        have : (|w 1| : ℤ) ≤ 1 := s0.le
        exact_mod_cast this
      have haw : |(a : ℝ) - (w 1 : ℝ)| ≤ 1 := by
        have : (|a - w 1| : ℤ) ≤ 1 := s1.le
        exact_mod_cast this
      have hmid : |(w 1 : ℝ) - (a : ℝ) / 2| ≤ 1 := by
        rw [abs_le] at hw1 haw ⊢
        constructor <;> linarith [hw1.1, hw1.2, haw.1, haw.2]
      have hmain : ∀ i : Fin 3, |(w i : ℝ) - (i.val : ℝ) * (a : ℝ) / ((2 : ℕ) : ℝ)| ≤ 1 := by
        intro i
        fin_cases i
        · simp [h0]
        · simpa using hmid
        · have : (w 2 : ℝ) = a := by exact_mod_cast h2
          simp [this]
      have a0 := abs_nonneg (v 0)
      have a1 := abs_nonneg (v 1)
      have a2 := abs_nonneg (v 2)
      rw [walkDev_le_iff]
      intro i
      have hsub : |(w i : ℝ) - (i.val : ℝ) * (a : ℝ) / ((2 : ℕ) : ℝ) - v i| ≤
          |(w i : ℝ) - (i.val : ℝ) * (a : ℝ) / ((2 : ℕ) : ℝ)| + |v i| := abs_sub _ _
      have hvi : |v i| ≤ |v 0| + |v 1| + |v 2| := by
        fin_cases i <;> simp <;> linarith
      simp only at hsub ⊢
      linarith [hmain i]
    · have hmap : ∫⁻ v, G v ∂bridgeLawTwo =
          ∫⁻ z, G (z • (![0, 1, 0] : Fin 3 → ℝ)) ∂(gaussianReal 0 (1 / 2 : ℝ≥0)) := by
        unfold bridgeLawTwo
        rw [lintegral_map hGm (by fun_prop)]
      rw [hmap]
      have hG1 : ∀ z : ℝ, G (z • (![0, 1, 0] : Fin 3 → ℝ)) =
          ENNReal.ofReal (Real.exp (lam * (1 + |z|))) := by
        intro z; simp [hG]
      simp only [hG1]
      have hpt : ∀ z : ℝ, ENNReal.ofReal (Real.exp (lam * (1 + |z|))) ≤
          ENNReal.ofReal (Real.exp lam) * (ENNReal.ofReal (Real.exp (lam * z)) +
            ENNReal.ofReal (Real.exp ((-lam) * z))) := by
        intro z
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_add, mul_one, Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rcases le_total 0 z with hz | hz
        · rw [abs_of_nonneg hz]
          have := Real.exp_pos ((-lam) * z)
          linarith
        · rw [abs_of_nonpos hz]
          have := Real.exp_pos (lam * z)
          have e : lam * -z = (-lam) * z := by ring
          rw [e]; linarith
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left
        (show Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (lam * z))) by fun_prop),
        lintegral_ofReal_exp_mul_gaussianReal', lintegral_ofReal_exp_mul_gaussianReal']
      have hexp : ENNReal.ofReal (Real.exp lam) * (ENNReal.ofReal (Real.exp (((1 / 2 : ℝ≥0) : ℝ) *
            lam ^ 2 / 2)) + ENNReal.ofReal (Real.exp (((1 / 2 : ℝ≥0) : ℝ) * (-lam) ^ 2 / 2))) ≤
          ENNReal.ofReal (Real.exp (C * Real.log ((2 : ℕ) : ℝ) +
            K * lam ^ 2 * (a : ℝ) ^ 2 / ((2 : ℕ) : ℝ))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        have hb : Real.exp lam * (Real.exp (((1 / 2 : ℝ≥0) : ℝ) * lam ^ 2 / 2) +
            Real.exp (((1 / 2 : ℝ≥0) : ℝ) * (-lam) ^ 2 / 2)) ≤ 64 := by
          have e1 : Real.exp lam ≤ Real.exp 1 := Real.exp_le_exp.2 hlam1
          have e2 : Real.exp (((1 / 2 : ℝ≥0) : ℝ) * lam ^ 2 / 2) ≤ Real.exp 1 := by
            apply Real.exp_le_exp.2
            push_cast
            nlinarith
          have e3 : Real.exp (((1 / 2 : ℝ≥0) : ℝ) * (-lam) ^ 2 / 2) ≤ Real.exp 1 := by
            apply Real.exp_le_exp.2
            push_cast
            nlinarith
          have e4 := Real.exp_one_lt_three
          have e5 := Real.exp_pos 1
          nlinarith [mul_le_mul e1 (add_le_add e2 e3) (by positivity) e5.le]
        have hc : (64 : ℝ) ≤ Real.exp (C * Real.log ((2 : ℕ) : ℝ)) := by
          have : (64 : ℝ) = Real.exp (6 * Real.log 2) := by
            rw [show (6 : ℝ) * Real.log 2 = Real.log (2 ^ 6) by rw [Real.log_pow]; norm_num,
              Real.exp_log (by norm_num)]
            norm_num
          rw [this]
          apply Real.exp_le_exp.2
          push_cast
          have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          nlinarith
        have hk : 1 ≤ Real.exp (K * lam ^ 2 * (a : ℝ) ^ 2 / ((2 : ℕ) : ℝ)) :=
          Real.one_le_exp (by positivity)
        calc _ ≤ 64 := hb
          _ ≤ Real.exp (C * Real.log ((2 : ℕ) : ℝ)) := hc
          _ ≤ Real.exp (C * Real.log ((2 : ℕ) : ℝ)) * Real.exp (K * lam ^ 2 * (a : ℝ) ^ 2 /
              ((2 : ℕ) : ℝ)) := le_mul_of_one_le_right (Real.exp_pos _).le hk
          _ = _ := by rw [← Real.exp_add]
      exact hexp

end Base

theorem log_const_ineq : 1 + Real.log 2 ≤ 6 * Real.log (3 / 2) := by
  have h1 : 1 - ((3 : ℝ) / 2)⁻¹ ≤ Real.log (3 / 2) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h2 := Real.log_two_lt_d9
  norm_num at h1 h2 ⊢
  linarith

/-- **Chatterjee, Thm 4.1** (bridge coupling, `\label{maincoupling}`): there are universal
constants `C, K, λ₀` such that for every `n ≥ 2` and every allowed value `a` of `S_n` there is a
probability measure `ρ^n_a` on pairs (pinned walk, Gaussian vector) with first marginal the uniform
law on `𝓐^n_a`, second marginal the centered Gaussian law with covariance `(i ∧ j)(n - i ∨ j)/n`
(`IsBridgeLaw`), and `E exp(λ max_i |s_i - i a/n - z_i|) ≤ exp(C log n + K λ² a²/n)` for
`0 < λ < λ₀`. -/
theorem bridge_coupling : ∃ C K l0 : ℝ, 0 < l0 ∧ ∀ n : ℕ, 2 ≤ n → ∀ a : ℤ, IsAllowed n a →
    ∃ ρ : Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = uniformOn (pinnedWalks n a) ∧ IsBridgeLaw n (ρ.map Prod.snd) ∧
      ∀ lam : ℝ, 0 < lam → lam < l0 →
        ∫⁻ p, ENNReal.ofReal (Real.exp (lam * walkDev n a p)) ∂ρ ≤
          ENNReal.ofReal (Real.exp (C * Real.log n + K * lam ^ 2 * (a : ℝ) ^ 2 / n)) := by
  obtain ⟨c, θ₀, hc, hθ, htus⟩ := tusnady_cond
  refine ⟨6, 8 * c, min (θ₀ / 2) (1 / (24 * c)), lt_min (by linarith) (by positivity), ?_⟩
  have hl0 : min (θ₀ / 2) (1 / (24 * c)) ≤ θ₀ / 2 := min_le_left _ _
  have hl0c : min (θ₀ / 2) (1 / (24 * c)) ≤ 1 / (24 * c) := min_le_right _ _
  have hl01 : min (θ₀ / 2) (1 / (24 * c)) ≤ 1 := by
    refine hl0c.trans ?_
    rw [div_le_one (by positivity)]
    linarith
  have key : ∀ n : ℕ, 1 ≤ n → ∀ a : ℤ, IsAllowed n a →
      BridgeCouplingAt 6 (8 * c) (min (θ₀ / 2) (1 / (24 * c))) n a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn a ha
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · interval_cases n
        · exact bridgeCoupling_one (by linarith) ha
        · exact bridgeCoupling_two (by linarith) hl01 le_rfl ha
      · refine bridge_step hc htus rfl hl0 hl0c log_const_ineq h3 (k := n / 2) (by omega)
          (by omega) ha ?_ ?_
        · intro s hs
          exact ih (n / 2) (by omega) (by omega) s hs
        · intro s hs
          exact ih (n - n / 2) (by omega) (by omega) s hs
  intro n hn a ha
  exact key n (by omega) a ha

/-- Thm 4.1 with the first marginal written as the walk of a uniformly permuted `±1` sequence
(the carrier of `tusnady_cond`). -/
theorem bridge_coupling_perm : ∃ C K l0 : ℝ, 0 < l0 ∧ ∀ (n : ℕ), 2 ≤ n → ∀ e : Fin n → Bool,
    ∃ ρ : Measure ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
        (fun π => walkOf fun j => e (π j)) ∧ IsBridgeLaw n (ρ.map Prod.snd) ∧
      ∀ lam : ℝ, 0 < lam → lam < l0 →
        ∫⁻ p, ENNReal.ofReal (Real.exp (lam * walkDev n (walkSum e n) p)) ∂ρ ≤
          ENNReal.ofReal (Real.exp (C * Real.log n +
            K * lam ^ 2 * (walkSum e n : ℝ) ^ 2 / n)) := by
  obtain ⟨C, K, l0, hl0, h⟩ := bridge_coupling
  refine ⟨C, K, l0, hl0, fun n hn e => ?_⟩
  obtain ⟨ρ, hρ, h1, h2, h3⟩ := h n hn (walkSum e n) ⟨walkOf e, walkOf_isPinned e⟩
  exact ⟨ρ, hρ, by rw [h1, map_walkOf_perm e rfl], h2, h3⟩

end

end DirectedUST.Infrastructure.KMT
