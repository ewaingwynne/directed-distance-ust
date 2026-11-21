module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.HalfLineRealization
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LocalEval

/-!
# Transfer of finite-dimensional laws from the windows to the half-line limit (packet F5, pair)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F5; AUTO-14).

* `evalLocal t x`: the value at time `t` of a half-line path (`DirectedUST.evalAt` on the
  zero-at-zero carrier, `evalAt_eq_evalLocal`);
* `map_eval_eq_of_marginal`: if `ν.map (finiteCutoffWindows N)` is the cutoff factor of a window
  law `νW`, then the vector of values at times `≤ N` has the same law under `ν` as under `νW`
  (the Billingsley cutoff is `1` on `[0, N]`).
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- Evaluation of a half-line path at time `t` (`t < 0` is read as `0`), as in `DirectedUST.evalAt`. -/
def evalLocal (t : ℝ) (x : CadlagLocal) : ℝ := x.1 ⟨max t 0, le_max_right _ _⟩

theorem evalAt_eq_evalLocal (t : ℝ) (x : CadlagLocalZero) :
    DirectedUST.evalAt t x = evalLocal t x.1 := rfl

theorem measurable_evalLocal (t : ℝ) : Measurable (evalLocal t) :=
  measurable_cadlagLocal_eval _

/-- Read the values at times `s i ≤ N` off the `N`-th cutoff window of a tuple. -/
def tupleEval {N k : ℕ} (s : Fin k → ℝ) (hs0 : ∀ i, 0 ≤ s i) (hsN : ∀ i, s i ≤ N)
    (τ : LocalCutoffTuple N) : Fin k → ℝ :=
  fun i => (τ ⟨N, Nat.lt_succ_self N⟩).path.1 ⟨s i, hs0 i, by linarith [hsN i]⟩

theorem measurable_tupleEval {N k : ℕ} (s : Fin k → ℝ) (hs0 : ∀ i, 0 ≤ s i)
    (hsN : ∀ i, s i ≤ N) : Measurable (tupleEval s hs0 hsN) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_j1WindowD_eval (T := (N : ℝ) + 1) (Nat.cast_add_one_pos N)
    ⟨s i, hs0 i, by linarith [hsN i]⟩).comp (measurable_pi_apply _)

theorem tupleEval_finiteCutoffWindows {N k : ℕ} (s : Fin k → ℝ) (hs0 : ∀ i, 0 ≤ s i)
    (hsN : ∀ i, s i ≤ N) (x : CadlagLocal) :
    tupleEval s hs0 hsN (finiteCutoffWindows N x) = fun i => x.1 ⟨s i, hs0 i⟩ := by
  funext i
  exact finiteCutoffWindows_apply_of_le N x (s i) (hs0 i) (hsN i)

theorem tupleEval_cutoffFactor {N k : ℕ} {T : ℝ} (hT : (N : ℝ) + 1 < T) (s : Fin k → ℝ)
    (hs0 : ∀ i, 0 ≤ s i) (hsN : ∀ i, s i ≤ N) (ξ : J1WindowD T (pos_of_cutoff_lt hT)) :
    tupleEval s hs0 hsN (cutoffFactor N hT ξ) =
      fun i => ξ.path.1 ⟨s i, hs0 i, by linarith [hsN i]⟩ := by
  funext i
  change ξ.path.1 _ * localCutoff N _ = _
  have : localCutoff N (localWindowTime (⟨s i, hs0 i, by linarith [hsN i]⟩ :
      J1Window ((N : ℝ) + 1))) = 1 := localCutoff_eq_one_of_le N _ (hsN i)
  rw [this, mul_one]
  rfl

/-- If the cutoff marginal of `ν` at level `N` is the cutoff factor of a window law, then the
vector of values at times `≤ N` has the same law under `ν` and under the window law. -/
theorem map_eval_eq_of_marginal {N k : ℕ} {T : ℝ} (hT : (N : ℝ) + 1 < T)
    (ν : ProbabilityMeasure CadlagLocal) (νW : ProbabilityMeasure (J1WindowD T (pos_of_cutoff_lt hT)))
    (h : ν.map (finiteCutoffWindows N) = νW.map (cutoffFactor N hT))
    (s : Fin k → ℝ) (hs0 : ∀ i, 0 ≤ s i) (hsN : ∀ i, s i ≤ N) :
    (ν : Measure CadlagLocal).map (fun x i => x.1 ⟨s i, hs0 i⟩) =
      (νW : Measure _).map (fun ξ : J1WindowD T (pos_of_cutoff_lt hT) =>
        fun i => ξ.path.1 ⟨s i, hs0 i, by linarith [hsN i]⟩) := by
  have h1 : (fun x : CadlagLocal => fun i => x.1 ⟨s i, hs0 i⟩) =
      tupleEval s hs0 hsN ∘ finiteCutoffWindows N :=
    funext fun x => (tupleEval_finiteCutoffWindows s hs0 hsN x).symm
  have h2 : (fun ξ : J1WindowD T (pos_of_cutoff_lt hT) =>
        fun i => ξ.path.1 ⟨s i, hs0 i, by linarith [hsN i]⟩) =
      tupleEval s hs0 hsN ∘ cutoffFactor N hT :=
    funext fun ξ => (tupleEval_cutoffFactor hT s hs0 hsN ξ).symm
  rw [h1, h2, ← Measure.map_map (measurable_tupleEval s hs0 hsN)
    (finiteCutoffWindows_measurable N),
    ← Measure.map_map (measurable_tupleEval s hs0 hsN) (measurable_cutoffFactor N hT)]
  exact congrArg (fun p : ProbabilityMeasure (LocalCutoffTuple N) =>
    (p : Measure (LocalCutoffTuple N)).map (tupleEval s hs0 hsN)) h

end

end

end DirectedUST.Infrastructure.HeavyTail
