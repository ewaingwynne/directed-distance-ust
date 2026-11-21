module

public import DirectedDistances.Probability.SkorokhodJ1LocalLawCriterionFinal
public import DirectedDistances.Probability.SkorokhodJ1WindowCylinder
public import DirectedDistances.Probability.SkorokhodJ1WindowDEvalInterior

/-!
# Restriction of finite-window paths to a shorter window

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F4; AUTO-14).  A re-proof, in this project, of the
generic content of the restriction `J1WindowD T → J1WindowD S` (`S < T`) of Billingsley, Thm 16.2:

* `restrictWindow`: restriction of a path on `[0, T]` to `[0, S]`;
* `measurable_restrictWindow`: it is Borel measurable;
* `exists_repairedTimeChange`: a time change of `[0, T]` that is `δ`-close to the identity is
  repaired near `S` into a time change of `[0, S]` (the point `S` is sent to `S`);
* `continuousAt_restrictWindow`: the restriction is continuous at every path that is continuous at
  the right endpoint `S`.
-/

open Filter Set Topology MeasureTheory
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- The inclusion of the window `[0, S]` into `[0, T]`, `S ≤ T`. -/
def inclWindow {S T : ℝ} (hST : S ≤ T) (t : J1Window S) : J1Window T :=
  ⟨t, t.2.1, t.2.2.trans hST⟩

@[simp] theorem coe_inclWindow {S T : ℝ} (hST : S ≤ T) (t : J1Window S) :
    ((inclWindow hST t : J1Window T) : ℝ) = t := rfl

theorem continuous_inclWindow {S T : ℝ} (hST : S ≤ T) : Continuous (inclWindow hST) :=
  Continuous.subtype_mk continuous_subtype_val _

theorem strictMono_inclWindow {S T : ℝ} (hST : S ≤ T) : StrictMono (inclWindow hST) :=
  fun _ _ h => h

/-- Restricting a càdlàg path on `[0, T]` to `[0, S]` gives a càdlàg path. -/
theorem isCadlag_comp_inclWindow {S T : ℝ} (hST : S ≤ T) {f : J1Window T → ℝ}
    (hf : IsCadlag f) : IsCadlag (fun t : J1Window S => f (inclWindow hST t)) := by
  constructor
  · intro a
    exact (hf.isRightContinuous (inclWindow hST a)).comp
      (continuous_inclWindow hST).continuousWithinAt
      (fun u hu => strictMono_inclWindow hST hu)
  · intro a
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (inclWindow hST a)
    refine ⟨l, hl.comp ?_⟩
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_inclWindow hST).tendsto a).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun u hu => strictMono_inclWindow hST hu

/-- Restriction of a path on `[0, T]` to the shorter window `[0, S]`. -/
def restrictWindow {S T : ℝ} (hS : 0 < S) (hST : S < T) :
    J1WindowD T (hS.trans hST) → J1WindowD S hS :=
  fun x => ⟨⟨fun t => x.path.1 (inclWindow hST.le t), isCadlag_comp_inclWindow hST.le x.path.2⟩⟩

@[simp] theorem restrictWindow_apply {S T : ℝ} (hS : 0 < S) (hST : S < T)
    (x : J1WindowD T (hS.trans hST)) (t : J1Window S) :
    (restrictWindow hS hST x).path.1 t = x.path.1 (inclWindow hST.le t) := rfl

/-- The restriction `J1WindowD T → J1WindowD S` is Borel measurable: its time evaluations are. -/
theorem measurable_restrictWindow {S T : ℝ} (hS : 0 < S) (hST : S < T) :
    Measurable (restrictWindow hS hST) := by
  classical
  let eS : J1Window S := ⟨S, hS.le, le_rfl⟩
  obtain ⟨D, hDcount, hD⟩ := TopologicalSpace.exists_countable_dense (J1Window S)
  let D' : Set (J1Window S) := insert eS D
  have hD'dense : Dense D' := hD.mono (Set.subset_insert _ _)
  have hD'count : D'.Countable := hDcount.insert _
  have heval : Measurable (fun x : J1WindowD T (hS.trans hST) =>
      fun t : D' => (restrictWindow hS hST x).path.1 t.val) := by
    apply measurable_pi_iff.mpr
    intro t
    exact measurable_j1WindowD_eval (hS.trans hST) (inclWindow hST.le t.val)
  apply Measurable.of_comap_le
  change (borel (J1WindowD S hS)).comap (restrictWindow hS hST) ≤
      borel (J1WindowD T (hS.trans hST))
  rw [borel_eq_comap_pi_eval hS D' hD'dense hD'count (Set.mem_insert _ _),
    MeasurableSpace.comap_comp]
  exact heval.comap_le

/-- Repair of a time change of `[0, T]` near `S`: a time change `φ` with displacement at most `δ`
is modified on `(S - η, S]` (linear interpolation) to a time change of `[0, S]`, agreeing with `φ`
up to `S - η`, with displacement at most `δ` everywhere and values `≥ S - η - δ` after `S - η`. -/
theorem exists_repairedTimeChange {S T : ℝ} (hST : S < T) (φ : J1TimeChange T)
    (η δ : ℝ) (hη : 0 < η) (hηS : η < S) (hδη : δ < η)
    (hδ : ∀ t : J1Window T, |(φ t : ℝ) - t| ≤ δ) :
    ∃ μ : J1TimeChange S,
      (∀ t : J1Window S, (t : ℝ) ≤ S - η →
        ((μ t : J1Window S) : ℝ) = (φ (inclWindow hST.le t) : ℝ)) ∧
      (∀ t : J1Window S, S - η < (t : ℝ) → S - η - δ ≤ ((μ t : J1Window S) : ℝ)) ∧
      (∀ t : J1Window S, |((μ t : J1Window S) : ℝ) - t| ≤ δ) := by
  classical
  set a : ℝ := S - η with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  let a' : J1Window S := ⟨a, ha0.le, by rw [ha]; linarith⟩
  set b : ℝ := (φ (inclWindow hST.le a') : ℝ) with hb
  have hab : |b - a| ≤ δ := hδ (inclWindow hST.le a')
  have hb0 : 0 ≤ b := (φ (inclWindow hST.le a')).2.1
  have hbS : b < S := by
    have := (abs_le.mp hab).2
    linarith
  have hbl : a - δ ≤ b := by have := (abs_le.mp hab).1; linarith
  have hSb : 0 < S - b := by linarith
  set c : ℝ := (S - b) / η with hc
  have hc0 : 0 < c := div_pos hSb hη
  have hηc : η * c = S - b := by rw [hc]; field_simp
  let g : J1Window S → ℝ := fun t =>
    if (t : ℝ) ≤ a then (φ (inclWindow hST.le t) : ℝ) else b + ((t : ℝ) - a) * c
  have hg_mem : ∀ t, g t ∈ Icc (0 : ℝ) S := by
    intro t
    by_cases ht : (t : ℝ) ≤ a
    · simp only [g, ht, ↓reduceIte]
      refine ⟨(φ (inclWindow hST.le t)).2.1, ?_⟩
      have hle : φ (inclWindow hST.le t) ≤ φ (inclWindow hST.le a') :=
        φ.monotone (by change (t : ℝ) ≤ a; exact ht)
      have : (φ (inclWindow hST.le t) : ℝ) ≤ b := hle
      linarith
    · simp only [g, ht, ↓reduceIte]
      push Not at ht
      have h1 : (t : ℝ) - a ≤ η := by have := t.2.2; rw [ha] at *; linarith
      refine ⟨by nlinarith, ?_⟩
      nlinarith
  let G : J1Window S → J1Window S := fun t => ⟨g t, hg_mem t⟩
  have hGcoe : ∀ t, ((G t : J1Window S) : ℝ) = g t := fun _ => rfl
  have hmono : StrictMono G := by
    intro x y hxy
    have hxy' : (x : ℝ) < y := hxy
    change g x < g y
    by_cases hx : (x : ℝ) ≤ a
    · by_cases hy : (y : ℝ) ≤ a
      · simp only [g, hx, ↓reduceIte, hy, ↓reduceIte]
        exact φ.strictMono (strictMono_inclWindow hST.le hxy)
      · simp only [g, hx, ↓reduceIte, hy, ↓reduceIte]
        push Not at hy
        have hle : φ (inclWindow hST.le x) ≤ φ (inclWindow hST.le a') :=
          φ.monotone (by change (x : ℝ) ≤ a; exact hx)
        have : (φ (inclWindow hST.le x) : ℝ) ≤ b := hle
        nlinarith
    · have hy : ¬ (y : ℝ) ≤ a := by linarith [not_le.mp hx]
      simp only [g, hx, ↓reduceIte, hy, ↓reduceIte]
      nlinarith
  have hsurj : Function.Surjective G := by
    intro y
    by_cases hy : (y : ℝ) ≤ b
    · set u : J1Window T := φ.symm (inclWindow hST.le y) with hu
      have hφu : φ u = inclWindow hST.le y := φ.apply_symm_apply _
      have hule : u ≤ inclWindow hST.le a' := by
        rw [← φ.le_iff_le, hφu]
        change (y : ℝ) ≤ b
        exact hy
      have hua : (u : ℝ) ≤ a := hule
      let t0 : J1Window S := ⟨u, u.2.1, by rw [ha] at hua; linarith⟩
      refine ⟨t0, Subtype.ext ?_⟩
      rw [hGcoe]
      simp only [g, (show (t0 : ℝ) ≤ a from hua), ↓reduceIte]
      have : inclWindow hST.le t0 = u := Subtype.ext rfl
      rw [this, hφu]; rfl
    · push Not at hy
      have hyS : (y : ℝ) ≤ S := y.2.2
      let t0 : J1Window S := ⟨a + ((y : ℝ) - b) / c, by
        have : 0 < ((y : ℝ) - b) / c := div_pos (by linarith) hc0
        linarith, by
        have : ((y : ℝ) - b) / c ≤ η := by
          rw [div_le_iff₀ hc0]; nlinarith
        rw [ha] at *; linarith⟩
      refine ⟨t0, Subtype.ext ?_⟩
      rw [hGcoe]
      have ht0 : ¬ (t0 : ℝ) ≤ a := by
        have : 0 < ((y : ℝ) - b) / c := div_pos (by linarith) hc0
        change ¬ a + ((y : ℝ) - b) / c ≤ a
        linarith
      simp only [g, ht0, ↓reduceIte]
      change b + (a + ((y : ℝ) - b) / c - a) * c = y
      field_simp
      ring
  refine ⟨StrictMono.orderIsoOfSurjective G hmono hsurj, ?_, ?_, ?_⟩
  · intro t ht
    change g t = _
    simp only [g, ht, ↓reduceIte]
  · intro t ht
    change a - δ ≤ g t
    simp only [g, not_le.mpr ht, ↓reduceIte]
    nlinarith
  · intro t
    change |g t - t| ≤ δ
    by_cases ht : (t : ℝ) ≤ a
    · simp only [g, ht, ↓reduceIte]
      exact hδ (inclWindow hST.le t)
    · simp only [g, ht, ↓reduceIte]
      push Not at ht
      set r : ℝ := ((t : ℝ) - a) / η with hr
      have hr0 : 0 ≤ r := div_nonneg (by linarith) hη.le
      have hr1 : r ≤ 1 := by
        rw [hr, div_le_one hη]; have := t.2.2; rw [ha] at *; linarith
      have : b + ((t : ℝ) - a) * c - t = (b - a) * (1 - r) := by
        rw [hr, hc]
        field_simp
        ring
      rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
      calc |b - a| * (1 - r) ≤ |b - a| * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ ≤ δ := by rw [mul_one]; exact hab

/-- The restriction `J1WindowD T → J1WindowD S` is continuous at every path that is continuous at
the right endpoint `S` (Billingsley, 2nd ed., proof of Thm 16.2). -/
theorem continuousAt_restrictWindow {S T : ℝ} (hS : 0 < S) (hST : S < T)
    (x : J1WindowD T (hS.trans hST))
    (hx : ContinuousAt x.path.1 (⟨S, hS.le, hST.le⟩ : J1Window T)) :
    ContinuousAt (restrictWindow hS hST) x := by
  classical
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨ρ, hρ, hxρ⟩ := Metric.continuousAt_iff.mp hx (ε / 4) (by linarith)
  set η : ℝ := min (ρ / 4) (S / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηS : η < S := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hηρ : η ≤ ρ / 4 := min_le_left _ _
  set δ : ℝ := min (η / 2) (ε / 4) with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδη : δ ≤ η / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  refine ⟨δ, hδ0, ?_⟩
  intro y hy
  have hy' : (⨅ φ : J1TimeChange T,
      max (⨆ t : J1Window T, |((φ t : ℝ) - (t : ℝ))|)
        (⨆ t : J1Window T, |y.path.1 (φ t) - x.path.1 t|)) < δ := hy
  obtain ⟨φ, hφ⟩ := exists_lt_of_ciInf_lt hy'
  have h1 := (max_lt_iff.mp hφ).1
  have h2 := (max_lt_iff.mp hφ).2
  have hne : Nonempty (J1Window T) := ⟨⟨0, le_rfl, (hS.trans hST).le⟩⟩
  have hδφ : ∀ s : J1Window T, |(φ s : ℝ) - s| ≤ δ := fun s =>
    (le_ciSup (j1WindowTimeChangeDistortion_bddAbove φ) s).trans h1.le
  have hval : ∀ s : J1Window T, |y.path.1 (φ s) - x.path.1 s| ≤ δ := fun s =>
    (le_ciSup (j1WindowValueError_bddAbove y.path x.path φ) s).trans h2.le
  obtain ⟨μ, hμl, hμb, hμs⟩ :=
    exists_repairedTimeChange hST φ η δ hη0 hηS (by linarith) hδφ
  have key : ∀ t : J1Window S,
      |y.path.1 (inclWindow hST.le (μ t)) - x.path.1 (inclWindow hST.le t)| ≤ 3 * ε / 4 := by
    intro t
    by_cases ht : (t : ℝ) ≤ S - η
    · have : inclWindow hST.le (μ t) = φ (inclWindow hST.le t) := Subtype.ext (hμl t ht)
      rw [this]
      have := hval (inclWindow hST.le t)
      linarith
    · have ht' : S - η < (t : ℝ) := lt_of_not_ge ht
      have htS : (t : ℝ) ≤ S := t.2.2
      set s : J1Window T := inclWindow hST.le (μ t) with hs
      set u : J1Window T := φ.symm s with hu
      have hφu' : φ u = s := φ.apply_symm_apply s
      have hμt := μ t |>.2
      have h3 := hμb t ht'
      have h4 := abs_le.mp (hδφ u)
      have hφu : ((φ u : J1Window T) : ℝ) = (μ t : ℝ) := congrArg Subtype.val hφu'
      have hμtS : ((μ t : J1Window S) : ℝ) ≤ S := hμt.2
      have hu1 : dist u (⟨S, hS.le, hST.le⟩ : J1Window T) < ρ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(u : ℝ) - S| < ρ
        rw [abs_lt]
        constructor <;> linarith
      have ht2 : dist (inclWindow hST.le t) (⟨S, hS.le, hST.le⟩ : J1Window T) < ρ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(t : ℝ) - S| < ρ
        rw [abs_lt]
        constructor <;> linarith
      have e1 := abs_lt.mp (by simpa only [Real.dist_eq] using hxρ hu1)
      have e2 := abs_lt.mp (by simpa only [Real.dist_eq] using hxρ ht2)
      have e3 := abs_le.mp (hval u)
      rw [hφu'] at e3
      rw [abs_le]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  have hbdd : BddBelow (Set.range fun ψ : J1TimeChange S =>
      max (⨆ t : J1Window S, |((ψ t : ℝ) - (t : ℝ))|)
        (⨆ t : J1Window S, |(restrictWindow hS hST y).path.1 (ψ t) -
          (restrictWindow hS hST x).path.1 t|)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact le_max_of_le_left (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hneS : Nonempty (J1Window S) := ⟨⟨0, le_rfl, hS.le⟩⟩
  change (⨅ ψ : J1TimeChange S,
      max (⨆ t : J1Window S, |((ψ t : ℝ) - (t : ℝ))|)
        (⨆ t : J1Window S, |(restrictWindow hS hST y).path.1 (ψ t) -
          (restrictWindow hS hST x).path.1 t|)) < ε
  refine lt_of_le_of_lt (ciInf_le hbdd μ) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (ciSup_le fun t => hμs t) (by linarith)
  · exact lt_of_le_of_lt (ciSup_le fun t => key t) (by linarith)

end

end

end DirectedUST.Infrastructure.HeavyTail
