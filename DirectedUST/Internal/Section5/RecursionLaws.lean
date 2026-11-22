module

public import DirectedUST.Internal.Section5.Deep
public import DirectedUST.Internal.Section4.StageCI
public import DirectedUST.Internal.Section4.Stationary
public import DirectedUST.Internal.Thm17.LChain

/-!
# Lemma 5.2, laws of the increments (packet L52)

Ingredients of the recursion (5.13): the increments `D_k = B(k) - B(k-1)` of the canonical Busemann
function are independent (`thm_1_7_1_of_CI`, under the hypothesis `CI : Lemma219CI`), those with
`k ≤ 0` have the pmf `fpm`, those with `k ≥ 1` the pmf `gpm` (stationarity), `D_k ≤ 1` for `k ≤ 0`,
and the pmfs are nonnegative with total mass one.  The product formulas for two and three
increments, and the splitting of the measure of an event along the values of an integer variable,
are the tools of the case computation in `Recursion.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

theorem ae_isBusemann_busemannFn : ∀ᵐ ω ∂walkLaw, IsBusemann ω (busemannFn ω) := by
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome] with ω hS hx
  exact isBusemann_busemannFn ω hS hx

theorem measurable_incr_busemannFn' (k : ℤ) :
    Measurable fun ω : ℕ → Step => incr (busemannFn ω) k := measurable_incr_busemannFn k

/-- independence of the increments of `busemannFn`, conditional on `Lemma219CI` -/
theorem iIndepFun_incr_busemannFn_of_CI (CI : Lemma219CI) :
    iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => incr (busemannFn ω) k) walkLaw :=
  thm_1_7_1_of_CI CI busemannFn measurable_busemannFn ae_isBusemann_busemannFn

/-- the product formula for finitely many increments -/
theorem measureReal_iInter_incr (CI : Lemma219CI) (S : Finset ℤ) (p : ℤ → ℤ) :
    walkLaw.real (⋂ i ∈ S, (fun ω : ℕ → Step => incr (busemannFn ω) i) ⁻¹' {p i}) =
      ∏ i ∈ S, walkLaw.real ((fun ω : ℕ → Step => incr (busemannFn ω) i) ⁻¹' {p i}) := by
  have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (iIndepFun_incr_busemannFn_of_CI CI)) S
    (sets := fun i => {p i}) (fun i _ => MeasurableSet.singleton _)
  simp only [measureReal_def]
  rw [h, ENNReal.toReal_prod]

theorem measureReal_incr_two (CI : Lemma219CI) {a b : ℤ} (hab : a ≠ b) (p q : ℤ) :
    walkLaw.real {ω | incr (busemannFn ω) a = p ∧ incr (busemannFn ω) b = q} =
      walkLaw.real {ω | incr (busemannFn ω) a = p} * walkLaw.real {ω | incr (busemannFn ω) b = q} := by
  have h := measureReal_iInter_incr CI {a, b} (fun i => if i = a then p else q)
  rw [Finset.prod_pair hab] at h
  simp only [↓reduceIte, hab.symm] at h
  have e : (⋂ i ∈ ({a, b} : Finset ℤ), (fun ω : ℕ → Step => incr (busemannFn ω) i) ⁻¹'
      {if i = a then p else q}) = {ω | incr (busemannFn ω) a = p ∧ incr (busemannFn ω) b = q} := by
    ext ω
    simp [hab.symm]
  rw [e] at h
  exact h

theorem measureReal_incr_three (CI : Lemma219CI) {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p q r : ℤ) :
    walkLaw.real {ω | incr (busemannFn ω) a = p ∧ incr (busemannFn ω) b = q ∧
        incr (busemannFn ω) c = r} =
      walkLaw.real {ω | incr (busemannFn ω) a = p} * walkLaw.real {ω | incr (busemannFn ω) b = q} *
        walkLaw.real {ω | incr (busemannFn ω) c = r} := by
  have h := measureReal_iInter_incr CI {a, b, c} (fun i => if i = a then p else if i = b then q else r)
  rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc] at h
  simp only [↓reduceIte, hab.symm, hac.symm, hbc.symm] at h
  have e : (⋂ i ∈ ({a, b, c} : Finset ℤ), (fun ω : ℕ → Step => incr (busemannFn ω) i) ⁻¹'
      {if i = a then p else if i = b then q else r}) =
      {ω | incr (busemannFn ω) a = p ∧ incr (busemannFn ω) b = q ∧ incr (busemannFn ω) c = r} := by
    ext ω
    simp [hab.symm, hac.symm, hbc.symm]
  rw [e] at h
  rw [h, mul_assoc]; rfl

/-- the pmf of the increments at times `k ≤ 0` -/
theorem measureReal_incr_left (k : ℤ) (hk : k ≤ 0) (x : ℤ) :
    walkLaw.real {ω | incr (busemannFn ω) k = x} = fpm x := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
  have h := identDistrib_incr_busemannFn_left m
  have := h.measure_mem_eq (MeasurableSet.singleton x)
  simp only [fpm, measureReal_def]
  congr 1

/-- the pmf of the increments at times `k ≥ 1` -/
theorem measureReal_incr_right (k : ℤ) (hk : 1 ≤ k) (x : ℤ) :
    walkLaw.real {ω | incr (busemannFn ω) k = x} = gpm x := by
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = (k' : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  by_cases h0 : k' = 0
  · subst h0
    simp only [gpm, Nat.cast_zero, zero_add, incr]
    rfl
  have h := identDistrib_incr_busemannFn_right k' (by omega)
  have := h.measure_mem_eq (MeasurableSet.singleton x)
  simp only [gpm, measureReal_def]
  rw [show ({ω : ℕ → Step | busemannFn ω 1 - busemannFn ω 0 = x}) =
    (fun ω => incr (busemannFn ω) 1) ⁻¹' {x} from rfl]
  congr 1

/-- splitting the measure of an event along the values of an integer variable -/
theorem hasSum_real_split {φ : (ℕ → Step) → ℤ} (hφ : Measurable φ) {W : Set (ℕ → Step)}
    (hW : MeasurableSet W) :
    HasSum (fun z : ℤ => walkLaw.real (W ∩ φ ⁻¹' {z})) (walkLaw.real W) := by
  have hm : ∀ z : ℤ, MeasurableSet (W ∩ φ ⁻¹' {z}) := fun z =>
    hW.inter (hφ (MeasurableSet.singleton z))
  have hd : Pairwise (Function.onFun Disjoint fun z : ℤ => W ∩ φ ⁻¹' {z}) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    have e1 : φ ω = a := h1.2
    have e2 : φ ω = b := h2.2
    exact e1.symm.trans e2
  have hU : (⋃ z : ℤ, W ∩ φ ⁻¹' {z}) = W := by
    ext ω; simp
  have h1 := measure_iUnion (μ := walkLaw) hd hm
  rw [hU] at h1
  have hfin : ∀ z : ℤ, walkLaw (W ∩ φ ⁻¹' {z}) ≠ ⊤ := fun z => measure_ne_top _ _
  have hs : ∑' z : ℤ, walkLaw (W ∩ φ ⁻¹' {z}) ≠ ⊤ := by rw [← h1]; exact measure_ne_top _ _
  simp only [measureReal_def]
  rw [h1, ENNReal.tsum_toReal_eq hfin]
  exact (ENNReal.summable_toReal hs).hasSum

theorem hasSum_fpm : HasSum fpm 1 := by
  have h := hasSum_real_split (φ := fun ω => incr (busemannFn ω) 0)
    (measurable_incr_busemannFn' 0) MeasurableSet.univ
  simp only [Set.univ_inter, probReal_univ] at h
  convert h using 1
  funext z
  rw [← measureReal_incr_left 0 le_rfl z]; rfl

theorem hasSum_gpm : HasSum gpm 1 := by
  have h := hasSum_real_split (φ := fun ω => incr (busemannFn ω) 1)
    (measurable_incr_busemannFn' 1) MeasurableSet.univ
  simp only [Set.univ_inter, probReal_univ] at h
  convert h using 1
  funext z
  rw [← measureReal_incr_right 1 le_rfl z]; rfl

theorem fpm_nonneg (x : ℤ) : 0 ≤ fpm x := measureReal_nonneg
theorem gpm_nonneg (x : ℤ) : 0 ≤ gpm x := measureReal_nonneg

theorem fpm_le_one (x : ℤ) : fpm x ≤ 1 := by
  simpa [(hasSum_fpm.tsum_eq)] using le_hasSum hasSum_fpm x (fun j _ => fpm_nonneg j)

theorem gpm_le_one (x : ℤ) : gpm x ≤ 1 := by
  simpa [(hasSum_gpm.tsum_eq)] using le_hasSum hasSum_gpm x (fun j _ => gpm_nonneg j)

/-- the increments at times `k ≤ 0` are a.s. at most `1` -/
theorem ae_incr_busemannFn_le_one : ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → incr (busemannFn ω) k ≤ 1 := by
  filter_upwards [ae_busemann_left_increment, ae_isBusemann_busemannFn] with ω h1 h2 k hk
  exact h1 (busemannFn ω) h2 k hk

theorem fpm_eq_zero_of_one_lt {x : ℤ} (hx : 1 < x) : fpm x = 0 := by
  rw [← measureReal_incr_left 0 le_rfl x, measureReal_def]
  have : walkLaw {ω : ℕ → Step | incr (busemannFn ω) 0 = x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_incr_busemannFn_le_one] with ω h hω
    have := h 0 le_rfl
    have e : incr (busemannFn ω) 0 = x := hω
    omega
  rw [this]; simp

end DirectedUST.Internal
