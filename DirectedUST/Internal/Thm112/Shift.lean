module

public import DirectedUST.Internal.Thm112.Transfer

/-!
# Translation invariance and Markov blocks for the pair (packet T6)

* `sdpE_crt_shift`, `sdpE_crt_shift_nnreal`: for paths continuous on `[i, i + m]`, the induced
  mated-CRT map `G_{i,i+m}(L, R)` is isomorphic, by `k ↦ k - i`, to
  `G_{0,m}(L(i + ·) - L(i), R(i + ·) - R(i))` (the infima over the cells are translated by the
  constant `L(i)`, and the adjacency conditions (1.11) only compare infima).
* `FwdPair.indep_past_shift`: the weak Markov property for the *pair*: the countable-time past
  `(L, R)|_{[0,N]}` is independent of the countable-time future
  `(L(N + ·) - L(N), R(N + ·) - R(N))|_{[0,K]}`.  Mathlib's `IsPreBrownianReal.indepFun_shift` is
  for one process; `indepFun_prodMk_of_four` combines it with `L ⊥ R`.
* `fwdPair_block_prob`: consecutive blocks of length `K` of the pair are i.i.d. as countable-time
  paths, so `P[all N blocks ∈ A] = P[block ∈ A]^N` for measurable `A`.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm112

open MeasureTheory ProbabilityTheory Set Quiver DirectedDistances
open scoped ENNReal NNReal

universe u

/-! ### Combining independences -/

theorem indepFun_prodMk_of_four {Ω α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F₁ : Ω → α₁} {G₁ : Ω → β₁} {F₂ : Ω → α₂} {G₂ : Ω → β₂}
    (h1 : AEMeasurable F₁ P) (h2 : AEMeasurable G₁ P) (h3 : AEMeasurable F₂ P)
    (h4 : AEMeasurable G₂ P)
    (hUV : IndepFun (fun ω => (F₁ ω, G₁ ω)) (fun ω => (F₂ ω, G₂ ω)) P)
    (hFG₁ : IndepFun F₁ G₁ P) (hFG₂ : IndepFun F₂ G₂ P) :
    IndepFun (fun ω => (F₁ ω, F₂ ω)) (fun ω => (G₁ ω, G₂ ω)) P := by
  have hF12 : IndepFun F₁ F₂ P := hUV.comp measurable_fst measurable_fst
  have hG12 : IndepFun G₁ G₂ P := hUV.comp measurable_snd measurable_snd
  have hU := h1.prodMk h2
  have hV := h3.prodMk h4
  have hΦ : AEMeasurable (fun ω => ((F₁ ω, G₁ ω), (F₂ ω, G₂ ω))) P := hU.prodMk hV
  have hΦ' : AEMeasurable (fun ω => ((F₁ ω, F₂ ω), (G₁ ω, G₂ ω))) P :=
    (h1.prodMk h3).prodMk (h2.prodMk h4)
  have eUV := (indepFun_iff_map_prod_eq_prod_map_map hU hV).1 hUV
  have eU := (indepFun_iff_map_prod_eq_prod_map_map h1 h2).1 hFG₁
  have eV := (indepFun_iff_map_prod_eq_prod_map_map h3 h4).1 hFG₂
  have e12 := (indepFun_iff_map_prod_eq_prod_map_map h1 h3).1 hF12
  have e34 := (indepFun_iff_map_prod_eq_prod_map_map h2 h4).1 hG12
  rw [indepFun_iff_map_prod_eq_prod_map_map (h1.prodMk h3) (h2.prodMk h4), e12, e34]
  have key : ∀ {A₁ : Set α₁} {A₂ : Set α₂} {B₁ : Set β₁} {B₂ : Set β₂}, MeasurableSet A₁ →
      MeasurableSet A₂ → MeasurableSet B₁ → MeasurableSet B₂ →
      (P.map (fun ω => ((F₁ ω, F₂ ω), (G₁ ω, G₂ ω)))) ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) =
      ((P.map F₁).prod (P.map F₂)).prod ((P.map G₁).prod (P.map G₂))
        ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) := by
    intro A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂
    rw [Measure.map_apply_of_aemeasurable hΦ' ((hA₁.prod hA₂).prod (hB₁.prod hB₂))]
    have : (fun ω => ((F₁ ω, F₂ ω), (G₁ ω, G₂ ω))) ⁻¹' ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) =
        (fun ω => ((F₁ ω, G₁ ω), (F₂ ω, G₂ ω))) ⁻¹' ((A₁ ×ˢ B₁) ×ˢ (A₂ ×ˢ B₂)) := by
      ext ω; simp only [mem_preimage, mem_prod]; tauto
    rw [this, ← Measure.map_apply_of_aemeasurable hΦ ((hA₁.prod hB₁).prod (hA₂.prod hB₂)), eUV,
      eU, eV]
    simp only [Measure.prod_prod]
    ring
  refine ext_of_generate_finite
    (image2 (· ×ˢ ·) (image2 (· ×ˢ ·) {s : Set α₁ | MeasurableSet s} {t : Set α₂ | MeasurableSet t})
      (image2 (· ×ˢ ·) {s : Set β₁ | MeasurableSet s} {t : Set β₂ | MeasurableSet t})) ?_ ?_ ?_ ?_
  · refine (generateFrom_eq_prod (generateFrom_prod (α := α₁) (β := α₂)) (generateFrom_prod (α := β₁) (β := β₂)) ?_ ?_).symm
    · exact ⟨fun _ => univ, fun _ => ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ,
        by simp⟩, iUnion_const _⟩
    · exact ⟨fun _ => univ, fun _ => ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ,
        by simp⟩, iUnion_const _⟩
  · exact isPiSystem_prod.prod isPiSystem_prod
  · rintro _ ⟨_, ⟨A₁, hA₁, A₂, hA₂, rfl⟩, _, ⟨B₁, hB₁, B₂, hB₂, rfl⟩, rfl⟩
    exact key hA₁ hA₂ hB₁ hB₂
  · simp

/-! ### Translation invariance of `sdpE` -/

theorem sInf_image_sub_const {S : Set ℝ} (hne : S.Nonempty) (hb : BddBelow S) (c : ℝ) :
    sInf ((fun s => s - c) '' S) = sInf S - c := by
  have hmono : Monotone (fun s : ℝ => s - c) := fun _ _ h => by simpa using h
  exact ((hmono.map_csInf_of_continuousAt (by fun_prop) hne hb)).symm

/-- The translated and re-based path `t ↦ B (i + t) - B i`. -/
def shiftPath (B : ℝ → ℝ) (i : ℤ) : ℝ → ℝ := fun t => B (i + t) - B i

theorem sInf_shiftPath {B : ℝ → ℝ} {i : ℤ} {m : ℕ} (hB : ContinuousOn B (Icc (i : ℝ) (i + m)))
    {x y : ℝ} (hxy : x ≤ y) (hx : (i : ℝ) ≤ x) (hy : y ≤ i + m) :
    sInf (shiftPath B i '' Icc (x - i) (y - i)) = sInf (B '' Icc x y) - B i := by
  have hsub : Icc x y ⊆ Icc (i : ℝ) (i + m) := Icc_subset_Icc hx hy
  have himg : shiftPath B i '' Icc (x - i) (y - i) = (fun s => s - B i) '' (B '' Icc x y) := by
    rw [image_image]
    have : (fun t : ℝ => (i : ℝ) + t) '' Icc (x - i) (y - i) = Icc x y := by
      rw [image_const_add_Icc]; simp
    ext z
    simp only [mem_image, shiftPath]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨i + t, by rw [← this]; exact ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rw [← this] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      exact ⟨t, ht, rfl⟩
  rw [himg]
  exact sInf_image_sub_const ((nonempty_Icc.2 hxy).image _)
    ((isCompact_Icc.image_of_continuousOn (hB.mono hsub)).bddBelow) _

theorem matedCond_shiftPath {B : ℝ → ℝ} {i : ℤ} {m : ℕ} (hB : ContinuousOn B (Icc (i : ℝ) (i + m)))
    {u v : ℤ} (hu : i < u) (huv : u < v) (hv : v ≤ i + m) :
    matedCond (shiftPath B i) (u - i) (v - i) ↔ matedCond B u v := by
  have hu' : (i : ℝ) + 1 ≤ u := by exact_mod_cast hu
  have huv' : (u : ℝ) + 1 ≤ v := by exact_mod_cast huv
  have hv' : (v : ℝ) ≤ i + m := by exact_mod_cast hv
  have cu : (((u - i : ℤ) : ℝ)) = (u : ℝ) - i := by push_cast; ring
  have cv : (((v - i : ℤ) : ℝ)) = (v : ℝ) - i := by push_cast; ring
  have e1 : sInf (shiftPath B i '' Icc (((u - i : ℤ) : ℝ) - 1) ((u - i : ℤ) : ℝ)) =
      sInf (B '' Icc ((u : ℝ) - 1) u) - B i := by
    rw [cu, show (u : ℝ) - i - 1 = ((u : ℝ) - 1) - i by ring]
    exact sInf_shiftPath hB (x := (u : ℝ) - 1) (y := u) (by linarith) (by linarith) (by linarith)
  have e2 : sInf (shiftPath B i '' Icc (((v - i : ℤ) : ℝ) - 1) ((v - i : ℤ) : ℝ)) =
      sInf (B '' Icc ((v : ℝ) - 1) v) - B i := by
    rw [cv, show (v : ℝ) - i - 1 = ((v : ℝ) - 1) - i by ring]
    exact sInf_shiftPath hB (x := (v : ℝ) - 1) (y := v) (by linarith) (by linarith) (by linarith)
  have e3 : sInf (shiftPath B i '' Icc (((u - i : ℤ) : ℝ)) (((v - i : ℤ) : ℝ) - 1)) =
      sInf (B '' Icc (u : ℝ) ((v : ℝ) - 1)) - B i := by
    rw [cu, cv, show (v : ℝ) - i - 1 = ((v : ℝ) - 1) - i by ring]
    exact sInf_shiftPath hB (x := (u : ℝ)) (y := (v : ℝ) - 1) (by linarith) (by linarith)
      (by linarith)
  unfold matedCond
  rw [e1, e2, e3, max_sub_sub_right, sub_le_sub_iff_right]

/-- Re-basing the vertices `i < k ≤ i + m` of `G_{i,i+m}` to `0 < k ≤ m`. -/
def shiftVertexEquiv (L R : ℝ → ℝ) (i : ℤ) (m : ℕ) :
    MatedCRTVertex L R i (i + m) ≃ MatedCRTVertex (shiftPath L i) (shiftPath R i) 0 m where
  toFun a := ⟨a.val - i, by have := a.lo_lt; omega, by have := a.le_hi; omega⟩
  invFun a := ⟨a.val + i, by have := a.lo_lt; omega, by have := a.le_hi; omega⟩
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp

/-- **Translation invariance** of the directed distance of the induced mated-CRT map: for paths
continuous on `[i, i + m]`, `G_{i,i+m}(L, R)` is isomorphic (by `k ↦ k - i`) to
`G_{0,m}(L(i + ·) - L(i), R(i + ·) - R(i))`. -/
theorem sdpE_crt_shift {L R : ℝ → ℝ} {i : ℤ} {m : ℕ}
    (hL : ContinuousOn L (Icc (i : ℝ) (i + m))) (hR : ContinuousOn R (Icc (i : ℝ) (i + m)))
    (a b : MatedCRTVertex L R i (i + m)) :
    sdpE a b =
      sdpE (⟨a.val - i, by have := a.lo_lt; omega, by have := a.le_hi; omega⟩ :
          MatedCRTVertex (fun t => L (i + t) - L i) (fun t => R (i + t) - R i) 0 m)
        ⟨b.val - i, by have := b.lo_lt; omega, by have := b.le_hi; omega⟩ := by
  refine (Mated.sdpE_eq_of_adj_iff (shiftVertexEquiv L R i m) ?_ a b).symm
  intro a b
  constructor
  · rintro ⟨⟨k, h1, h2, h3⟩⟩
    refine ⟨⟨k, ?_, fun hk => ?_, fun hk => ?_⟩⟩
    · show a.val - i < b.val - i
      omega
    · exact (matedCond_shiftPath hL a.lo_lt h1 b.le_hi).2 (h2 hk)
    · exact (matedCond_shiftPath hR a.lo_lt h1 b.le_hi).2 (h3 hk)
  · rintro ⟨⟨k, h1, h2, h3⟩⟩
    have h1' : a.val < b.val := by
      have : a.val - i < b.val - i := h1
      omega
    refine ⟨⟨k, h1', fun hk => ?_, fun hk => ?_⟩⟩
    · exact (matedCond_shiftPath hL a.lo_lt h1' b.le_hi).1 (h2 hk)
    · exact (matedCond_shiftPath hR a.lo_lt h1' b.le_hi).1 (h3 hk)

theorem matedCond_congr {B B' : ℝ → ℝ} {m : ℕ} {u v : ℤ} (hu : 0 < u) (huv : u < v)
    (hv : v ≤ m) (h : ∀ t ∈ Icc (0 : ℝ) m, B t = B' t) : matedCond B u v ↔ matedCond B' u v := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have huv' : (u : ℝ) + 1 ≤ v := by exact_mod_cast huv
  have hv' : (v : ℝ) ≤ m := by exact_mod_cast hv
  have key : ∀ x y : ℝ, 0 ≤ x → y ≤ m → B '' Icc x y = B' '' Icc x y := fun x y hx hy =>
    image_congr fun t ht => h t ⟨hx.trans ht.1, ht.2.trans hy⟩
  unfold matedCond
  rw [key ((u : ℝ) - 1) u (by linarith) (by linarith), key ((v : ℝ) - 1) v (by linarith) hv',
    key (u : ℝ) ((v : ℝ) - 1) (by linarith) (by linarith)]

/-- Translation invariance for processes indexed by `ℝ≥0` (the form produced by `FwdPair.shift`
at an integer time `i`): for paths continuous on `[0, i + m]`, the induced mated-CRT map
`G_{i,i+m}(L, R)` is isomorphic (by `k ↦ k - i`) to `G_{0,m}(L(i + ·) - L(i), R(i + ·) - R(i))`. -/
theorem sdpE_crt_shift_nnreal {L R : ℝ≥0 → ℝ} {i m : ℕ}
    (hL : ContinuousOn L {t | t ≤ (i : ℝ≥0) + m}) (hR : ContinuousOn R {t | t ≤ (i : ℝ≥0) + m})
    (a b : MatedCRTVertex (fun t => L t.toNNReal) (fun t => R t.toNNReal) (i : ℤ) ((i : ℤ) + m)) :
    sdpE a b =
      sdpE (⟨a.val - i, by have := a.lo_lt; omega, by have := a.le_hi; omega⟩ :
          MatedCRTVertex (fun t => L ((i : ℝ≥0) + t.toNNReal) - L i)
            (fun t => R ((i : ℝ≥0) + t.toNNReal) - R i) 0 m)
        ⟨b.val - i, by have := b.lo_lt; omega, by have := b.le_hi; omega⟩ := by
  have key : ∀ {B : ℝ≥0 → ℝ}, ContinuousOn B {t | t ≤ (i : ℝ≥0) + m} →
      ContinuousOn (fun t : ℝ => B t.toNNReal) (Icc (i : ℝ) ((i : ℝ) + m)) := fun hB =>
    hB.comp continuous_real_toNNReal.continuousOn fun t ht => by
      have : t ≤ (i : ℝ) + m := ht.2
      have h0 : (0 : ℝ) ≤ i + m := by positivity
      simp only [mem_ofPred_eq, Real.toNNReal_le_iff_le_coe]
      push_cast
      exact this
  have h1 := sdpE_crt_shift (L := fun t : ℝ => L t.toNNReal) (R := fun t : ℝ => R t.toNNReal)
    (i := (i : ℤ)) (m := m) (by simpa using key hL) (by simpa using key hR) a b
  rw [h1]
  refine (Mated.sdpE_eq_of_adj_iff
    (⟨fun a => ⟨a.val, a.lo_lt, a.le_hi⟩, fun a => ⟨a.val, a.lo_lt, a.le_hi⟩,
      fun _ => rfl, fun _ => rfl⟩ :
      MatedCRTVertex (fun t : ℝ => (shiftPath (fun t : ℝ => L t.toNNReal) (i : ℤ) t))
        (fun t : ℝ => (shiftPath (fun t : ℝ => R t.toNNReal) (i : ℤ) t)) 0 m ≃
      MatedCRTVertex (fun t : ℝ => L ((i : ℝ≥0) + t.toNNReal) - L i)
        (fun t : ℝ => R ((i : ℝ≥0) + t.toNNReal) - R i) 0 m) ?_ _ _).symm
  intro a b
  have hcongr : ∀ {B : ℝ≥0 → ℝ}, ∀ t ∈ Icc (0 : ℝ) m,
      shiftPath (fun t : ℝ => B t.toNNReal) (i : ℤ) t = B ((i : ℝ≥0) + t.toNNReal) - B i := by
    intro B t ht
    simp only [shiftPath]
    congr 2
    · apply NNReal.eq
      simp [Real.coe_toNNReal _ ht.1]
      have := ht.1
      positivity
    · simp
  constructor
  · rintro ⟨⟨k, h1, h2, h3⟩⟩
    refine ⟨⟨k, h1, fun hk => ?_, fun hk => ?_⟩⟩
    · exact (matedCond_congr a.lo_lt h1 b.le_hi (fun t ht => hcongr t ht)).1 (h2 hk)
    · exact (matedCond_congr a.lo_lt h1 b.le_hi (fun t ht => hcongr t ht)).1 (h3 hk)
  · rintro ⟨⟨k, h1, h2, h3⟩⟩
    refine ⟨⟨k, h1, fun hk => ?_, fun hk => ?_⟩⟩
    · exact (matedCond_congr a.lo_lt h1 b.le_hi (fun t ht => hcongr t ht)).2 (h2 hk)
    · exact (matedCond_congr a.lo_lt h1 b.le_hi (fun t ht => hcongr t ht)).2 (h3 hk)

/-! ### The weak Markov property for the pair -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {L R : ℝ≥0 → Ω → ℝ}

/-- The pair `(past, future)` of a forward planar Brownian pair at time `N` is independent:
`(L|_{[0,N]}, R|_{[0,N]})` against `(L(N + ·) - L(N), R(N + ·) - R(N))|_{[0,K]}`, on countable times. -/
theorem FwdPair.indep_past_shift (h : FwdPair L R P) (N K : ℕ) :
    IndepFun (fun ω => (restrictT N (L · ω), restrictT N (R · ω)))
      (fun ω => (restrictT K (fun t => L ((N : ℝ≥0) + t) ω - L (N : ℝ≥0) ω),
        restrictT K (fun t => R ((N : ℝ≥0) + t) ω - R (N : ℝ≥0) ω))) P := by
  have _ := h.prob
  -- measurable maps on path spaces
  have mShift : Measurable (fun (y : ℝ≥0 → ℝ) => restrictT K (fun t => y ((N : ℝ≥0) + t) - y N)) :=
    Measurable.of_eval fun q => by
      have h1 := measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) ((N : ℝ≥0) + ((q.1 : ℝ)).toNNReal)
      have h2 := measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) (N : ℝ≥0)
      exact h1.sub h2
  have mRes : Measurable (fun (y : ℝ≥0 → ℝ) => restrictT K y) :=
    Measurable.of_eval fun q => measurable_pi_apply _
  have mPast : Measurable (fun (z : Set.Iic (N : ℝ≥0) → ℝ) => (fun q : TIdx N =>
      z ⟨q.toNN, q.toNN_le⟩)) :=
    Measurable.of_eval fun q => measurable_pi_apply _
  have iL : IndepFun (fun ω => restrictT K (fun t => L ((N : ℝ≥0) + t) ω - L (N : ℝ≥0) ω))
      (fun ω => restrictT N (L · ω)) P :=
    (h.hL.toIsPreBrownianReal.indepFun_shift (N : ℝ≥0)).comp mRes mPast
  have iR : IndepFun (fun ω => restrictT K (fun t => R ((N : ℝ≥0) + t) ω - R (N : ℝ≥0) ω))
      (fun ω => restrictT N (R · ω)) P :=
    (h.hR.toIsPreBrownianReal.indepFun_shift (N : ℝ≥0)).comp mRes mPast
  have hXY : IndepFun (fun ω => (restrictT N (L · ω), restrictT K (fun t => L ((N : ℝ≥0) + t) ω -
      L (N : ℝ≥0) ω))) (fun ω => (restrictT N (R · ω), restrictT K (fun t => R ((N : ℝ≥0) + t) ω -
      R (N : ℝ≥0) ω))) P := by
    have mPair : Measurable (fun (y : ℝ≥0 → ℝ) => (fun q : TIdx N => y q.toNN,
        restrictT K (fun t => y ((N : ℝ≥0) + t) - y N))) :=
      (Measurable.of_eval fun q => measurable_pi_apply _).prodMk mShift
    exact h.hLR.comp mPair mPair
  have hb := h.on N
  have hs := (h.shift (N : ℝ≥0)).on K
  exact (indepFun_prodMk_of_four (aemeasurable_restrictT hb.hL)
    (aemeasurable_restrictT hs.hL) (aemeasurable_restrictT hb.hR) (aemeasurable_restrictT hs.hR)
    hXY iL.symm iR.symm)

/-! ### Markov blocks -/

/-- The rational time `a K + q` of the `a`-th block, for `a < n`, as a time in `[0, n K]`. -/
def blockIdx (K n : ℕ) (a : Fin n) (q : TIdx K) : TIdx (n * K) :=
  ⟨(a : ℚ) * K + q.1, by have := q.2.1; positivity, by
    have h1 := q.2.2
    have h2 : (a : ℚ) + 1 ≤ n := by exact_mod_cast a.2
    have h3 : (0 : ℚ) ≤ K := by positivity
    push_cast
    nlinarith⟩

/-- The `a`-th block of a countable-time path on `[0, n K]`, re-based at its starting time. -/
def blockOf (K n : ℕ) (a : Fin n) (x : TPath (n * K)) : TPath K :=
  fun q => x (blockIdx K n a q) - x (blockIdx K n a ⟨0, le_rfl, by positivity⟩)

theorem measurable_blockOf (K n : ℕ) (a : Fin n) : Measurable (blockOf K n a) :=
  Measurable.of_eval fun _ =>
    (measurable_pi_apply (blockIdx K n a _)).sub (measurable_pi_apply (blockIdx K n a _))

/-- The set of pairs of paths on `[0, n K]` all of whose `n` blocks lie in `A`. -/
def blockSet (K n : ℕ) (A : Set (TPath K × TPath K)) : Set (TPath (n * K) × TPath (n * K)) :=
  {p | ∀ a : Fin n, (blockOf K n a p.1, blockOf K n a p.2) ∈ A}

theorem measurableSet_blockSet (K n : ℕ) {A : Set (TPath K × TPath K)} (hA : MeasurableSet A) :
    MeasurableSet (blockSet K n A) := by
  have : blockSet K n A = ⋂ a : Fin n, (fun p : TPath (n * K) × TPath (n * K) =>
      (blockOf K n a p.1, blockOf K n a p.2)) ⁻¹' A := by
    ext p; simp [blockSet]
  rw [this]
  exact MeasurableSet.iInter fun a => hA.preimage
    (((measurable_blockOf K n a).comp measurable_fst).prodMk
      ((measurable_blockOf K n a).comp measurable_snd))

theorem toNNReal_blockIdx (K n : ℕ) (a : Fin n) (q : TIdx K) :
    ((((blockIdx K n a q).1 : ℚ)) : ℝ).toNNReal = (a.1 : ℝ≥0) * K + ((q.1 : ℚ) : ℝ).toNNReal := by
  have hq : (0 : ℝ) ≤ ((q.1 : ℚ) : ℝ) := by exact_mod_cast q.2.1
  apply NNReal.eq
  have : (0 : ℝ) ≤ (a.1 : ℝ) * K + (q.1 : ℝ) := by positivity
  simp only [blockIdx]
  push_cast
  rw [Real.coe_toNNReal _ this, Real.coe_toNNReal _ hq]

/-- The `n` blocks of a pair are the blocks of the countable-time restriction to `[0, n K]`. -/
theorem blockOf_restrictT (K n : ℕ) (a : Fin n) (B : ℝ≥0 → ℝ) :
    blockOf K n a (restrictT (n * K) B) =
      restrictT K (fun t => B ((a.1 : ℝ≥0) * K + t) - B ((a.1 : ℝ≥0) * K)) := by
  funext q
  simp only [blockOf, restrictT, toNNReal_blockIdx]
  simp

/-- **Markov blocks for the pair**: the `N` consecutive length-`K` increments blocks of a forward
planar Brownian pair are independent and identically distributed (as countable-time paths), so the
probability that all of them lie in a measurable event `A` is the `N`-th power of the probability
for a single block. -/
theorem fwdPair_block_prob (h : FwdPair L R P) (K N : ℕ) {A : Set (TPath K × TPath K)}
    (hA : MeasurableSet A) :
    P {ω | ∀ a ∈ Finset.range N,
        (restrictT K (fun t => L ((a : ℝ≥0) * K + t) ω - L ((a : ℝ≥0) * K) ω),
          restrictT K (fun t => R ((a : ℝ≥0) * K + t) ω - R ((a : ℝ≥0) * K) ω)) ∈ A} =
      P {ω | (restrictT K (L · ω), restrictT K (R · ω)) ∈ A} ^ N := by
  have _ := h.prob
  induction N with
  | zero => simp
  | succ n ih =>
    have hE : {ω | ∀ a ∈ Finset.range n,
        (restrictT K (fun t => L ((a : ℝ≥0) * K + t) ω - L ((a : ℝ≥0) * K) ω),
          restrictT K (fun t => R ((a : ℝ≥0) * K + t) ω - R ((a : ℝ≥0) * K) ω)) ∈ A} =
        (fun ω => (restrictT (n * K) (L · ω), restrictT (n * K) (R · ω))) ⁻¹' blockSet K n A := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, blockSet, Finset.mem_range, blockOf_restrictT]
      exact ⟨fun h a => h a.1 a.2, fun h a ha => h ⟨a, ha⟩⟩
    have hF : {ω | (restrictT K (fun t => L (((n : ℝ≥0) * K) + t) ω - L ((n : ℝ≥0) * K) ω),
          restrictT K (fun t => R (((n : ℝ≥0) * K) + t) ω - R ((n : ℝ≥0) * K) ω)) ∈ A} =
        (fun ω => (restrictT K (fun t => L (((n * K : ℕ) : ℝ≥0) + t) ω - L ((n * K : ℕ) : ℝ≥0) ω),
          restrictT K (fun t => R (((n * K : ℕ) : ℝ≥0) + t) ω - R ((n * K : ℕ) : ℝ≥0) ω))) ⁻¹' A := by
      ext ω; simp [Nat.cast_mul]
    have hsplit : {ω | ∀ a ∈ Finset.range (n + 1),
        (restrictT K (fun t => L ((a : ℝ≥0) * K + t) ω - L ((a : ℝ≥0) * K) ω),
          restrictT K (fun t => R ((a : ℝ≥0) * K + t) ω - R ((a : ℝ≥0) * K) ω)) ∈ A} =
        {ω | ∀ a ∈ Finset.range n,
        (restrictT K (fun t => L ((a : ℝ≥0) * K + t) ω - L ((a : ℝ≥0) * K) ω),
          restrictT K (fun t => R ((a : ℝ≥0) * K + t) ω - R ((a : ℝ≥0) * K) ω)) ∈ A} ∩
        {ω | (restrictT K (fun t => L (((n : ℝ≥0) * K) + t) ω - L ((n : ℝ≥0) * K) ω),
          restrictT K (fun t => R (((n : ℝ≥0) * K) + t) ω - R ((n : ℝ≥0) * K) ω)) ∈ A} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, Finset.range_add_one, Finset.forall_mem_insert]
      tauto
    rw [hsplit, hE, hF, (h.indep_past_shift (n * K) K).measure_inter_preimage_eq_mul _ _
      (measurableSet_blockSet K n hA) hA, ← hF, ← hE, ih, pow_succ]
    congr 1
    have := measure_pair_eq ((h.shift (((n : ℝ≥0) * K))).on K) (h.on K) hA
    simpa using this

end DirectedUST.Internal.Thm112

end
