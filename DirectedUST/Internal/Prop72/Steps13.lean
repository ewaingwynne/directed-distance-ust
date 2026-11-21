module

public import DirectedUST.Internal.Prop72.LevelCore
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 7.2, steps (1)-(3) from the good event (packet P72a)

With `K = c³ (log n)³` and `h : GoodEvent n c z s bl br` (`n ≥ 3`, `c ≥ 1`), the comparison of the
three graphs on the vertices `1, …, n`:

* `step1_ims_to_dm`: an arrow of `IMS_{0,n}` of the two `±1` walks of `s` is joined in `DM = t*_{0,n}`
  (the open meandric system of the coordinate walks `coordL z`, `coordR z`) by a path of length `≤ K`;
* `step2_dm_to_ims`: an arrow of `DM` is joined in `IMS_{0,n}` by a path of length `≤ K`;
* `step3_crt_to_dm`: an arrow of the mated-CRT map `G_{0,n}` of `(bl, br)` is joined in `DM` by a path of
  length `≤ K`.

All are stated on `OpenMeandricVertex`; the vertices are matched by the integer label.  Condition (2) of
`GoodEvent` makes every `sInf` genuine.  The proofs are three instances of the integer level-set lemma
`sdpE_open_le_levelSet` (MT2), with the real-variable work in `LevelCore`.
-/

@[expose] public section

namespace DirectedUST.Internal

open Quiver DirectedUST DirectedUST.Mated
open scoped ENNReal NNReal

section Unpack

variable {n : ℕ} {c : ℝ} {z : Fin n → Step} {s : Fin n → Bool × Bool} {bl br : ℝ≥0 → ℝ}

theorem eucl_fst_le (a b : ℝ × ℝ) : |a.1 - b.1| ≤ eucl a b :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (a.2 - b.2)])

theorem eucl_snd_le (a b : ℝ × ℝ) : |a.2 - b.2| ≤ eucl a b :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (a.1 - b.1)])

theorem log_ge_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem goodEvent_walk (h : GoodEvent n c z s bl br) (j : ℕ) (hj : j ≤ n) :
    |Real.sqrt 2 * (coordL (List.ofFn z) j : ℝ) - bl j| ≤ c / 10 * Real.log n ∧
    |Real.sqrt 2 * (coordR (List.ofFn z) j : ℝ) - br j| ≤ c / 10 * Real.log n ∧
    |(signWalk (fun i => (s i).1) j : ℝ) - bl j| ≤ c / 10 * Real.log n ∧
    |(signWalk (fun i => (s i).2) j : ℝ) - br j| ≤ c / 10 * Real.log n := by
  obtain ⟨h1, -⟩ := h
  obtain ⟨ha, hb⟩ := h1 j hj
  have e1 := eucl_fst_le (Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).1 : ℝ),
    Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).2 : ℝ)) (bl j, br j)
  have e2 := eucl_snd_le (Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).1 : ℝ),
    Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).2 : ℝ)) (bl j, br j)
  have e3 := eucl_fst_le ((signWalk (fun i => (s i).1) j : ℝ), (signWalk (fun i => (s i).2) j : ℝ))
    (bl j, br j)
  have e4 := eucl_snd_le ((signWalk (fun i => (s i).1) j : ℝ), (signWalk (fun i => (s i).2) j : ℝ))
    (bl j, br j)
  simp only [coordL, coordR, Int.toNat_natCast]
  exact ⟨e1.trans ha, e2.trans ha, e3.trans hb, e4.trans hb⟩

theorem goodEvent_osc (h : GoodEvent n c z s bl br) :
    (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |bl u - bl v| ≤ Real.log n) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |br u - br v| ≤ Real.log n) := by
  obtain ⟨-, h2, -⟩ := h
  refine ⟨fun i hi1 hin u v hu1 hu2 hv1 hv2 => ?_, fun i hi1 hin u v hu1 hu2 hv1 hv2 => ?_⟩
  · exact (eucl_fst_le (bl u, br u) (bl v, br v)).trans (h2 i hi1 hin u v hu1 hu2 hv1 hv2)
  · exact (eucl_snd_le (bl u, br u) (bl v, br v)).trans (h2 i hi1 hin u v hu1 hu2 hv1 hv2)

theorem one_le_K {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hL : 1 ≤ Real.log n) :
    1 ≤ c ^ 3 * Real.log n ^ 3 := by
  have h1 : 1 ≤ c ^ 3 := one_le_pow₀ hc
  have h2 : 1 ≤ Real.log n ^ 3 := one_le_pow₀ hL
  nlinarith

end Unpack

/-- Common end of steps (1)-(3), first walk: a level `m` with a small level set gives a short path. -/
theorem finish_open {SL SR : ℤ → ℤ} {n : ℕ} (S : ℤ → ℤ) (hstep : ∀ k, |S (k + 1) - S k| ≤ 1)
    (harc : ∀ x y : OpenMeandricVertex SL SR 0 n, IsMeandricArc S x.val y.val → Nonempty (x ⟶ y))
    (x y : OpenMeandricVertex SL SR 0 n) {i₁ i₂ : ℕ} (hx : x.val = i₁) (hy : y.val = i₂)
    (hlt : i₁ < i₂) {Kr : ℝ}
    (hex : ∃ m : ℤ, S i₁ ≤ m ∧ S i₂ ≤ m ∧
      (((Finset.Icc (i₁ : ℤ) i₂).filter fun k => min (S (k - 1)) (S k) ≤ m).card : ℝ) ≤ Kr) :
    sdpE x y ≤ ENNReal.ofReal Kr := by
  obtain ⟨m, hm1, hm2, hcard⟩ := hex
  have := sdpE_open_le_levelSet_of_arc S hstep harc x y (by omega) m
    (by rw [hx]; exact min_le_of_right_le hm1) (by rw [hy]; exact min_le_of_right_le hm2)
  rw [hx, hy] at this
  refine this.trans ?_
  calc _ ≤ ((((Finset.Icc (i₁ : ℤ) i₂).filter fun k => min (S (k - 1)) (S k) ≤ m).card : ℕ) :
        ℝ≥0∞) := tsub_le_self
    _ = ENNReal.ofReal ((((Finset.Icc (i₁ : ℤ) i₂).filter fun k => min (S (k - 1)) (S k) ≤ m).card :
        ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal Kr := ENNReal.ofReal_le_ofReal hcard

theorem sdpE_le_K_of_seg {SL SR : ℤ → ℤ} {n : ℕ} {Kr : ℝ} (hK : 1 ≤ Kr)
    (x y : OpenMeandricVertex SL SR 0 n) (h : y.val = x.val + 1) : sdpE x y ≤ ENNReal.ofReal Kr := by
  obtain ⟨e⟩ := open_hom_seg x y h
  exact (sdpE_le_one_of_hom e).trans (ENNReal.one_le_ofReal.mpr hK)

section Steps

variable {n : ℕ} {c : ℝ} {z : Fin n → Step} {s : Fin n → Bool × Bool} {bl br : ℝ≥0 → ℝ}

theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- Step (1): an arrow of `IMS_{0,n}` is joined in `DM` by a path of length `≤ c³ (log n)³`. -/
theorem step1_ims_to_dm (hn : 3 ≤ n) (hc : 1 ≤ c) (h : GoodEvent n c z s bl br)
    (x y : OpenMeandricVertex (signWalk fun i => (s i).1) (signWalk fun i => (s i).2) 0 n)
    (x' y' : OpenMeandricVertex (coordL (List.ofFn z)) (coordR (List.ofFn z)) 0 n)
    (hx : x'.val = x.val) (hy : y'.val = y.val) (hxy : Nonempty (x ⟶ y)) :
    sdpE x' y' ≤ ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) := by
  have hL := log_ge_one_of_three_le hn
  have hK := one_le_K hc hL
  obtain ⟨e, hlt, h0, h1, h2⟩ := hxy.some
  obtain ⟨i₁, hi₁⟩ := Int.eq_ofNat_of_zero_le x.lo_lt.le
  obtain ⟨i₂, hi₂⟩ := Int.eq_ofNat_of_zero_le y.lo_lt.le
  have hx' : x'.val = i₁ := hx.trans hi₁
  have hy' : y'.val = i₂ := hy.trans hi₂
  have hi1 : 1 ≤ i₁ := by have := x.lo_lt; omega
  have hi12 : i₁ < i₂ := by omega
  have hi2n : i₂ ≤ n := by have := y.le_hi; omega
  obtain ⟨hosc, hosc'⟩ := goodEvent_osc h
  have hCL := h.2.2.1
  have hCR := h.2.2.2
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases e
  · exact sdpE_le_K_of_seg hK x' y' (by rw [hx, hy]; exact h0 rfl)
  · have harc := h1 rfl
    rw [hi₁, hi₂] at harc
    refine finish_open (coordL (List.ofFn z)) (coordL_step _) (fun a b hab => open_hom_arc1 a b hab)
      x' y' hx' hy' hi12 ?_
    exact arc_levelSet hc hL (coordL (List.ofFn z)) hs2 _ one_pos one_le_two (signWalk_step _)
      (fun j hj => (goodEvent_walk h j hj).1)
      (fun j hj => by simpa using (goodEvent_walk h j hj).2.2.1) hosc hCL hi1 hi12 hi2n harc
  · have harc := h2 rfl
    rw [hi₁, hi₂] at harc
    refine finish_open (coordR (List.ofFn z)) (coordR_step _) (fun a b hab => open_hom_arc2 a b hab)
      x' y' hx' hy' hi12 ?_
    exact arc_levelSet hc hL (coordR (List.ofFn z)) hs2 _ one_pos one_le_two (signWalk_step _)
      (fun j hj => (goodEvent_walk h j hj).2.1)
      (fun j hj => by simpa using (goodEvent_walk h j hj).2.2.2) hosc' hCR hi1 hi12 hi2n harc


/-- Step (2): an arrow of `DM` is joined in `IMS_{0,n}` by a path of length `≤ c³ (log n)³`. -/
theorem step2_dm_to_ims (hn : 3 ≤ n) (hc : 1 ≤ c) (h : GoodEvent n c z s bl br)
    (x y : OpenMeandricVertex (coordL (List.ofFn z)) (coordR (List.ofFn z)) 0 n)
    (x' y' : OpenMeandricVertex (signWalk fun i => (s i).1) (signWalk fun i => (s i).2) 0 n)
    (hx : x'.val = x.val) (hy : y'.val = y.val) (hxy : Nonempty (x ⟶ y)) :
    sdpE x' y' ≤ ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) := by
  have hL := log_ge_one_of_three_le hn
  have hK := one_le_K hc hL
  obtain ⟨e, hlt, h0, h1, h2⟩ := hxy.some
  obtain ⟨i₁, hi₁⟩ := Int.eq_ofNat_of_zero_le x.lo_lt.le
  obtain ⟨i₂, hi₂⟩ := Int.eq_ofNat_of_zero_le y.lo_lt.le
  have hx' : x'.val = i₁ := hx.trans hi₁
  have hy' : y'.val = i₂ := hy.trans hi₂
  have hi1 : 1 ≤ i₁ := by have := x.lo_lt; omega
  have hi12 : i₁ < i₂ := by omega
  have hi2n : i₂ ≤ n := by have := y.le_hi; omega
  obtain ⟨hosc, hosc'⟩ := goodEvent_osc h
  have hCL := h.2.2.1
  have hCR := h.2.2.2
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases e
  · exact sdpE_le_K_of_seg hK x' y' (by rw [hx, hy]; exact h0 rfl)
  · have harc := h1 rfl
    rw [hi₁, hi₂] at harc
    refine finish_open (signWalk fun i => (s i).1) (signWalk_step _)
      (fun a b hab => open_hom_arc1 a b hab) x' y' hx' hy' hi12 ?_
    exact arc_levelSet hc hL (signWalk fun i => (s i).1) one_pos (coordL (List.ofFn z)) hs2
      sqrt_two_le_two (coordL_step _)
      (fun j hj => by simpa using (goodEvent_walk h j hj).2.2.1)
      (fun j hj => (goodEvent_walk h j hj).1) hosc hCL hi1 hi12 hi2n harc
  · have harc := h2 rfl
    rw [hi₁, hi₂] at harc
    refine finish_open (signWalk fun i => (s i).2) (signWalk_step _)
      (fun a b hab => open_hom_arc2 a b hab) x' y' hx' hy' hi12 ?_
    exact arc_levelSet hc hL (signWalk fun i => (s i).2) one_pos (coordR (List.ofFn z)) hs2
      sqrt_two_le_two (coordR_step _)
      (fun j hj => by simpa using (goodEvent_walk h j hj).2.2.2)
      (fun j hj => (goodEvent_walk h j hj).2.1) hosc' hCR hi1 hi12 hi2n harc

/-- Step (3): an arrow of the mated-CRT map `G_{0,n}` of `(bl, br)` is joined in `DM` by a path of
length `≤ c³ (log n)³`. -/
theorem step3_crt_to_dm (hn : 3 ≤ n) (hc : 1 ≤ c) (h : GoodEvent n c z s bl br)
    (x y : MatedCRTVertex (fun t : ℝ => bl t.toNNReal) (fun t : ℝ => br t.toNNReal) 0 n)
    (x' y' : OpenMeandricVertex (coordL (List.ofFn z)) (coordR (List.ofFn z)) 0 n)
    (hx : x'.val = x.val) (hy : y'.val = y.val) (hxy : Nonempty (x ⟶ y)) :
    sdpE x' y' ≤ ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) := by
  have hL := log_ge_one_of_three_le hn
  obtain ⟨e, hlt, h0, h1⟩ := hxy.some
  obtain ⟨i₁, hi₁⟩ := Int.eq_ofNat_of_zero_le x.lo_lt.le
  obtain ⟨i₂, hi₂⟩ := Int.eq_ofNat_of_zero_le y.lo_lt.le
  have hx' : x'.val = i₁ := hx.trans hi₁
  have hy' : y'.val = i₂ := hy.trans hi₂
  have hi1 : 1 ≤ i₁ := by have := x.lo_lt; omega
  have hi12 : i₁ < i₂ := by omega
  have hi2n : i₂ ≤ n := by have := y.le_hi; omega
  obtain ⟨hosc, hosc'⟩ := goodEvent_osc h
  have hCL := h.2.2.1
  have hCR := h.2.2.2
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases e
  · have hmat := h0 rfl
    rw [hi₁, hi₂] at hmat
    refine finish_open (coordL (List.ofFn z)) (coordL_step _)
      (fun a b hab => open_hom_arc1 a b hab) x' y' hx' hy' hi12 ?_
    exact mated_levelSet hc hL (coordL (List.ofFn z)) hs2 (fun j hj => (goodEvent_walk h j hj).1)
      hosc hCL hi1 hi12 hi2n hmat
  · have hmat := h1 rfl
    rw [hi₁, hi₂] at hmat
    refine finish_open (coordR (List.ofFn z)) (coordR_step _)
      (fun a b hab => open_hom_arc2 a b hab) x' y' hx' hy' hi12 ?_
    exact mated_levelSet hc hL (coordR (List.ofFn z)) hs2 (fun j hj => (goodEvent_walk h j hj).2.1)
      hosc' hCR hi1 hi12 hi2n hmat

/-! ### Forms on the vertices `a, b` of the discrete mated map (as consumed by the assembly) -/

/-- Step (1) on the vertices of `t*_{0,n}`. -/
theorem step1_ims_to_dm_mated (hn : 3 ≤ n) (hc : 1 ≤ c) (h : GoodEvent n c z s bl br)
    (a b : MatedVertex (List.ofFn z) 0 n)
    (hab : Nonempty (a.toOpenMeandric (signWalk fun i => (s i).1) (signWalk fun i => (s i).2) ⟶
      b.toOpenMeandric (signWalk fun i => (s i).1) (signWalk fun i => (s i).2))) :
    sdpE (a.toOpenMeandric (coordL (List.ofFn z)) (coordR (List.ofFn z)))
      (b.toOpenMeandric (coordL (List.ofFn z)) (coordR (List.ofFn z))) ≤
      ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) :=
  step1_ims_to_dm hn hc h _ _ _ _ rfl rfl hab

/-- Step (2) on the vertices of `t*_{0,n}`. -/
theorem step2_dm_to_ims_mated (hn : 3 ≤ n) (hc : 1 ≤ c) (h : GoodEvent n c z s bl br)
    (a b : MatedVertex (List.ofFn z) 0 n)
    (hab : Nonempty (a.toOpenMeandric (coordL (List.ofFn z)) (coordR (List.ofFn z)) ⟶
      b.toOpenMeandric (coordL (List.ofFn z)) (coordR (List.ofFn z)))) :
    sdpE (a.toOpenMeandric (signWalk fun i => (s i).1) (signWalk fun i => (s i).2))
      (b.toOpenMeandric (signWalk fun i => (s i).1) (signWalk fun i => (s i).2)) ≤
      ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) :=
  step2_dm_to_ims hn hc h _ _ _ _ rfl rfl hab

/-- Step (3) on the vertices of `t*_{0,n}`. -/
theorem step3_crt_to_dm_mated (hn : 3 ≤ n) (hc : 1 ≤ c) (h : GoodEvent n c z s bl br)
    (a b : MatedVertex (List.ofFn z) 0 n)
    (hab : Nonempty (a.toMatedCRT (fun t : ℝ => bl t.toNNReal) (fun t : ℝ => br t.toNNReal) ⟶
      b.toMatedCRT (fun t : ℝ => bl t.toNNReal) (fun t : ℝ => br t.toNNReal))) :
    sdpE (a.toOpenMeandric (coordL (List.ofFn z)) (coordR (List.ofFn z)))
      (b.toOpenMeandric (coordL (List.ofFn z)) (coordR (List.ofFn z))) ≤
      ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) :=
  step3_crt_to_dm hn hc h _ _ _ _ rfl rfl hab

end Steps

end DirectedUST.Internal
