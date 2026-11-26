module

public import DirectedUST.Internal.Thm110.Sign
public import DirectedUST.Internal.Thm110.SignPi
public import DirectedUST.Infrastructure.Mated.Stretch
public import DirectedUST.Frozen.MatedMeandric.InstQuiverOpenMeandricVertex

/-!
# The induced open meandric system on a window of a sign pair (packet T10)

For `s : SignPair N` and a window `[i, i+m] ⊆ [0, N]`, the open meandric system
`IMS_{i,i+m}(signWalk s.1, signWalk s.2)` is isomorphic, by the shift `val ↦ val - i`, to
`IMS_{0,m}` of the block `blockAt i m h s` (`sdpE_open_blockShift`).  Combined with the block
marginal `(signMeasure N).map (blockAt i m h) = signMeasure m` this transfers window events of
the long sign pair to the same event for a sign pair of length `m`
(`measure_window_up`, `measure_window_low`).
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mated
open scoped ENNReal

theorem signWalk_blockAt {N : ℕ} (ε : Fin N → Bool) (i m : ℕ) (h : i + m ≤ N) {j : ℕ}
    (hj : j ≤ m) :
    signWalk (blockAt i m h ε) (j : ℤ) =
      signWalk ε ((i + j : ℕ) : ℤ) - signWalk ε (i : ℤ) := by
  rw [signWalk_nat, signWalk_nat, signWalk_nat, Finset.sum_range_add]
  have : ∀ l ∈ Finset.range j, signStep (blockAt i m h ε) l = signStep ε (i + l) := by
    intro l hl
    have hl' : l < m := lt_of_lt_of_le (Finset.mem_range.mp hl) hj
    have h2 : i + l < N := by omega
    simp only [signStep, hl', h2, ↓reduceDIte, blockAt]
    rfl
  rw [Finset.sum_congr rfl this]
  ring

/-- `signWalk` of the block, at an integer time inside the window. -/
theorem signWalk_blockAt_int {N : ℕ} (ε : Fin N → Bool) (i m : ℕ) (h : i + m ≤ N) {t : ℤ}
    (h0 : 0 ≤ t) (hm : t ≤ m) :
    signWalk (blockAt i m h ε) t = signWalk ε ((i : ℤ) + t) - signWalk ε (i : ℤ) := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have := signWalk_blockAt ε i m h (j := j) (by omega)
  simpa using this

/-- Shifting a walk by `i` and subtracting `S i` preserves arcs inside the window. -/
theorem isMeandricArc_shift {S S' : ℤ → ℤ} {i : ℤ} {m : ℕ}
    (hS : ∀ t, i ≤ t → t ≤ i + m → S t = S' (t - i) + S i) {x y : ℤ}
    (hx : i + 1 ≤ x) (hy : y ≤ i + m) :
    IsMeandricArc S x y ↔ IsMeandricArc S' (x - i) (y - i) := by
  unfold IsMeandricArc
  by_cases hxy : x < y
  swap
  · constructor
    · rintro ⟨h, -⟩; exact absurd h hxy
    · rintro ⟨h, -⟩; exact absurd (by omega) hxy
  have e1 : S (x - 1) = S' (x - i - 1) + S i := by
    have := hS (x - 1) (by omega) (by omega)
    rwa [show x - 1 - i = x - i - 1 by ring] at this
  have e2 : S y = S' (y - i) + S i := hS y (by omega) (by omega)
  refine and_congr (by omega) (and_congr ?_ ?_)
  · rw [e1, e2]; omega
  · constructor
    · intro h k hk1 hk2
      have := h (k + i) (by omega) (by omega)
      rw [e2, hS (k + i) (by omega) (by omega)] at this
      simp only [add_sub_cancel_right] at this
      omega
    · intro h k hk1 hk2
      have := h (k - i) (by omega) (by omega)
      rw [e2, hS k (by omega) (by omega)]
      omega


variable {N : ℕ}

/-- The shift of vertices `val ↦ val - i` from the window `(i, i+m]` to `(0, m]`. -/
def windowShift (SL SR SL' SR' : ℤ → ℤ) (i m : ℕ) :
    OpenMeandricVertex SL SR (i : ℤ) ((i : ℤ) + m) ≃
      OpenMeandricVertex SL' SR' 0 (m : ℤ) where
  toFun v := ⟨v.val - i, by have := v.lo_lt; omega, by have := v.le_hi; omega⟩
  invFun w := ⟨w.val + i, by have := w.lo_lt; omega, by have := w.le_hi; omega⟩
  left_inv v := by obtain ⟨v, h1, h2⟩ := v; simp
  right_inv w := by obtain ⟨w, h1, h2⟩ := w; simp

theorem windowShift_adj (s : SignPair N) (i m : ℕ) (h : i + m ≤ N)
    (a b : OpenMeandricVertex (signWalk fun k => (s k).1) (signWalk fun k => (s k).2)
      (i : ℤ) ((i : ℤ) + m)) :
    Nonempty (a ⟶ b) ↔ Nonempty (
      windowShift (signWalk fun k => (s k).1) (signWalk fun k => (s k).2)
        (signWalk fun k => ((blockAt i m h s) k).1) (signWalk fun k => ((blockAt i m h s) k).2)
        i m a ⟶
      windowShift (signWalk fun k => (s k).1) (signWalk fun k => (s k).2)
        (signWalk fun k => ((blockAt i m h s) k).1) (signWalk fun k => ((blockAt i m h s) k).2)
        i m b) := by
  have hL : ∀ t : ℤ, (i : ℤ) ≤ t → t ≤ i + m →
      signWalk (fun k => (s k).1) t =
        signWalk (fun k => ((blockAt i m h s) k).1) (t - i) + signWalk (fun k => (s k).1) i := by
    intro t h1 h2
    have e : (fun k => ((blockAt i m h s) k).1) = blockAt i m h (fun k => (s k).1) := rfl
    rw [e]
    have := signWalk_blockAt_int (fun k => (s k).1) i m h (t := t - i) (by omega) (by omega)
    simp only [add_sub_cancel] at this
    rw [this]; ring
  have hR : ∀ t : ℤ, (i : ℤ) ≤ t → t ≤ i + m →
      signWalk (fun k => (s k).2) t =
        signWalk (fun k => ((blockAt i m h s) k).2) (t - i) + signWalk (fun k => (s k).2) i := by
    intro t h1 h2
    have e : (fun k => ((blockAt i m h s) k).2) = blockAt i m h (fun k => (s k).2) := rfl
    rw [e]
    have := signWalk_blockAt_int (fun k => (s k).2) i m h (t := t - i) (by omega) (by omega)
    simp only [add_sub_cancel] at this
    rw [this]; ring
  have a1 := a.lo_lt
  have a2 := a.le_hi
  have b1 := b.lo_lt
  have b2 := b.le_hi
  constructor
  · rintro ⟨e, hab, he0, he1, he2⟩
    refine ⟨⟨e, by simp only [windowShift, Equiv.coe_fn_mk]; omega, fun hh => ?_, fun hh => ?_,
      fun hh => ?_⟩⟩
    · have := he0 hh
      simp only [windowShift, Equiv.coe_fn_mk]
      omega
    · have := he1 hh
      simp only [windowShift, Equiv.coe_fn_mk]
      exact (isMeandricArc_shift hL (by omega) (by omega)).mp this
    · have := he2 hh
      simp only [windowShift, Equiv.coe_fn_mk]
      exact (isMeandricArc_shift hR (by omega) (by omega)).mp this
  · rintro ⟨e, hab, he0, he1, he2⟩
    simp only [windowShift, Equiv.coe_fn_mk] at hab he0 he1 he2
    refine ⟨⟨e, by omega, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩⟩
    · have := he0 hh
      omega
    · exact (isMeandricArc_shift hL (by omega) (by omega)).mpr (he1 hh)
    · exact (isMeandricArc_shift hR (by omega) (by omega)).mpr (he2 hh)

/-- The induced open meandric system `IMS_{lo,hi}` of the two coordinate walks of a sign pair. -/
abbrev SignIMS {N : ℕ} (s : SignPair N) (lo hi : ℤ) : Type :=
  OpenMeandricVertex (signWalk fun k => (s k).1) (signWalk fun k => (s k).2) lo hi

/-- The window shift as an equivalence `IMS_{i,i+m}(s) ≃ IMS_{0,m}(block)`. -/
def signWindowEquiv (s : SignPair N) (i m : ℕ) (h : i + m ≤ N) :
    SignIMS s (i : ℤ) ((i : ℤ) + m) ≃ SignIMS (blockAt i m h s) 0 (m : ℤ) :=
  windowShift _ _ _ _ i m

theorem signWindowEquiv_val (s : SignPair N) (i m : ℕ) (h : i + m ≤ N)
    (a : SignIMS s (i : ℤ) ((i : ℤ) + m)) : (signWindowEquiv s i m h a).val = a.val - i := rfl

/-- Window shift: directed distances in `IMS_{i,i+m}(s)` and `IMS_{0,m}(block)` agree. -/
theorem sdpE_open_blockShift (s : SignPair N) (i m : ℕ) (h : i + m ≤ N)
    (a b : SignIMS s (i : ℤ) ((i : ℤ) + m)) :
    sdpE a b = sdpE (signWindowEquiv s i m h a) (signWindowEquiv s i m h b) :=
  (sdpE_eq_of_adj_iff (signWindowEquiv s i m h) (windowShift_adj s i m h) a b).symm

theorem exists_window_iff (s : SignPair N) (i m : ℕ) (h : i + m ≤ N)
    (P : ℤ → ℤ → ℝ≥0∞ → Prop) :
    (∃ a b : SignIMS s (i : ℤ) ((i : ℤ) + m), P (a.val - i) (b.val - i) (sdpE a b)) ↔
      ∃ a b : SignIMS (blockAt i m h s) 0 (m : ℤ), P a.val b.val (sdpE a b) := by
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨signWindowEquiv s i m h a, signWindowEquiv s i m h b, ?_⟩
    rw [← sdpE_open_blockShift]
    exact hab
  · rintro ⟨a, b, hab⟩
    refine ⟨(signWindowEquiv s i m h).symm a, (signWindowEquiv s i m h).symm b, ?_⟩
    rw [sdpE_open_blockShift s i m h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simpa [signWindowEquiv, windowShift] using hab

theorem forall_window_iff (s : SignPair N) (i m : ℕ) (h : i + m ≤ N)
    (P : ℤ → ℤ → ℝ≥0∞ → Prop) :
    (∀ a b : SignIMS s (i : ℤ) ((i : ℤ) + m), P (a.val - i) (b.val - i) (sdpE a b)) ↔
      ∀ a b : SignIMS (blockAt i m h s) 0 (m : ℤ), P a.val b.val (sdpE a b) := by
  constructor
  · intro H a b
    have := H ((signWindowEquiv s i m h).symm a) ((signWindowEquiv s i m h).symm b)
    rw [sdpE_open_blockShift s i m h, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    simpa [signWindowEquiv, windowShift] using this
  · intro H a b
    rw [sdpE_open_blockShift s i m h]
    exact H (signWindowEquiv s i m h a) (signWindowEquiv s i m h b)

/-- A window event of the long sign pair has the same probability as the event for a sign pair
of the window's length. -/
theorem signMeasure_window_eq (i m : ℕ) (h : i + m ≤ N) (Q : Set (SignPair m)) :
    signMeasure N {s | blockAt i m h s ∈ Q} = signMeasure m Q := by
  have := map_blockAt uniformSignPair i m h
  unfold signMeasure
  rw [← this, Measure.map_apply (measurable_blockAt _ _ _) MeasurableSet.of_discrete]
  rfl

/-- `ims_window_up` transfer: the event that `sdp(i+1, i+m)` in `IMS_{i,i+m}` satisfies `R`. -/
theorem measure_window_up (i m : ℕ) (h : i + m ≤ N) (R : ℝ≥0∞ → Prop) :
    signMeasure N {s | ∃ a b : SignIMS s (i : ℤ) ((i : ℤ) + m),
        a.val = i + 1 ∧ b.val = i + m ∧ R (sdpE a b)} =
      signMeasure m {s | ∃ a b : SignIMS s 0 (m : ℤ),
        a.val = 1 ∧ b.val = m ∧ R (sdpE a b)} := by
  rw [← signMeasure_window_eq i m h]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  rw [← exists_window_iff s i m h (fun x y z => x = 1 ∧ y = m ∧ R z)]
  refine exists_congr fun a => exists_congr fun b => ?_
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, h3⟩

/-- `ims_window_low` transfer: the event that every ordered pair in `IMS_{i,i+m}` is at
distance satisfying `R`. -/
theorem measure_window_low (i m : ℕ) (h : i + m ≤ N) (R : ℝ≥0∞ → Prop) :
    signMeasure N {s | ∀ a b : SignIMS s (i : ℤ) ((i : ℤ) + m),
        a.val ≤ b.val → R (sdpE a b)} =
      signMeasure m {s | ∀ a b : SignIMS s 0 (m : ℤ), a.val ≤ b.val → R (sdpE a b)} := by
  rw [← signMeasure_window_eq i m h]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  rw [← forall_window_iff s i m h (fun x y z => x ≤ y → R z)]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  have : a.val - i ≤ b.val - i ↔ a.val ≤ b.val := by omega
  rw [this]

/-- `N'` consecutive disjoint windows of length `K` are independent: the probability that every
ordered pair in each window `IMS_{aK, aK+K}` satisfies `R` is the `N'`-th power of the probability
for one window of length `K` (the `hmul` step of (7.33)). -/
theorem measure_windows_low (N' K : ℕ) (hNK : N' * K ≤ N) (R : ℝ≥0∞ → Prop) :
    signMeasure N {s | ∀ (a : ℕ) (_ : a < N'), ∀ x y : SignIMS s ((a * K : ℕ) : ℤ)
        (((a * K : ℕ) : ℤ) + K), x.val ≤ y.val → R (sdpE x y)} =
      (signMeasure K {s | ∀ x y : SignIMS s 0 (K : ℤ),
        x.val ≤ y.val → R (sdpE x y)}) ^ N' := by
  have key : {s : SignPair N | ∀ (a : ℕ) (_ : a < N'), ∀ x y : SignIMS s ((a * K : ℕ) : ℤ)
        (((a * K : ℕ) : ℤ) + K), x.val ≤ y.val → R (sdpE x y)} =
      {s | ∀ (a : ℕ) (ha : a < N'), blockAt (a * K) K ((block_end_le ha).trans hNK) s ∈
        {s' : SignPair K | ∀ x y : SignIMS s' 0 (K : ℤ),
          x.val ≤ y.val → R (sdpE x y)}} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    rw [← forall_window_iff s (a * K) K ((block_end_le ha).trans hNK)
      (fun x y z => x ≤ y → R z)]
    refine forall_congr' fun x => forall_congr' fun y => ?_
    have : x.val - ((a * K : ℕ) : ℤ) ≤ y.val - ((a * K : ℕ) : ℤ) ↔ x.val ≤ y.val := by
      omega
    rw [this]
  rw [key]
  exact measure_blocks uniformSignPair N' K hNK _

end DirectedUST.Internal.Thm110
