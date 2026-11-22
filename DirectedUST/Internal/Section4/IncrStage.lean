module

public import DirectedUST.Internal.Section4.CondExp
public import DirectedUST.Internal.Section4.Cylinders
public import DirectedUST.Internal.Thm15.Busemann
public import DirectedUST.Internal.Thm15.Core

/-!
# `IncrEqStageInc` (packet P44 of S4G, design `incr_eq_stageInc`)

* `busemannFn_eq_dStage`: the canonical Busemann function read at any critical stage `T` containing
  `x_k`, in terms of the finite stage distances `dStage` (`busemannFn_eq_cut` and `sdp_stage_eq`);
* `xVertex_stage_left`, `xVertex_stage_right`: for `-ℓ ≤ k ≤ r` (`ℓ = -L(T)`, `r = -R(T)`) the vertex
  `x_k` is the stage vertex `xStage` of `prefixList ω T` (first-hit times `lHit`, `rHit`);
* `incrEqStageInc`: the a.s. identity `IncrEqStageInc` at the critical stage `T_{k_{m+1}}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- The Busemann function read at any critical stage `T` containing `x_k`, in terms of the finite
stage distances `dStage`. -/
theorem busemannFn_eq_dStage (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ k, (xVertex ω k).isSome) {k : ℤ} {a : FutureVertex ω} (ha : xVertex ω k = some a)
    {T : ℕ} (hT : IsCriticalAt (prefixList ω T)) (hv : IsVert (prefixList ω T) a.val) :
    busemannFn ω k = (dStage (prefixList ω T) a.val : ℤ) - dStage (prefixList ω T) 0 := by
  rw [busemannFn_eq_cut ω hS hx ha hT hv]
  have hr : ∀ a b : MullinVertex (prefixList ω T),
      DirectedDistances.sdp (stageEmb ω T a) (stageEmb ω T b) = DirectedDistances.sdp a b :=
    sdp_stage_eq ω hT
  have hfin : ∀ (d : FutureVertex ω) (hd : IsVert (prefixList ω T) d.val),
      DirectedDistances.sdp (⟨d.val, hd⟩ : MullinVertex (prefixList ω T))
        ⟨(MullinTriangulation.ofWalk (prefixList ω T)).u, isVert_u _⟩ ≠ ⊤ := by
    intro d hd
    have h1 := reachable_cut ω hT d hd
    have h2 := hr ⟨d.val, hd⟩ ⟨(MullinTriangulation.ofWalk (prefixList ω T)).u, isVert_u _⟩
    have h3 : stageEmb ω T ⟨(MullinTriangulation.ofWalk (prefixList ω T)).u, isVert_u _⟩ =
        uVert ω T := FutureVertex.ext_val (by rw [uVert_val]; rfl)
    rw [← h2, h3]
    exact h1
  have e1 := hfin a hv
  have e0 := hfin (futureOrigin ω) (isVert_futureOrigin ω T)
  unfold dStage cutBase
  rw [dist_eq_sdp _ hv (isVert_u _) e1,
    dist_eq_sdp _ (show IsVert (prefixList ω T) 0 from Or.inl rfl) (isVert_u _) e0]
  simp only [Option.getD_some]
  have h3 : stageEmb ω T ⟨(MullinTriangulation.ofWalk (prefixList ω T)).u, isVert_u _⟩ = uVert ω T :=
    FutureVertex.ext_val (by rw [uVert_val]; rfl)
  have ha' := hr ⟨a.val, hv⟩ ⟨(MullinTriangulation.ofWalk (prefixList ω T)).u, isVert_u _⟩
  have h0' := hr ⟨(futureOrigin ω).val, isVert_futureOrigin ω T⟩
    ⟨(MullinTriangulation.ofWalk (prefixList ω T)).u, isVert_u _⟩
  rw [h3] at ha' h0'
  have hA : stageEmb ω T ⟨a.val, hv⟩ = a := FutureVertex.ext_val rfl
  have hO : stageEmb ω T ⟨(futureOrigin ω).val, isVert_futureOrigin ω T⟩ = futureOrigin ω :=
    FutureVertex.ext_val rfl
  rw [hA] at ha'
  rw [hO] at h0'
  exact congrArg₂ (fun x y : ℕ∞ => (x.toNat : ℤ) - (y.toNat : ℤ)) ha' h0'

/-! ### Hitting times inside a stage -/

theorem head?_filter_range (p : ℕ → Prop) [DecidablePred p] :
    ∀ (n N : ℕ), n < N → p n → (∀ j < n, ¬ p j) → ((List.range N).filter p).head? = some n := by
  intro n
  induction n generalizing p with
  | zero =>
    intro N hN hp _
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [List.range_succ_eq_map, List.filter_cons_of_pos (by simpa using hp)]
    rfl
  | succ k ih =>
    intro N hN hp hmin
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [List.range_succ_eq_map, List.filter_cons_of_neg (by simpa using hmin 0 (by omega)),
      List.filter_map, List.head?_map]
    have := ih (p ∘ Nat.succ) N' (by omega) hp (fun j hj => hmin (j + 1) (by omega))
    simp only [Function.comp_def] at this ⊢
    rw [this]
    rfl

theorem exists_hit_le (π : ℤ × ℤ → ℤ) (Z : ℕ → Step) (h0 : π (walkAt Z 0) = 0)
    (hstep : ∀ n, π (walkAt Z n) - 1 ≤ π (walkAt Z (n + 1))) {T i : ℕ}
    (hT : π (walkAt Z T) ≤ -(i : ℤ)) : ∃ n ≤ T, π (walkAt Z n) = -(i : ℤ) := by
  classical
  have h : ∃ n, π (walkAt Z n) ≤ -(i : ℤ) := ⟨T, hT⟩
  have hle : Nat.find h ≤ T := Nat.find_min' h hT
  refine ⟨Nat.find h, hle, ?_⟩
  have hs := Nat.find_spec h
  cases hn : Nat.find h with
  | zero => rw [hn] at hs; omega
  | succ p =>
    have hp : ¬ π (walkAt Z p) ≤ -(i : ℤ) := Nat.find_min h (by omega)
    have := hstep p
    rw [hn] at hs
    omega

theorem hitTimeL_le_of_le (Z : ℕ → Step) {i T : ℕ} (h : (walkAt Z T).1 ≤ -(i : ℤ)) :
    ∃ n, hitTimeL Z i = some n ∧ n ≤ T := by
  classical
  obtain ⟨n0, hn0, hn0e⟩ := exists_hit_le Prod.fst Z (by simp [walkAt_zero_eq])
    (fun n => walkAt_succ_fst_ge Z n) h
  have hex : ∃ n, (walkAt Z n).1 = -(i : ℤ) := ⟨n0, hn0e⟩
  refine ⟨Nat.find hex, ?_, (Nat.find_min' hex hn0e).trans hn0⟩
  unfold hitTimeL
  simp [hex]

theorem hitTimeR_le_of_le (Z : ℕ → Step) {i T : ℕ} (h : (walkAt Z T).2 ≤ -(i : ℤ)) :
    ∃ n, hitTimeR Z i = some n ∧ n ≤ T := by
  classical
  obtain ⟨n0, hn0, hn0e⟩ := exists_hit_le Prod.snd Z (by simp [walkAt_zero_eq])
    (fun n => walkAt_succ_snd_ge Z n) h
  have hex : ∃ n, (walkAt Z n).2 = -(i : ℤ) := ⟨n0, hn0e⟩
  refine ⟨Nat.find hex, ?_, (Nat.find_min' hex hn0e).trans hn0⟩
  unfold hitTimeR
  simp [hex]

theorem length_prefixList_stage (Z : ℕ → Step) (T : ℕ) : (prefixList Z T).length = T := by
  simp [prefixList]

theorem lHit_eq (Z : ℕ → Step) {i n T : ℕ} (h : hitTimeL Z i = some n) (hn : n ≤ T) :
    lHit (prefixList Z T) i = n := by
  rw [hitTimeL_eq_some_iff] at h
  unfold lHit
  rw [length_prefixList_stage]
  have := head?_filter_range (fun n' => ((walkPos ((prefixList Z T).take n')).getLastD
    (0, 0)).1 = -(i : ℤ)) n (T + 1) (by omega) ?_ ?_
  · rw [List.headD_eq_head?_getD, this]; rfl
  · rw [prefixList_take' Z hn]; exact h.1
  · intro j hj
    rw [prefixList_take' Z (by omega)]; exact h.2 j hj

theorem rHit_eq (Z : ℕ → Step) {i n T : ℕ} (h : hitTimeR Z i = some n) (hn : n ≤ T) :
    rHit (prefixList Z T) i = n := by
  rw [hitTimeR_eq_some_iff] at h
  unfold rHit
  rw [length_prefixList_stage]
  have := head?_filter_range (fun n' => ((walkPos ((prefixList Z T).take n')).getLastD
    (0, 0)).2 = -(i : ℤ)) n (T + 1) (by omega) ?_ ?_
  · rw [List.headD_eq_head?_getD, this]; rfl
  · rw [prefixList_take' Z hn]; exact h.1
  · intro j hj
    rw [prefixList_take' Z (by omega)]; exact h.2 j hj

/-- the vertices `x_{-i}` with `L(T) ≤ -i` are the stage vertices `xStage` of `m_{0,T}` -/
theorem xVertex_stage_left (ω : ℕ → Step) {T i : ℕ} (h : (walkAt ω T).1 ≤ -(i : ℤ)) :
    ∃ a, xVertex ω (-(i : ℤ)) = some a ∧ a.val = xStage (prefixList ω T) (-(i : ℤ)) ∧
      IsVert (prefixList ω T) a.val := by
  obtain ⟨n, hn, hnT⟩ := hitTimeL_le_of_le ω h
  have hl := lHit_eq ω hn hnT
  have hna : (-(i : ℤ)).natAbs = i := by simp
  have hxs : xStage (prefixList ω T) (-(i : ℤ)) =
      (MullinTriangulation.ofWalk (prefixList ω n)).u := by
    unfold xStage
    have hc : -(i : ℤ) ≤ 0 := by omega
    simp only [hc, ↓reduceIte]
    rw [hna, hl, prefixList_take' ω hnT]
  rcases i with _ | j
  · have hn0 : n = 0 := by
      have := hitTimeL_zero ω
      rw [this] at hn; exact (Option.some.inj hn).symm
    subst hn0
    refine ⟨⟨0, Or.inl rfl⟩, by simpa using xVertex_zero ω, ?_, Or.inl rfl⟩
    rw [hxs]
    exact (show (MullinTriangulation.ofWalk ([] : List Step)).u = 0 from rfl).symm
  · refine ⟨uVert ω n, ?_, ?_, ?_⟩
    · have := xVertex_negSucc_eq ω hn
      rw [show (-((j + 1 : ℕ) : ℤ)) = Int.negSucc j by omega]
      exact this
    · rw [hxs, uVert_val]
    · exact isVert_mono ω hnT (isVert_uVert ω n)

theorem xVertex_stage_right (ω : ℕ → Step) {T i : ℕ} (hi : 1 ≤ i) (h : (walkAt ω T).2 ≤ -(i : ℤ)) :
    ∃ a, xVertex ω (i : ℤ) = some a ∧ a.val = xStage (prefixList ω T) (i : ℤ) ∧
      IsVert (prefixList ω T) a.val := by
  obtain ⟨n, hn, hnT⟩ := hitTimeR_le_of_le ω h
  have hl := rHit_eq ω hn hnT
  have hna : ((i : ℤ)).natAbs = i := by simp
  have hxs : xStage (prefixList ω T) (i : ℤ) =
      (MullinTriangulation.ofWalk (prefixList ω n)).u := by
    unfold xStage
    have hc : ¬ (i : ℤ) ≤ 0 := by omega
    simp only [hc, ↓reduceIte]
    rw [hna, hl, prefixList_take' ω hnT]
  refine ⟨uVert ω n, ?_, ?_, ?_⟩
  · exact xVertex_nat_eq ω (by omega) hn
  · rw [hxs, uVert_val]
  · exact isVert_mono ω hnT (isVert_uVert ω n)

/-- **`IncrEqStageInc`** (design `incr_eq_stageInc`): almost surely, the increments of the canonical
Busemann function in the window `-ℓ_m < j ≤ r_m` are the stage increments of the stage prefix. -/
theorem incrEqStageInc : IncrEqStageInc := by
  filter_upwards [ae_stage_good, ae_xVertex_isSome] with ω hgood hx
  obtain ⟨hZ, hS, -⟩ := hgood
  intro m j hj1 hj2
  have hne := hZ (kIdx (m + 1) ω)
  have hm := srmTime_mem (ENat.natCast_toNat hne).symm
  have hcrit : IsCriticalAt (prefixList ω (stageTime (m + 1) ω)) := by
    rcases hm with h0 | hT
    · unfold stageTime; rw [h0]; exact isCriticalAt_prefixList_zero ω
    · exact (isCriticalAt_iff ω hT.1).2 hT
  have hneg : (walkAt ω (stageTime (m + 1) ω)).1 ≤ 0 ∧ (walkAt ω (stageTime (m + 1) ω)).2 ≤ 0 := by
    rcases hm with h0 | hT
    · unfold stageTime; rw [h0]; simp [walkAt_zero_eq]
    · have := hT.2 0 (Nat.zero_le _)
      rw [walkAt_zero_eq] at this
      exact ⟨this.1, this.2⟩
  have hell : (ellStage m ω : ℤ) = -(walkAt ω (stageTime (m + 1) ω)).1 := by
    unfold ellStage; omega
  have hrr : (rStage m ω : ℤ) = -(walkAt ω (stageTime (m + 1) ω)).2 := by
    unfold rStage; omega
  have key : ∀ k : ℤ, -(ellStage m ω : ℤ) ≤ k → k ≤ (rStage m ω : ℤ) →
      busemannFn ω k = (dStage (prefixList ω (stageTime (m + 1) ω)) (xStage (prefixList ω (stageTime (m + 1) ω)) k) : ℤ) -
        dStage (prefixList ω (stageTime (m + 1) ω)) 0 := by
    intro k hk1 hk2
    by_cases hk : k ≤ 0
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = -(i : ℤ) := ⟨(-k).toNat, by omega⟩
      obtain ⟨a, ha, hav, hv⟩ := xVertex_stage_left ω (T := stageTime (m + 1) ω) (i := i) (by omega)
      rw [busemannFn_eq_dStage ω hS hx ha hcrit hv, hav]
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = (i : ℤ) := ⟨k.toNat, by omega⟩
      obtain ⟨a, ha, hav, hv⟩ := xVertex_stage_right ω (T := stageTime (m + 1) ω) (i := i) (by omega) (by omega)
      rw [busemannFn_eq_dStage ω hS hx ha hcrit hv, hav]
  unfold incr stageInc stagePref
  rw [key j (by omega) hj2, key (j - 1) (by omega) (by omega)]
  ring

end DirectedUST.Internal
