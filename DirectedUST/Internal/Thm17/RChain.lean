module

public import DirectedUST.Internal.Thm17.GeomTail
public import DirectedUST.Internal.Thm17.PathBound
public import DirectedUST.Infrastructure.Mullin.Orientation.Endpoints
import all DirectedUST.Internal.Thm17.GeomTail

/-!
# Theorem 1.7(3): the right chain from `x_0` to `x_1` (packet TH3)

`exists_path_x0_x1`: when `x_1` exists there is a directed path from `x_0` to `x_1` in the infinite
map of length `p.length + 1 ≤ N`, where `N = rMinCount Z` is the number of times `n` at which `R(n)`
is at its running minimum `0` (and `rMinTimes Z` is finite as soon as `R` hits `-1`).

The path goes through the consecutive elements `s < t` of `rMinTimes Z`
(`exists_path_rmin`, `arrow_rmin`): either `t = s + 1` and step `s + 1` is an `E`/`W` step, whose
red/yellow dart is an arrow `u_s ⟶ u_{s+1}`, or `Z s = e2` is matched by `Z (t - 1) = n2` and the
black dart of the pair `(s + 1, t)` is an arrow `u_s ⟶ u_t` (the time-pair dictionary of
`Infrastructure/Mullin/Orientation`).  The last time of `rMinTimes Z` is `η - 1`, where `η` is the
hitting time of `-1`, and `u_{η - 1} = u_η = x_1` since `n2` does not move `u`.

`ae_busemann_right_increment`: almost surely `X 1 - X 0 ≥ -(N - 1)` for every Busemann function
(with `busemann_path_bound`); this is the hypothesis of `exp_tail_of_pathBound`.

`import all` of `GeomTail` is only used to unfold `rMinTimes` (`mem_rMinTimes_iff`).
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin

namespace DirectedUST.Internal

theorem prefixList_take_le (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) :
    (prefixList Z n).take m = prefixList Z m := by
  unfold prefixList
  rw [← List.map_take, List.take_range, min_eq_left h]

theorem Rw_prefixList (Z : ℕ → Step) {j n : ℕ} (h : j ≤ n) :
    Rw (prefixList Z n) j = (walkAt Z j).2 := by
  unfold Rw listWalkAt walkAt
  rw [prefixList_take_le Z h]

theorem walkAt_snd_succ (Z : ℕ → Step) (n : ℕ) :
    (walkAt Z (n + 1)).2 = (walkAt Z n).2 + (Z n).vec.2 := by
  have h : (prefixList Z (n + 1))[n]? = some (Z n) := by simp [prefixList]
  have := Rw_succ (prefixList Z (n + 1)) h
  rwa [Rw_prefixList Z (le_refl _), Rw_prefixList Z (Nat.le_succ n)] at this

theorem walkAt_snd_zero (Z : ℕ → Step) : (walkAt Z 0).2 = 0 := by
  have := Rw_zero (prefixList Z 0)
  rwa [Rw_prefixList Z (le_refl _)] at this

theorem futureVertex_eq {Z : ℕ → Step} (a b : FutureVertex Z) (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl


theorem step_vec_snd_zero_iff {y : Step} : y.vec.2 = 0 ↔ (y = .e1 ∨ y = .n1) := by
  cases y <;> simp [Step.vec]

theorem step_vec_snd_neg_one {y : Step} (h : y.vec.2 = -1) : y = .n2 := by
  cases y <;> simp_all [Step.vec]

theorem mem_rMinTimes_iff (Z : ℕ → Step) (n : ℕ) :
    n ∈ rMinTimes Z ↔ (walkAt Z n).2 = 0 ∧ ∀ j ≤ n, 0 ≤ (walkAt Z j).2 := Iff.rfl

/-- the arrow between consecutive elements of `rMinTimes` -/
theorem arrow_rmin (Z : ℕ → Step) {s t : ℕ} (hs : s ∈ rMinTimes Z) (ht : t ∈ rMinTimes Z)
    (hst : s < t) (hnone : ∀ i, s < i → i < t → i ∉ rMinTimes Z) :
    Nonempty (uVert Z s ⟶ uVert Z t) := by
  obtain ⟨hs0, hsnn⟩ := (mem_rMinTimes_iff Z s).1 hs
  obtain ⟨ht0, htnn⟩ := (mem_rMinTimes_iff Z t).1 ht
  rw [nonempty_hom_iff]
  refine ⟨t, ?_⟩
  by_cases hts : t = s + 1
  · subst hts
    have hstep := walkAt_snd_succ Z s
    have hvec : (Z s).vec.2 = 0 := by omega
    have hZ := step_vec_snd_zero_iff.1 hvec
    obtain ⟨d, hd⟩ := (newDart_inl_iff (prefixList Z s) (Z s)).2 hZ
    have hmem : (Sum.inl d : MDart) ∈ orientation (prefixList Z (s + 1)) := by
      rw [prefixList_succ]
      exact (mem_orientation_snoc _ _ _).2 (Or.inr hd)
    obtain ⟨h1, h2⟩ := newDart_inl_endpoints (prefixList Z s) (Z s) hd
    refine ⟨Sum.inl d, hmem, ?_, ?_⟩
    · rw [prefixList_succ, h1, uVert_val]
    · rw [prefixList_succ, h2, ← prefixList_succ, uVert_val]
  · have hts2 : s + 2 ≤ t := by omega
    -- all intermediate values of `R` are positive
    have hpos : ∀ i, s < i → i ≤ t - 1 → 1 ≤ (walkAt Z i).2 := by
      intro i hi hi'
      have h1 := htnn i (by omega)
      have h2 : (walkAt Z i).2 ≠ 0 := by
        intro h0
        exact hnone i hi (by omega) ((mem_rMinTimes_iff Z i).2 ⟨h0, fun j hj => htnn j (by omega)⟩)
      omega
    have hstep1 := walkAt_snd_succ Z s
    have hZs : Z s = .e2 := by
      have := hpos (s + 1) (by omega) (by omega)
      have hle : (Z s).vec.2 ≤ 1 := by cases Z s <;> simp [Step.vec]
      have hvec : (Z s).vec.2 = 1 := by omega
      exact step_vec_snd_eq_one hvec
    have hstep2 := walkAt_snd_succ Z (t - 1)
    have hZt : Z (t - 1) = .n2 := by
      have := hpos (t - 1) (by omega) le_rfl
      rw [show t - 1 + 1 = t by omega] at hstep2
      have hvec : (Z (t - 1)).vec.2 = -1 := by
        have h3 : (Z (t - 1)).vec.2 ≥ -1 := by cases Z (t - 1) <;> simp [Step.vec]
        omega
      exact step_vec_snd_neg_one hvec
    have hRt1 : (walkAt Z (t - 1)).2 = 1 := by
      rw [show t - 1 + 1 = t by omega] at hstep2
      have : (Z (t - 1)).vec.2 = -1 := by rw [hZt]; simp [Step.vec]
      omega
    set xs := prefixList Z (t - 1) with hxs
    have hlen : xs.length = t - 1 := by simp [hxs, prefixList]
    have hop : OpenPair xs (s + 1) := by
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · have : xs[s]? = some (Z s) := by
          simp only [hxs, prefixList, List.getElem?_map, List.getElem?_range (show s < t - 1 by omega)]
          rfl
        rw [Nat.add_sub_cancel, this, hZs]
      · rw [show s + 1 - 1 = s by omega, hlen, Rw_prefixList Z (by omega), Rw_prefixList Z le_rfl,
          hRt1, hs0]
        omega
      · intro i hi hi'
        rw [hlen] at hi' ⊢
        rw [Rw_prefixList Z le_rfl, Rw_prefixList Z (by omega), hRt1]
        exact hpos i (by omega) hi'
    have hnd := (newDart_n2_iff xs (s + 1)).2 hop
    have hxsn : prefixList Z t = xs ++ [Step.n2] := by
      rw [← hZt, hxs, ← prefixList_succ, show t - 1 + 1 = t by omega]
    have hmem : (Sum.inr (s + 1) : MDart) ∈ orientation (prefixList Z t) := by
      rw [hxsn]
      exact (mem_orientation_snoc _ _ _).2 (Or.inr hnd)
    obtain ⟨h1, h2⟩ := newDart_inr_endpoints xs (s + 1) hop
    refine ⟨Sum.inr (s + 1), hmem, ?_, ?_⟩
    · rw [hxsn, h1, uVert_val, show s + 1 - 1 = s by omega, hxs, prefixList_take_le Z (by omega)]
    · rw [hxsn, h2, ← hxsn, uVert_val]


theorem uVert_zero (Z : ℕ → Step) : uVert Z 0 = ⟨0, Or.inl rfl⟩ := by
  apply futureVertex_eq
  rw [uVert_val]
  simp [prefixList, ofWalk_nil, MullinTriangulation.init, MullinTriangulation.u,
    MullinTriangulation.dtail]

theorem zero_mem_rMinTimes (Z : ℕ → Step) : 0 ∈ rMinTimes Z := by
  refine (mem_rMinTimes_iff Z 0).2 ⟨walkAt_snd_zero Z, fun j hj => ?_⟩
  have : j = 0 := by omega
  subst this
  rw [walkAt_snd_zero]

/-- The chain of arrows through `rMinTimes`, from `x_0` to the cut vertex `u_t`, one arrow per
element of `rMinTimes ∩ [0, t]` after the first. -/
theorem exists_path_rmin (Z : ℕ → Step) (hfin : (rMinTimes Z).Finite) :
    ∀ t, t ∈ rMinTimes Z → ∃ p : Quiver.Path (uVert Z 0) (uVert Z t),
      p.length + 1 ≤ ((rMinTimes Z) ∩ Set.Iic t).ncard := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hfin' : ((rMinTimes Z) ∩ Set.Iic t).Finite := hfin.subset Set.inter_subset_left
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨Quiver.Path.nil, ?_⟩
      have : 0 < ((rMinTimes Z) ∩ Set.Iic 0).ncard :=
        Set.ncard_pos hfin' |>.2 ⟨0, zero_mem_rMinTimes Z, le_refl 0⟩
      simp only [Quiver.Path.length_nil]; omega
    · classical
      set s := Nat.findGreatest (fun i => i ∈ rMinTimes Z) (t - 1) with hs
      have hs_spec : s ∈ rMinTimes Z :=
        Nat.findGreatest_spec (P := fun i => i ∈ rMinTimes Z) (m := 0) (Nat.zero_le _)
          (zero_mem_rMinTimes Z)
      have hs_le : s ≤ t - 1 := Nat.findGreatest_le _
      have hs_lt : s < t := by omega
      have hs_greatest : ∀ i, s < i → i < t → i ∉ rMinTimes Z := by
        intro i hi hi' hmem
        exact Nat.findGreatest_is_greatest (P := fun i => i ∈ rMinTimes Z) hi (by omega) hmem
      obtain ⟨p, hp⟩ := ih s hs_lt hs_spec
      obtain ⟨e⟩ := arrow_rmin Z hs_spec ht hs_lt hs_greatest
      refine ⟨p.cons e, ?_⟩
      have hsub : ((rMinTimes Z) ∩ Set.Iic s) ⊂ ((rMinTimes Z) ∩ Set.Iic t) := by
        refine ⟨fun x hx => ⟨hx.1, le_trans hx.2 hs_lt.le⟩, fun hh => ?_⟩
        have := hh ⟨ht, le_refl t⟩
        have := this.2
        simp only [Set.mem_Iic] at this
        omega
      have := Set.ncard_lt_ncard hsub hfin'
      simp only [Quiver.Path.length_cons]
      omega


theorem walkAt_snd_nonneg_before (Z : ℕ → Step) {η : ℕ}
    (hη : ∀ j < η, (walkAt Z j).2 ≠ -1) : ∀ j < η, 0 ≤ (walkAt Z j).2 := by
  intro j
  induction j with
  | zero => intro _; rw [walkAt_snd_zero]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hη (j + 1) hj
    have h3 := walkAt_snd_succ Z j
    have h4 : (Z j).vec.2 ≥ -1 := by cases Z j <;> simp [Step.vec]
    omega

/-- **The right chain** (TOPO-design §4): when `x_1` exists there is a directed path from `x_0` to
`x_1` of length `p.length + 1 ≤ N`, where `N = rMinCount Z` is the number of times at which `R`
is at its running minimum `0`.  (`rMinTimes Z` is finite as soon as `R` hits `-1`.) -/
theorem exists_path_x0_x1 (Z : ℕ → Step) {a b : FutureVertex Z} (ha : xVertex Z 0 = some a)
    (hb : xVertex Z 1 = some b) : ∃ p : Quiver.Path a b, p.length + 1 ≤ rMinCount Z := by
  rw [xVertex_zero] at ha
  have ha' : a = ⟨0, Or.inl rfl⟩ := (Option.some.inj ha).symm
  have hsome : (hitTimeR Z 1).isSome = true :=
    (xVertex_nat_isSome_iff Z (j := 1) one_ne_zero).1 (by simp [hb])
  obtain ⟨η, hη⟩ := Option.isSome_iff_exists.1 hsome
  have hbη : b = uVert Z η := by
    have := xVertex_nat_eq Z (j := 1) (n := η) one_ne_zero hη
    simp only [Nat.cast_one] at this
    rw [this] at hb
    exact (Option.some.inj hb).symm
  obtain ⟨hη1, hη2⟩ := (hitTimeR_eq_some_iff Z 1 η).1 hη
  simp only [Nat.cast_one] at hη1 hη2
  have hnn := walkAt_snd_nonneg_before Z hη2
  have hη0 : 1 ≤ η := by
    by_contra h
    have : η = 0 := by omega
    subst this
    rw [walkAt_snd_zero] at hη1
    omega
  have hstep := walkAt_snd_succ Z (η - 1)
  rw [show η - 1 + 1 = η by omega] at hstep
  have hR0 : (walkAt Z (η - 1)).2 = 0 := by
    have h1 := hnn (η - 1) (by omega)
    have h2 : (Z (η - 1)).vec.2 ≥ -1 := by cases Z (η - 1) <;> simp [Step.vec]
    omega
  have hZ : Z (η - 1) = .n2 := by
    apply step_vec_snd_neg_one
    omega
  have hmin : η - 1 ∈ rMinTimes Z :=
    (mem_rMinTimes_iff Z _).2 ⟨hR0, fun j hj => hnn j (by omega)⟩
  have hfin : (rMinTimes Z).Finite := by
    refine (Set.finite_lt_nat η).subset ?_
    intro n hn
    obtain ⟨-, hn2⟩ := (mem_rMinTimes_iff Z n).1 hn
    by_contra hlt
    have := hn2 η (by simp only [Set.mem_ofPred_eq, not_lt] at hlt; exact hlt)
    omega
  obtain ⟨p, hp⟩ := exists_path_rmin Z hfin (η - 1) hmin
  have hvert : uVert Z (η - 1) = uVert Z η := by
    apply futureVertex_eq
    rw [uVert_val, uVert_val, show η = (η - 1) + 1 by omega, prefixList_succ, hZ, ofWalk_snoc_n2_u]
    simp only [Nat.add_sub_cancel]
  have hcount : ((rMinTimes Z) ∩ Set.Iic (η - 1)).ncard ≤ rMinCount Z :=
    Set.ncard_le_ncard Set.inter_subset_left hfin
  rw [ha', hbη, ← hvert, ← uVert_zero]
  exact ⟨p, by omega⟩


/-- Almost surely, every Busemann function satisfies `X 1 - X 0 ≥ -(N - 1)` with `N = rMinCount`. -/
theorem ae_busemann_right_increment : ∀ᵐ Z ∂walkLaw, ∀ X : ℤ → ℤ, IsBusemann Z X →
    -((rMinCount Z : ℤ) - 1) ≤ X 1 - X 0 := by
  filter_upwards [Prop35.ae_srm_infinite, ae_xVertex_isSome] with Z hS hx X hB
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hx 0)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hx 1)
  obtain ⟨p, hp⟩ := exists_path_x0_x1 Z ha hb
  have := busemann_path_bound Z hS hx hB ha hb p
  have h0 : X 0 = 0 := hB.1
  omega

end DirectedUST.Internal
