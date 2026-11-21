module

public import DirectedUST.Internal.Thm15.Measurable
public import DirectedUST.Infrastructure.Mullin.Infinite.CutPaths
public import DirectedDistances.DirectedPath.Separator

/-!
# The deterministic core of Theorem 1.5 (packet INF-A5) and `busemannFn` is Busemann (INF-A7, part 2)

On the frozen carriers `FutureVertex`, `instQuiverFutureVertex`, `xVertex`, `IsBusemann`:

* `lemma_3_2`: every directed path of `m_{0,∞}` from a vertex of `m_{0,n}` to a vertex outside
  passes the cut vertex `u_n` (`n` critical); from `lemma_3_2_arrow` and prefix stability of
  vertex ids (`arrow_leave`, `arrow_enter`, `arr_isVert`);
* `sdp_diff_at_cut`, `isBusemann_of_stage`: the additivity of the infinite `sdp` at the cut
  (DLQG1 `sdp_difference_eq_of_common_separator`) gives (3.7)/(3.8): a function `X` read at
  critical stages containing `x_k` is Busemann;
* `busemannInf`, `exists_isBusemann`, `isBusemann_unique`: existence with `X(k) = d(x_k,u_T) - d(x_0,u_T)`
  at `T = T_{m₁(k)}`, and uniqueness along the admissible sequences `w_j = x_{-K-j}`.
  Both need no orientation monotonicity;
* `sdp_stage_eq_of_mono`, `isBusemann_busemannFn_of_mono`: the finite stage distance equals the
  infinite one, conditionally on orientation stability (`arr_prefix_mono` and the restriction
  hypothesis `hrestr`); `sdp_stageEmb_le` is the unconditional half.
-/

@[expose] public section

open DirectedUST DirectedUST.Mullin

namespace DirectedUST.Internal

theorem alp_inr_range {S : MullinTriangulation} (hS : WF S) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ S.tris.length) :
    ∃ j', S.alp (.inr j) = .inr j' ∧ 1 ≤ j' ∧ j' ≤ S.tris.length := by
  simp only [MullinTriangulation.alp]
  cases hto : S.triOf (dartRev (S.ng (S.tri j))) with
  | none => exact ⟨j, rfl, hj1, hj⟩
  | some t' =>
    have := hS.tri_birth_mem (triOf_mem hto).1
    exact ⟨t'.birth, rfl, this.1, this.2.1⟩

/-- The endpoints of an arrow of a stage are vertices of that stage. -/
theorem arr_isVert (xs : List Step) {a b : ℕ} (h : Arr xs a b) : IsVert xs a ∧ IsVert xs b := by
  have hS := ofWalk_wf xs
  obtain ⟨x, hx, rfl, rfl⟩ := h
  have hm := orientation_subset_mdarts xs hx
  rcases x with d | j
  · unfold MullinTriangulation.mdarts at hm
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hm
    rcases hm with ⟨d', ⟨hd, hry⟩, hdd⟩ | ⟨tr, ⟨htr, -⟩, hh⟩
    · cases hdd
      exact isVert_dtail_dhead_of_ry xs hd hry
    · cases hh
  · unfold MullinTriangulation.mdarts at hm
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hm
    rcases hm with ⟨d', -, hdd⟩ | ⟨tr, ⟨htr, -⟩, hh⟩
    · cases hdd
    · cases hh
      obtain ⟨h1, h2, h3⟩ := hS.tri_birth_mem htr
      obtain ⟨j', hj', h1', h2'⟩ := alp_inr_range hS h1 h2
      refine ⟨?_, ?_⟩
      · exact isVertT_redV hS (hS.tri_mem h1 h2).1
      · unfold MullinTriangulation.headM
        rw [hj']
        exact isVertT_redV hS (hS.tri_mem h1' h2').1

/-- An arrow leaving `V(m_{0,n})` starts at the cut vertex. -/
theorem arrow_leave (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    {b c : FutureVertex Z} (hb : IsVert (prefixList Z n) b.val)
    (hc : ¬ IsVert (prefixList Z n) c.val) (f : b ⟶ c) :
    b.val = (MullinTriangulation.ofWalk (prefixList Z n)).u := by
  obtain ⟨N, hN⟩ := (nonempty_hom_iff Z b c).1 ⟨f⟩
  by_cases hnN : n ≤ N
  · by_contra hne
    exact hc ((lemma_3_2_arrow Z hn hnN hN).1 ⟨hb, hne⟩)
  · exact absurd (isVert_mono Z (by omega) (arr_isVert _ hN).2) hc

/-- An arrow entering `V(m_{0,n})` from outside ends at the cut vertex. -/
theorem arrow_enter (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    {b c : FutureVertex Z} (hb : ¬ IsVert (prefixList Z n) b.val)
    (hc : IsVert (prefixList Z n) c.val) (f : b ⟶ c) :
    c.val = (MullinTriangulation.ofWalk (prefixList Z n)).u := by
  obtain ⟨N, hN⟩ := (nonempty_hom_iff Z b c).1 ⟨f⟩
  by_cases hnN : n ≤ N
  · by_contra hne
    exact hb ((lemma_3_2_arrow Z hn hnN hN).2 ⟨hc, hne⟩)
  · exact absurd (isVert_mono Z (by omega) (arr_isVert _ hN).1) hb

/-- **Lemma 3.2** (path form): every directed path of `m_{0,∞}` from a vertex of `m_{0,n}` to a
vertex outside passes through the cut vertex `u_n` (`n` critical). -/
theorem lemma_3_2 (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    {a c : FutureVertex Z} (ha : IsVert (prefixList Z n) a.val)
    (hc : ¬ IsVert (prefixList Z n) c.val) (p : Quiver.Path a c) :
    uVert Z n ∈ p.vertices := by
  induction p with
  | nil => exact absurd ha hc
  | @cons b c' q f ih =>
    rw [Quiver.Path.mem_vertices_cons]
    by_cases hb : IsVert (prefixList Z n) b.val
    · left
      have h1 := arrow_leave Z hn hb hc f
      have : b = uVert Z n := FutureVertex.ext_val (by rw [h1, uVert_val])
      rw [← this]
      exact Quiver.Path.end_mem_vertices q
    · left
      exact ih hb

/-! ### The Busemann function read at a cut -/

/-- The root `x_0 = 0` of the infinite map as a `FutureVertex`. -/
def futureOrigin (Z : ℕ → Step) : FutureVertex Z := ⟨0, Or.inl rfl⟩

theorem isVert_futureOrigin (Z : ℕ → Step) (n : ℕ) :
    IsVert (prefixList Z n) (futureOrigin Z).val := Or.inl rfl

theorem isCriticalAt_prefixList_zero (Z : ℕ → Step) : IsCriticalAt (prefixList Z 0) := by
  have : prefixList Z 0 = [] := rfl
  rw [this]; exact isCriticalAt_nil

theorem exists_inj_ge (f : ℕ → ℕ) (hf : Function.Injective f) (L : ℕ) :
    ∃ J, ∀ j ≥ J, L ≤ f j := by
  have hfin : {j | f j < L}.Finite :=
    (Set.finite_lt_nat L).preimage hf.injOn
  obtain ⟨J, hJ⟩ := hfin.bddAbove
  refine ⟨J + 1, fun j hj => ?_⟩
  by_contra h
  have := hJ (show j ∈ {j | f j < L} from by simpa using h)
  omega

theorem reachable_of_sdp_ne_top {V : Type*} [Quiver V] {a b : V}
    (h : DirectedDistances.sdp a b ≠ ⊤) : Quiver.Reachable a b := by
  by_contra hn
  exact h (DirectedDistances.sdp_eq_top_iff_not_reachable.2 hn)

/-- Key additivity at the cut: for `c` outside `m_{0,n}` reachable from `a ∈ m_{0,n}`, the
difference `d(a,c) - d(x_0,c)` equals `d(a,u_n) - d(x_0,u_n)`. -/
theorem sdp_diff_at_cut (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    {a c : FutureVertex Z} (ha : IsVert (prefixList Z n) a.val)
    (hc : ¬ IsVert (prefixList Z n) c.val) (hac : Quiver.Reachable a c) :
    ((DirectedDistances.sdp a c).toNat : ℤ) - ((DirectedDistances.sdp (futureOrigin Z) c).toNat : ℤ) =
      ((DirectedDistances.sdp a (uVert Z n)).toNat : ℤ) -
        ((DirectedDistances.sdp (futureOrigin Z) (uVert Z n)).toNat : ℤ) := by
  have hbc : Quiver.Reachable (uVert Z n) c := by
    obtain ⟨p⟩ := hac
    obtain ⟨p₁, p₂, -⟩ := p.exists_eq_comp_of_mem_vertices (lemma_3_2 Z hn ha hc p)
    exact ⟨p₂⟩
  have h := DirectedDistances.sdp_difference_eq_of_common_separator
    (a := futureOrigin Z) (a' := a) (b := uVert Z n) (c := c)
    (fun r => lemma_3_2 Z hn (isVert_futureOrigin Z n) hc r) (fun r => lemma_3_2 Z hn ha hc r)
    (reachable_of_sdp_ne_top (reachable_cut Z hn _ (isVert_futureOrigin Z n)))
    (reachable_of_sdp_ne_top (reachable_cut Z hn _ ha)) hbc
  exact h

/-- `X` is a Busemann function as soon as each `X k` is read at some critical stage containing `x_k`. -/
theorem isBusemann_of_stage (Z : ℕ → Step) {X : ℤ → ℤ}
    (H : ∀ (k : ℤ) (a : FutureVertex Z), xVertex Z k = some a → ∃ T,
      IsCriticalAt (prefixList Z T) ∧ IsVert (prefixList Z T) a.val ∧
      X k = ((DirectedDistances.sdp a (uVert Z T)).toNat : ℤ) -
        ((DirectedDistances.sdp (futureOrigin Z) (uVert Z T)).toNat : ℤ)) :
    IsBusemann Z X := by
  have h0 : xVertex Z 0 = some (futureOrigin Z) := xVertex_zero Z
  refine ⟨?_, ?_⟩
  · obtain ⟨T, -, -, h⟩ := H 0 _ h0
    rw [h]; ring
  · intro k k' a b ha hb w hw hreach
    obtain ⟨T1, hc1, hV1, hX1⟩ := H k a ha
    obtain ⟨T2, hc2, hV2, hX2⟩ := H k' b hb
    have hinj : Function.Injective fun j => (w j).val := fun i j h =>
      hw (FutureVertex.ext_val h)
    obtain ⟨J1, hJ1⟩ := exists_inj_ge _ hinj
      (MullinTriangulation.ofWalk (prefixList Z T1)).vred.length
    obtain ⟨J2, hJ2⟩ := exists_inj_ge _ hinj
      (MullinTriangulation.ofWalk (prefixList Z T2)).vred.length
    refine ⟨max J1 J2, fun j hj => ?_⟩
    have hn1 : ¬ IsVert (prefixList Z T1) (w j).val := fun h => by
      have := (IsVertT.lt (ofWalk_wf _) h); have := hJ1 j (le_trans (le_max_left _ _) hj)
      omega
    have hn2 : ¬ IsVert (prefixList Z T2) (w j).val := fun h => by
      have := (IsVertT.lt (ofWalk_wf _) h); have := hJ2 j (le_trans (le_max_right _ _) hj)
      omega
    have e1 := sdp_diff_at_cut Z hc1 hV1 hn1 (reachable_of_sdp_ne_top (hreach j).1)
    have e2 := sdp_diff_at_cut Z hc2 hV2 hn2 (reachable_of_sdp_ne_top (hreach j).2)
    rw [← hX1] at e1
    rw [← hX2] at e2
    linarith

/-- The Busemann function of Theorem 1.5, with `X(k) = d(x_k,u_T) - d(x_0,u_T)` computed with the
infinite directed distance at the stage `T = T_{m₁(k)}`. -/
noncomputable def busemannInf (Z : ℕ → Step) (k : ℤ) : ℤ :=
  match xVertex Z k with
  | none => 0
  | some a =>
    ((DirectedDistances.sdp a (uVert Z (srmTime (m1 Z k) Z).toNat)).toNat : ℤ) -
      ((DirectedDistances.sdp (futureOrigin Z) (uVert Z (srmTime (m1 Z k) Z).toNat)).toNat : ℤ)

/-- The index `T_{m₁(k)}` is a critical stage containing `x_k`. -/
theorem exists_stage_m1 (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    {k : ℤ} {a : FutureVertex Z} (ha : xVertex Z k = some a) :
    IsCriticalAt (prefixList Z (srmTime (m1 Z k) Z).toNat) ∧
      IsVert (prefixList Z (srmTime (m1 Z k) Z).toNat) a.val := by
  obtain ⟨hne, a', ha', hv⟩ := good_m1 (exists_good_of_infinite hS (by rw [ha]; rfl))
  rw [ha] at ha'
  cases ha'
  refine ⟨?_, hv⟩
  have hm := srmTime_mem (ENat.natCast_toNat hne).symm
  rcases hm with h0 | hT
  · rw [h0]; exact isCriticalAt_prefixList_zero Z
  · exact (isCriticalAt_iff Z hT.1).2 hT

theorem isBusemann_busemannInf (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite) :
    IsBusemann Z (busemannInf Z) := by
  refine isBusemann_of_stage Z fun k a ha => ?_
  obtain ⟨hc, hv⟩ := exists_stage_m1 Z hS ha
  exact ⟨_, hc, hv, by simp [busemannInf, ha]⟩

theorem exists_isBusemann (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (_hx : ∀ k, (xVertex Z k).isSome) : ∃ X, IsBusemann Z X :=
  ⟨busemannInf Z, isBusemann_busemannInf Z hS⟩

/-- Uniqueness of the Busemann function (Theorem 1.5). -/
theorem isBusemann_unique (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (hx : ∀ k, (xVertex Z k).isSome) {X X' : ℤ → ℤ} (h : IsBusemann Z X)
    (h' : IsBusemann Z X') : X = X' := by
  funext k
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hx k)
  have h0 : xVertex Z 0 = some (futureOrigin Z) := xVertex_zero Z
  obtain ⟨K, w, hw, -, hreach⟩ := exists_admissible Z hS hx (futureOrigin Z) b
  obtain ⟨J, hJ⟩ := h.2 0 k _ b h0 hb w hw hreach
  obtain ⟨J', hJ'⟩ := h'.2 0 k _ b h0 hb w hw hreach
  have e1 := hJ (max J J') (le_max_left _ _)
  have e2 := hJ' (max J J') (le_max_right _ _)
  rw [h.1] at e1
  rw [h'.1] at e2
  linarith

/-! ### Stage distance versus infinite distance (conditional on orientation stability) -/

theorem length_mapPath_stage (Z : ℕ → Step) (n : ℕ) {a b : MullinVertex (prefixList Z n)}
    (p : Quiver.Path a b) : ((stageFunctor Z n).mapPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((stageFunctor Z n).mapPath p).length + 1 = p.length + 1
    rw [ih]

/-- The unconditional half of the stage distance identity: the finite stage quiver embeds in the
infinite one, so infinite distances are at most stage distances. -/
theorem sdp_stageEmb_le (Z : ℕ → Step) (n : ℕ) (a b : MullinVertex (prefixList Z n)) :
    DirectedDistances.sdp (stageEmb Z n a) (stageEmb Z n b) ≤ DirectedDistances.sdp a b := by
  refine le_iInf fun p => ?_
  calc DirectedDistances.sdp (stageEmb Z n a) (stageEmb Z n b)
      ≤ (((stageFunctor Z n).mapPath p).length : ℕ∞) := DirectedDistances.sdp_le_length _
    _ = (p.length : ℕ∞) := by rw [length_mapPath_stage]

theorem mullinVertex_ext {xs : List Step} {v w : MullinVertex xs} (h : v.val = w.val) : v = w := by
  cases v; cases w; simp only at h; subst h; rfl

/-- Lifting of an infinite path starting in `m_{0,n}` to a stage path, under the two
orientation-stability hypotheses `hmono` (`arr_prefix_mono`) and `hrestr` (arrows of later stages
between old vertices are arrows of stage `n`). -/
theorem stage_path_lift (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    (hmono : ∀ {m n : ℕ}, m ≤ n → ∀ {a b : ℕ},
      Arr (prefixList Z m) a b → Arr (prefixList Z n) a b)
    (hrestr : ∀ {N a b : ℕ}, n ≤ N → Arr (prefixList Z N) a b → IsVert (prefixList Z n) a →
      IsVert (prefixList Z n) b → a ≠ b → Arr (prefixList Z n) a b)
    (a : FutureVertex Z) (ha : IsVert (prefixList Z n) a.val) {c : FutureVertex Z}
    (p : Quiver.Path a c) :
    (∀ v : MullinVertex (prefixList Z n), v.val = c.val →
      ∃ q : Quiver.Path (⟨a.val, ha⟩ : MullinVertex (prefixList Z n)) v, q.length ≤ p.length) ∧
    (¬ IsVert (prefixList Z n) c.val →
      ∃ q : Quiver.Path (⟨a.val, ha⟩ : MullinVertex (prefixList Z n))
        (⟨(MullinTriangulation.ofWalk (prefixList Z n)).u, isVert_u _⟩ : MullinVertex (prefixList Z n)),
        q.length < p.length) := by
  induction p with
  | nil =>
    refine ⟨fun v hv => ?_, fun h => absurd ha h⟩
    have : v = ⟨a.val, ha⟩ := mullinVertex_ext hv
    subst this
    exact ⟨Quiver.Path.nil, le_refl _⟩
  | @cons b c' q f ih =>
    obtain ⟨ih1, ih2⟩ := ih
    by_cases hb : IsVert (prefixList Z n) b.val
    · by_cases hc : IsVert (prefixList Z n) c'.val
      · refine ⟨fun v hv => ?_, fun h => absurd hc h⟩
        by_cases hbc : b.val = c'.val
        · obtain ⟨q', hq'⟩ := ih1 v (hv.trans hbc.symm)
          exact ⟨q', by simp only [Quiver.Path.length_cons]; omega⟩
        · obtain ⟨q', hq'⟩ := ih1 ⟨b.val, hb⟩ rfl
          obtain ⟨N, hN⟩ := (nonempty_hom_iff Z b c').1 ⟨f⟩
          have hA : Arr (prefixList Z n) b.val c'.val := by
            by_cases hnN : n ≤ N
            · exact hrestr hnN hN hb hc hbc
            · exact hmono (by omega) hN
          obtain ⟨x, hx, h1, h2⟩ := hA
          refine ⟨q'.cons (⟨x, hx, h1, h2.trans hv.symm⟩ : (⟨b.val, hb⟩ : MullinVertex _) ⟶ v), ?_⟩
          simp only [Quiver.Path.length_cons]; omega
      · refine ⟨fun v hv => absurd (hv ▸ v.property) hc, fun _ => ?_⟩
        have hbu := arrow_leave Z hn hb hc f
        obtain ⟨q', hq'⟩ := ih1 ⟨(MullinTriangulation.ofWalk (prefixList Z n)).u, isVert_u _⟩ hbu.symm
        exact ⟨q', by simp only [Quiver.Path.length_cons]; omega⟩
    · by_cases hc : IsVert (prefixList Z n) c'.val
      · have hcu := arrow_enter Z hn hb hc f
        obtain ⟨q', hq'⟩ := ih2 hb
        refine ⟨fun v hv => ?_, fun h => absurd hc h⟩
        have : v = ⟨(MullinTriangulation.ofWalk (prefixList Z n)).u, isVert_u _⟩ :=
          mullinVertex_ext (hv.trans hcu)
        subst this
        exact ⟨q', by simp only [Quiver.Path.length_cons]; omega⟩
      · refine ⟨fun v hv => absurd (hv ▸ v.property) hc, fun _ => ?_⟩
        obtain ⟨q', hq'⟩ := ih2 hb
        exact ⟨q', by simp only [Quiver.Path.length_cons]; omega⟩

/-- Stage distance equals infinite distance at a critical stage, conditional on orientation
stability (`hmono` is the statement of `arr_prefix_mono`; `hrestr` says arrows of later stages
between distinct vertices of `m_{0,n}` are arrows of `E_{0,n}`).  The inequality `≤` holds
unconditionally (`sdp_map_le`). -/
theorem sdp_stage_eq_of_mono (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    (hmono : ∀ {m n : ℕ}, m ≤ n → ∀ {a b : ℕ},
      Arr (prefixList Z m) a b → Arr (prefixList Z n) a b)
    (hrestr : ∀ {N a b : ℕ}, n ≤ N → Arr (prefixList Z N) a b → IsVert (prefixList Z n) a →
      IsVert (prefixList Z n) b → a ≠ b → Arr (prefixList Z n) a b)
    (a b : MullinVertex (prefixList Z n)) :
    DirectedDistances.sdp (stageEmb Z n a) (stageEmb Z n b) = DirectedDistances.sdp a b := by
  refine le_antisymm (sdp_stageEmb_le Z n a b) ?_
  refine le_iInf fun p => ?_
  obtain ⟨q, hq⟩ := (stage_path_lift Z hn hmono hrestr (stageEmb Z n a) a.property p).1 b rfl
  exact (DirectedDistances.sdp_le_length q).trans (by exact_mod_cast hq)


theorem dist_eq_sdp (xs : List Step) {a b : ℕ} (ha : IsVert xs a) (hb : IsVert xs b)
    (h : DirectedDistances.sdp (⟨a, ha⟩ : MullinVertex xs) ⟨b, hb⟩ ≠ ⊤) :
    MullinVertex.dist xs a b = some (DirectedDistances.sdp (⟨a, ha⟩ : MullinVertex xs) ⟨b, hb⟩).toNat := by
  have ha' : a = 0 ∨ (MullinTriangulation.ofWalk xs).vred[a]? = some true := ha
  have hb' : b = 0 ∨ (MullinTriangulation.ofWalk xs).vred[b]? = some true := hb
  unfold MullinVertex.dist
  simp only [ha', hb', h, dite_true, ite_false]

/-- `busemannFn` is a Busemann function (conditional on orientation stability). -/
theorem isBusemann_busemannFn_of_mono (Z : ℕ → Step)
    (hS : (simultaneousRunningMinTimes Z).Infinite) (_hx : ∀ k, (xVertex Z k).isSome)
    (hmono : ∀ {m n : ℕ}, m ≤ n → ∀ {a b : ℕ},
      Arr (prefixList Z m) a b → Arr (prefixList Z n) a b)
    (hrestr : ∀ {n N a b : ℕ}, IsCriticalAt (prefixList Z n) → n ≤ N →
      Arr (prefixList Z N) a b → IsVert (prefixList Z n) a →
      IsVert (prefixList Z n) b → a ≠ b → Arr (prefixList Z n) a b) :
    IsBusemann Z (busemannFn Z) := by
  refine isBusemann_of_stage Z fun k a ha => ?_
  obtain ⟨hc, hv⟩ := exists_stage_m1 Z hS ha
  refine ⟨_, hc, hv, ?_⟩
  set T := (srmTime (m1 Z k) Z).toNat with hT
  have hr : ∀ a b : MullinVertex (prefixList Z T),
      DirectedDistances.sdp (stageEmb Z T a) (stageEmb Z T b) = DirectedDistances.sdp a b :=
    sdp_stage_eq_of_mono Z hc hmono (fun h1 h2 h3 h4 h5 => hrestr hc h1 h2 h3 h4 h5)
  have hfin : ∀ (d : FutureVertex Z) (hd : IsVert (prefixList Z T) d.val),
      DirectedDistances.sdp (⟨d.val, hd⟩ : MullinVertex (prefixList Z T))
        ⟨(MullinTriangulation.ofWalk (prefixList Z T)).u, isVert_u _⟩ ≠ ⊤ := by
    intro d hd
    have h1 := reachable_cut Z hc d hd
    have h2 := hr ⟨d.val, hd⟩ ⟨(MullinTriangulation.ofWalk (prefixList Z T)).u, isVert_u _⟩
    have h3 : stageEmb Z T ⟨(MullinTriangulation.ofWalk (prefixList Z T)).u, isVert_u _⟩ = uVert Z T :=
      FutureVertex.ext_val (by rw [uVert_val]; rfl)
    rw [← h2, h3]
    exact h1
  have e1 := hfin a hv
  have e0 := hfin (futureOrigin Z) (isVert_futureOrigin Z T)
  rw [busemannFn_eq_stage ha, stageValue]
  rw [dist_eq_sdp _ hv (isVert_u _) e1,
    dist_eq_sdp _ (show IsVert (prefixList Z T) 0 from Or.inl rfl) (isVert_u _) e0]
  simp only [Option.getD_some]
  have h3 : stageEmb Z T ⟨(MullinTriangulation.ofWalk (prefixList Z T)).u, isVert_u _⟩ = uVert Z T :=
    FutureVertex.ext_val (by rw [uVert_val]; rfl)
  have ha' := hr ⟨a.val, hv⟩ ⟨(MullinTriangulation.ofWalk (prefixList Z T)).u, isVert_u _⟩
  have h0' := hr ⟨(futureOrigin Z).val, isVert_futureOrigin Z T⟩
    ⟨(MullinTriangulation.ofWalk (prefixList Z T)).u, isVert_u _⟩
  rw [h3] at ha' h0'
  have hA : stageEmb Z T ⟨a.val, hv⟩ = a := FutureVertex.ext_val rfl
  have hO : stageEmb Z T ⟨(futureOrigin Z).val, isVert_futureOrigin Z T⟩ = futureOrigin Z :=
    FutureVertex.ext_val rfl
  rw [hA] at ha'
  rw [hO] at h0'
  exact congrArg₂ (fun x y : ℕ∞ => (x.toNat : ℤ) - (y.toNat : ℤ)) ha'.symm h0'.symm

end DirectedUST.Internal
