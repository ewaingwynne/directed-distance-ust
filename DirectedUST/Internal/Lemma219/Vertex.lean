module

public import DirectedUST.Infrastructure.Mullin.Procedure.PopWF
public import DirectedUST.Infrastructure.Mullin.Procedure.RotLaws
public import DirectedUST.Infrastructure.Mullin.Procedure.Lookup
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_step
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryBasic
public import DirectedUST.Infrastructure.Mullin.Procedure.Size
public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingPath
public import DirectedUST.Infrastructure.Mullin.Geodesic.Classes
public import DirectedUST.Internal.Lemma219.Dist

/-!
# The vertex correspondence of the frozen Mullin map (Lemma 2.19 packet LG7)

Two darts `x, y` of `M̄(ofWalk xs)` (`xs ≠ []`) lie in one `σ̂`-orbit (`SameVtx`) iff they have the
same `tailM` (`sameVtx_iff_tailM`).  The easy half is that `σ̂` preserves `tailM`
(`tailM_sig`, from `WF.nextFrom_cases`).  The other half is a counting argument: the `σ̂`-orbits
are `|T|/2 + 1` (Mullin law of `IsMullin`), the red vertices of the triangulation are one more
than its red/yellow edges (`CntInv`, invariant of the Mullin procedure), every red vertex is the
`tailM` of a dart (`red_vertex_is_tailM`), so the surjection orbits → red vertices is a bijection
(`reach_of_tailM_eq`).

With it `isGeo12_iff_dist` of `Dist.lean` becomes unconditional (`isGeo12_iff_dist'`).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

/-! ### Counting vertices and edges of the triangulation of a walk -/

section Count

/-- the number of indices of a list whose entry satisfies `p` -/
def countIdx {α : Type} [Inhabited α] (l : List α) (p : α → Prop) [DecidablePred p] : ℕ :=
  ((Finset.range l.length).filter fun k => p l[k]!).card

theorem cnt_append_single {α : Type} [Inhabited α] (l : List α) (a : α) (p : α → Prop)
    [DecidablePred p] : countIdx (l ++ [a]) p = countIdx l p + if p a then 1 else 0 := by
  unfold countIdx
  rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
  have hc : (Finset.filter (fun k => p (l ++ [a])[k]!) (Finset.range l.length)) =
      Finset.filter (fun k => p l[k]!) (Finset.range l.length) := by
    apply Finset.filter_congr
    intro k hk
    rw [wf_getElem!_append_left l [a] (Finset.mem_range.1 hk)]
  rw [hc]
  by_cases hp : p a
  · simp [hp]
  · simp [hp]

/-- a red or yellow edge -/
def IsRYe (e : TEdge) : Prop := e.col = .red ∨ e.col = .yellow

instance : DecidablePred IsRYe := fun e => by unfold IsRYe; infer_instance

/-- the counting invariant: red vertices are one more than red/yellow edges, and every red vertex
other than `0` is the head of a red/yellow edge -/
def CntInv (s : MullinTriangulation) : Prop :=
  countIdx s.vred (fun b => b = true) = countIdx s.edges IsRYe + 1 ∧
    ∀ v < s.vred.length, s.vred[v]! = true → v = 0 ∨
      ∃ k < s.edges.length, (s.edges[k]!).head = v ∧ IsRYe (s.edges[k]!)

theorem cntInv_init : CntInv MullinTriangulation.init := by
  refine ⟨by decide, ?_⟩
  intro v hv hr
  left
  simp [MullinTriangulation.init] at hv
  interval_cases v <;> simp_all [MullinTriangulation.init]


theorem cnt_append_pair {α : Type} [Inhabited α] (l : List α) (a b : α) (p : α → Prop)
    [DecidablePred p] : countIdx (l ++ [a, b]) p =
      countIdx l p + (if p a then 1 else 0) + if p b then 1 else 0 := by
  have : l ++ [a, b] = (l ++ [a]) ++ [b] := by simp
  rw [this, cnt_append_single, cnt_append_single]

theorem get_append_pair_fst {α : Type} [Inhabited α] (l : List α) (a b : α) :
    (l ++ [a, b])[l.length]! = a := by simp

theorem cntInv_pushL {s : MullinTriangulation} (h : CntInv s) (j : ℕ) {c : EdgeColor}
    (hc : c = .red ∨ c = .yellow) : CntInv (s.pushL j c) := by
  obtain ⟨h1, h2⟩ := h
  have hI : IsRYe ⟨c, s.dtail s.act, s.vred.length, j⟩ := hc
  have hg : ¬ IsRYe ⟨.green, s.vred.length, s.dhead s.act, j⟩ := by
    simp [IsRYe]
  refine ⟨?_, ?_⟩
  · unfold MullinTriangulation.pushL
    simp only
    rw [cnt_append_single, cnt_append_pair]
    simp [hI, hg, h1]
  · intro v hv hr
    unfold MullinTriangulation.pushL at hv hr ⊢
    simp only [List.length_append, List.length_singleton] at hv ⊢
    by_cases hvn : v < s.vred.length
    · rw [wf_getElem!_append_left _ _ hvn] at hr
      rcases h2 v hvn hr with h0 | ⟨k, hk, hh, hr'⟩
      · exact Or.inl h0
      · refine Or.inr ⟨k, by omega, ?_, ?_⟩
        · rw [wf_getElem!_append_left _ _ hk]; exact hh
        · rw [wf_getElem!_append_left _ _ hk]; exact hr'
    · right
      have hv' : v = s.vred.length := by omega
      subst hv'
      exact ⟨s.edges.length, by simp, by simp, by simpa using hI⟩

theorem cntInv_pushR {s : MullinTriangulation} (h : CntInv s) (j : ℕ) {c : EdgeColor}
    (hc : c = .blue ∨ c = .purple) : CntInv (s.pushR j c) := by
  obtain ⟨h1, h2⟩ := h
  have hI : ¬ IsRYe ⟨c, s.vred.length, s.dhead s.act, j⟩ := by
    rcases hc with rfl | rfl <;> simp [IsRYe]
  have hg : ¬ IsRYe ⟨.green, s.dtail s.act, s.vred.length, j⟩ := by
    simp [IsRYe]
  refine ⟨?_, ?_⟩
  · unfold MullinTriangulation.pushR
    simp only
    rw [cnt_append_single, cnt_append_pair]
    simp [hI, hg, h1]
  · intro v hv hr
    unfold MullinTriangulation.pushR at hv hr ⊢
    simp only [List.length_append, List.length_singleton] at hv ⊢
    by_cases hvn : v < s.vred.length
    · rw [wf_getElem!_append_left _ _ hvn] at hr
      rcases h2 v hvn hr with h0 | ⟨k, hk, hh, hr'⟩
      · exact Or.inl h0
      · refine Or.inr ⟨k, by omega, ?_, ?_⟩
        · rw [wf_getElem!_append_left _ _ hk]; exact hh
        · rw [wf_getElem!_append_left _ _ hk]; exact hr'
    · exfalso
      have hv' : v = s.vred.length := by omega
      subst hv'
      simp at hr

theorem cntInv_popL {s : MullinTriangulation} (h : CntInv s) (j p : ℕ) (rest : List ℕ) :
    CntInv (s.popL j p rest) := by
  obtain ⟨h1, h2⟩ := h
  have hg : ¬ IsRYe ⟨.green, s.dtail p, s.dhead s.act, j⟩ := by simp [IsRYe]
  refine ⟨?_, ?_⟩
  · unfold MullinTriangulation.popL
    simp only
    rw [cnt_append_single]
    simp [hg, h1]
  · intro v hv hr
    unfold MullinTriangulation.popL at hv hr ⊢
    simp only at hv hr ⊢
    rcases h2 v hv hr with h0 | ⟨k, hk, hh, hr'⟩
    · exact Or.inl h0
    · refine Or.inr ⟨k, by simp; omega, ?_, ?_⟩
      · rw [wf_getElem!_append_left _ _ hk]; exact hh
      · rw [wf_getElem!_append_left _ _ hk]; exact hr'

theorem cntInv_popR {s : MullinTriangulation} (h : CntInv s) (j q : ℕ) (rest : List ℕ) :
    CntInv (s.popR j q rest) := by
  obtain ⟨h1, h2⟩ := h
  have hg : ¬ IsRYe ⟨.green, s.dtail s.act, s.dhead q, j⟩ := by simp [IsRYe]
  refine ⟨?_, ?_⟩
  · unfold MullinTriangulation.popR
    simp only
    rw [cnt_append_single]
    simp [hg, h1]
  · intro v hv hr
    unfold MullinTriangulation.popR at hv hr ⊢
    simp only at hv hr ⊢
    rcases h2 v hv hr with h0 | ⟨k, hk, hh, hr'⟩
    · exact Or.inl h0
    · refine Or.inr ⟨k, by simp; omega, ?_, ?_⟩
      · rw [wf_getElem!_append_left _ _ hk]; exact hh
      · rw [wf_getElem!_append_left _ _ hk]; exact hr'

theorem cntInv_step {s : MullinTriangulation} (h : CntInv s) (j : ℕ) (x : Step) :
    CntInv (s.step j x) := by
  cases x with
  | e1 => exact cntInv_pushL h j (Or.inl rfl)
  | e2 => exact cntInv_pushR h j (Or.inl rfl)
  | n1 =>
    simp only [MullinTriangulation.step]
    split
    · split
      · exact cntInv_popL h _ _ _
      · exact cntInv_pushL h j (Or.inr rfl)
    · exact cntInv_pushL h j (Or.inr rfl)
  | n2 =>
    simp only [MullinTriangulation.step]
    split
    · split
      · exact cntInv_popR h _ _ _
      · exact cntInv_pushR h j (Or.inr rfl)
    · exact cntInv_pushR h j (Or.inr rfl)

theorem cntInv_ofWalk (xs : List Step) : CntInv (MullinTriangulation.ofWalk xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact cntInv_init
  | append_singleton xs x ih =>
    rw [ofWalk_append_singleton]
    exact cntInv_step ih _ x

end Count


/-! ### The vertex of a dart is constant along the rotation -/

section Rot

variable {t : MullinTriangulation}

theorem tailM_eq_dtail_srcOf (hs : WF t) {d : MDart} (hd : d ∈ t.mdarts) :
    t.tailM d = t.dtail (srcOf t d) := by
  rcases mem_mdarts_cases hd with ⟨d0, rfl, -, -⟩ | ⟨t0, ht, rfl, hb⟩
  · rfl
  · obtain ⟨-, -, h3⟩ := hs.tri_birth_mem ht
    have hspec := hs.blue_tri_spec ht hb
    have heq : srcOf t (Sum.inr t0.birth) = t.outD t0 := by simp [srcOf, h3]
    rw [heq, hspec.2.2.1]
    show t.redV (t.tri t0.birth) = t.redV t0
    rw [h3]

theorem tailM_sig (hs : WF t) (hE : 2 ≤ t.edges.length) {d : MDart} (hd : d ∈ t.mdarts) :
    t.tailM (t.sig d) = t.tailM d := by
  rw [tailM_eq_dtail_srcOf hs hd, sig_eq_nextFrom_src]
  obtain ⟨hlt, hred⟩ := hs.srcOf_spec hd
  rcases hs.nextFrom_cases hE hlt hred with ⟨d', h, -, -, ht⟩ | ⟨t0, ht0, h, -, hr⟩
  · rw [h]; exact ht
  · rw [h]
    obtain ⟨-, -, h3⟩ := hs.tri_birth_mem ht0
    show t.redV (t.tri t0.birth) = _
    rw [h3]; exact hr

theorem tailM_iterate_sig (hs : WF t) (hE : 2 ≤ t.edges.length) {d : MDart} (hd : d ∈ t.mdarts)
    (k : ℕ) : t.tailM (t.sig^[k] d) = t.tailM d ∧ t.sig^[k] d ∈ t.mdarts := by
  induction k with
  | zero => exact ⟨rfl, hd⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(tailM_sig hs hE ih.2).trans ih.1, hs.sig_mem hE ih.2⟩

end Rot


/-! ### The number of tree darts -/

section TreeCount

variable {t : MullinTriangulation}

theorem length_filter_range_div (q : ℕ → Prop) [DecidablePred q] (E : ℕ) :
    ((List.range (2 * E)).filter fun d => decide (q (d / 2))).length =
      2 * ((Finset.range E).filter q).card := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [show 2 * (E + 1) = 2 * E + 1 + 1 by ring, List.range_succ, List.range_succ,
      ]
    simp only [List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    have h1 : (2 * E) / 2 = E := by omega
    have h2 : (2 * E + 1) / 2 = E := by omega
    by_cases hq : q E
    · simp [hq, h1, h2, Finset.card_insert_of_notMem]
      omega
    · simp [hq, h1, h2]

theorem isRY_iff (t : MullinTriangulation) (d : ℕ) :
    t.isRY d = true ↔ IsRYe (t.edges[d / 2]!) := by
  unfold MullinTriangulation.isRY IsRYe
  have : t.dcol d = (t.edges[d / 2]!).col := by
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · rw [dcol_even]; congr 2; omega
    · rw [dcol_odd]; congr 2; omega
  rw [this]
  simp

theorem tree_count (t : MullinTriangulation) :
    (t.mdarts.filter fun d => t.inT d).length = 2 * countIdx t.edges IsRYe := by
  unfold MullinTriangulation.mdarts countIdx
  rw [List.filter_append, List.length_append]
  have h2 : (List.filter (fun d => t.inT d)
      (List.map (fun t' => (Sum.inr t'.birth : MDart)) (t.tris.filter fun t' => t.isBlueTri t'))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨t', -, rfl⟩ := List.mem_map.1 ha
    simp [MullinTriangulation.inT]
  rw [h2]
  have h1 : (List.filter (fun d => t.inT d)
      (List.map Sum.inl (List.filter (fun d => t.isRY d) (List.range (2 * t.edges.length))))).length =
      (List.filter (fun d => t.isRY d) (List.range (2 * t.edges.length))).length := by
    rw [List.filter_map, List.length_map, List.filter_filter]
    simp [MullinTriangulation.inT]
  rw [h1, List.length_nil, Nat.add_zero, ← length_filter_range_div (fun k => IsRYe (t.edges[k]!))]
  congr 1

end TreeCount


/-! ### The vertex correspondence -/

section Corr

/-- the generic counting form of the vertex correspondence: darts with equal `tailM` are in one
`σ̂`-orbit, provided the red vertices are one more than the red/yellow edges and each is a `tailM` -/
theorem reach_of_tailM_eq (s : MullinTriangulation) (hs : WF s) (hE : 2 ≤ s.edges.length)
    (hM : s.toData.IsMullin) (hcnt : countIdx s.vred (fun b => b = true) = countIdx s.edges IsRYe + 1)
    (hred : ∀ v < s.vred.length, s.vred[v]! = true → ∃ d ∈ s.mdarts, s.tailM d = v)
    {x y : MDart} (hx : x ∈ s.mdarts) (hy : y ∈ s.mdarts) (e : s.tailM x = s.tailM y) :
    ∃ k, s.sig^[k] x = y := by
  have hf : PermOn s.toData s.toData.sig := hM.permOn_sig
  have hnd : s.toData.dom.Nodup := hM.nodup
  have hx' : x ∈ s.toData.dom := hx
  have hy' : y ∈ s.toData.dom := hy
  have hfwd : ∀ {a b : MDart}, a ∈ s.mdarts → (∃ k, s.toData.sig^[k] a = b) →
      s.tailM a = s.tailM b := by
    rintro a b ha ⟨k, rfl⟩
    exact (tailM_iterate_sig hs hE ha k).1.symm
  let r : {d // d ∈ s.toData.dom} → {d // d ∈ s.toData.dom} → Prop :=
    fun a b => ∃ k, s.toData.sig^[k] a.1 = b.1
  have hr : Equivalence r :=
    ⟨fun a => ⟨0, rfl⟩, fun {a b} h => PermOn.reach_symm hf a.2 h,
      fun {a b c} h1 h2 => reach_trans h1 h2⟩
  have hQ : Nat.card (Quot r) = s.toData.orbCount s.toData.sig := (orbCount_eq_card hnd hf).symm
  let g : Quot r → ℕ := Quot.lift (fun a => s.tailM a.1) (fun a b hab => hfwd a.2 hab)
  let V : Finset ℕ := (Finset.range s.vred.length).filter fun v => s.vred[v]! = true
  have hVcard : V.card = countIdx s.vred (fun b => b = true) := rfl
  have hcard : Nat.card (Quot r) = V.card := by
    rw [hQ, ← hM.card_tree, hVcard, hcnt]
    have h1 := tree_count s
    change (s.mdarts.filter fun d => s.inT d).length / 2 + 1 = _
    rw [h1]
    omega
  have hsub : (V : Set ℕ) ⊆ Set.range g := by
    intro v hv
    simp only [V, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv
    obtain ⟨d, hd, hdv⟩ := hred v hv.1 hv.2
    exact ⟨Quot.mk _ ⟨d, hd⟩, hdv⟩
  have hle : Nat.card (Quot r) ≤ Nat.card (Set.range g) := by
    rw [hcard]
    have := Nat.card_mono (Set.finite_range g) hsub
    simpa using this
  have hbij := (Set.rangeFactorization_surjective (f := g)).bijective_of_nat_card_le hle
  have hinj : Function.Injective g := fun a b h => hbij.1 (Subtype.ext h)
  have hq : Quot.mk r ⟨x, hx'⟩ = Quot.mk r ⟨y, hy'⟩ := hinj e
  have := (Equivalence.eqvGen_iff hr).1 (Quot.eqvGen_exact hq)
  exact this

/-- every red vertex is the tail of a dart of `M̄` -/
theorem red_vertex_is_tailM {xs : List Step} (hxs : xs ≠ []) {v : ℕ}
    (hv : v < (MullinTriangulation.ofWalk xs).vred.length)
    (hr : (MullinTriangulation.ofWalk xs).vred[v]! = true) :
    ∃ d ∈ (MullinTriangulation.ofWalk xs).mdarts, (MullinTriangulation.ofWalk xs).tailM d = v := by
  rcases (cntInv_ofWalk xs).2 v hv hr with rfl | ⟨k, hk, hh, hry⟩
  · exact ⟨(MullinTriangulation.ofWalk xs).toData.c1, (ofWalk_isMullin xs hxs).c1_mem,
      tailM_c1_ofWalk hxs⟩
  · have hlt : 2 * k + 1 < 2 * (MullinTriangulation.ofWalk xs).edges.length := by omega
    have hry' : (MullinTriangulation.ofWalk xs).isRY (2 * k + 1) = true := by
      rw [isRY_iff]
      have : (2 * k + 1) / 2 = k := by omega
      rw [this]; exact hry
    refine ⟨Sum.inl (2 * k + 1), inl_mem_mdarts hlt hry', ?_⟩
    show (MullinTriangulation.ofWalk xs).dtail (2 * k + 1) = v
    rw [dtail_odd]; exact hh

/-- **Vertex correspondence.**  For the frozen Mullin map of a nonempty walk, two darts lie at one
vertex (`σ̂`-orbit) iff they have the same `tailM`. -/
theorem sameVtx_iff_tailM {xs : List Step} (hxs : xs ≠ []) {x y : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk xs).mdarts)
    (hy : y ∈ (MullinTriangulation.ofWalk xs).mdarts) :
    SameVtx (MullinTriangulation.ofWalk xs).toData x y ↔
      (MullinTriangulation.ofWalk xs).tailM x = (MullinTriangulation.ofWalk xs).tailM y := by
  have hs : WF (MullinTriangulation.ofWalk xs) := ofWalk_wf xs
  have hE : 2 ≤ (MullinTriangulation.ofWalk xs).edges.length := ofWalk_two_le_edges hxs
  have hM := ofWalk_isMullin xs hxs
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := mem_iterList.1 h
    rw [← hk]
    exact (tailM_iterate_sig hs hE hx k).1.symm
  · intro e
    obtain ⟨k, hk⟩ := reach_of_tailM_eq _ hs hE hM (cntInv_ofWalk xs).1
      (fun v hv hr => red_vertex_is_tailM hxs hv hr) hx hy e
    rw [← hk]
    exact iterate_mem_orbit hM.nodup hM.permOn_sig hx k

end Corr


/-- `IsGeo12` of the frozen Mullin map of a nonempty walk is exactly a shortest walk of oriented
darts: the unconditional form of `isGeo12_iff_dist` (the vertex correspondence is proved). -/
theorem isGeo12_iff_dist' {xs : List Step} (hxs : xs ≠ []) {Q : List MDart} :
    IsGeo12 (MullinTriangulation.ofWalk xs).toData Q ↔
      OWalk xs 0 (MullinTriangulation.ofWalk xs).u Q ∧
        MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some Q.length :=
  isGeo12_iff_dist hxs (fun _ hx _ hy => sameVtx_iff_tailM hxs hx hy)

end DirectedUST.Internal
