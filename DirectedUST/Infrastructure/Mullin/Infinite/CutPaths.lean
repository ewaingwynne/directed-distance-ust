module

public import DirectedUST.Infrastructure.Mullin.Infinite.CutVertex
public import DirectedUST.Infrastructure.Mullin.Infinite.CutInv
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryDict
public import DirectedDistances.DirectedPath.Distance
public import DirectedUST.Frozen.Walk.SimultaneousRunningMinTimes

/-!
# Directed paths to the cut vertex (packet INF-A3)

At a critical stage `T` (stack form: `lst` all yellow, `rst` all purple) of the Mullin procedure:

* `reachable_cut`: every vertex of `m_{0,T}` has a directed path to the cut vertex `u_T` in the
  infinite directed map (`stage_reach` is the stage-level statement: by strong induction on the
  vertex id; a red edge has both darts oriented, a yellow edge lies on the left stack, whose
  chain `lchain` is a directed path `x_0 → … → u_T`);
* `arrow_xVertex_neg`: the yellow arc is oriented away from `x_0`, `x_{-i} → x_{-(i+1)}`, with
  increasing vertex ids;
* `xVertex_neg_eq_uVert`: `u_T = x_{-j}` when `L(T) = -j` (the finite content of Lemma 2.20);
* `exists_admissible`: admissible sequences `w_i = x_{-(K+i)}` (footnote 3) exist, are injective,
  and are reachable from any two given vertices, so the quantifier over sequences in `IsBusemann`
  is not vacuous.
-/

@[expose] public section

open DirectedUST

namespace DirectedUST.Mullin

theorem step_split (s : MullinTriangulation) (j : ℕ) (x : Step) :
    (∃ c, (c = EdgeColor.red ∨ c = EdgeColor.yellow) ∧ s.step j x = s.pushL j c) ∨
    (∃ c, (c = EdgeColor.blue ∨ c = EdgeColor.purple) ∧ s.step j x = s.pushR j c) ∨
    (∃ p rest, s.lst = p :: rest ∧ s.dcol p = .red ∧ s.step j x = s.popL j p rest) ∨
    (∃ q rest, s.rst = q :: rest ∧ s.step j x = s.popR j q rest) := by
  cases x
  · left; exact ⟨_, Or.inl rfl, rfl⟩
  · right; left; exact ⟨_, Or.inl rfl, rfl⟩
  · cases hl : s.lst with
    | nil => left; exact ⟨_, Or.inr rfl, by simp [MullinTriangulation.step, hl]⟩
    | cons p rest =>
      by_cases hp : s.dcol p = .red
      · right; right; left; exact ⟨p, rest, rfl, hp, by simp [MullinTriangulation.step, hl, hp]⟩
      · left; exact ⟨_, Or.inr rfl, by simp [MullinTriangulation.step, hl, hp]⟩
  · cases hr : s.rst with
    | nil => right; left; exact ⟨.purple, Or.inr rfl, by simp [MullinTriangulation.step, hr]⟩
    | cons q rest =>
      by_cases hq : s.dcol q = .blue
      · right; right; right; exact ⟨q, rest, rfl, by simp [MullinTriangulation.step, hr, hq]⟩
      · right; left; exact ⟨.purple, Or.inr rfl, by simp [MullinTriangulation.step, hr, hq]⟩

theorem getElem!_edges_ext {T s : MullinTriangulation} {E : List TEdge}
    (h : T.edges = s.edges ++ E) {k : ℕ} (hk : k < s.edges.length) : T.edges[k]! = s.edges[k]! := by
  rw [h]; exact wf_getElem!_append_left _ _ hk

theorem step_edges_ext (s : MullinTriangulation) (j : ℕ) (x : Step) :
    ∃ E, (s.step j x).edges = s.edges ++ E := by
  rcases step_split s j x with ⟨c, hc, he⟩ | ⟨c, hc, he⟩ | ⟨p, rest, hl, hp, he⟩ | ⟨q, rest, hr, he⟩ <;>
    rw [he]
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem ofWalk_induction (P : MullinTriangulation → Prop) (h0 : P MullinTriangulation.init)
    (hstep : ∀ s j x, WF s → P s → P (s.step j x)) (xs : List Step) :
    P (MullinTriangulation.ofWalk xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact h0
  | append_singleton xs x ih =>
    rw [ofWalk_append_singleton]
    exact hstep _ _ _ (ofWalk_wf xs) ih

/-- Every red vertex `v ≠ 0` is the head of a red or yellow edge whose tail is older. -/
def RedParent (s : MullinTriangulation) : Prop :=
  ∀ v < s.vred.length, 0 < v → s.vred[v]! = true →
    ∃ k < s.edges.length, ((s.edges[k]!).col = .red ∨ (s.edges[k]!).col = .yellow) ∧
      (s.edges[k]!).head = v ∧ (s.edges[k]!).tail < v

theorem redParent_step (s : MullinTriangulation) (j : ℕ) (x : Step) (hs : WF s)
    (h : RedParent s) : RedParent (s.step j x) := by
  obtain ⟨E, hE⟩ := step_edges_ext s j x
  have old : ∀ {v}, v < s.vred.length → 0 < v → (s.step j x).vred[v]! = s.vred[v]! → 
      (s.step j x).vred[v]! = true →
      ∃ k < (s.step j x).edges.length,
        (((s.step j x).edges[k]!).col = .red ∨ ((s.step j x).edges[k]!).col = .yellow) ∧
        ((s.step j x).edges[k]!).head = v ∧ ((s.step j x).edges[k]!).tail < v := by
    intro v hv hv0 hveq hvr
    obtain ⟨k, hk, hc', hh, ht⟩ := h v hv hv0 (hveq ▸ hvr)
    refine ⟨k, ?_, ?_⟩
    · rw [hE]; simp; omega
    · rw [getElem!_edges_ext hE hk]; exact ⟨hc', hh, ht⟩
  rcases step_split s j x with ⟨c, hc, he⟩ | ⟨c, hc, he⟩ | ⟨p, rest, hl, hp, he⟩ | ⟨q, rest, hr, he⟩
  · intro v hv hv0 hvr
    by_cases hold : v < s.vred.length
    · refine old hold hv0 ?_ hvr
      rw [he]; exact wf_getElem!_append_left s.vred [true] hold
    · have hv' : v = s.vred.length := by
        have : v < s.vred.length + 1 := by rw [he] at hv; simpa [MullinTriangulation.pushL] using hv
        omega
      subst hv'
      refine ⟨s.edges.length, by rw [he]; simp [MullinTriangulation.pushL], ?_⟩
      have hg : (s.step j x).edges[s.edges.length]! = ⟨c, s.dtail s.act, s.vred.length, j⟩ := by
        rw [he]; simp [MullinTriangulation.pushL]
      rw [hg]
      exact ⟨hc, rfl, hs.dtail_lt hs.act_lt⟩
  · intro v hv hv0 hvr
    have hold : v < s.vred.length := by
      by_contra hn
      have : v = s.vred.length := by
        have : v < s.vred.length + 1 := by rw [he] at hv; simpa [MullinTriangulation.pushR] using hv
        omega
      subst this
      rw [he] at hvr
      simp [MullinTriangulation.pushR] at hvr
    refine old hold hv0 ?_ hvr
    rw [he]; exact wf_getElem!_append_left s.vred [false] hold
  · intro v hv hv0 hvr
    have hv' : v < s.vred.length := by rw [he] at hv; simpa [MullinTriangulation.popL] using hv
    exact old hv' hv0 (by rw [he]; rfl) hvr
  · intro v hv hv0 hvr
    have hv' : v < s.vred.length := by rw [he] at hv; simpa [MullinTriangulation.popR] using hv
    exact old hv' hv0 (by rw [he]; rfl) hvr

theorem ofWalk_redParent (xs : List Step) : RedParent (MullinTriangulation.ofWalk xs) := by
  refine ofWalk_induction RedParent ?_ (fun s j x hs h => redParent_step s j x hs h) xs
  intro v hv hv0 hvr
  have : v = 1 := by
    have : v < 2 := by simpa [MullinTriangulation.init] using hv
    omega
  subst this
  simp [MullinTriangulation.init] at hvr


/-- Every yellow edge has its forward dart on the left stack. -/
def YellowInLst (s : MullinTriangulation) : Prop :=
  ∀ k < s.edges.length, (s.edges[k]!).col = .yellow → 2 * k ∈ s.lst

theorem yellowInLst_step (s : MullinTriangulation) (j : ℕ) (x : Step) (hs : WF s)
    (h : YellowInLst s) : YellowInLst (s.step j x) := by
  obtain ⟨E, hE⟩ := step_edges_ext s j x
  rcases step_split s j x with ⟨c, hc, he⟩ | ⟨c, hc, he⟩ | ⟨p, rest, hl, hp, he⟩ | ⟨q, rest, hr, he⟩
  · intro k hk hy
    have hk' : k < s.edges.length + 2 := by rw [he] at hk; simpa [MullinTriangulation.pushL] using hk
    rw [he]
    by_cases hold : k < s.edges.length
    · have : (s.pushL j c).edges[k]! = s.edges[k]! := getElem!_edges_ext (by rw [← he]; exact hE) hold
      rw [he] at hy
      rw [this] at hy
      exact List.mem_cons_of_mem _ (h k hold hy)
    · by_cases hk0 : k = s.edges.length
      · subst hk0
        simp [MullinTriangulation.pushL]
      · have hk1 : k = s.edges.length + 1 := by omega
        subst hk1
        rw [he] at hy
        simp [MullinTriangulation.pushL] at hy
  · intro k hk hy
    have hk' : k < s.edges.length + 2 := by rw [he] at hk; simpa [MullinTriangulation.pushR] using hk
    rw [he] at hy ⊢
    by_cases hold : k < s.edges.length
    · have : (s.pushR j c).edges[k]! = s.edges[k]! := getElem!_edges_ext rfl hold
      rw [this] at hy
      exact h k hold hy
    · exfalso
      by_cases hk0 : k = s.edges.length
      · subst hk0
        simp [MullinTriangulation.pushR] at hy
        rcases hc with rfl | rfl <;> simp at hy
      · have hk1 : k = s.edges.length + 1 := by omega
        subst hk1
        simp [MullinTriangulation.pushR] at hy
  · intro k hk hy
    have hk' : k < s.edges.length + 1 := by rw [he] at hk; simpa [MullinTriangulation.popL] using hk
    rw [he] at hy ⊢
    by_cases hold : k < s.edges.length
    · have : (s.popL j p rest).edges[k]! = s.edges[k]! := getElem!_edges_ext rfl hold
      rw [this] at hy
      have h2 := h k hold hy
      rw [hl] at h2
      rcases List.mem_cons.1 h2 with h3 | h3
      · exfalso
        have : s.dcol p = .yellow := by rw [← h3, dcol_even]; exact hy
        rw [hp] at this; exact absurd this (by decide)
      · exact h3
    · exfalso
      have hk0 : k = s.edges.length := by omega
      subst hk0
      simp [MullinTriangulation.popL] at hy
  · intro k hk hy
    have hk' : k < s.edges.length + 1 := by rw [he] at hk; simpa [MullinTriangulation.popR] using hk
    rw [he] at hy ⊢
    by_cases hold : k < s.edges.length
    · have : (s.popR j q rest).edges[k]! = s.edges[k]! := getElem!_edges_ext rfl hold
      rw [this] at hy
      exact h k hold hy
    · exfalso
      have hk0 : k = s.edges.length := by omega
      subst hk0
      simp [MullinTriangulation.popR] at hy

theorem ofWalk_yellowInLst (xs : List Step) : YellowInLst (MullinTriangulation.ofWalk xs) := by
  refine ofWalk_induction YellowInLst ?_ (fun s j x hs h => yellowInLst_step s j x hs h) xs
  intro k hk hy
  have : k = 0 := by simpa [MullinTriangulation.init] using hk
  subst this
  simp [MullinTriangulation.init] at hy


/-! ### Oriented darts of red and yellow edges -/

theorem inl_mem_orientation (xs : List Step) {d : ℕ}
    (hd : d < 2 * (MullinTriangulation.ofWalk xs).edges.length)
    (hry : (MullinTriangulation.ofWalk xs).isRY d = true)
    (h : d ∈ (MullinTriangulation.ofWalk xs).lst ∨
      dartRev d ∉ (MullinTriangulation.ofWalk xs).lst) :
    Sum.inl d ∈ orientation xs := by
  unfold orientation MData.orient
  rw [List.mem_filter]
  constructor
  · rw [toData_dom]
    unfold MullinTriangulation.mdarts
    rw [List.mem_append]
    left
    rw [List.mem_map]
    exact ⟨d, List.mem_filter.2 ⟨List.mem_range.2 hd, hry⟩, rfl⟩
  · have htree : (MullinTriangulation.ofWalk xs).toData.tree (Sum.inl d) = true := hry
    simp only [htree, ite_true]
    rw [ofWalk_baSeg]
    have halp : (MullinTriangulation.ofWalk xs).toData.alp (Sum.inl d) = Sum.inl (dartRev d) := rfl
    rw [halp]
    have hc : ∀ y : MDart, ((MullinTriangulation.ofWalk xs).lst.reverse.map
        (Sum.inl : ℕ → MDart)).contains y = true ↔
        ∃ a ∈ (MullinTriangulation.ofWalk xs).lst, Sum.inl a = y := by
      intro y; simp [List.contains_iff_mem]
    rcases h with h | h
    · have : ((MullinTriangulation.ofWalk xs).lst.reverse.map (Sum.inl : ℕ → MDart)).contains
          (Sum.inl d) = true := (hc _).2 ⟨d, h, rfl⟩
      simp [this, h]
    · have : ((MullinTriangulation.ofWalk xs).lst.reverse.map (Sum.inl : ℕ → MDart)).contains
          (Sum.inl (dartRev d)) = false := by
        by_contra hne
        rw [Bool.not_eq_false] at hne
        obtain ⟨a, ha, hae⟩ := (hc _).1 hne
        cases hae
        exact h ha
      simp [this, h]

theorem arr_of_dart (xs : List Step) {d : ℕ}
    (hd : d < 2 * (MullinTriangulation.ofWalk xs).edges.length)
    (hry : (MullinTriangulation.ofWalk xs).isRY d = true)
    (h : d ∈ (MullinTriangulation.ofWalk xs).lst ∨
      dartRev d ∉ (MullinTriangulation.ofWalk xs).lst) :
    Arr xs ((MullinTriangulation.ofWalk xs).dtail d) ((MullinTriangulation.ofWalk xs).dhead d) :=
  ⟨Sum.inl d, inl_mem_orientation xs hd hry h, rfl, rfl⟩


/-! ### Paths to the cut vertex at a critical stage -/

/-- `a → b` is an arrow of the stage quiver between vertices of `m_{0,|xs|}`. -/
def ArrV (xs : List Step) (a b : ℕ) : Prop := Arr xs a b ∧ IsVert xs a ∧ IsVert xs b

theorem isVert_of_red {xs : List Step} {v : ℕ} (hv : v < (MullinTriangulation.ofWalk xs).vred.length)
    (h : (MullinTriangulation.ofWalk xs).vred[v]! = true) : IsVert xs v := by
  refine Or.inr ?_
  rw [getElem!_pos (MullinTriangulation.ofWalk xs).vred v hv] at h
  rw [List.getElem?_eq_getElem hv, h]

theorem isVert_dtail_dhead_of_ry (xs : List Step) {d : ℕ}
    (hd : d < 2 * (MullinTriangulation.ofWalk xs).edges.length)
    (hry : (MullinTriangulation.ofWalk xs).isRY d = true) :
    IsVert xs ((MullinTriangulation.ofWalk xs).dtail d) ∧
      IsVert xs ((MullinTriangulation.ofWalk xs).dhead d) := by
  have hs := ofWalk_wf xs
  obtain ⟨e, he, hcol, hcase⟩ := dart_data (MullinTriangulation.ofWalk xs)
    (d := d) (by omega)
  have hry' : e.col = .red ∨ e.col = .yellow := by
    simp only [MullinTriangulation.isRY, Bool.or_eq_true, beq_iff_eq] at hry
    rw [hcol] at hry; exact hry
  obtain ⟨ht, hh⟩ := hs.edge_ry e he hry'
  obtain ⟨hlt1, hlt2, -⟩ := hs.edge_lt e he
  have v1 := isVert_of_red (xs := xs) hlt1 ht
  have v2 := isVert_of_red (xs := xs) hlt2 hh
  rcases hcase with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · rw [h1, h2]; exact ⟨v1, v2⟩
  · rw [h1, h2]; exact ⟨v2, v1⟩

theorem arrV_of_lst (xs : List Step) {q : ℕ} (hq : q ∈ (MullinTriangulation.ofWalk xs).lst)
    (hry : (MullinTriangulation.ofWalk xs).isRY q = true) :
    ArrV xs ((MullinTriangulation.ofWalk xs).dtail q) ((MullinTriangulation.ofWalk xs).dhead q) := by
  have hs := ofWalk_wf xs
  have hd := hs.lst_lt q hq
  exact ⟨arr_of_dart xs hd hry (Or.inl hq), isVert_dtail_dhead_of_ry xs hd hry⟩

theorem chain_reach (xs : List Step)
    (hry : ∀ d ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).isRY d = true) :
    ∀ (l : List ℕ) (a : ℕ), (∀ q ∈ l, q ∈ (MullinTriangulation.ofWalk xs).lst) →
      List.IsChain (fun a b => (MullinTriangulation.ofWalk xs).dhead b =
        (MullinTriangulation.ofWalk xs).dtail a) (a :: (l ++ [1])) →
      Relation.ReflTransGen (ArrV xs) ((MullinTriangulation.ofWalk xs).dhead 1)
        ((MullinTriangulation.ofWalk xs).dtail a) ∧
      ∀ q ∈ l, Relation.ReflTransGen (ArrV xs) ((MullinTriangulation.ofWalk xs).dtail q)
          ((MullinTriangulation.ofWalk xs).dtail a) ∧
        Relation.ReflTransGen (ArrV xs) ((MullinTriangulation.ofWalk xs).dhead q)
          ((MullinTriangulation.ofWalk xs).dtail a) := by
  intro l
  induction l with
  | nil =>
    intro a _ hch
    simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    refine ⟨?_, by simp⟩
    rw [hch]
  | cons q l ih =>
    intro a hl hch
    simp only [List.cons_append, List.isChain_cons_cons] at hch
    obtain ⟨h1, h2⟩ := hch
    have hq := hl q (by simp)
    obtain ⟨ih1, ih2⟩ := ih q (fun x hx => hl x (by simp [hx])) (by simpa using h2)
    have harr := arrV_of_lst xs hq (hry q hq)
    rw [h1] at harr
    refine ⟨ih1.tail harr, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨Relation.ReflTransGen.single harr, by rw [h1]⟩
    · obtain ⟨a1, a2⟩ := ih2 x hx
      exact ⟨a1.tail harr, a2.tail harr⟩


theorem edge0_get (xs : List Step) :
    (MullinTriangulation.ofWalk xs).edges[0]! = ⟨.green, 0, 1, 0⟩ := by
  have h := (ofWalk_wf xs).edge0
  simp [getElem!_def, h]

theorem dhead_one_eq (xs : List Step) : (MullinTriangulation.ofWalk xs).dhead 1 = 0 := by
  have := dhead_odd (MullinTriangulation.ofWalk xs) 0
  simpa [edge0_get xs] using this

/-- At a critical stage every vertex of `m_{0,|xs|}` reaches the cut vertex `u` along arrows. -/
theorem stage_reach (xs : List Step) (hc : IsCriticalAt xs) :
    ∀ v, IsVert xs v →
      Relation.ReflTransGen (ArrV xs) v (MullinTriangulation.ofWalk xs).u := by
  have hs := ofWalk_wf xs
  have hry : ∀ d ∈ (MullinTriangulation.ofWalk xs).lst,
      (MullinTriangulation.ofWalk xs).isRY d = true := by
    intro d hd
    simp [MullinTriangulation.isRY, hc.1 d hd]
  have hch := chain_reach xs hry (MullinTriangulation.ofWalk xs).lst
    (MullinTriangulation.ofWalk xs).act (fun q hq => hq) hs.lchain
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hv0 : v = 0
    · subst hv0
      have := hch.1
      rw [dhead_one_eq] at this
      exact this
    · have hvred : (MullinTriangulation.ofWalk xs).vred[v]? = some true := by
        rcases hv with h | h
        · exact absurd h hv0
        · exact h
      have hvlt : v < (MullinTriangulation.ofWalk xs).vred.length := by
        by_contra hn
        rw [List.getElem?_eq_none (by omega)] at hvred
        exact absurd hvred (by simp)
      have hvb : (MullinTriangulation.ofWalk xs).vred[v]! = true := by
        rw [getElem!_pos (MullinTriangulation.ofWalk xs).vred v hvlt]
        rw [List.getElem?_eq_getElem hvlt] at hvred
        simpa using hvred
      obtain ⟨k, hk, hcol, hhead, htail⟩ :=
        ofWalk_redParent xs v hvlt (Nat.pos_of_ne_zero hv0) hvb
      rcases hcol with hcol | hcol
      · -- red edge: the reverse dart `2k+1` is oriented, arrow `v → tail`
        have hd : 2 * k + 1 < 2 * (MullinTriangulation.ofWalk xs).edges.length := by omega
        have hcd : (MullinTriangulation.ofWalk xs).dcol (2 * k + 1) = .red := by
          rw [dcol_odd]; exact hcol
        have hry' : (MullinTriangulation.ofWalk xs).isRY (2 * k + 1) = true := by
          simp [MullinTriangulation.isRY, hcd]
        have hnot : dartRev (2 * k + 1) ∉ (MullinTriangulation.ofWalk xs).lst := by
          intro hmem
          have := hc.1 _ hmem
          rw [dartRev_odd, dcol_even, hcol] at this
          exact absurd this (by decide)
        have harr := arr_of_dart xs hd hry' (Or.inr hnot)
        rw [dtail_odd, dhead_odd, hhead] at harr
        have hvv := isVert_dtail_dhead_of_ry xs hd hry'
        rw [dtail_odd, dhead_odd] at hvv
        have := ih _ htail hvv.2
        exact Relation.ReflTransGen.head ⟨harr, hv, hvv.2⟩ this
      · -- yellow edge: the forward dart `2k` lies on the left stack
        have hmem := ofWalk_yellowInLst xs k hk hcol
        have := (hch.2 (2 * k) hmem).2
        rw [dhead_even, hhead] at this
        exact this


/-! ### Paths in the infinite map -/

theorem FutureVertex.ext_val {Z : ℕ → Step} {a b : FutureVertex Z} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

/-- A vertex of the stage `n` as a vertex of the infinite map. -/
def mkVert (Z : ℕ → Step) (n v : ℕ) (h : IsVert (prefixList Z n) v) : FutureVertex Z :=
  ⟨v, h.elim Or.inl (fun h => Or.inr ⟨n, h⟩)⟩

theorem reachable_of_rtg (Z : ℕ → Step) (n : ℕ) {a b : ℕ}
    (h : Relation.ReflTransGen (ArrV (prefixList Z n)) a b) (a' b' : FutureVertex Z)
    (ha : a'.val = a) (hb : b'.val = b) : Quiver.Reachable a' b' := by
  induction h generalizing b' with
  | refl =>
    have : a' = b' := FutureVertex.ext_val (by rw [ha, hb])
    subst this; exact Quiver.Reachable.refl _
  | tail hab hbc ih =>
    rename_i m c
    have hm : IsVert (prefixList Z n) m := hbc.2.1
    have h1 := ih (mkVert Z n m hm) rfl
    have h2 : Nonempty (mkVert Z n m hm ⟶ b') :=
      (nonempty_hom_iff Z _ _).2 ⟨n, by simpa [mkVert, hb] using hbc.1⟩
    obtain ⟨f⟩ := h2
    exact h1.trans ⟨Quiver.Path.nil.cons f⟩

/-- **`reachable_cut`**: at a critical stage `n`, every vertex of `m_{0,n}` has a directed path
to the cut vertex `u_n` in the infinite directed map. -/
theorem reachable_cut (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    (a : FutureVertex Z) (ha : IsVert (prefixList Z n) a.val) :
    DirectedDistances.sdp a (uVert Z n) ≠ ⊤ := by
  rw [Ne, DirectedDistances.sdp_eq_top_iff_not_reachable, not_not]
  exact reachable_of_rtg Z n (stage_reach _ hn _ ha) a (uVert Z n) rfl (uVert_val Z n)


/-! ### Stability of the left stack -/

theorem ofWalk_edges_ext (xs ys : List Step) :
    ∃ E, (MullinTriangulation.ofWalk (xs ++ ys)).edges = (MullinTriangulation.ofWalk xs).edges ++ E := by
  induction ys using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ys y ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨E', hE'⟩ := step_edges_ext (MullinTriangulation.ofWalk (xs ++ ys)) (xs ++ ys).length.succ y
    refine ⟨E ++ E', ?_⟩
    rw [← List.append_assoc, ofWalk_append_singleton, hE', hE, List.append_assoc]

/-- A left stack without red darts stays a suffix of the left stack at all later stages. -/
theorem lst_suffix (xs ys : List Step)
    (h : ∀ d ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).dcol d ≠ .red) :
    (MullinTriangulation.ofWalk xs).lst <:+ (MullinTriangulation.ofWalk (xs ++ ys)).lst := by
  have hxs := ofWalk_wf xs
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    obtain ⟨E, hE⟩ := ofWalk_edges_ext xs ys
    rw [← List.append_assoc, ofWalk_append_singleton]
    set t := MullinTriangulation.ofWalk (xs ++ ys) with ht
    rcases step_split t (xs ++ ys).length.succ y with
      ⟨c, hc, he⟩ | ⟨c, hc, he⟩ | ⟨p, rest, hl, hp, he⟩ | ⟨q, rest, hr, he⟩ <;> rw [he]
    · exact ih.trans (List.suffix_cons _ _)
    · exact ih
    · rw [hl] at ih
      rcases List.suffix_cons_iff.1 ih with h1 | h1
      · exfalso
        have hpmem : p ∈ (MullinTriangulation.ofWalk xs).lst := by rw [h1]; simp
        have := h p hpmem
        rw [← dcol_ext hE (hxs.lst_lt p hpmem)] at this
        exact this hp
      · exact h1
    · exact ih

/-- The stage `xs` has `L(|xs|) = min_{j ≤ |xs|} L(j)` (`L`-critical). -/
def LMin (xs : List Step) : Prop :=
  ∀ j ≤ xs.length, (listWalkAt xs xs.length).1 ≤ (listWalkAt xs j).1

theorem lmin_lst {xs : List Step} (h : LMin xs) :
    (∀ d ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).dcol d = .yellow) ∧
    (((MullinTriangulation.ofWalk xs).lst.length : ℕ) : ℤ) = -(listWalkAt xs xs.length).1 := by
  have h1 := (lst_all_yellow_iff xs).2 ((eq_walkMinL_iff xs).2 h)
  refine ⟨h1, ?_⟩
  obtain ⟨c, d, hm, hc, hd⟩ := ofWalk_lst_inv xs
  have hlen := congrArg List.length hm
  simp only [List.length_map, List.length_append, List.length_replicate] at hlen
  have : (listWalkAt xs xs.length).1 = walkMinL xs := (eq_walkMinL_iff xs).2 h
  omega

theorem isCriticalAt_lmin {xs : List Step} (h : IsCriticalAt xs) : LMin xs :=
  (eq_walkMinL_iff xs).1 ((lst_all_yellow_iff xs).1 h.1)

/-- The vertex at the top of the left stack (`0` if the stack is empty). -/
def topHead (s : MullinTriangulation) (l : List ℕ) : ℕ :=
  match l with
  | [] => 0
  | q :: _ => s.dhead q

theorem u_eq_topHead (xs : List Step) :
    (MullinTriangulation.ofWalk xs).u =
      topHead (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk xs).lst := by
  have hs := ofWalk_wf xs
  have hch := hs.lchain
  unfold MullinTriangulation.u
  cases hl : (MullinTriangulation.ofWalk xs).lst with
  | nil =>
    rw [hl] at hch
    simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    rw [← hch, dhead_one_eq]; rfl
  | cons q l =>
    rw [hl] at hch
    simp only [List.cons_append, List.isChain_cons_cons] at hch
    exact hch.1.symm


theorem u_eq_of_lmin (xs ys : List Step) (h1 : LMin xs) (h2 : LMin (xs ++ ys))
    (h3 : (listWalkAt xs xs.length).1 = (listWalkAt (xs ++ ys) (xs ++ ys).length).1) :
    (MullinTriangulation.ofWalk xs).u = (MullinTriangulation.ofWalk (xs ++ ys)).u := by
  have hxs := ofWalk_wf xs
  obtain ⟨E, hE⟩ := ofWalk_edges_ext xs ys
  obtain ⟨y1, l1⟩ := lmin_lst h1
  obtain ⟨y2, l2⟩ := lmin_lst h2
  have hsuf := lst_suffix xs ys (fun d hd => by rw [y1 d hd]; decide)
  have heq : (MullinTriangulation.ofWalk xs).lst = (MullinTriangulation.ofWalk (xs ++ ys)).lst :=
    hsuf.eq_of_length (by omega)
  rw [u_eq_topHead xs, u_eq_topHead (xs ++ ys), ← heq]
  cases hl : (MullinTriangulation.ofWalk xs).lst with
  | nil => rfl
  | cons q l =>
    have hq : q ∈ (MullinTriangulation.ofWalk xs).lst := by rw [hl]; simp
    exact (dhead_ext hE (by have := hxs.lst_lt q hq; omega)).symm

theorem arrow_of_lmin (xs ys : List Step) (h1 : LMin xs) (h2 : LMin (xs ++ ys))
    (h3 : (listWalkAt (xs ++ ys) (xs ++ ys).length).1 + 1 = (listWalkAt xs xs.length).1) :
    ∃ q ∈ (MullinTriangulation.ofWalk (xs ++ ys)).lst,
      (MullinTriangulation.ofWalk (xs ++ ys)).dtail q = (MullinTriangulation.ofWalk xs).u ∧
      (MullinTriangulation.ofWalk (xs ++ ys)).dhead q = (MullinTriangulation.ofWalk (xs ++ ys)).u ∧
      (MullinTriangulation.ofWalk (xs ++ ys)).dcol q = .yellow := by
  have hxs := ofWalk_wf xs
  have hxy := ofWalk_wf (xs ++ ys)
  obtain ⟨E, hE⟩ := ofWalk_edges_ext xs ys
  obtain ⟨y1, l1⟩ := lmin_lst h1
  obtain ⟨y2, l2⟩ := lmin_lst h2
  obtain ⟨pre, hpre⟩ := lst_suffix xs ys (fun d hd => by rw [y1 d hd]; decide)
  have hlen := congrArg List.length hpre
  simp only [List.length_append] at hlen
  have hpl : pre.length = 1 := by omega
  obtain ⟨q, rfl⟩ : ∃ q, pre = [q] := by
    match pre, hpl with
    | [q], _ => exact ⟨q, rfl⟩
  simp only [List.singleton_append] at hpre
  have hqmem : q ∈ (MullinTriangulation.ofWalk (xs ++ ys)).lst := by rw [← hpre]; simp
  refine ⟨q, hqmem, ?_, ?_, y2 q hqmem⟩
  · have hch := hxy.lchain
    rw [← hpre] at hch
    simp only [List.cons_append, List.isChain_cons_cons] at hch
    obtain ⟨-, h5⟩ := hch
    rw [u_eq_topHead xs]
    cases hl : (MullinTriangulation.ofWalk xs).lst with
    | nil =>
      rw [hl] at h5
      simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at h5
      rw [← h5, dhead_one_eq]; rfl
    | cons q' l =>
      rw [hl] at h5
      simp only [List.cons_append, List.isChain_cons_cons] at h5
      have hq' : q' ∈ (MullinTriangulation.ofWalk xs).lst := by rw [hl]; simp
      rw [← h5.1]
      exact (dhead_ext hE (by have := hxs.lst_lt q' hq'; omega))
  · have hch := hxy.lchain
    rw [← hpre] at hch
    simp only [List.cons_append, List.isChain_cons_cons] at hch
    exact hch.1


/-! ### Hitting times of `L` and the cut vertices -/

theorem walkAt_zero_pt (Z : ℕ → Step) : walkAt Z 0 = (0, 0) := by
  simp [walkAt, prefixList, walkPos]

theorem walkAt_succ_fst (Z : ℕ → Step) (n : ℕ) :
    (walkAt Z (n + 1)).1 = (walkAt Z n).1 + (Z n).vec.1 := by
  simp only [walkAt, prefixList_succ, walkPos]
  rw [List.scanl_append]
  simp [List.getLastD_eq_getLast?, List.getLast?_scanl]

theorem vec_fst_bound (s : Step) : -1 ≤ s.vec.1 ∧ s.vec.1 ≤ 1 := by
  cases s <;> simp [Step.vec]

theorem exists_le_hit (Z : ℕ → Step) (k : ℕ) :
    ∀ i, (walkAt Z i).1 ≤ -(k : ℤ) → ∃ n ≤ i, (walkAt Z n).1 = -(k : ℤ) := by
  intro i
  induction i with
  | zero =>
    intro h
    rw [walkAt_zero_pt] at h
    exact ⟨0, le_rfl, by rw [walkAt_zero_pt]; simp at h ⊢; omega⟩
  | succ i ih =>
    intro h
    by_cases heq : (walkAt Z (i + 1)).1 = -(k : ℤ)
    · exact ⟨i + 1, le_rfl, heq⟩
    · have hb := vec_fst_bound (Z i)
      rw [walkAt_succ_fst] at h heq
      obtain ⟨n, hn, hn'⟩ := ih (by omega)
      exact ⟨n, by omega, hn'⟩

theorem listWalkAt_prefix_len (Z : ℕ → Step) (n : ℕ) :
    listWalkAt (prefixList Z n) (prefixList Z n).length = walkAt Z n := by
  rw [prefixList_length]; exact listWalkAt_prefixList Z le_rfl

theorem lmin_prefix_iff (Z : ℕ → Step) (n : ℕ) :
    LMin (prefixList Z n) ↔ ∀ j ≤ n, (walkAt Z n).1 ≤ (walkAt Z j).1 := by
  unfold LMin
  rw [listWalkAt_prefix_len, prefixList_length]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [listWalkAt_prefixList Z hj]

theorem lmin_of_hit {Z : ℕ → Step} {k τ : ℕ} (h : hitTimeL Z k = some τ) :
    LMin (prefixList Z τ) := by
  rw [hitTimeL_eq_some_iff] at h
  rw [lmin_prefix_iff]
  intro j hj
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn, hn'⟩ := exists_le_hit Z k j (by rw [h.1] at hlt; omega)
  have : n = τ := by
    by_contra hne
    exact h.2 n (by omega) hn'
  subst this
  have : j = n := by omega
  subst this
  omega

theorem xneg_data (Z : ℕ → Step) {i : ℕ} {a : FutureVertex Z} (h : xVertex Z (-(i : ℤ)) = some a) :
    ∃ τ, LMin (prefixList Z τ) ∧ (walkAt Z τ).1 = -(i : ℤ) ∧
      (∀ n < τ, (walkAt Z n).1 ≠ -(i : ℤ)) ∧
      a.val = (MullinTriangulation.ofWalk (prefixList Z τ)).u := by
  cases i with
  | zero =>
    refine ⟨0, ?_, ?_, fun n hn => absurd hn (by omega), ?_⟩
    · rw [lmin_prefix_iff]; intro j hj; have : j = 0 := by omega
      subst this; exact le_rfl
    · rw [walkAt_zero_pt]; rfl
    · have h0 : xVertex Z (-((0 : ℕ) : ℤ)) = xVertex Z 0 := by simp
      rw [h0, xVertex_zero] at h
      have := Option.some.inj h
      rw [← this]
      have e : MullinTriangulation.ofWalk (prefixList Z 0) = MullinTriangulation.ofWalk [] := rfl
      rw [e]
      simp only [MullinTriangulation.u]
      have : (MullinTriangulation.ofWalk []).act = 2 * 0 := rfl
      rw [this, dtail_even, edge0_get]
  | succ k =>
    have h' : xVertex Z (Int.negSucc k) = some a := by
      have : -(((k + 1 : ℕ)) : ℤ) = Int.negSucc k := by omega
      rw [← this]; exact h
    have hsome : (hitTimeL Z (k + 1)).isSome := by
      rw [← xVertex_negSucc_isSome_iff, h']; rfl
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hsome
    have hx := xVertex_negSucc_eq Z hτ
    rw [h'] at hx
    have ha := Option.some.inj hx
    have hh := (hitTimeL_eq_some_iff Z (k + 1) τ).1 hτ
    refine ⟨τ, lmin_of_hit hτ, by simpa using hh.1, by simpa using hh.2, ?_⟩
    rw [ha, uVert_val]

theorem xVertex_neg_eq_uVert (Z : ℕ → Step) {T : ℕ} (hT : IsCriticalAt (prefixList Z T)) {j : ℕ}
    (hj : (walkAt Z T).1 = -(j : ℤ)) : xVertex Z (-(j : ℤ)) = some (uVert Z T) := by
  have hTmin := isCriticalAt_lmin hT
  cases j with
  | zero =>
    have h0 : xVertex Z (-((0 : ℕ) : ℤ)) = xVertex Z 0 := by simp
    rw [h0, xVertex_zero]
    congr 1
    apply FutureVertex.ext_val
    rw [uVert_val, u_eq_topHead]
    obtain ⟨-, hl⟩ := lmin_lst hTmin
    rw [listWalkAt_prefix_len, hj] at hl
    have : (MullinTriangulation.ofWalk (prefixList Z T)).lst = [] :=
      List.length_eq_zero_iff.1 (by omega)
    rw [this]; rfl
  | succ k =>
    have hsome : (hitTimeL Z (k + 1)).isSome := by
      rw [Option.isSome_iff_ne_none, Ne, hitTimeL_eq_none_iff]
      push Not; exact ⟨T, by rw [hj]⟩
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hsome
    have hx := xVertex_negSucc_eq Z hτ
    have hh := (hitTimeL_eq_some_iff Z (k + 1) τ).1 hτ
    have hτT : τ ≤ T := by
      by_contra hn
      exact hh.2 T (by omega) (by rw [hj])
    have : -(((k + 1 : ℕ)) : ℤ) = Int.negSucc k := by omega
    rw [this, hx]
    congr 1
    apply FutureVertex.ext_val
    rw [uVert_val, uVert_val]
    obtain ⟨zs, hzs⟩ := prefixList_append_of_le Z hτT
    have hLτ := lmin_of_hit hτ
    have e1 := u_eq_of_lmin (prefixList Z τ) zs hLτ (by rw [← hzs]; exact hTmin) (by
      rw [← hzs, listWalkAt_prefix_len, listWalkAt_prefix_len, hj]; simpa using hh.1)
    rw [e1, hzs]


/-! ### Order of the ids along the left stack -/

/-- Every dart on the left stack is the forward dart of an edge whose tail is older than its head. -/
def LstOK (s : MullinTriangulation) : Prop :=
  ∀ q ∈ s.lst, ∃ k < s.edges.length, q = 2 * k ∧ (s.edges[k]!).tail < (s.edges[k]!).head

theorem lstOK_step (s : MullinTriangulation) (j : ℕ) (x : Step) (hs : WF s)
    (h : LstOK s) : LstOK (s.step j x) := by
  obtain ⟨E, hE⟩ := step_edges_ext s j x
  have old : ∀ q ∈ s.lst, ∃ k < (s.step j x).edges.length, q = 2 * k ∧
      ((s.step j x).edges[k]!).tail < ((s.step j x).edges[k]!).head := by
    intro q hq
    obtain ⟨k, hk, hq', ht⟩ := h q hq
    refine ⟨k, ?_, hq', ?_⟩
    · rw [hE]; simp; omega
    · rw [getElem!_edges_ext hE hk]; exact ht
  rcases step_split s j x with ⟨c, hc, he⟩ | ⟨c, hc, he⟩ | ⟨p, rest, hl, hp, he⟩ | ⟨q, rest, hr, he⟩
  · intro q hq
    have hq' : q ∈ (s.pushL j c).lst := by rw [← he]; exact hq
    simp only [MullinTriangulation.pushL, List.mem_cons] at hq'
    rcases hq' with rfl | hq'
    · refine ⟨s.edges.length, by rw [he]; simp [MullinTriangulation.pushL], rfl, ?_⟩
      have hg : (s.step j x).edges[s.edges.length]! = ⟨c, s.dtail s.act, s.vred.length, j⟩ := by
        rw [he]; simp [MullinTriangulation.pushL]
      rw [hg]
      exact hs.dtail_lt hs.act_lt
    · exact old q hq'
  · intro q hq
    have hq' : q ∈ s.lst := by rw [he] at hq; simpa [MullinTriangulation.pushR] using hq
    exact old q hq'
  · intro q hq
    have hq' : q ∈ s.lst := by
      rw [he] at hq; simp only [MullinTriangulation.popL] at hq; rw [hl]; exact List.mem_cons_of_mem _ hq
    exact old q hq'
  · intro q hq
    have hq' : q ∈ s.lst := by rw [he] at hq; simpa [MullinTriangulation.popR] using hq
    exact old q hq'

theorem ofWalk_lstOK (xs : List Step) : LstOK (MullinTriangulation.ofWalk xs) := by
  refine ofWalk_induction LstOK ?_ (fun s j x hs h => lstOK_step s j x hs h) xs
  intro q hq
  simp [MullinTriangulation.init] at hq

/-- **The yellow arc is oriented away from `x_0`**: consecutive vertices `x_{-i}`, `x_{-(i+1)}`
are joined by an arrow `x_{-i} → x_{-(i+1)}` (the yellow edge created at `τ_{i+1}`), and the vertex
ids increase. -/
theorem arrow_xVertex_neg (Z : ℕ → Step) {i : ℕ} {a b : FutureVertex Z}
    (ha : xVertex Z (-(i : ℤ)) = some a) (hb : xVertex Z (-((i + 1 : ℕ) : ℤ)) = some b) :
    Nonempty (a ⟶ b) ∧ a.val < b.val := by
  obtain ⟨τ, hLτ, hτ1, hτ2, hτa⟩ := xneg_data Z ha
  obtain ⟨τ', hLτ', hτ1', hτ2', hτb⟩ := xneg_data Z hb
  have hle : τ ≤ τ' := by
    obtain ⟨n, hn, hn'⟩ := exists_le_hit Z i τ' (by rw [hτ1']; push_cast; omega)
    by_contra hlt
    exact hτ2 n (by omega) hn'
  obtain ⟨zs, hzs⟩ := prefixList_append_of_le Z hle
  have hLτ'' : LMin (prefixList Z τ ++ zs) := by rw [← hzs]; exact hLτ'
  obtain ⟨q, hq, h1, h2, h3⟩ := arrow_of_lmin (prefixList Z τ) zs hLτ hLτ'' (by
    rw [← hzs, listWalkAt_prefix_len, listWalkAt_prefix_len, hτ1, hτ1']; push_cast; ring)
  rw [← hzs] at hq h1 h2 h3
  rw [hτa, ← h1]
  rw [hτb, ← h2]
  have hs' := ofWalk_wf (prefixList Z τ')
  obtain ⟨k, hk, hqk, hlt⟩ := ofWalk_lstOK (prefixList Z τ') q hq
  refine ⟨?_, ?_⟩
  · refine (nonempty_hom_iff Z a b).2 ⟨τ', ?_⟩
    rw [hτa, hτb, ← h1, ← h2]
    exact arr_of_dart (prefixList Z τ') (hs'.lst_lt q hq) (by simp [MullinTriangulation.isRY, h3]) (Or.inl hq)
  · rw [hqk, dtail_even, dhead_even]; exact hlt


/-! ### Admissible sequences (footnote 3) -/

/-- The vertex `x_{-i}` of the infinite map, when all `x_k` exist. -/
noncomputable def xn (Z : ℕ → Step) (hx : ∀ k, (xVertex Z k).isSome) (i : ℕ) : FutureVertex Z :=
  (xVertex Z (-(i : ℤ))).get (hx _)

theorem xVertex_xn (Z : ℕ → Step) (hx : ∀ k, (xVertex Z k).isSome) (i : ℕ) :
    xVertex Z (-(i : ℤ)) = some (xn Z hx i) := by
  unfold xn; exact (Option.some_get _).symm

theorem xn_arrow (Z : ℕ → Step) (hx : ∀ k, (xVertex Z k).isSome) (i : ℕ) :
    Nonempty (xn Z hx i ⟶ xn Z hx (i + 1)) ∧ (xn Z hx i).val < (xn Z hx (i + 1)).val :=
  arrow_xVertex_neg Z (xVertex_xn Z hx i) (xVertex_xn Z hx (i + 1))

theorem xn_strictMono (Z : ℕ → Step) (hx : ∀ k, (xVertex Z k).isSome) :
    StrictMono fun i => (xn Z hx i).val :=
  strictMono_nat_of_lt_succ fun i => (xn_arrow Z hx i).2

theorem xn_injective (Z : ℕ → Step) (hx : ∀ k, (xVertex Z k).isSome) :
    Function.Injective (xn Z hx) := by
  intro i j h
  exact (xn_strictMono Z hx).injective (congrArg FutureVertex.val h)

theorem xn_reachable (Z : ℕ → Step) (hx : ∀ k, (xVertex Z k).isSome) (i m : ℕ) :
    Quiver.Reachable (xn Z hx i) (xn Z hx (i + m)) := by
  induction m with
  | zero => exact Quiver.Reachable.refl _
  | succ m ih =>
    obtain ⟨f⟩ := (xn_arrow Z hx (i + m)).1
    exact ih.trans ⟨Quiver.Path.nil.cons f⟩

/-- Every vertex of the infinite map reaches some `x_{-K}`. -/
theorem exists_reach_xn (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (hx : ∀ k, (xVertex Z k).isSome) (a : FutureVertex Z) :
    ∃ K, Quiver.Reachable a (xn Z hx K) := by
  obtain ⟨n, hn⟩ := FutureVertex.exists_isVert Z a
  obtain ⟨T, hT, hTn⟩ := hS.exists_gt n
  have hT' : IsSimultaneousRunningMin Z T := hT
  have hcrit : IsCriticalAt (prefixList Z T) := (isCriticalAt_iff Z hT'.1).2 hT'
  have hL : (walkAt Z T).1 ≤ 0 := by
    have := (hT'.2 0 (Nat.zero_le _)).1
    rwa [walkAt_zero_pt] at this
  set K := (-(walkAt Z T).1).toNat with hK
  have hKe : (walkAt Z T).1 = -(K : ℤ) := by omega
  have h1 := xVertex_neg_eq_uVert Z hcrit hKe
  have h2 : xn Z hx K = uVert Z T := by
    have := xVertex_xn Z hx K
    rw [h1] at this
    exact (Option.some.inj this).symm
  refine ⟨K, ?_⟩
  rw [h2]
  have := reachable_cut Z hcrit a (hn T hTn.le)
  rwa [Ne, DirectedDistances.sdp_eq_top_iff_not_reachable, not_not] at this

/-- **Admissible sequences exist** (footnote 3 of the source): for any two vertices `a`, `b` there
is an injective sequence `w_i = x_{-(K+i)}` of distinct vertices reachable from both. -/
theorem exists_admissible (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (hx : ∀ k, (xVertex Z k).isSome) (a b : FutureVertex Z) :
    ∃ (K : ℕ) (w : ℕ → FutureVertex Z), Function.Injective w ∧
      (∀ i, xVertex Z (-((K + i : ℕ) : ℤ)) = some (w i)) ∧
      ∀ i, DirectedDistances.sdp a (w i) ≠ ⊤ ∧ DirectedDistances.sdp b (w i) ≠ ⊤ := by
  obtain ⟨Ka, ha⟩ := exists_reach_xn Z hS hx a
  obtain ⟨Kb, hb⟩ := exists_reach_xn Z hS hx b
  refine ⟨Ka + Kb, fun i => xn Z hx (Ka + Kb + i), ?_, fun i => xVertex_xn Z hx _, ?_⟩
  · intro i j h
    have := xn_injective Z hx h
    omega
  · intro i
    refine ⟨?_, ?_⟩
    · rw [Ne, DirectedDistances.sdp_eq_top_iff_not_reachable, not_not]
      have := ha.trans (xn_reachable Z hx Ka (Kb + i))
      rwa [show Ka + (Kb + i) = Ka + Kb + i by omega] at this
    · rw [Ne, DirectedDistances.sdp_eq_top_iff_not_reachable, not_not]
      have := hb.trans (xn_reachable Z hx Kb (Ka + i))
      rwa [show Kb + (Ka + i) = Ka + Kb + i by omega] at this

end DirectedUST.Mullin
