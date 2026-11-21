module

public import DirectedUST.Frozen.Triangulation.MullinTriangulation_ofWalk
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_pushL
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_pushR
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_popL
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_popR
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_nextFrom
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_phi
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_ng
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_outD
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_dhead
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_bdry
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerLeft
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_tri
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_toData
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_upperRight
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_fuel
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_endM
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_vidx
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_dcol
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_dtail
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_triOf
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_redV
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_isRY
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_isBlueTri
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_rotCW
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_nextFromAux
public import DirectedUST.Frozen.Triangulation.TTri_darts
public import DirectedUST.Frozen.Triangulation.CycNext
public import DirectedUST.Frozen.Triangulation.DartRev
public import DirectedUST.Frozen.Walk.ListWalkAt
public import DirectedUST.Frozen.Walk.Step_vec

/-!
# Well-formedness invariant of the Mullin procedure (packet P1)

`WF s` collects what later packets need about the append-only dart structure of a
`MullinTriangulation` produced by the Mullin procedure (`paper.txt:L792-940`).  It is preserved by
each of the six cases of one step (`step_wf`, in `PushWF` and `PopWF`) and holds for every
`ofWalk xs` (`ofWalk_wf`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

section Lookups

theorem wf_getElem!_append_left {α : Type*} [Inhabited α] (l l' : List α) {i : ℕ} (h : i < l.length) :
    (l ++ l')[i]! = l[i]! := by
  rw [getElem!_pos (l ++ l') i (by simp; omega), getElem!_pos l i h]
  exact List.getElem_append_left h

end Lookups

/-- The well-formedness invariant of a Mullin triangulation built by the Mullin procedure
(`paper.txt:L792-940`, properties (1)-(3) and the append-only dart numbering).

Edge `k` of `edges` owns the darts `2k` and `2k+1`.  Vertex `v` is red iff `vred[v]`.  The
boundary cycle is `bdry = [1] ++ lst.reverse ++ [act] ++ rst`; the only darts of `t` that are not
in a triangle are exactly the boundary darts. -/
structure WF (s : MullinTriangulation) : Prop where
  /-- the starting edge `λ₀`: a green edge from the red vertex `0` to the blue vertex `1`. -/
  edge0 : s.edges[0]? = some ⟨.green, 0, 1, 0⟩
  /-- endpoints exist, and there are no self-loops. -/
  edge_lt : ∀ e ∈ s.edges, e.tail < s.vred.length ∧ e.head < s.vred.length ∧ e.tail ≠ e.head
  /-- property (1): green edges join a red tail to a blue head. -/
  edge_green : ∀ e ∈ s.edges, e.col = .green → s.vred[e.tail]! = true ∧ s.vred[e.head]! = false
  /-- property (1): red and yellow edges have two red endpoints. -/
  edge_ry : ∀ e ∈ s.edges, (e.col = .red ∨ e.col = .yellow) →
    s.vred[e.tail]! = true ∧ s.vred[e.head]! = true
  /-- property (1): blue and purple edges have two blue endpoints. -/
  edge_bp : ∀ e ∈ s.edges, (e.col = .blue ∨ e.col = .purple) →
    s.vred[e.tail]! = false ∧ s.vred[e.head]! = false
  /-- the active dart is the first dart of the last edge. -/
  act_eq : s.act = 2 * (s.edges.length - 1)
  /-- the active edge is green. -/
  act_green : s.dcol s.act = .green
  /-- the `i`-th triangle (0-indexed) has birth `i + 1`. -/
  tris_birth : s.tris.map TTri.birth = List.range' 1 s.tris.length
  /-- the darts of the triangles are darts of the edge list. -/
  tri_lt : ∀ t ∈ s.tris, ∀ d ∈ t.darts, d < 2 * s.edges.length
  /-- the three darts of a triangle form a closed cycle. -/
  tri_close : ∀ t ∈ s.tris,
    s.dhead t.d1 = s.dtail t.d2 ∧ s.dhead t.d2 = s.dtail t.d3 ∧ s.dhead t.d3 = s.dtail t.d1
  /-- every triangle has exactly one non-green dart (property (1)). -/
  tri_ng : ∀ t ∈ s.tris, (t.darts.filter fun d => s.dcol d != .green).length = 1
  /-- every dart lies in at most one triangle, once. -/
  tri_nodup : (s.tris.flatMap TTri.darts).Nodup
  /-- the left stack consists of darts of the edge list. -/
  lst_lt : ∀ d ∈ s.lst, d < 2 * s.edges.length
  /-- the right stack consists of darts of the edge list. -/
  rst_lt : ∀ d ∈ s.rst, d < 2 * s.edges.length
  /-- the boundary cycle is a duplicate-free list of darts (it has at least two darts). -/
  bdry_nodup : s.bdry.Nodup
  /-- the boundary is a simple cycle: its darts have pairwise distinct tails. -/
  bdry_vert_nodup : (s.bdry.map s.dtail).Nodup
  /-- the left stack is a path: going down the stack, from the active dart to the dart `1`. -/
  lchain : List.IsChain (fun a b => s.dhead b = s.dtail a) (s.act :: (s.lst ++ [1]))
  /-- the right stack is a path: from the active dart to the dart `1`. -/
  rchain : List.IsChain (fun a b => s.dhead a = s.dtail b) (s.act :: (s.rst ++ [1]))
  /-- property (2): the left stack is red (near the active edge) then yellow. -/
  lcol : ∃ c d, s.lst.map s.dcol = List.replicate c .red ++ List.replicate d .yellow
  /-- property (2): the right stack is blue (near the active edge) then purple. -/
  rcol : ∃ c d, s.rst.map s.dcol = List.replicate c .blue ++ List.replicate d .purple
  /-- a dart of the edge list is on the boundary iff it is in no triangle. -/
  bdry_iff : ∀ d, d < 2 * s.edges.length → (d ∈ s.bdry ↔ d ∉ s.tris.flatMap TTri.darts)

/-! ### Dart accessors -/

theorem dartRev_div (d : ℕ) : dartRev d / 2 = d / 2 := by
  unfold dartRev; split_ifs <;> omega

theorem dartRev_dartRev (d : ℕ) : dartRev (dartRev d) = d := by
  unfold dartRev; split_ifs <;> omega

theorem dartRev_even (k : ℕ) : dartRev (2 * k) = 2 * k + 1 := by
  unfold dartRev; split_ifs <;> omega

theorem dartRev_odd (k : ℕ) : dartRev (2 * k + 1) = 2 * k := by
  unfold dartRev; split_ifs <;> omega

theorem dcol_even (s : MullinTriangulation) (k : ℕ) : s.dcol (2 * k) = (s.edges[k]!).col := by
  simp [MullinTriangulation.dcol]

theorem dcol_odd (s : MullinTriangulation) (k : ℕ) : s.dcol (2 * k + 1) = (s.edges[k]!).col := by
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [MullinTriangulation.dcol, h2]

theorem dtail_even (s : MullinTriangulation) (k : ℕ) : s.dtail (2 * k) = (s.edges[k]!).tail := by
  simp [MullinTriangulation.dtail]

theorem dtail_odd (s : MullinTriangulation) (k : ℕ) : s.dtail (2 * k + 1) = (s.edges[k]!).head := by
  have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [MullinTriangulation.dtail, h1, h2]

theorem dhead_even (s : MullinTriangulation) (k : ℕ) : s.dhead (2 * k) = (s.edges[k]!).head := by
  simp [MullinTriangulation.dhead, dartRev_even, dtail_odd]

theorem dhead_odd (s : MullinTriangulation) (k : ℕ) : s.dhead (2 * k + 1) = (s.edges[k]!).tail := by
  simp [MullinTriangulation.dhead, dartRev_odd, dtail_even]

theorem dart_data (s : MullinTriangulation) {d : ℕ} (hd : d / 2 < s.edges.length) :
    ∃ e ∈ s.edges, s.dcol d = e.col ∧
      ((d % 2 = 0 ∧ s.dtail d = e.tail ∧ s.dhead d = e.head) ∨
       (d % 2 = 1 ∧ s.dtail d = e.head ∧ s.dhead d = e.tail)) := by
  have hmem : s.edges[d / 2]! ∈ s.edges := by
    rw [getElem!_pos s.edges (d / 2) hd]; exact List.getElem_mem hd
  refine ⟨s.edges[d / 2]!, hmem, ?_⟩
  obtain ⟨k, rfl | rfl⟩ : ∃ k, d = 2 * k ∨ d = 2 * k + 1 := ⟨d / 2, by omega⟩
  · have : 2 * k / 2 = k := by omega
    rw [this]
    exact ⟨dcol_even s k, Or.inl ⟨by omega, dtail_even s k, dhead_even s k⟩⟩
  · have : (2 * k + 1) / 2 = k := by omega
    rw [this]
    exact ⟨dcol_odd s k, Or.inr ⟨by omega, dtail_odd s k, dhead_odd s k⟩⟩

theorem dcol_of_edges_append (s s' : MullinTriangulation) (new : List TEdge)
    (h : s'.edges = s.edges ++ new) {d : ℕ} (hd : d / 2 < s.edges.length) :
    s'.dcol d = s.dcol d := by
  simp [MullinTriangulation.dcol, h, wf_getElem!_append_left _ _ hd]

theorem dtail_of_edges_append (s s' : MullinTriangulation) (new : List TEdge)
    (h : s'.edges = s.edges ++ new) {d : ℕ} (hd : d / 2 < s.edges.length) :
    s'.dtail d = s.dtail d := by
  simp [MullinTriangulation.dtail, h, wf_getElem!_append_left _ _ hd]

theorem dhead_of_edges_append (s s' : MullinTriangulation) (new : List TEdge)
    (h : s'.edges = s.edges ++ new) {d : ℕ} (hd : d / 2 < s.edges.length) :
    s'.dhead d = s.dhead d := by
  have : dartRev d / 2 < s.edges.length := by rw [dartRev_div]; exact hd
  simp [MullinTriangulation.dhead, dtail_of_edges_append s s' new h this]

section NewEdges

variable (s s' : MullinTriangulation) (e0 e1 : TEdge) (l : List TEdge)

theorem new_dart0 (h : s'.edges = s.edges ++ e0 :: l) :
    s'.dcol (2 * s.edges.length) = e0.col ∧ s'.dtail (2 * s.edges.length) = e0.tail ∧
    s'.dhead (2 * s.edges.length) = e0.head ∧ s'.dcol (2 * s.edges.length + 1) = e0.col ∧
    s'.dtail (2 * s.edges.length + 1) = e0.head ∧ s'.dhead (2 * s.edges.length + 1) = e0.tail := by
  have h2 : (2 * s.edges.length) / 2 = s.edges.length := by omega
  have h3 : (2 * s.edges.length + 1) / 2 = s.edges.length := by omega
  have h4 : (2 * s.edges.length + 1) % 2 = 1 := by omega
  have h5 : (2 * s.edges.length) % 2 = 0 := by omega
  have hg : s'.edges[s.edges.length]! = e0 := by simp [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [MullinTriangulation.dcol, MullinTriangulation.dtail, MullinTriangulation.dhead,
      dartRev, h2, h3, h4, h5, hg]

theorem new_dart1 (h : s'.edges = s.edges ++ e0 :: e1 :: l) :
    s'.dcol (2 * s.edges.length + 2) = e1.col ∧ s'.dtail (2 * s.edges.length + 2) = e1.tail ∧
    s'.dhead (2 * s.edges.length + 2) = e1.head ∧ s'.dcol (2 * s.edges.length + 3) = e1.col ∧
    s'.dtail (2 * s.edges.length + 3) = e1.head ∧ s'.dhead (2 * s.edges.length + 3) = e1.tail := by
  have h2 : (2 * s.edges.length + 2) / 2 = s.edges.length + 1 := by omega
  have h3 : (2 * s.edges.length + 3) / 2 = s.edges.length + 1 := by omega
  have h4 : (2 * s.edges.length + 3) % 2 = 1 := by omega
  have h5 : (2 * s.edges.length + 2) % 2 = 0 := by omega
  have hg : s'.edges[s.edges.length + 1]! = e1 := by simp [h]
  have h6 : (2 * s.edges.length + 3) - 1 = 2 * s.edges.length + 2 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [MullinTriangulation.dcol, MullinTriangulation.dtail, MullinTriangulation.dhead,
      dartRev, h2, h3, h4, h5, hg, h6]

end NewEdges

namespace WF

variable {s : MullinTriangulation}

theorem edges_pos (hs : WF s) : 0 < s.edges.length := by
  have := hs.edge0
  rw [List.getElem?_eq_some_iff] at this
  obtain ⟨h, _⟩ := this
  exact h

theorem dtail_lt (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s.dtail d < s.vred.length := by
  obtain ⟨e, he, -, hc⟩ := dart_data s (d := d) (by omega)
  have := hs.edge_lt e he
  rcases hc with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> omega

theorem dhead_lt (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s.dhead d < s.vred.length := by
  obtain ⟨e, he, -, hc⟩ := dart_data s (d := d) (by omega)
  have := hs.edge_lt e he
  rcases hc with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> omega

theorem dtail_ne_dhead (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s.dtail d ≠ s.dhead d := by
  obtain ⟨e, he, -, hc⟩ := dart_data s (d := d) (by omega)
  have := (hs.edge_lt e he).2.2
  rcases hc with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> rw [h, h'] <;> omega

theorem green_dart (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length) (h : s.dcol d = .green) :
    (s.vred[s.dtail d]! = true ∧ s.vred[s.dhead d]! = false) ∨
    (s.vred[s.dtail d]! = false ∧ s.vred[s.dhead d]! = true) := by
  obtain ⟨e, he, hc, hc'⟩ := dart_data s (d := d) (by omega)
  rw [hc] at h
  have := hs.edge_green e he h
  rcases hc' with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · left; rw [h1, h2]; exact this
  · right; rw [h1, h2]; exact ⟨this.2, this.1⟩

theorem ry_dart (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length)
    (h : s.dcol d = .red ∨ s.dcol d = .yellow) :
    s.vred[s.dtail d]! = true ∧ s.vred[s.dhead d]! = true := by
  obtain ⟨e, he, hc, hc'⟩ := dart_data s (d := d) (by omega)
  rw [hc] at h
  have := hs.edge_ry e he h
  rcases hc' with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · rw [h1, h2]; exact this
  · rw [h1, h2]; exact ⟨this.2, this.1⟩

theorem bp_dart (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length)
    (h : s.dcol d = .blue ∨ s.dcol d = .purple) :
    s.vred[s.dtail d]! = false ∧ s.vred[s.dhead d]! = false := by
  obtain ⟨e, he, hc, hc'⟩ := dart_data s (d := d) (by omega)
  rw [hc] at h
  have := hs.edge_bp e he h
  rcases hc' with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · rw [h1, h2]; exact this
  · rw [h1, h2]; exact ⟨this.2, this.1⟩

theorem act_lt (hs : WF s) : s.act < 2 * s.edges.length := by
  have := hs.edges_pos; have := hs.act_eq; omega

theorem act_tail_red (hs : WF s) : s.vred[s.dtail s.act]! = true := by
  rcases hs.green_dart hs.act_lt hs.act_green with h | h
  · exact h.1
  · exfalso
    have he := hs.act_eq
    have := hs.edges_pos
    obtain ⟨e, he', hc, hc'⟩ := dart_data s (d := s.act) (by omega)
    have hg := hs.edge_green e he' (by rw [← hc]; exact hs.act_green)
    rcases hc' with ⟨-, h1, h2⟩ | ⟨h0, -, -⟩
    · rw [h1] at h; rw [hg.1] at h; simp at h
    · omega

theorem act_head_blue (hs : WF s) : s.vred[s.dhead s.act]! = false := by
  have he := hs.act_eq
  have := hs.edges_pos
  obtain ⟨e, he', hc, hc'⟩ := dart_data s (d := s.act) (by omega)
  have hg := hs.edge_green e he' (by rw [← hc]; exact hs.act_green)
  rcases hc' with ⟨-, h1, h2⟩ | ⟨h0, -, -⟩
  · rw [h2]; exact hg.2
  · omega

end WF

/-! ### List helpers -/

theorem mem_bdry_iff (s : MullinTriangulation) (d : ℕ) :
    d ∈ s.bdry ↔ d = 1 ∨ d ∈ s.lst ∨ d = s.act ∨ d ∈ s.rst := by
  simp [MullinTriangulation.bdry]

theorem WF.bdry_lt {s : MullinTriangulation} (hs : WF s) {d : ℕ} (hd : d ∈ s.bdry) :
    d < 2 * s.edges.length := by
  rw [mem_bdry_iff] at hd
  have := hs.edges_pos
  rcases hd with rfl | h | rfl | h
  · omega
  · exact hs.lst_lt _ h
  · exact hs.act_lt
  · exact hs.rst_lt _ h

theorem wf_nodup_replace {α : Type*} {A M N B : List α} (h : (A ++ M ++ B).Nodup) (hN : N.Nodup)
    (hf : ∀ x ∈ N, x ∉ A ∧ x ∉ B) : (A ++ N ++ B).Nodup := by
  rw [List.nodup_append, List.nodup_append] at h ⊢
  obtain ⟨⟨hA, hM, hAM⟩, hB, hMB⟩ := h
  refine ⟨⟨hA, hN, ?_⟩, hB, ?_⟩
  · intro a ha b hb hab; subst hab; exact (hf _ hb).1 ha
  · intro a ha b hb hab
    subst hab
    simp only [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hMB a (List.mem_append_left _ ha) a hb rfl
    · exact (hf _ ha).2 hb
  
theorem wf_nodup_mid {α : Type*} {A M B : List α} (h : (A ++ M ++ B).Nodup) :
    ∀ x ∈ M, x ∉ A ∧ x ∉ B := by
  rw [List.nodup_append, List.nodup_append] at h
  obtain ⟨⟨_, _, hAM⟩, _, hMB⟩ := h
  intro x hx
  refine ⟨fun hA => hAM x hA x hx rfl, fun hB => hMB x (List.mem_append_right _ hx) x hB rfl⟩

theorem wf_isChain_congr_mem {α : Type*} {R R' : α → α → Prop} :
    ∀ {l : List α}, List.IsChain R l → (∀ a ∈ l, ∀ b ∈ l, R a b → R' a b) → List.IsChain R' l
  | [], _, _ => List.isChain_nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: l, h, hR => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨hR a (by simp) b (by simp) h.1,
      wf_isChain_congr_mem h.2 (fun x hx y hy hxy => hR x (by simp [hx]) y (by simp [hy]) hxy)⟩

theorem wf_chain_insert {α : Type*} {R R' : α → α → Prop} {a a' b x0 : α} {L0 : List α}
    (h : List.IsChain R (a :: x0 :: L0)) (hb : R' a' b) (hbx : R' b x0)
    (hcong : ∀ x ∈ x0 :: L0, ∀ y ∈ x0 :: L0, R x y → R' x y) :
    List.IsChain R' (a' :: b :: x0 :: L0) := by
  rw [List.isChain_cons_cons] at h
  rw [List.isChain_cons_cons, List.isChain_cons_cons]
  exact ⟨hb, hbx, wf_isChain_congr_mem h.2 hcong⟩

theorem wf_chain_swap {α : Type*} {R R' : α → α → Prop} {a a' x0 : α} {L0 : List α}
    (h : List.IsChain R (a :: x0 :: L0)) (hb : R' a' x0)
    (hcong : ∀ x ∈ x0 :: L0, ∀ y ∈ x0 :: L0, R x y → R' x y) :
    List.IsChain R' (a' :: x0 :: L0) := by
  rw [List.isChain_cons_cons] at h
  rw [List.isChain_cons_cons]
  exact ⟨hb, wf_isChain_congr_mem h.2 hcong⟩

theorem wf_chain_drop {α : Type*} {R R' : α → α → Prop} {a a' b x0 : α} {L0 : List α}
    (h : List.IsChain R (a :: b :: x0 :: L0)) (hb : R' a' x0)
    (hcong : ∀ x ∈ x0 :: L0, ∀ y ∈ x0 :: L0, R x y → R' x y) :
    List.IsChain R' (a' :: x0 :: L0) := by
  rw [List.isChain_cons_cons, List.isChain_cons_cons] at h
  rw [List.isChain_cons_cons]
  exact ⟨hb, wf_isChain_congr_mem h.2.2 hcong⟩

theorem wf_congL {s s' : MullinTriangulation} {n : ℕ} (hh : ∀ d < n, s'.dhead d = s.dhead d)
    (ht : ∀ d < n, s'.dtail d = s.dtail d) {l : List ℕ} (hl : ∀ x ∈ l, x < n) :
    ∀ x ∈ l, ∀ y ∈ l, s.dhead y = s.dtail x → s'.dhead y = s'.dtail x := by
  intro x hx y hy h
  rw [hh y (hl y hy), ht x (hl x hx)]; exact h

theorem wf_congR {s s' : MullinTriangulation} {n : ℕ} (hh : ∀ d < n, s'.dhead d = s.dhead d)
    (ht : ∀ d < n, s'.dtail d = s.dtail d) {l : List ℕ} (hl : ∀ x ∈ l, x < n) :
    ∀ x ∈ l, ∀ y ∈ l, s.dhead x = s.dtail y → s'.dhead x = s'.dtail y := by
  intro x hx y hy h
  rw [hh x (hl x hx), ht y (hl y hy)]; exact h

theorem WF.lst_one_lt {s : MullinTriangulation} (hs : WF s) :
    ∀ x ∈ s.lst ++ [1], x < 2 * s.edges.length := by
  have := hs.edges_pos
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact hs.lst_lt x hx
  · simp at hx; omega

theorem WF.rst_one_lt {s : MullinTriangulation} (hs : WF s) :
    ∀ x ∈ s.rst ++ [1], x < 2 * s.edges.length := by
  have := hs.edges_pos
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact hs.rst_lt x hx
  · simp at hx; omega

theorem WF.act_nmem {s : MullinTriangulation} (hs : WF s) :
    s.act ≠ 1 ∧ s.act ∉ s.lst ∧ s.act ∉ s.rst := by
  have h := wf_nodup_mid (A := [1] ++ s.lst.reverse) (M := [s.act]) (B := s.rst) hs.bdry_nodup s.act
    (by simp)
  simp at h
  tauto

theorem init_edges : MullinTriangulation.init.edges = [⟨.green, 0, 1, 0⟩] := rfl
theorem init_vred : MullinTriangulation.init.vred = [true, false] := rfl
theorem init_tris : MullinTriangulation.init.tris = [] := rfl
theorem init_act : MullinTriangulation.init.act = 0 := rfl
theorem init_lst : MullinTriangulation.init.lst = [] := rfl
theorem init_rst : MullinTriangulation.init.rst = [] := rfl

theorem init_wf : WF MullinTriangulation.init := by
  have h1 : MullinTriangulation.init.dcol 0 = .green := by
    simp [MullinTriangulation.dcol, init_edges]
  have h2 : MullinTriangulation.init.dtail 0 = 0 := by
    simp [MullinTriangulation.dtail, init_edges]
  have h3 : MullinTriangulation.init.dtail 1 = 1 := by
    simp [MullinTriangulation.dtail, init_edges]
  have h4 : MullinTriangulation.init.dhead 1 = 0 := by
    simp [MullinTriangulation.dhead, dartRev, h2]
  have h5 : MullinTriangulation.init.dhead 0 = 1 := by
    simp [MullinTriangulation.dhead, dartRev, h3]
  constructor <;>
    simp [MullinTriangulation.bdry, init_edges, init_vred, init_tris, init_act, init_lst, init_rst,
      h1, h2, h3, h4, h5]
  omega

end DirectedUST.Mullin
