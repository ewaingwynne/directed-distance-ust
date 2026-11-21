module

public import DirectedUST.Infrastructure.Mullin.Procedure.PopWF

/-!
# Lookup specifications for the Mullin procedure (packet P1)

For a well-formed `s : MullinTriangulation` (`WF s`) the frozen lookups with junk defaults
(`triOf`, `ng`, `redV`, `outD`, `phi`, `cycNext`, `nextFrom`) return genuine values:

* `triOf_mem`, `WF.triOf_eq_some`, `WF.triOf_eq_none_iff`: `triOf d = none ↔ d ∈ bdry`;
* `WF.tri_birth_mem`, `WF.tri_mem`: `tri j` is the triangle of birth `j`;
* `WF.ng_spec`: `ng t` is the unique non-green dart of a triangle;
* `WF.blue_tri_spec`: a blue/purple triangle has a unique red vertex `redV t` and a unique dart
  `outD t` leaving it, which is green;
* `WF.phi_spec`, `WF.phi_bdry_cons`, `WF.phi_bdry_last`, `WF.phi_one`, `WF.phi_act`,
  `WF.phi_lst_head`: the face permutation `phi`;
* `WF.nextFrom_stop`, `WF.nextFrom_cases`: for a dart `e` with red tail, `nextFrom e` is found
  within three rotations (`nextFrom_of_stop1/2/3` compute it from the first stop).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {s : MullinTriangulation}

/-! ### `triOf` -/

theorem triOf_mem {d : ℕ} {t : TTri} (h : s.triOf d = some t) : t ∈ s.tris ∧ d ∈ t.darts := by
  unfold MullinTriangulation.triOf at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have h2 := List.find?_some h
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem WF.tri_unique (hs : WF s) {t t' : TTri} {d : ℕ} (ht : t ∈ s.tris) (ht' : t' ∈ s.tris)
    (hd : d ∈ t.darts) (hd' : d ∈ t'.darts) : t = t' := by
  by_contra hne
  have h := hs.tri_nodup
  rw [List.nodup_flatMap] at h
  have := h.2.forall (R := Function.onFun List.Disjoint TTri.darts) ht ht' hne
  exact this hd hd'

theorem WF.triOf_eq_some (hs : WF s) {t : TTri} {d : ℕ} (ht : t ∈ s.tris) (hd : d ∈ t.darts) :
    s.triOf d = some t := by
  unfold MullinTriangulation.triOf
  have hsome : (s.tris.find? fun t => d == t.d1 || d == t.d2 || d == t.d3).isSome = true := by
    rw [List.find?_isSome]
    refine ⟨t, ht, ?_⟩
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd
    simp only [Bool.or_eq_true, beq_iff_eq]
    tauto
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 hsome
  rw [ht']
  have := triOf_mem (s := s) (d := d) (t := t') ht'
  rw [hs.tri_unique ht this.1 hd this.2]

theorem WF.triOf_eq_none_iff (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s.triOf d = none ↔ d ∈ s.bdry := by
  rw [hs.bdry_iff d hd]
  constructor
  · intro h hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨t, ht, hdt⟩ := hmem
    rw [hs.triOf_eq_some ht hdt] at h
    simp at h
  · intro h
    cases hh : s.triOf d with
    | none => rfl
    | some t =>
      exfalso
      obtain ⟨ht, hdt⟩ := triOf_mem hh
      exact h (List.mem_flatMap.2 ⟨t, ht, hdt⟩)

theorem WF.tri_birth_mem (hs : WF s) {t : TTri} (ht : t ∈ s.tris) :
    1 ≤ t.birth ∧ t.birth ≤ s.tris.length ∧ s.tri t.birth = t := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
  have h1 : (s.tris.map TTri.birth)[i]'(by simpa using hi) =
      (List.range' 1 s.tris.length)[i]'(by simpa using hi) := by
    congr 1; exact hs.tris_birth
  simp only [List.getElem_map, List.getElem_range'] at h1
  have hb : (s.tris[i]).birth = 1 + i := by simpa using h1
  refine ⟨by omega, by omega, ?_⟩
  unfold MullinTriangulation.tri
  rw [hb]
  simp [getElem!_pos s.tris i hi]

theorem WF.tri_mem (hs : WF s) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s.tris.length) :
    s.tri j ∈ s.tris ∧ (s.tri j).birth = j := by
  have hi : j - 1 < s.tris.length := by omega
  have hmem : s.tri j ∈ s.tris := by
    unfold MullinTriangulation.tri
    rw [getElem!_pos s.tris (j - 1) hi]; exact List.getElem_mem hi
  refine ⟨hmem, ?_⟩
  have := (hs.tri_birth_mem hmem).2.2
  -- `tri (tri j).birth = tri j`; compute the birth directly
  obtain ⟨i, hi', hij⟩ := List.mem_iff_getElem.1 hmem
  have h1' : (s.tris.map TTri.birth)[j - 1]'(by simpa using hi) =
      (List.range' 1 s.tris.length)[j - 1]'(by simpa using hi) := by
    congr 1; exact hs.tris_birth
  simp only [List.getElem_map, List.getElem_range'] at h1'
  unfold MullinTriangulation.tri
  rw [getElem!_pos s.tris (j - 1) hi]
  simp at h1'
  omega

/-! ### Triangle colour data -/

/-- Colour constraints of one dart from a vertex of colour `v` to a vertex of colour `w`
(property (1): green joins a red and a blue vertex, red/yellow two red, blue/purple two blue). -/
def DartOK (c : EdgeColor) (v w : Bool) : Prop :=
  (c = .green → v ≠ w) ∧ ((c = .red ∨ c = .yellow) → v = true ∧ w = true) ∧
    ((c = .blue ∨ c = .purple) → v = false ∧ w = false)

/-- Colour data of a triangle `a → b → c → a` with darts of colours `c1 c2 c3` and vertex colours
`va vb vc`: every dart is `DartOK` and exactly one dart is not green. -/
def TriValid (c1 c2 c3 : EdgeColor) (va vb vc : Bool) : Prop :=
  DartOK c1 va vb ∧ DartOK c2 vb vc ∧ DartOK c3 vc va ∧
  ((c1 ≠ .green ∧ c2 = .green ∧ c3 = .green) ∨ (c1 = .green ∧ c2 ≠ .green ∧ c3 = .green) ∨
    (c1 = .green ∧ c2 = .green ∧ c3 ≠ .green))

theorem WF.dart_ok (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length) :
    DartOK (s.dcol d) (s.vred[s.dtail d]!) (s.vred[s.dhead d]!) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hs.green_dart hd h with h | h <;> rw [h.1, h.2] <;> simp
  · exact hs.ry_dart hd h
  · exact hs.bp_dart hd h

theorem WF.tri_valid (hs : WF s) {t : TTri} (ht : t ∈ s.tris) :
    TriValid (s.dcol t.d1) (s.dcol t.d2) (s.dcol t.d3) (s.vred[s.dtail t.d1]!)
      (s.vred[s.dtail t.d2]!) (s.vred[s.dtail t.d3]!) := by
  have hl := hs.tri_lt t ht
  have h1 := hl t.d1 (by simp [TTri.darts])
  have h2 := hl t.d2 (by simp [TTri.darts])
  have h3 := hl t.d3 (by simp [TTri.darts])
  obtain ⟨c1, c2, c3⟩ := hs.tri_close t ht
  have o1 := hs.dart_ok h1
  have o2 := hs.dart_ok h2
  have o3 := hs.dart_ok h3
  rw [c1] at o1
  rw [c2] at o2
  rw [c3] at o3
  refine ⟨o1, o2, o3, ?_⟩
  have hng := hs.tri_ng t ht
  simp only [TTri.darts, List.filter] at hng
  cases e1 : (s.dcol t.d1 != EdgeColor.green) <;> cases e2 : (s.dcol t.d2 != EdgeColor.green) <;>
    cases e3 : (s.dcol t.d3 != EdgeColor.green) <;> simp [e1, e2, e3] at hng <;>
    simp_all [bne_iff_ne]

local instance instFintypeEdgeColorProc : Fintype EdgeColor :=
  ⟨{.red, .yellow, .blue, .purple, .green}, fun x => by cases x <;> decide⟩

instance (c : EdgeColor) (v w : Bool) : Decidable (DartOK c v w) := by
  unfold DartOK; infer_instance

instance (c1 c2 c3 : EdgeColor) (va vb vc : Bool) : Decidable (TriValid c1 c2 c3 va vb vc) := by
  unfold TriValid; infer_instance

theorem TriValid.ry_green_pair (c1 c2 c3 : EdgeColor) (va vb vc : Bool)
    (h : TriValid c1 c2 c3 va vb vc)
    (hry : (c1 = .red ∨ c1 = .yellow) ∨ (c2 = .red ∨ c2 = .yellow) ∨ (c3 = .red ∨ c3 = .yellow)) :
    (c1 = .green → c2 = .green → vb = false) ∧ (c2 = .green → c3 = .green → vc = false) ∧
      (c3 = .green → c1 = .green → va = false) := by
  revert c1 c2 c3 va vb vc
  decide

theorem TriValid.blue_one_red (c1 c2 c3 : EdgeColor) (va vb vc : Bool)
    (h : TriValid c1 c2 c3 va vb vc)
    (hbl : ¬((c1 = .red ∨ c1 = .yellow) ∨ (c2 = .red ∨ c2 = .yellow) ∨ (c3 = .red ∨ c3 = .yellow))) :
    (va = true ∧ vb = false ∧ vc = false ∧ c1 = .green) ∨
    (va = false ∧ vb = true ∧ vc = false ∧ c2 = .green) ∨
    (va = false ∧ vb = false ∧ vc = true ∧ c3 = .green) := by
  revert h hbl
  cases c1 <;> cases c2 <;> cases c3 <;> cases va <;> cases vb <;> cases vc <;> decide

theorem WF.tri_tails_ne (hs : WF s) {t : TTri} (ht : t ∈ s.tris) :
    s.dtail t.d1 ≠ s.dtail t.d2 ∧ s.dtail t.d2 ≠ s.dtail t.d3 ∧ s.dtail t.d3 ≠ s.dtail t.d1 := by
  have hl := hs.tri_lt t ht
  obtain ⟨c1, c2, c3⟩ := hs.tri_close t ht
  have h1 := hs.dtail_ne_dhead (hl t.d1 (by simp [TTri.darts]))
  have h2 := hs.dtail_ne_dhead (hl t.d2 (by simp [TTri.darts]))
  have h3 := hs.dtail_ne_dhead (hl t.d3 (by simp [TTri.darts]))
  rw [c1] at h1; rw [c2] at h2; rw [c3] at h3
  exact ⟨h1, h2, h3⟩

theorem WF.ng_spec (hs : WF s) {t : TTri} (ht : t ∈ s.tris) :
    s.ng t ∈ t.darts ∧ s.dcol (s.ng t) ≠ .green ∧
      ∀ d ∈ t.darts, s.dcol d ≠ .green → d = s.ng t := by
  have hlen := hs.tri_ng t ht
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
  have hmem : ∀ d, d ∈ t.darts ∧ (s.dcol d != .green) = true ↔ d = a := by
    intro d
    have : d ∈ t.darts.filter (fun d => s.dcol d != .green) ↔
        d ∈ t.darts ∧ (s.dcol d != .green) = true := List.mem_filter
    rw [ha] at this
    simpa using this.symm
  have haa := (hmem a).2 rfl
  have hsome : (t.darts.find? fun d => s.dcol d != .green).isSome = true := by
    rw [List.find?_isSome]; exact ⟨a, haa.1, haa.2⟩
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 hsome
  have hng : s.ng t = a' := by
    unfold MullinTriangulation.ng; rw [ha']; rfl
  have h1 := List.mem_of_find?_eq_some ha'
  have h2 := List.find?_some ha'
  have hpa : a' = a := (hmem a').1 ⟨h1, h2⟩
  rw [hng, hpa]
  refine ⟨haa.1, by simpa using haa.2, fun d hd hne => ?_⟩
  exact (hmem d).1 ⟨hd, by simpa using hne⟩

theorem WF.blue_tri_spec (hs : WF s) {t : TTri} (ht : t ∈ s.tris) (hb : s.isBlueTri t = true) :
    s.vred[s.redV t]! = true ∧ s.outD t ∈ t.darts ∧ s.dtail (s.outD t) = s.redV t ∧
      s.dcol (s.outD t) = .green ∧ (∀ d ∈ t.darts, s.dtail d = s.redV t → d = s.outD t) ∧
      (s.dcol (s.ng t) = .blue ∨ s.dcol (s.ng t) = .purple) ∧
      (∀ d ∈ t.darts, s.vred[s.dtail d]! = true → s.dtail d = s.redV t) := by
  obtain ⟨hng1, hng2, hng3⟩ := hs.ng_spec ht
  have hnry : s.isRY (s.ng t) = false := by
    unfold MullinTriangulation.isBlueTri at hb
    simpa using hb
  have hcol : s.dcol (s.ng t) = .blue ∨ s.dcol (s.ng t) = .purple := by
    unfold MullinTriangulation.isRY at hnry
    have hl := hs.tri_lt t ht
    have hd := hs.dart_ok (hl _ hng1)
    generalize s.dcol (s.ng t) = c at *
    cases c <;> simp_all [DartOK]
  have hnoRY : ¬((s.dcol t.d1 = .red ∨ s.dcol t.d1 = .yellow) ∨
      (s.dcol t.d2 = .red ∨ s.dcol t.d2 = .yellow) ∨ (s.dcol t.d3 = .red ∨ s.dcol t.d3 = .yellow)) := by
    intro h
    have key : ∀ d ∈ t.darts, (s.dcol d = .red ∨ s.dcol d = .yellow) → False := by
      intro d hd hry
      have : d = s.ng t := hng3 d hd (by rcases hry with h | h <;> rw [h] <;> decide)
      rw [this] at hry
      rcases hcol with h' | h' <;> rcases hry with h'' | h'' <;> rw [h'] at h'' <;> exact absurd h'' (by decide)
    rcases h with h | h | h
    · exact key t.d1 (by simp [TTri.darts]) h
    · exact key t.d2 (by simp [TTri.darts]) h
    · exact key t.d3 (by simp [TTri.darts]) h
  have hv := (hs.tri_valid ht)
  have hone := TriValid.blue_one_red _ _ _ _ _ _ hv hnoRY
  obtain ⟨n12, n23, n31⟩ := hs.tri_tails_ne ht
  have hmemd : ∀ d ∈ t.darts, d = t.d1 ∨ d = t.d2 ∨ d = t.d3 := by
    intro d hd; simpa [TTri.darts] using hd
  rcases hone with ⟨ha, hb', hc, hg⟩ | ⟨ha, hb', hc, hg⟩ | ⟨ha, hb', hc, hg⟩
  · have hr : s.redV t = s.dtail t.d1 := by
      unfold MullinTriangulation.redV
      simp only [TTri.darts, List.map_cons, List.map_nil, List.find?, ha]
      rfl
    have ho : s.outD t = t.d1 := by
      unfold MullinTriangulation.outD; rw [hr]
      simp [TTri.darts, List.find?]
    refine ⟨by rw [hr]; exact ha, by rw [ho]; simp [TTri.darts], by rw [ho, hr], by rw [ho]; exact hg,
      fun d hd hdt => ?_, hcol, fun d hd hv => ?_⟩
    · rw [ho]
      rcases hmemd d hd with rfl | rfl | rfl
      · rfl
      · exact absurd (hr ▸ hdt) (Ne.symm n12)
      · exact absurd (hr ▸ hdt) n31
    · rw [hr]
      rcases hmemd d hd with rfl | rfl | rfl
      · rfl
      · rw [hb'] at hv; exact absurd hv (by decide)
      · rw [hc] at hv; exact absurd hv (by decide)
  · have hr : s.redV t = s.dtail t.d2 := by
      unfold MullinTriangulation.redV
      simp only [TTri.darts, List.map_cons, List.map_nil, List.find?, ha, hb']
      rfl
    have ho : s.outD t = t.d2 := by
      unfold MullinTriangulation.outD; rw [hr]
      simp [TTri.darts, List.find?, n12]
    refine ⟨by rw [hr]; exact hb', by rw [ho]; simp [TTri.darts], by rw [ho, hr], by rw [ho]; exact hg,
      fun d hd hdt => ?_, hcol, fun d hd hv => ?_⟩
    · rw [ho]
      rcases hmemd d hd with rfl | rfl | rfl
      · exact absurd (hr ▸ hdt) n12
      · rfl
      · exact absurd (hr ▸ hdt) (Ne.symm n23)
    · rw [hr]
      rcases hmemd d hd with rfl | rfl | rfl
      · rw [ha] at hv; exact absurd hv (by decide)
      · rfl
      · rw [hc] at hv; exact absurd hv (by decide)
  · have hr : s.redV t = s.dtail t.d3 := by
      unfold MullinTriangulation.redV
      simp only [TTri.darts, List.map_cons, List.map_nil, List.find?, ha, hb', hc]
      rfl
    have ho : s.outD t = t.d3 := by
      unfold MullinTriangulation.outD; rw [hr]
      have e2 : (s.dtail t.d2 == s.dtail t.d3) = false := by simpa using n23
      have e1 : (s.dtail t.d1 == s.dtail t.d3) = false := by simpa using n31.symm
      simp [TTri.darts, List.find?, e1, e2]
    refine ⟨by rw [hr]; exact hc, by rw [ho]; simp [TTri.darts], by rw [ho, hr], by rw [ho]; exact hg,
      fun d hd hdt => ?_, hcol, fun d hd hv => ?_⟩
    · rw [ho]
      rcases hmemd d hd with rfl | rfl | rfl
      · exact absurd (hr ▸ hdt) n31.symm
      · exact absurd (hr ▸ hdt) n23
      · rfl
    · rw [hr]
      rcases hmemd d hd with rfl | rfl | rfl
      · rw [ha] at hv; exact absurd hv (by decide)
      · rw [hb'] at hv; exact absurd hv (by decide)
      · rfl

/-! ### The boundary cycle and `cycNext` -/

theorem cycNext_getElem {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    cycNext l l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  unfold cycNext
  have h : l.findIdx (· == l[i]) = i := hnd.idxOf_getElem i hi
  rw [h]
  exact getElem!_pos l _ (Nat.mod_lt _ (by omega))

theorem WF.bdry_chain (hs : WF s) :
    List.IsChain (fun a b => s.dhead a = s.dtail b) (s.bdry ++ [1]) := by
  have h1 : List.IsChain (fun a b => s.dhead a = s.dtail b) (s.act :: (s.lst ++ [1])).reverse :=
    List.isChain_reverse.2 hs.lchain
  have h1' : List.IsChain (fun a b => s.dhead a = s.dtail b) ((1 :: s.lst.reverse) ++ [s.act]) := by
    simpa using h1
  have h2 := hs.rchain
  have : (s.bdry ++ [1]) = ((1 :: s.lst.reverse) ++ [s.act]) ++ (s.rst ++ [1]) := by
    simp [MullinTriangulation.bdry]
  rw [this]
  have h3 := List.IsChain.append_overlap (l₁ := 1 :: s.lst.reverse) (l₂ := [s.act])
    (l₃ := s.rst ++ [1]) h1' (by simpa using h2) (by simp)
  simpa using h3

theorem WF.cycNext_bdry (hs : WF s) {d : ℕ} (hd : d ∈ s.bdry) :
    cycNext s.bdry d ∈ s.bdry ∧ s.dtail (cycNext s.bdry d) = s.dhead d := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
  rw [cycNext_getElem hs.bdry_nodup hi]
  have hmem := List.getElem_mem (Nat.mod_lt (i + 1) (by omega : 0 < s.bdry.length))
  refine ⟨hmem, ?_⟩
  have hch := List.isChain_iff_getElem.1 hs.bdry_chain i (by simp; omega)
  have h0 : s.bdry[0]'(by omega) = 1 := by simp [MullinTriangulation.bdry]
  by_cases hlast : i + 1 < s.bdry.length
  · have hmod : (i + 1) % s.bdry.length = i + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hch
    exact hch.symm
  · have hn : i + 1 = s.bdry.length := by omega
    have hmod : (i + 1) % s.bdry.length = 0 := by rw [hn]; exact Nat.mod_self _
    simp only [hmod]
    rw [h0]
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at hch
    have : (i + 1 - s.bdry.length) = 0 := by omega
    simpa [this] using hch.symm

theorem cycNext_cons_cons {A B : List ℕ} {a b : ℕ} (hnd : (A ++ a :: b :: B).Nodup) :
    cycNext (A ++ a :: b :: B) a = b := by
  have hi : A.length < (A ++ a :: b :: B).length := by simp
  have := cycNext_getElem hnd hi
  have e1 : (A ++ a :: b :: B)[A.length]'hi = a := by simp
  rw [e1] at this
  have hl : A.length + 1 < (A ++ a :: b :: B).length := by simp
  have hm : (A.length + 1) % (A ++ a :: b :: B).length = A.length + 1 := Nat.mod_eq_of_lt hl
  rw [this]
  have key : ∀ k (hk : k < (A ++ a :: b :: B).length), k = A.length + 1 →
      (A ++ a :: b :: B)[k] = b := by
    intro k hk h; subst h; simp
  exact key _ _ hm

theorem cycNext_last {A : List ℕ} {a : ℕ} (hnd : (A ++ [a]).Nodup) :
    cycNext (A ++ [a]) a = (A ++ [a])[0]'(by simp) := by
  have hi : A.length < (A ++ [a]).length := by simp
  have := cycNext_getElem hnd hi
  have e1 : (A ++ [a])[A.length]'hi = a := by simp
  rw [e1] at this
  rw [this]
  have : (A.length + 1) % (A ++ [a]).length = 0 := by simp
  simp [this]

theorem WF.phi_of_tri (_hs : WF s) {d : ℕ} {t : TTri} (h : s.triOf d = some t) :
    s.phi d = (if d == t.d1 then t.d2 else if d == t.d2 then t.d3 else t.d1) := by
  unfold MullinTriangulation.phi; rw [h]

theorem WF.phi_of_bdry (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length) (h : d ∈ s.bdry) :
    s.phi d = cycNext s.bdry d := by
  unfold MullinTriangulation.phi
  rw [(hs.triOf_eq_none_iff hd).2 h]

theorem WF.phi_spec (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s.phi d < 2 * s.edges.length ∧ s.dtail (s.phi d) = s.dhead d := by
  cases htri : s.triOf d with
  | none =>
    have hb := (hs.triOf_eq_none_iff hd).1 htri
    rw [hs.phi_of_bdry hd hb]
    obtain ⟨h1, h2⟩ := hs.cycNext_bdry hb
    exact ⟨hs.bdry_lt h1, h2⟩
  | some t =>
    obtain ⟨ht, hdt⟩ := triOf_mem htri
    rw [hs.phi_of_tri htri]
    simp only [beq_iff_eq]
    obtain ⟨c1, c2, c3⟩ := hs.tri_close t ht
    have hl := hs.tri_lt t ht
    have l1 := hl t.d1 (by simp [TTri.darts])
    have l2 := hl t.d2 (by simp [TTri.darts])
    have l3 := hl t.d3 (by simp [TTri.darts])
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hdt
    by_cases e1 : d = t.d1
    · simp only [e1, ↓reduceIte]; exact ⟨l2, c1.symm⟩
    · simp only [e1, ↓reduceIte]
      by_cases e2 : d = t.d2
      · simp only [e2, ↓reduceIte]; exact ⟨l3, c2.symm⟩
      · simp only [e2, ↓reduceIte]
        have e3 : d = t.d3 := by tauto
        exact ⟨l1, by rw [e3]; exact c3.symm⟩

/-- The face permutation is a permutation of the darts in a triangle: next dart in `t`. -/
theorem WF.phi_mem_tri (hs : WF s) {d : ℕ} {t : TTri} (h : s.triOf d = some t) :
    s.phi d ∈ t.darts := by
  obtain ⟨ht, hdt⟩ := triOf_mem h
  rw [hs.phi_of_tri h]
  simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hdt ⊢
  split_ifs <;> simp

theorem WF.phi_mem_bdry (hs : WF s) {d : ℕ} (hd : d ∈ s.bdry) : s.phi d ∈ s.bdry := by
  rw [hs.phi_of_bdry (hs.bdry_lt hd) hd]
  exact (hs.cycNext_bdry hd).1

theorem WF.phi_bdry_cons (hs : WF s) {A B : List ℕ} {a b : ℕ}
    (h : s.bdry = A ++ a :: b :: B) : s.phi a = b := by
  have ha : a ∈ s.bdry := by rw [h]; simp
  rw [hs.phi_of_bdry (hs.bdry_lt ha) ha, h]
  exact cycNext_cons_cons (h ▸ hs.bdry_nodup)

theorem WF.phi_bdry_last (hs : WF s) {A : List ℕ} {a : ℕ} (h : s.bdry = A ++ [a]) :
    s.phi a = 1 := by
  have ha : a ∈ s.bdry := by rw [h]; simp
  rw [hs.phi_of_bdry (hs.bdry_lt ha) ha, h]
  rw [cycNext_last (h ▸ hs.bdry_nodup)]
  have : s.bdry[0]'(by rw [h]; simp) = 1 := by simp [MullinTriangulation.bdry]
  simpa [h] using this

/-! ### `nextFrom` -/

theorem dartRev_lt {n d : ℕ} (hd : d < 2 * n) : dartRev d < 2 * n := by
  unfold dartRev; split_ifs <;> omega

theorem dcol_dartRev (s : MullinTriangulation) (d : ℕ) : s.dcol (dartRev d) = s.dcol d := by
  simp [MullinTriangulation.dcol, dartRev_div]

theorem dartRev_ne (d : ℕ) : dartRev d ≠ d := by
  unfold dartRev; split_ifs <;> omega

/-- One probe of `nextFromAux`: the dart `e1` is returned (as an `M̄`-dart) if its corner is
inside a blue/purple triangle (the half edge of the triangle), or if it is a red/yellow dart. -/
def _root_.DirectedUST.MullinTriangulation.nfStop (s : MullinTriangulation) (e1 : ℕ) : Option MDart :=
  match s.triOf e1 with
  | some t => if s.isBlueTri t then some (Sum.inr t.birth) else
      if s.isRY e1 then some (Sum.inl e1) else none
  | none => if s.isRY e1 then some (Sum.inl e1) else none

theorem nextFromAux_succ (s : MullinTriangulation) (f e : ℕ) :
    s.nextFromAux (f + 1) e = match s.nfStop (s.rotCW e) with
      | some r => r
      | none => s.nextFromAux f (s.rotCW e) := by
  rw [MullinTriangulation.nextFromAux]
  unfold MullinTriangulation.nfStop
  cases h : s.triOf (s.rotCW e) with
  | none => by_cases h2 : s.isRY (s.rotCW e) = true <;> simp [h, h2]
  | some t =>
    by_cases h1 : s.isBlueTri t = true
    · simp [h, h1]
    · by_cases h2 : s.isRY (s.rotCW e) = true <;> simp_all

theorem nfStop_eq_none_iff (s : MullinTriangulation) (e1 : ℕ) :
    s.nfStop e1 = none ↔ s.isRY e1 = false ∧ ∀ t, s.triOf e1 = some t → s.isBlueTri t = false := by
  unfold MullinTriangulation.nfStop
  cases h : s.triOf e1 with
  | none => by_cases h2 : s.isRY e1 = true <;> simp [h2]
  | some t =>
    by_cases h1 : s.isBlueTri t = true <;> by_cases h2 : s.isRY e1 = true <;> simp_all

theorem nextFrom_of_stop1 (s : MullinTriangulation) (e : ℕ) {r : MDart}
    (h1 : s.nfStop (s.rotCW e) = some r) : s.nextFrom e = r := by
  unfold MullinTriangulation.nextFrom MullinTriangulation.fuel
  rw [show 2 * s.edges.length + 3 = (2 * s.edges.length + 2) + 1 from rfl, nextFromAux_succ, h1]

theorem nextFrom_of_stop2 (s : MullinTriangulation) (e : ℕ) {r : MDart}
    (h1 : s.nfStop (s.rotCW e) = none) (h2 : s.nfStop (s.rotCW (s.rotCW e)) = some r) :
    s.nextFrom e = r := by
  unfold MullinTriangulation.nextFrom MullinTriangulation.fuel
  rw [show 2 * s.edges.length + 3 = (2 * s.edges.length + 1) + 1 + 1 from rfl, nextFromAux_succ,
    h1, nextFromAux_succ, h2]

theorem nextFrom_of_stop3 (s : MullinTriangulation) (e : ℕ) {r : MDart}
    (h1 : s.nfStop (s.rotCW e) = none) (h2 : s.nfStop (s.rotCW (s.rotCW e)) = none)
    (h3 : s.nfStop (s.rotCW (s.rotCW (s.rotCW e))) = some r) : s.nextFrom e = r := by
  unfold MullinTriangulation.nextFrom MullinTriangulation.fuel
  rw [show 2 * s.edges.length + 3 = (2 * s.edges.length) + 1 + 1 + 1 from rfl, nextFromAux_succ,
    h1, nextFromAux_succ, h2, nextFromAux_succ, h3]

/-! #### The rotation at a vertex -/

theorem WF.rotCW_spec (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s.rotCW d < 2 * s.edges.length ∧ s.dtail (s.rotCW d) = s.dtail d := by
  have hr := dartRev_lt hd
  obtain ⟨h1, h2⟩ := hs.phi_spec hr
  refine ⟨h1, ?_⟩
  unfold MullinTriangulation.rotCW
  rw [h2]
  simp [MullinTriangulation.dhead, dartRev_dartRev]

theorem WF.green_of_none (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length)
    (hred : s.vred[s.dtail d]! = true) (hn : s.nfStop d = none) : s.dcol d = .green := by
  rw [nfStop_eq_none_iff] at hn
  have h1 := hn.1
  unfold MullinTriangulation.isRY at h1
  have hbp := hs.bp_dart hd
  generalize s.dcol d = c at *
  cases c <;> simp_all

/-- In a non-blue (red/yellow) triangle a green--green corner is at a blue vertex. -/
theorem WF.corner_tri (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length) {t : TTri}
    (hred : s.vred[s.dtail d]! = true) (hg : s.dcol d = .green)
    (ht : s.triOf (dartRev d) = some t) (hn : s.nfStop (s.rotCW d) = none) : False := by
  obtain ⟨htm, hdt⟩ := triOf_mem ht
  have hphi := hs.phi_mem_tri ht
  have hr := (hs.rotCW_spec hd)
  have hd'lt := hr.1
  have hred' : s.vred[s.dtail (s.rotCW d)]! = true := by rw [hr.2]; exact hred
  have hg' := hs.green_of_none hd'lt hred' hn
  have htri' : s.triOf (s.rotCW d) = some t := hs.triOf_eq_some htm hphi
  rw [nfStop_eq_none_iff] at hn
  have hnb := hn.2 t htri'
  -- ng t is red/yellow
  obtain ⟨hng1, hng2, hng3⟩ := hs.ng_spec htm
  have hryng : s.isRY (s.ng t) = true := by
    unfold MullinTriangulation.isBlueTri at hnb
    simpa using hnb
  have hry3 : (s.dcol (s.ng t) = .red ∨ s.dcol (s.ng t) = .yellow) := by
    unfold MullinTriangulation.isRY at hryng
    simpa using hryng
  have hv := hs.tri_valid htm
  have hex : (s.dcol t.d1 = .red ∨ s.dcol t.d1 = .yellow) ∨
      (s.dcol t.d2 = .red ∨ s.dcol t.d2 = .yellow) ∨ (s.dcol t.d3 = .red ∨ s.dcol t.d3 = .yellow) := by
    have : s.ng t = t.d1 ∨ s.ng t = t.d2 ∨ s.ng t = t.d3 := by
      simpa [TTri.darts] using hng1
    rcases this with h | h | h <;> rw [h] at hry3 <;> tauto
  obtain ⟨p1, p2, p3⟩ := TriValid.ry_green_pair _ _ _ _ _ _ hv hex
  have hrg : s.dcol (dartRev d) = .green := by rw [dcol_dartRev]; exact hg
  have hdd' : s.rotCW d = (if dartRev d = t.d1 then t.d2 else if dartRev d = t.d2 then t.d3
      else t.d1) := by
    unfold MullinTriangulation.rotCW; rw [hs.phi_of_tri ht]; simp only [beq_iff_eq]
  simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hdt
  by_cases e1 : dartRev d = t.d1
  · simp only [e1, ↓reduceIte] at hdd'
    rw [hdd'] at hg' hred'
    rw [e1] at hrg
    have := p1 hrg hg'
    rw [hred'] at this; simp at this
  · simp only [e1, ↓reduceIte] at hdd'
    by_cases e2 : dartRev d = t.d2
    · simp only [e2, ↓reduceIte] at hdd'
      rw [hdd'] at hg' hred'
      rw [e2] at hrg
      have := p2 hrg hg'
      rw [hred'] at this; simp at this
    · simp only [e2, ↓reduceIte] at hdd'
      have e3 : dartRev d = t.d3 := by tauto
      rw [hdd'] at hg' hred'
      rw [e3] at hrg
      have := p3 hrg hg'
      rw [hred'] at this; simp at this

theorem cycNext_two {l : List ℕ} (hnd : l.Nodup) {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (h1 : cycNext l a = b) (h2 : cycNext l b = a) : l.length = 2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  rw [cycNext_getElem hnd hi] at h1
  rw [cycNext_getElem hnd hj] at h2
  have e1 : (i + 1) % l.length = j := (hnd.getElem_inj_iff.1 h1)
  have e2 : (j + 1) % l.length = i := (hnd.getElem_inj_iff.1 h2)
  have hij : i ≠ j := fun h => hab (by subst h; rfl)
  by_cases hc : i + 1 < l.length
  · rw [Nat.mod_eq_of_lt hc] at e1
    subst e1
    by_cases hc2 : i + 1 + 1 < l.length
    · rw [Nat.mod_eq_of_lt hc2] at e2; omega
    · have : i + 1 + 1 = l.length := by omega
      rw [this, Nat.mod_self] at e2
      omega
  · have hn : i + 1 = l.length := by omega
    rw [hn, Nat.mod_self] at e1
    subst e1
    have : 1 % l.length = i := by simpa using e2
    have hl2 : 2 ≤ l.length := by omega
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem WF.not_three_none (hs : WF s) (hE : 2 ≤ s.edges.length) {e : ℕ}
    (he : e < 2 * s.edges.length) (hred : s.vred[s.dtail e]! = true) :
    ¬ (s.nfStop (s.rotCW e) = none ∧ s.nfStop (s.rotCW (s.rotCW e)) = none ∧
      s.nfStop (s.rotCW (s.rotCW (s.rotCW e))) = none) := by
  rintro ⟨n1, n2, n3⟩
  obtain ⟨l1, t1⟩ := hs.rotCW_spec he
  obtain ⟨l2, t2⟩ := hs.rotCW_spec l1
  obtain ⟨l3, t3⟩ := hs.rotCW_spec l2
  have r1 : s.vred[s.dtail (s.rotCW e)]! = true := by rw [t1]; exact hred
  have r2 : s.vred[s.dtail (s.rotCW (s.rotCW e))]! = true := by rw [t2, t1]; exact hred
  have g1 := hs.green_of_none l1 r1 n1
  have g2 := hs.green_of_none l2 r2 n2
  -- no triangle corners
  have c1 : s.triOf (dartRev (s.rotCW e)) = none := by
    cases h : s.triOf (dartRev (s.rotCW e)) with
    | none => rfl
    | some t => exact (hs.corner_tri l1 r1 g1 h n2).elim
  have c2 : s.triOf (dartRev (s.rotCW (s.rotCW e))) = none := by
    cases h : s.triOf (dartRev (s.rotCW (s.rotCW e))) with
    | none => rfl
    | some t => exact (hs.corner_tri l2 r2 g2 h n3).elim
  have b1 := (hs.triOf_eq_none_iff (dartRev_lt l1)).1 c1
  have b2 := (hs.triOf_eq_none_iff (dartRev_lt l2)).1 c2
  have p2 : s.rotCW (s.rotCW e) = cycNext s.bdry (dartRev (s.rotCW e)) := by
    unfold MullinTriangulation.rotCW
    exact hs.phi_of_bdry (dartRev_lt l1) b1
  have p3 : s.rotCW (s.rotCW (s.rotCW e)) = cycNext s.bdry (dartRev (s.rotCW (s.rotCW e))) := by
    conv_lhs => unfold MullinTriangulation.rotCW
    exact hs.phi_of_bdry (dartRev_lt l2) b2
  have m2 : s.rotCW (s.rotCW e) ∈ s.bdry := by rw [p2]; exact (hs.cycNext_bdry b1).1
  have m3 : s.rotCW (s.rotCW (s.rotCW e)) ∈ s.bdry := by rw [p3]; exact (hs.cycNext_bdry b2).1
  have heq : s.rotCW (s.rotCW (s.rotCW e)) = s.rotCW (s.rotCW e) :=
    (List.inj_on_of_nodup_map hs.bdry_vert_nodup m3 m2 (by rw [t3, t2])).symm.symm
  -- digon
  set a := s.rotCW (s.rotCW e) with ha
  have hb : dartRev a ∈ s.bdry := b2
  have h1 : cycNext s.bdry (dartRev a) = a := by rw [← p3, heq]
  obtain ⟨hm, ht⟩ := hs.cycNext_bdry m2
  have h2 : cycNext s.bdry a = dartRev a := by
    refine List.inj_on_of_nodup_map hs.bdry_vert_nodup hm hb ?_
    rw [ht]
    simp [MullinTriangulation.dhead, dartRev_dartRev]
  have hlen := cycNext_two hs.bdry_nodup m2 hb (dartRev_ne a).symm h2 h1
  have hbd : s.bdry = [1, s.act] := by
    have hl : s.bdry.length = 1 + s.lst.length + 1 + s.rst.length := by
      simp [MullinTriangulation.bdry]; omega
    have h0 : s.lst = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h0' : s.rst = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [MullinTriangulation.bdry, h0, h0']
  rw [hbd] at m2 hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m2 hb
  have hact := hs.act_eq
  have hrev1 : dartRev 1 = 0 := by unfold dartRev; simp
  have hrev0 : ∀ d, dartRev d = 1 → d = 0 := by intro d; unfold dartRev; split_ifs <;> omega
  rcases m2 with h | h
  · rw [h, hrev1] at hb
    rcases hb with h' | h' <;> omega
  · rw [h] at hb
    rcases hb with h' | h'
    · have := hrev0 _ h'; omega
    · exact (dartRev_ne _ h')

theorem WF.nextFrom_stop (hs : WF s) (hE : 2 ≤ s.edges.length) {e : ℕ}
    (he : e < 2 * s.edges.length) (hred : s.vred[s.dtail e]! = true) :
    (∃ r, s.nfStop (s.rotCW e) = some r ∧ s.nextFrom e = r) ∨
    (s.nfStop (s.rotCW e) = none ∧ ∃ r, s.nfStop (s.rotCW (s.rotCW e)) = some r ∧
      s.nextFrom e = r) ∨
    (s.nfStop (s.rotCW e) = none ∧ s.nfStop (s.rotCW (s.rotCW e)) = none ∧
      ∃ r, s.nfStop (s.rotCW (s.rotCW (s.rotCW e))) = some r ∧ s.nextFrom e = r) := by
  have hn := hs.not_three_none hE he hred
  cases h1 : s.nfStop (s.rotCW e) with
  | some r => exact Or.inl ⟨r, rfl, nextFrom_of_stop1 s e h1⟩
  | none =>
    cases h2 : s.nfStop (s.rotCW (s.rotCW e)) with
    | some r => exact Or.inr (Or.inl ⟨rfl, r, rfl, nextFrom_of_stop2 s e h1 h2⟩)
    | none =>
      cases h3 : s.nfStop (s.rotCW (s.rotCW (s.rotCW e))) with
      | some r => exact Or.inr (Or.inr ⟨rfl, rfl, r, rfl, nextFrom_of_stop3 s e h1 h2 h3⟩)
      | none => exact (hn ⟨h1, h2, h3⟩).elim

/-- What `nextFrom` returns: a red/yellow dart or the half edge of a blue/purple triangle at the
(red) tail of `e`. -/
theorem WF.nextFrom_cases (hs : WF s) (hE : 2 ≤ s.edges.length) {e : ℕ}
    (he : e < 2 * s.edges.length) (hred : s.vred[s.dtail e]! = true) :
    (∃ d, s.nextFrom e = Sum.inl d ∧ d < 2 * s.edges.length ∧ s.isRY d = true ∧
        s.dtail d = s.dtail e) ∨
    (∃ t ∈ s.tris, s.nextFrom e = Sum.inr t.birth ∧ s.isBlueTri t = true ∧
        s.redV t = s.dtail e) := by
  -- the three probes
  have key : ∀ d, d < 2 * s.edges.length → s.dtail d = s.dtail e → ∀ r, s.nfStop d = some r →
      (∃ d', r = Sum.inl d' ∧ d' < 2 * s.edges.length ∧ s.isRY d' = true ∧
        s.dtail d' = s.dtail e) ∨
      (∃ t ∈ s.tris, r = Sum.inr t.birth ∧ s.isBlueTri t = true ∧ s.redV t = s.dtail e) := by
    intro d hd htd r hr
    unfold MullinTriangulation.nfStop at hr
    cases ht : s.triOf d with
    | none =>
      rw [ht] at hr
      by_cases hry : s.isRY d = true
      · simp [hry] at hr
        exact Or.inl ⟨d, hr.symm, hd, hry, htd⟩
      · simp [hry] at hr
    | some t =>
      rw [ht] at hr
      obtain ⟨htm, hdt⟩ := triOf_mem ht
      by_cases hb : s.isBlueTri t = true
      · simp [hb] at hr
        refine Or.inr ⟨t, htm, hr.symm, hb, ?_⟩
        have := (hs.blue_tri_spec htm hb).2.2.2.2.2.2 d hdt (by rw [htd]; exact hred)
        rw [← this, htd]
      · by_cases hry : s.isRY d = true
        · simp [hb, hry] at hr
          exact Or.inl ⟨d, hr.symm, hd, hry, htd⟩
        · simp [hb, hry] at hr
  have fin : ∀ d, d < 2 * s.edges.length → s.dtail d = s.dtail e → ∀ r, s.nfStop d = some r →
      s.nextFrom e = r →
      (∃ d, s.nextFrom e = Sum.inl d ∧ d < 2 * s.edges.length ∧ s.isRY d = true ∧
        s.dtail d = s.dtail e) ∨
      (∃ t ∈ s.tris, s.nextFrom e = Sum.inr t.birth ∧ s.isBlueTri t = true ∧
        s.redV t = s.dtail e) := by
    intro d hd htd r hr hnf
    rcases key d hd htd r hr with ⟨d', hd', h'⟩ | ⟨t, ht, h'⟩
    · exact Or.inl ⟨d', by rw [hnf, hd'], h'⟩
    · exact Or.inr ⟨t, ht, by rw [hnf, h'.1], h'.2⟩
  obtain ⟨l1, t1⟩ := hs.rotCW_spec he
  obtain ⟨l2, t2⟩ := hs.rotCW_spec l1
  obtain ⟨l3, t3⟩ := hs.rotCW_spec l2
  rcases hs.nextFrom_stop hE he hred with ⟨r, h1, h⟩ | ⟨-, r, h1, h⟩ | ⟨-, -, r, h1, h⟩
  · exact fin _ l1 t1 r h1 h
  · exact fin _ l2 (by rw [t2, t1]) r h1 h
  · exact fin _ l3 (by rw [t3, t2, t1]) r h1 h

/-! ### Phi at the corners of the boundary -/

theorem WF.phi_lst_head (hs : WF s) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) :
    s.phi p = s.act := by
  apply hs.phi_bdry_cons (A := [1] ++ rest.reverse) (B := s.rst)
  simp [MullinTriangulation.bdry, hl]

theorem WF.phi_act (hs : WF s) : s.phi s.act = s.rst.headD 1 := by
  cases hr : s.rst with
  | nil =>
    apply hs.phi_bdry_last (A := [1] ++ s.lst.reverse)
    simp [MullinTriangulation.bdry, hr]
  | cons q B =>
    simp only [List.headD_cons]
    apply hs.phi_bdry_cons (A := [1] ++ s.lst.reverse) (B := B)
    simp [MullinTriangulation.bdry, hr]

theorem WF.phi_one (hs : WF s) : s.phi 1 = (s.lst.reverse ++ [s.act]).headD 0 := by
  cases hl : s.lst.reverse with
  | nil =>
    simp only [List.nil_append, List.headD_cons]
    apply hs.phi_bdry_cons (A := []) (B := s.rst)
    have : s.lst = [] := by simpa using congrArg List.reverse hl
    simp [MullinTriangulation.bdry, this]
  | cons r0 R =>
    simp only [List.cons_append, List.headD_cons]
    apply hs.phi_bdry_cons (A := []) (B := R ++ s.act :: s.rst)
    simp [MullinTriangulation.bdry, hl]

/-! ### Size -/

theorem WF.two_le_edges (hs : WF s) {t : TTri} (ht : t ∈ s.tris) : 2 ≤ s.edges.length := by
  have hnd := (List.nodup_flatMap.1 hs.tri_nodup).1 t ht
  have hl := hs.tri_lt t ht
  have h1 := hl t.d1 (by simp [TTri.darts])
  have h2 := hl t.d2 (by simp [TTri.darts])
  have h3 := hl t.d3 (by simp [TTri.darts])
  simp only [TTri.darts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, List.not_mem_nil] at hnd
  by_contra hlt
  omega

theorem ofWalk_two_le_edges {xs : List Step} (hxs : xs ≠ []) :
    2 ≤ (MullinTriangulation.ofWalk xs).edges.length := by
  have hlen : 0 < (MullinTriangulation.ofWalk xs).tris.length := by
    rw [tris_length_ofWalk]; exact List.length_pos_iff.2 hxs
  obtain ⟨t, ht⟩ := List.length_pos_iff_exists_mem.1 hlen
  exact (ofWalk_wf xs).two_le_edges ht

end DirectedUST.Mullin
