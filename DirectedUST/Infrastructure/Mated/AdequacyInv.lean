module

public import DirectedUST.Infrastructure.Mated.AdequacyStack
public import DirectedUST.Infrastructure.Mated.AdequacyTri

/-!
# The stack/time invariant of the Mullin procedure (packet MT3)

`AdqInv xs` for `s = ofWalk xs`: the left stack is `reds ++ ys` with `reds` red, `ys` not red, and
the times (births of the triangle owning the reverse dart) of `reds` are the stack `adqStk e1 n1 xs`
of unmatched `+1` steps of `L`; the same for the right stack and `R`; the reverse of every stack dart
is in a triangle; the reverse of the active dart lies in the triangle `Δ_n`.
-/

@[expose] public section

namespace DirectedUST.Mated

open DirectedUST DirectedUST.Mullin

/-- The birth of the triangle owning the reverse of `d` (`0` if there is none). -/
def adqPtime (s : MullinTriangulation) (d : ℕ) : ℕ := ((s.triOf (dartRev d)).map TTri.birth).getD 0

/-- A boundary stack `l` of colour `c` is `reds ++ ys` with `reds` of colour `c`, `ys` not, and the
times of `reds` equal to `st`. -/
def StkOK (s : MullinTriangulation) (l : List ℕ) (c : EdgeColor) (st : List ℕ) : Prop :=
  ∃ reds ys, l = reds ++ ys ∧ (∀ d ∈ reds, s.dcol d = c) ∧ (∀ d ∈ ys, s.dcol d ≠ c) ∧
    reds.map (adqPtime s) = st

theorem triOf_append_some {s s' : MullinTriangulation} {T : TTri} (h : s'.tris = s.tris ++ [T])
    {d : ℕ} {t : TTri} (ht : s.triOf d = some t) : s'.triOf d = some t := by
  rw [triOf_append h, ht]; rfl

theorem adqPtime_append {s s' : MullinTriangulation} {T : TTri} (h : s'.tris = s.tris ++ [T])
    {d : ℕ} (hd : (s.triOf (dartRev d)).isSome) : adqPtime s' d = adqPtime s d := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hd
  simp [adqPtime, ht, triOf_append_some h ht]

theorem StkOK.mono {s s' : MullinTriangulation} {new : List TEdge} {T : TTri}
    (ho : AppendOnly s s' new T) {l : List ℕ} {c : EdgeColor} {st : List ℕ}
    (hl : ∀ d ∈ l, d < 2 * s.edges.length ∧ (s.triOf (dartRev d)).isSome) (h : StkOK s l c st) :
    StkOK s' l c st := by
  obtain ⟨reds, ys, rfl, h1, h2, h3⟩ := h
  have hl' : ∀ d ∈ reds ++ ys, s'.dcol d = s.dcol d := fun d hd =>
    dcol_of_edges_append s s' new ho.edges (by have := (hl d hd).1; omega)
  refine ⟨reds, ys, rfl, fun d hd => ?_, fun d hd => ?_, ?_⟩
  · rw [hl' d (List.mem_append_left _ hd)]; exact h1 d hd
  · rw [hl' d (List.mem_append_right _ hd)]; exact h2 d hd
  · rw [← h3]
    apply List.map_congr_left
    intro d hd
    exact adqPtime_append ho.tris (hl d (List.mem_append_left _ hd)).2

theorem StkOK.push_same {s : MullinTriangulation} {l : List ℕ} {c : EdgeColor} {st : List ℕ} {d : ℕ}
    (h : StkOK s l c st) (hc : s.dcol d = c) : StkOK s (d :: l) c (adqPtime s d :: st) := by
  obtain ⟨reds, ys, rfl, h1, h2, h3⟩ := h
  refine ⟨d :: reds, ys, rfl, ?_, h2, ?_⟩
  · intro e he; rcases List.mem_cons.1 he with rfl | he
    · exact hc
    · exact h1 e he
  · simp [h3]

theorem StkOK.push_other {s : MullinTriangulation} {l : List ℕ} {c : EdgeColor} {d : ℕ}
    (h : StkOK s l c []) (hc : s.dcol d ≠ c) : StkOK s (d :: l) c [] := by
  obtain ⟨reds, ys, rfl, h1, h2, h3⟩ := h
  have : reds = [] := by simpa using h3
  subst this
  refine ⟨[], d :: ys, rfl, by simp, ?_, rfl⟩
  intro e he; rcases List.mem_cons.1 he with rfl | he
  · exact hc
  · exact h2 e he

theorem StkOK.pop {s : MullinTriangulation} {l : List ℕ} {c : EdgeColor} {st : List ℕ} {p : ℕ}
    {rest : List ℕ} (h : StkOK s l c st) (hl : l = p :: rest) (hc : s.dcol p = c) :
    ∃ st', st = adqPtime s p :: st' ∧ StkOK s rest c st' := by
  obtain ⟨reds, ys, rfl, h1, h2, h3⟩ := h
  cases reds with
  | nil =>
    simp only [List.nil_append] at hl
    subst hl
    exact absurd hc (h2 p (by simp))
  | cons r reds' =>
    simp only [List.cons_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    refine ⟨reds'.map (adqPtime s), ?_, reds', ys, rfl, fun e he => h1 e (List.mem_cons_of_mem _ he),
      h2, rfl⟩
    rw [← h3]; simp

theorem StkOK.pop_nil {s : MullinTriangulation} {l : List ℕ} {c : EdgeColor} {st : List ℕ} {p : ℕ}
    {rest : List ℕ} (h : StkOK s l c st) (hl : l = p :: rest) (hc : s.dcol p ≠ c) : st = [] := by
  obtain ⟨reds, ys, rfl, h1, h2, h3⟩ := h
  cases reds with
  | nil => simpa using h3.symm
  | cons r reds' =>
    simp only [List.cons_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact absurd (h1 _ (by simp)) hc

/-- The stack/time invariant of `ofWalk xs`. -/
structure AdqInv (xs : List Step) : Prop where
  L : StkOK (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk xs).lst .red
    (adqStk .e1 .n1 xs)
  R : StkOK (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk xs).rst .blue
    (adqStk .e2 .n2 xs)
  rev : ∀ d ∈ (MullinTriangulation.ofWalk xs).lst ++ (MullinTriangulation.ofWalk xs).rst,
    ((MullinTriangulation.ofWalk xs).triOf (dartRev d)).isSome
  act : ((MullinTriangulation.ofWalk xs).triOf (dartRev (MullinTriangulation.ofWalk xs).act)).map
    TTri.birth = if xs.length = 0 then none else some xs.length

theorem adqInv_nil : AdqInv [] := by
  refine ⟨⟨[], [], rfl, by simp, by simp, rfl⟩, ⟨[], [], rfl, by simp, by simp, rfl⟩, ?_, ?_⟩
  · simp [MullinTriangulation.ofWalk, init_lst, init_rst]
  · simp [MullinTriangulation.ofWalk, MullinTriangulation.triOf, MullinTriangulation.init]

/-! ### Generic facts -/

theorem adqDartRev_ne (d : ℕ) : dartRev d ≠ d := by unfold dartRev; split_ifs <;> omega

theorem adqTriOf_new {s s' : MullinTriangulation} {T : TTri} (hs : WF s) (h : s'.tris = s.tris ++ [T])
    {d : ℕ} (hd : d ∈ T.darts) (hge : 2 * s.edges.length ≤ d) : s'.triOf d = some T := by
  rw [triOf_append h, triOf_none_of_ge hs hge]; simp [hd]

theorem triOf_none_of_bdry {s : MullinTriangulation} (hs : WF s) {d : ℕ} (hd : d ∈ s.bdry) :
    s.triOf d = none := by
  rw [adqTriOf_eq_none_iff]
  exact (hs.bdry_iff d (hs.bdry_lt hd)).1 hd

theorem births_lt {s : MullinTriangulation} (hs : WF s) {t : TTri} (ht : t ∈ s.tris) :
    t.birth < s.tris.length + 1 := by
  have h := hs.tris_birth
  have : t.birth ∈ s.tris.map TTri.birth := List.mem_map_of_mem ht
  rw [h, List.mem_range'_1] at this
  omega

theorem act_pairs {o : Option TTri} {n : ℕ} {p : ℕ × ℕ}
    (h : o.map TTri.birth = if n = 0 then none else some n) :
    (∃ t, o = some t ∧ p = (t.birth, n + 1)) ↔ (1 ≤ n ∧ p = (n, n + 1)) := by
  constructor
  · rintro ⟨t, rfl, rfl⟩
    by_cases hn : n = 0
    · simp [hn] at h
    · simp only [hn, ite_false, Option.map_some, Option.some.injEq] at h
      exact ⟨by omega, by rw [h]⟩
  · rintro ⟨hn, rfl⟩
    have hn' : n ≠ 0 := by omega
    simp only [hn', ite_false] at h
    obtain ⟨t, ht, hb⟩ := Option.map_eq_some_iff.1 h
    exact ⟨t, ht, by rw [hb]⟩

theorem stk_dom {xs : List Step} (hI : AdqInv xs) :
    (∀ d ∈ (MullinTriangulation.ofWalk xs).lst, d < 2 * (MullinTriangulation.ofWalk xs).edges.length ∧
      ((MullinTriangulation.ofWalk xs).triOf (dartRev d)).isSome) ∧
    (∀ d ∈ (MullinTriangulation.ofWalk xs).rst, d < 2 * (MullinTriangulation.ofWalk xs).edges.length ∧
      ((MullinTriangulation.ofWalk xs).triOf (dartRev d)).isSome) :=
  ⟨fun d hd => ⟨(ofWalk_wf xs).lst_lt d hd, hI.rev d (List.mem_append_left _ hd)⟩,
   fun d hd => ⟨(ofWalk_wf xs).rst_lt d hd, hI.rev d (List.mem_append_right _ hd)⟩⟩

end DirectedUST.Mated
