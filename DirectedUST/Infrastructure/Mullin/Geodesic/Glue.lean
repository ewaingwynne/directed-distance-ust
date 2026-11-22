module

public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueArcs
public import DirectedUST.Infrastructure.Mullin.Procedure.IsMullin

/-!
# The abstract glue of two intrinsic Mullin data along `P` (packet LG9)

The surjectivity half of Lemma 2.19: given `mL ∈ M^L_{ℓ,s}` and `mR ∈ M^R_{s,r}` (intrinsic data
`mullinMap a = .proper mL`, `mullinMap b = .proper mR`), the data `glue mL mR` on the dart type
`D ⊕ D'` is obtained by identifying the darts of the counterclockwise arc `P = ccwArc mL` with the
clockwise arc `ba(mR)` (`embR`), and interleaving the two rotations (`glueSig`).  The definitions
are those of the design `review/plans/L219-design.md` Appendix A (layer GL), unchanged: the
evaluation below found no discrepancy.

## Vertex types of `glueSig` (dart level)

With `P = [p₀, …, p_{s-1}]`, `Q = ba(mR) = [q₀, …, q_{s-1}]`, `x¹` = tail of `p₀`, `x²` = head of
`p_{s-1}`, `e₀ = σ_L⁻¹ (α p_{s-1})`:

* off `P` (`glueSig_off`): `σ (inl x) = inl (σ_L x)` unless `x = e₀`; at an interior vertex `v_k`
  the left block `[α p_{k-1}, ℓ₁, …]` is read off `σ_L`;
* interior vertex `v_k` of `P`, `1 ≤ k < s` (`glueSig_arc`): `σ (inl p_k) = embR (σ_R q_k)`, the first
  dart of the right block (`σ_R q_k ≠ q_k`), which ends with `embR (α q_{k-1}) = inl (α p_{k-1})`;
* `x¹` (`glueSig_arc` at `k = 0`, `glueSig_inr`): only `p₀ = q₀` is shared; the predecessor `d` of
  `q₀` in `σ_R` continues into the left block, `σ (inr d) = inl (σ_L p₀)` (`σ_L p₀ = c1`);
* `x²` (`glueSig_e0`): only `α p_{s-1} = embR (α q_{s-1})` is shared; the left block ends with `e₀`,
  which continues into the right block at `σ_R (α q_{s-1}) = c2`.

`glueSig_char` is the exhaustive classification: every dart of the glue is of exactly the shapes
`LSrc` (followed by `σ_L` of a dart of `mL`) or `RSrc` (followed by `embR (σ_R u)`).

## Main results

`glue_laws` (conjuncts 1, 2, 4 and `c1`, `c2 ∈ dom` of `IsMullin (glue mL mR)`),
`glue_permOn_sig_of_classes`; the hypotheses of the glue are packaged in `GlueGood`, which is
derived from the two classes (`GlueGood.of_classes`).

## Evaluation (probe, deleted)

On all `(a, b)` with `a ∈ M^L_{ℓ,s}`, `b ∈ M^R_{s,r}` (decided via the BFS bridge of
`AU-LG2-classes.md`: `IsA`, ccw arc a directed path of minimum length and the unique geodesic /
`ba` a directed path of length `s = SDP`) and `|a| + |b| ≤ 7` (walks of length ≤ 6: 24 left-class
walks, 695 right-class walks, 407 pairs), every one of the 14 conjuncts of `MData.IsMullin` of
`glue mL mR` holds (Bool mirrors, including Euler, tree count, tree reach, `c2 ∈ φ`-orbit of `c1`,
`ba` simple, half edges on `restSeg`), and the encoding walk of the glue is in `A_{ℓ,r}` with
length `|a| + |b| - s`.  Failures: 0.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

section Def

variable {D D' : Type} [DecidableEq D] [DecidableEq D']

/-- embedding of the darts of the right map into the glued dart type: the darts of `ba(m^R) = P` and their
reverses are identified with the corresponding darts of the ccw arc of `m^L` -/
def embR (mL : MData D) (mR : MData D') (d : D') : D ⊕ D' :=
  match (mR.baSeg.idxOf? d : Option ℕ), (mR.baSeg.idxOf? (mR.alp d) : Option ℕ) with
  | some i, _ => (ccwArc mL)[i]?.elim (Sum.inr d) Sum.inl
  | none, some i => (ccwArc mL)[i]?.elim (Sum.inr d) (fun x => Sum.inl (mL.alp x))
  | none, none => Sum.inr d

/-- the glued rotation (carrier `D ⊕ D'`): the unique interleaving of the two restricted rotations.
At a vertex off `P` a single side; at an interior vertex of `P` the order is
`[α p_{k-1}, left block, p_k, right block]`; at `x¹` only `p₀` is shared (`[p₀, right block, left
block from c1]`); at `x²` only `α p_{s-1}` is shared (`[α p_{s-1}, left block, e₀, right block from
c2]`), `e₀ = σ_L⁻¹ (α p_{s-1})`. -/
def glueSig (mL : MData D) (mR : MData D') : D ⊕ D' → D ⊕ D' := fun
  | .inl x =>
    match (ccwArc mL).idxOf? x with
    | some i =>
      (match mR.baSeg[i]? with
       | some p => if i = 0 ∧ mR.sig p = p then Sum.inl (mL.sig x) else embR mL mR (mR.sig p)
       | none => Sum.inl (mL.sig x))
    | none =>
      (match (ccwArc mL).getLast?, mR.baSeg.getLast? with
       | some pl, some ql =>
         if x = mL.sigInv (mL.alp pl) then
           (if mR.sig (mR.alp ql) = mR.alp ql then Sum.inl (mL.sig x) else embR mL mR (mR.sig (mR.alp ql)))
         else Sum.inl (mL.sig x)
       | _, _ => Sum.inl (mL.sig x))
  | .inr d =>
    match (ccwArc mL).head?, mR.baSeg.head? with
    | some p0, some q0 => if mR.sig d = q0 then Sum.inl (mL.sig p0) else embR mL mR (mR.sig d)
    | _, _ => embR mL mR (mR.sig d)

/-- the glued data (tree `T^L ∪ (T^R ∖ P)`, marks from `m^L`: `v̄ = x²`, no marked half edge; the
corner `c2` is the corner after the end of `ba(mL)` in the glued map, `σ_glue (α b_ℓ)`) -/
def glue (mL : MData D) (mR : MData D') : MData (D ⊕ D') :=
  let dom := mL.dom.map Sum.inl ++ (mR.dom.filter fun d => embR mL mR d = Sum.inr d).map Sum.inr
  { dom := dom
    alp := fun
      | .inl x => .inl (mL.alp x)
      | .inr d => embR mL mR (mR.alp d)
    sig := glueSig mL mR
    sigInv := fun z => (dom.find? fun y => glueSig mL mR y = z).getD z
    tree := fun
      | .inl x => mL.tree x
      | .inr d => mR.tree d
    c1 := .inl mL.c1
    c2 := (mL.baSeg.getLast?).elim (.inl mL.c2) fun b => glueSig mL mR (.inl (mL.alp b))
    vidx := mL.vidx
    ebar := none }

end Def

section Good

variable {D D' : Type} [DecidableEq D] [DecidableEq D']

/-- hypotheses for the glue of `mL` and `mR` along the geodesic: both are intrinsic Mullin data,
the ccw arc of `mL` and the clockwise arc `ba` of `mR` are directed geodesics of the same positive
length.  They hold for `mL ∈ M^L_{ℓ,s}`, `mR ∈ M^R_{s,r}` (`GlueGood.of_classes`). -/
structure GlueGood (mL : MData D) (mR : MData D') : Prop where
  hL : mL.IsMullin
  hR : mR.IsMullin
  gL : IsGeo12 mL (ccwArc mL)
  gR : IsGeo12 mR mR.baSeg
  hlen : (ccwArc mL).length = mR.baSeg.length
  hpos : 0 < (ccwArc mL).length

variable {mL : MData D} {mR : MData D'}

theorem idxOf?_of_getElem? {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {i : ℕ} {a : α}
    (h : l[i]? = some a) : l.idxOf? a = some i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.idxOf?_eq_some_iff]
  refine ⟨hi, rfl, fun j hj hjl => ?_⟩
  have := (List.Nodup.getElem_inj_iff hl).1 hjl
  omega

theorem GlueGood.nodupP (G : GlueGood mL mR) : (ccwArc mL).Nodup := geo_nodup G.hL G.gL
theorem GlueGood.nodupQ (G : GlueGood mL mR) : mR.baSeg.Nodup := geo_nodup G.hR G.gR

theorem GlueGood.mem_domP (G : GlueGood mL mR) {x : D} (hx : x ∈ ccwArc mL) : x ∈ mL.dom :=
  ccwArc_mem_dom G.hL hx
theorem GlueGood.mem_domQ (G : GlueGood mL mR) {x : D'} (hx : x ∈ mR.baSeg) : x ∈ mR.dom :=
  G.hR.baSeg_subset_dom hx

theorem GlueGood.alpP (G : GlueGood mL mR) {x : D} (hx : x ∈ ccwArc mL) : mL.alp x ∉ ccwArc mL :=
  geo_alp_not_mem G.hL G.gL hx
theorem GlueGood.alpQ (G : GlueGood mL mR) {x : D'} (hx : x ∈ mR.baSeg) : mR.alp x ∉ mR.baSeg :=
  geo_alp_not_mem G.hR G.gR hx

theorem GlueGood.getElem?_P (G : GlueGood mL mR) {i : ℕ} (hi : i < mR.baSeg.length) :
    ∃ p, (ccwArc mL)[i]? = some p :=
  ⟨_, List.getElem?_eq_getElem (by rw [G.hlen]; exact hi)⟩

/-! ### The embedding `embR` -/

section Emb

variable (G : GlueGood mL mR)

include G in
theorem embR_Q {i : ℕ} {d : D'} {w : D} (hQ : mR.baSeg[i]? = some d)
    (hP : (ccwArc mL)[i]? = some w) : embR mL mR d = Sum.inl w := by
  unfold embR
  rw [idxOf?_of_getElem? G.nodupQ hQ]
  dsimp only
  rw [hP]
  rfl

include G in
theorem embR_aQ {i : ℕ} {d : D'} {w : D} (hQ : mR.baSeg[i]? = some d)
    (hP : (ccwArc mL)[i]? = some w) :
    embR mL mR (mR.alp d) = Sum.inl (mL.alp w) := by
  have hmem : d ∈ mR.baSeg := List.mem_of_getElem? hQ
  have hn : mR.baSeg.idxOf? (mR.alp d) = none := by
    rw [List.idxOf?_eq_none_iff]; exact G.alpQ hmem
  unfold embR
  rw [hn, G.hR.alp_alp (G.mem_domQ hmem), idxOf?_of_getElem? G.nodupQ hQ]
  dsimp only
  rw [hP]
  rfl

theorem embR_rest {d : D'} (h1 : d ∉ mR.baSeg) (h2 : mR.alp d ∉ mR.baSeg) :
    embR mL mR d = Sum.inr d := by
  unfold embR
  rw [(List.idxOf?_eq_none_iff).2 h1, (List.idxOf?_eq_none_iff).2 h2]

theorem embR_eq_inl {d : D'} {w : D} (h : embR mL mR d = Sum.inl w) :
    ∃ i : ℕ, (mR.baSeg[i]? = some d ∧ (ccwArc mL)[i]? = some w) ∨
      (mR.baSeg[i]? = some (mR.alp d) ∧ ∃ p, (ccwArc mL)[i]? = some p ∧ w = mL.alp p) := by
  unfold embR at h
  rcases h1 : mR.baSeg.idxOf? d with _ | i
  · rcases h2 : mR.baSeg.idxOf? (mR.alp d) with _ | j
    · rw [h1, h2] at h; simp at h
    · obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.1 h2
      rw [h1, h2] at h
      dsimp only at h
      cases hP : (ccwArc mL)[j]? with
      | none => rw [hP] at h; simp at h
      | some p =>
        rw [hP] at h
        simp only [Option.elim_some, Sum.inl.injEq] at h
        exact ⟨j, Or.inr ⟨by rw [List.getElem?_eq_getElem hlt, hget], p, hP, h.symm⟩⟩
  · obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.1 h1
    rw [h1] at h
    dsimp only at h
    cases hP : (ccwArc mL)[i]? with
    | none => rw [hP] at h; simp at h
    | some p =>
      rw [hP] at h
      simp only [Option.elim_some, Sum.inl.injEq] at h
      exact ⟨i, Or.inl ⟨by rw [List.getElem?_eq_getElem hlt, hget], by rw [hP, h]⟩⟩

theorem embR_eq_inr_left {d d' : D'} (h : embR mL mR d = Sum.inr d') : d' = d := by
  unfold embR at h
  rcases h1 : mR.baSeg.idxOf? d with _ | i
  · rcases h2 : mR.baSeg.idxOf? (mR.alp d) with _ | j
    · rw [h1, h2] at h; simpa using h.symm
    · rw [h1, h2] at h
      dsimp only at h
      cases hP : (ccwArc mL)[j]? with
      | none => rw [hP] at h; simpa using h.symm
      | some p => rw [hP] at h; simp at h
  · rw [h1] at h
    dsimp only at h
    cases hP : (ccwArc mL)[i]? with
    | none => rw [hP] at h; simpa using h.symm
    | some p => rw [hP] at h; simp at h

include G in
theorem embR_eq_inr {d d' : D'} (hd : d ∈ mR.dom) (h : embR mL mR d = Sum.inr d') :
    d' = d ∧ d ∉ mR.baSeg ∧ mR.alp d ∉ mR.baSeg := by
  have hd' := embR_eq_inr_left h
  subst hd'
  refine ⟨rfl, fun hmem => ?_, fun hmem => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
    obtain ⟨p, hp⟩ := G.getElem?_P (i := i) (List.getElem?_eq_some_iff.1 hi).1
    rw [embR_Q G hi hp] at h
    simp at h
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
    obtain ⟨p, hp⟩ := G.getElem?_P (i := i) (List.getElem?_eq_some_iff.1 hi).1
    have := embR_aQ G hi hp
    rw [G.hR.alp_alp hd] at this
    rw [this] at h
    simp at h

end Emb

/-! ### Equations of `glueSig` -/

section Sig

variable (G : GlueGood mL mR)

include G in
theorem GlueGood.exists_ends : ∃ p0 pl q0 ql, (ccwArc mL).head? = some p0 ∧
    (ccwArc mL).getLast? = some pl ∧ mR.baSeg.head? = some q0 ∧ mR.baSeg.getLast? = some ql := by
  have hP : (ccwArc mL) ≠ [] := List.ne_nil_of_length_pos G.hpos
  have hQ : mR.baSeg ≠ [] := List.ne_nil_of_length_pos (G.hlen ▸ G.hpos)
  obtain ⟨p0, h1⟩ := Option.ne_none_iff_exists'.1 (by simpa [List.head?_eq_none_iff] using hP :
    (ccwArc mL).head? ≠ none)
  obtain ⟨pl, h2⟩ := Option.ne_none_iff_exists'.1 (by simpa [List.getLast?_eq_none_iff] using hP :
    (ccwArc mL).getLast? ≠ none)
  obtain ⟨q0, h3⟩ := Option.ne_none_iff_exists'.1 (by simpa [List.head?_eq_none_iff] using hQ :
    mR.baSeg.head? ≠ none)
  obtain ⟨ql, h4⟩ := Option.ne_none_iff_exists'.1 (by simpa [List.getLast?_eq_none_iff] using hQ :
    mR.baSeg.getLast? ≠ none)
  exact ⟨p0, pl, q0, ql, h1, h2, h3, h4⟩

theorem glueSig_off {x pl : D} {ql' : D'} (hx : x ∉ ccwArc mL) (hne : x ≠ mL.sigInv (mL.alp pl))
    (hpl : (ccwArc mL).getLast? = some pl) (hql : mR.baSeg.getLast? = some ql') :
    glueSig mL mR (Sum.inl x) = Sum.inl (mL.sig x) := by
  unfold glueSig
  dsimp only
  rw [(List.idxOf?_eq_none_iff).2 hx]
  dsimp only
  rw [hpl, hql]
  dsimp only
  simp only [hne, ↓reduceIte]

theorem glueSig_arc {i : ℕ} {p : D} {q : D'} (hnd : (ccwArc mL).Nodup) (hP : (ccwArc mL)[i]? = some p)
    (hQ : mR.baSeg[i]? = some q) :
    glueSig mL mR (Sum.inl p) =
      if i = 0 ∧ mR.sig q = q then Sum.inl (mL.sig p) else embR mL mR (mR.sig q) := by
  unfold glueSig
  dsimp only
  rw [idxOf?_of_getElem? hnd hP]
  dsimp only
  rw [hQ]

theorem glueSig_e0 {pl : D} {ql : D'} (hx : mL.sigInv (mL.alp pl) ∉ ccwArc mL)
    (hpl : (ccwArc mL).getLast? = some pl) (hql : mR.baSeg.getLast? = some ql) :
    glueSig mL mR (Sum.inl (mL.sigInv (mL.alp pl))) =
      if mR.sig (mR.alp ql) = mR.alp ql then Sum.inl (mL.sig (mL.sigInv (mL.alp pl)))
      else embR mL mR (mR.sig (mR.alp ql)) := by
  unfold glueSig
  dsimp only
  rw [(List.idxOf?_eq_none_iff).2 hx]
  dsimp only
  rw [hpl, hql]
  dsimp only
  simp only [↓reduceIte]

theorem glueSig_inr {p0 : D} {q0 : D'} (d : D') (hp : (ccwArc mL).head? = some p0)
    (hq : mR.baSeg.head? = some q0) :
    glueSig mL mR (Sum.inr d) =
      if mR.sig d = q0 then Sum.inl (mL.sig p0) else embR mL mR (mR.sig d) := by
  unfold glueSig
  dsimp only
  rw [hp, hq]

include G in
theorem GlueGood.e0_not_mem {pl : D} (hpl : (ccwArc mL).getLast? = some pl) :
    mL.sigInv (mL.alp pl) ∉ ccwArc mL := by
  intro hmem
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  have hpd : pl ∈ mL.dom := G.mem_domP (List.mem_of_getLast? hpl)
  have := geo_sig_ne_end G.hL G.gL hi hpl
  apply this
  rw [he, G.hL.sig_sigInv (G.hL.alp_mem hpd)]

end Sig

/-! ### The two kinds of sources of `glueSig` -/

section Src

/-- the end darts of the two arcs -/
structure Ends (mL : MData D) (mR : MData D') (p0 pl : D) (q0 ql : D') : Prop where
  hp0 : (ccwArc mL).head? = some p0
  hpl : (ccwArc mL).getLast? = some pl
  hq0 : mR.baSeg.head? = some q0
  hql : mR.baSeg.getLast? = some ql

/-- the dart `σ⁻¹ (α p_{s-1})` of `m^L` at the end vertex `x²`, before the left block `L_{x²}` -/
def e0 (mL : MData D) (pl : D) : D := mL.sigInv (mL.alp pl)

/-- the result is `inl (σ_L y)` (a dart of the left map is followed by the rotation of `m^L`) -/
def LSrc (mL : MData D) (mR : MData D') (p0 pl : D) (q0 ql : D') (z : D ⊕ D') (y : D) : Prop :=
  (z = Sum.inl y ∧ y ∉ ccwArc mL ∧ y ≠ e0 mL pl) ∨
  (z = Sum.inl y ∧ y = p0 ∧ mR.sig q0 = q0) ∨
  (z = Sum.inl y ∧ y = e0 mL pl ∧ mR.sig (mR.alp ql) = mR.alp ql) ∨
  (∃ d, d ∈ mR.dom ∧ embR mL mR d = Sum.inr d ∧ z = Sum.inr d ∧ mR.sig d = q0 ∧ y = p0)

/-- the result is `embR (σ_R u)` (the rotation of `m^R` at the dart `u`) -/
def RSrc (mL : MData D) (mR : MData D') (pl : D) (q0 ql : D') (z : D ⊕ D') (u : D') : Prop :=
  (∃ (i : ℕ) (p : D), z = Sum.inl p ∧ (ccwArc mL)[i]? = some p ∧ mR.baSeg[i]? = some u ∧
      ¬ (i = 0 ∧ mR.sig u = u)) ∨
  (z = Sum.inl (e0 mL pl) ∧ u = mR.alp ql ∧ mR.sig u ≠ u) ∨
  (z = Sum.inr u ∧ embR mL mR u = Sum.inr u ∧ mR.sig u ≠ q0)

theorem mem_glue_dom {z : D ⊕ D'} :
    z ∈ (glue mL mR).dom ↔ (∃ x ∈ mL.dom, z = Sum.inl x) ∨
      (∃ d ∈ mR.dom, embR mL mR d = Sum.inr d ∧ z = Sum.inr d) := by
  simp only [glue, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨d, ⟨hd, he⟩, rfl⟩)
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨d, hd, he, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨d, hd, he, rfl⟩)
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨d, ⟨hd, he⟩, rfl⟩

variable {p0 pl : D} {q0 ql : D'}

theorem glueSig_char (G : GlueGood mL mR) (E : Ends mL mR p0 pl q0 ql) {z : D ⊕ D'}
    (hz : z ∈ (glue mL mR).dom) :
    (∃ y ∈ mL.dom, glueSig mL mR z = Sum.inl (mL.sig y) ∧ LSrc mL mR p0 pl q0 ql z y) ∨
    (∃ u ∈ mR.dom, glueSig mL mR z = embR mL mR (mR.sig u) ∧ RSrc mL mR pl q0 ql z u) := by
  rcases mem_glue_dom.1 hz with ⟨x, hx, rfl⟩ | ⟨d, hd, he, rfl⟩
  · by_cases hxP : x ∈ ccwArc mL
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hxP
      have hilt : i < (ccwArc mL).length := (List.getElem?_eq_some_iff.1 hi).1
      obtain ⟨q, hq⟩ : ∃ q, mR.baSeg[i]? = some q :=
        ⟨_, List.getElem?_eq_getElem (by rw [← G.hlen]; exact hilt)⟩
      have hqd : q ∈ mR.dom := G.mem_domQ (List.mem_of_getElem? hq)
      have := glueSig_arc G.nodupP hi hq
      by_cases hc : i = 0 ∧ mR.sig q = q
      · simp only [hc] at this
        left
        refine ⟨x, hx, this, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩
        · have h0 : (ccwArc mL).head? = some x := by
            rw [List.head?_eq_getElem?, ← hc.1, hi]
          rw [E.hp0] at h0; exact (Option.some.inj h0).symm
        · have h0 : mR.baSeg.head? = some q := by
            rw [List.head?_eq_getElem?, ← hc.1, hq]
          rw [E.hq0] at h0; rw [Option.some.inj h0]; exact hc.2
      · simp only [hc, ↓reduceIte] at this
        right
        exact ⟨q, hqd, this, Or.inl ⟨i, x, rfl, hi, hq, hc⟩⟩
    · by_cases hx0 : x = e0 mL pl
      · subst hx0
        have hn := G.e0_not_mem E.hpl
        have := glueSig_e0 (mR := mR) hn E.hpl E.hql
        have hqd : mR.alp ql ∈ mR.dom := G.hR.alp_mem (G.mem_domQ (List.mem_of_getLast? E.hql))
        by_cases hc : mR.sig (mR.alp ql) = mR.alp ql
        · simp only [hc, ↓reduceIte] at this
          left
          exact ⟨_, hx, this, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc⟩))⟩
        · simp only [hc, ↓reduceIte] at this
          right
          exact ⟨_, hqd, this, Or.inr (Or.inl ⟨rfl, rfl, hc⟩)⟩
      · left
        exact ⟨x, hx, glueSig_off hxP hx0 E.hpl E.hql, Or.inl ⟨rfl, hxP, hx0⟩⟩
  · have := glueSig_inr (mL := mL) d E.hp0 E.hq0
    by_cases hc : mR.sig d = q0
    · simp only [hc, ↓reduceIte] at this
      left
      have hp0d : p0 ∈ mL.dom := G.mem_domP (List.mem_of_mem_head? E.hp0)
      exact ⟨p0, hp0d, this, Or.inr (Or.inr (Or.inr ⟨d, hd, he, rfl, hc, rfl⟩))⟩
    · simp only [hc, ↓reduceIte] at this
      right
      exact ⟨d, hd, this, Or.inr (Or.inr ⟨rfl, he, hc⟩)⟩

section Inj

variable {p0 pl : D} {q0 ql : D'} (G : GlueGood mL mR) (E : Ends mL mR p0 pl q0 ql)
include G E

omit E in
theorem rest_not_mem {d : D'} (hd : d ∈ mR.dom) (he : embR mL mR d = Sum.inr d) :
    d ∉ mR.baSeg ∧ mR.alp d ∉ mR.baSeg := (embR_eq_inr G hd he).2

theorem LSrc_inj {z z' : D ⊕ D'} {y : D} (h : LSrc mL mR p0 pl q0 ql z y)
    (h' : LSrc mL mR p0 pl q0 ql z' y) : z = z' := by
  have hp0P : p0 ∈ ccwArc mL := List.mem_of_mem_head? E.hp0
  have hq0Q : q0 ∈ mR.baSeg := List.mem_of_mem_head? E.hq0
  have hq0d : q0 ∈ mR.dom := G.mem_domQ hq0Q
  have he0 : e0 mL pl ∉ ccwArc mL := G.e0_not_mem E.hpl
  have h24 : mR.sig q0 = q0 → ∀ d, d ∈ mR.dom → embR mL mR d = Sum.inr d → mR.sig d = q0 →
      False := by
    intro hq d hd he hdq
    have : d = q0 := G.hR.permOn_sig.2 d hd q0 hq0d (by rw [hdq, hq])
    exact (rest_not_mem G hd he).1 (this ▸ hq0Q)
  have hp0e : e0 mL pl ≠ p0 := fun e => he0 (e ▸ hp0P)
  rcases h with ⟨ez, a1, a2⟩ | ⟨ez, a1, a2⟩ | ⟨ez, a1, a2⟩ | ⟨d, hd, he, ez, a1, a2⟩ <;>
  rcases h' with ⟨ez', b1, b2⟩ | ⟨ez', b1, b2⟩ | ⟨ez', b1, b2⟩ | ⟨d', hd', he', ez', b1, b2⟩
  · rw [ez, ez']
  · exact absurd (by rw [b1]; exact hp0P) a1
  · exact absurd b1 a2
  · exact absurd (by rw [b2]; exact hp0P) a1
  · exact absurd (by rw [a1]; exact hp0P) b1
  · rw [ez, ez']
  · exact absurd (b1.symm.trans a1) hp0e
  · exact (h24 a2 d' hd' he' b1).elim
  · exact absurd a1 b2
  · exact absurd (a1.symm.trans b1) hp0e
  · rw [ez, ez']
  · exact absurd (a1.symm.trans b2) hp0e
  · exact absurd (by rw [a2]; exact hp0P) b1
  · exact (h24 b2 d hd he a1).elim
  · exact absurd (b1.symm.trans a2) hp0e
  · have : d = d' := G.hR.permOn_sig.2 d hd d' hd' (a1.trans b1.symm)
    rw [ez, ez', this]

theorem alp_ql_not_mem : mR.alp ql ∉ mR.baSeg := G.alpQ (List.mem_of_getLast? E.hql)

theorem RSrc_inj {z z' : D ⊕ D'} {u : D'} (h : RSrc mL mR pl q0 ql z u)
    (h' : RSrc mL mR pl q0 ql z' u) : z = z' := by
  have hqld : ql ∈ mR.dom := G.mem_domQ (List.mem_of_getLast? E.hql)
  have hnot := alp_ql_not_mem G E
  have r12 : ∀ {i : ℕ}, mR.baSeg[i]? = some u → u = mR.alp ql → False := by
    intro i hQ hu
    exact hnot (hu ▸ List.mem_of_getElem? hQ)
  have r13 : ∀ {i : ℕ}, mR.baSeg[i]? = some u → embR mL mR u = Sum.inr u → False := by
    intro i hQ he
    exact (rest_not_mem G (G.mem_domQ (List.mem_of_getElem? hQ)) he).1 (List.mem_of_getElem? hQ)
  have r23 : u = mR.alp ql → embR mL mR u = Sum.inr u → False := by
    intro hu he
    have hud : u ∈ mR.dom := hu ▸ G.hR.alp_mem hqld
    exact (rest_not_mem G hud he).2 (by rw [hu, G.hR.alp_alp hqld]; exact List.mem_of_getLast? E.hql)
  rcases h with ⟨i, p, ez, hP, hQ, hc⟩ | ⟨ez, hu, hne⟩ | ⟨ez, he, hne⟩ <;>
  rcases h' with ⟨i', p', ez', hP', hQ', hc'⟩ | ⟨ez', hu', hne'⟩ | ⟨ez', he', hne'⟩
  · have e1 := idxOf?_of_getElem? G.nodupQ hQ
    have e2 := idxOf?_of_getElem? G.nodupQ hQ'
    rw [e1] at e2
    have : i = i' := Option.some.inj e2
    subst this
    rw [hP] at hP'
    rw [ez, ez', Option.some.inj hP']
  · exact (r12 hQ hu').elim
  · exact (r13 hQ he').elim
  · exact (r12 hQ' hu).elim
  · rw [ez, ez']
  · exact (r23 hu he').elim
  · exact (r13 hQ' he).elim
  · exact (r23 hu' he).elim
  · rw [ez, ez']

theorem sig_alp_ql : mR.sig (mR.alp ql) = mR.c2 := by
  have hpos : 0 < mR.baSeg.length := G.hlen ▸ G.hpos
  have hk : mR.baSeg[mR.baSeg.length - 1]? = some ql := by
    rw [← List.getLast?_eq_getElem?]; exact E.hql
  have := baSeg_sig_alp_last G.hR (k := mR.baSeg.length - 1) (by omega)
  have e : mR.baSeg[mR.baSeg.length - 1]'(by omega) = ql := by
    have := List.getElem?_eq_getElem (l := mR.baSeg) (i := mR.baSeg.length - 1) (by omega)
    rw [hk] at this; exact (Option.some.inj this).symm
  rwa [e] at this

theorem q0_eq_c1 : q0 = mR.c1 := baSeg_head G.hR E.hq0

omit E in
theorem c1_ne_c2 : mR.c1 ≠ mR.c2 := by
  intro e
  have hne : mR.baSeg ≠ [] := List.ne_nil_of_length_pos (G.hlen ▸ G.hpos)
  exact geo_not_sameVtx_c12 G.hR G.gR hne
    (e ▸ SameVtx.refl G.hR.permOn_sig G.hR.c1_mem)

theorem LR_ne {z z' : D ⊕ D'} {y : D} {u : D'} (hy : y ∈ mL.dom) (hu : u ∈ mR.dom)
    (hL : LSrc mL mR p0 pl q0 ql z y) (hR : RSrc mL mR pl q0 ql z' u) :
    Sum.inl (mL.sig y) ≠ embR mL mR (mR.sig u) := by
  intro h
  have hp0P : p0 ∈ ccwArc mL := List.mem_of_mem_head? E.hp0
  have hqlQ : ql ∈ mR.baSeg := List.mem_of_getLast? E.hql
  have hqld : ql ∈ mR.dom := G.mem_domQ hqlQ
  have hplP : pl ∈ ccwArc mL := List.mem_of_getLast? E.hpl
  have hpld : pl ∈ mL.dom := G.mem_domP hplP
  have he0 : e0 mL pl ∉ ccwArc mL := G.e0_not_mem E.hpl
  have hsu : mR.sig u ∈ mR.dom := G.hR.sig_mem hu
  have hnot := alp_ql_not_mem G E
  obtain ⟨i, hcase⟩ := embR_eq_inl h.symm
  have hQhead : ∀ {x : D'}, mR.baSeg[0]? = some x → x = q0 := by
    intro x hx
    have : mR.baSeg.head? = some x := by rw [List.head?_eq_getElem?]; exact hx
    rw [E.hq0] at this; exact (Option.some.inj this).symm
  have hQlast : ∀ {j : ℕ} {x : D'}, mR.baSeg[j]? = some x → j + 1 = mR.baSeg.length → x = ql := by
    intro j x hj hjl
    have : mR.baSeg.getLast? = some x := by
      rw [List.getLast?_eq_getElem?, ← hjl]; simpa using hj
    rw [E.hql] at this; exact (Option.some.inj this).symm
  have hPlast : ∀ {j : ℕ} {x : D}, (ccwArc mL)[j]? = some x → j + 1 = (ccwArc mL).length →
      x = pl := by
    intro j x hj hjl
    have : (ccwArc mL).getLast? = some x := by
      rw [List.getLast?_eq_getElem?, ← hjl]; simpa using hj
    rw [E.hpl] at this; exact (Option.some.inj this).symm
  rcases hcase with ⟨hQi, hPi⟩ | ⟨hQi, p, hPi, hw⟩
  · -- kind 1: `σ_R u = q_i`, `σ_L y = p_i`
    obtain ⟨hilt, hQig⟩ := List.getElem?_eq_some_iff.1 hQi
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      have hq : mR.sig u = q0 := by rw [← hQhead hQi, ← hQig]
      have h0 : mR.baSeg[0]'hilt = q0 := hQhead (List.getElem?_eq_getElem hilt)
      rcases hR with ⟨i', p', ez', hP', hQ', hc'⟩ | ⟨ez', hu', hne'⟩ | ⟨ez', he', hne'⟩
      · obtain ⟨hlt', hget'⟩ := List.getElem?_eq_some_iff.1 hQ'
        rcases Nat.eq_zero_or_pos i' with hi' | hi'
        · subst hi'
          exact hc' ⟨rfl, hq.trans (hQhead hQ').symm⟩
        · exact geo_sig_ne_head G.hR G.gR hlt' hi' (by rw [hget', hq, h0])
      · apply c1_ne_c2 G
        rw [← q0_eq_c1 G E, ← hq, hu', sig_alp_ql G E]
      · exact hne' hq
    · have hi1 : i - 1 + 1 < mR.baSeg.length := by omega
      have hK := baSeg_sig_alp G.hR hi1
      have hQi' : mR.baSeg[i - 1 + 1] = mR.baSeg[i] := by congr 1; omega
      have hQd : mR.alp mR.baSeg[i - 1] ∈ mR.dom :=
        G.hR.alp_mem (G.mem_domQ (List.getElem_mem (by omega)))
      have huq : u = mR.alp mR.baSeg[i - 1] :=
        G.hR.permOn_sig.2 u hu _ hQd (by rw [hK, hQi', hQig])
      have hmemQ : mR.baSeg[i - 1] ∈ mR.baSeg := List.getElem_mem (by omega)
      rcases hR with ⟨i', p', ez', hP', hQ', hc'⟩ | ⟨ez', hu', hne'⟩ | ⟨ez', he', hne'⟩
      · exact G.alpQ hmemQ (huq ▸ List.mem_of_getElem? hQ')
      · have hql : ql = mR.baSeg[i - 1] := by
          have := hu'.symm.trans huq
          have := congrArg mR.alp this
          rwa [G.hR.alp_alp hqld, G.hR.alp_alp (G.mem_domQ hmemQ)] at this
        have hql' : mR.baSeg.getLast? = some mR.baSeg[i - 1] := by rw [← hql]; exact E.hql
        rw [List.getLast?_eq_getElem?] at hql'
        have := (List.Nodup.getElem?_inj (by omega) G.nodupQ).1 (hql'.trans
          (List.getElem?_eq_getElem (by omega)).symm)
        omega
      · obtain ⟨p1, hp1⟩ := G.getElem?_P (i := i - 1) (by omega)
        have := embR_aQ G (List.getElem?_eq_getElem (l := mR.baSeg) (i := i - 1) (by omega)) hp1
        rw [← huq] at this
        rw [this] at he'
        simp at he'
  · -- kind 2: `σ_R u = α q_i`, `σ_L y = α p_i`
    obtain ⟨hilt, hQig⟩ := List.getElem?_eq_some_iff.1 hQi
    have hiP : i < (ccwArc mL).length := by rw [G.hlen]; exact hilt
    have hpd : p ∈ mL.dom := G.mem_domP (List.mem_of_getElem? hPi)
    have hlenPQ := G.hlen
    by_cases hlast : i + 1 < (ccwArc mL).length
    · have hK := ccwArc_sig_succ G.hL hlast
      have hPi' : (ccwArc mL)[i] = p := by
        have := List.getElem?_eq_getElem hiP
        rw [hPi] at this; exact (Option.some.inj this).symm
      have hyP : y = (ccwArc mL)[i + 1] := by
        apply G.hL.permOn_sig.2 y hy _ (G.mem_domP (List.getElem_mem hlast))
        rw [hK, hPi', ← hw]
      have hyP' : y ∈ ccwArc mL := hyP ▸ List.getElem_mem hlast
      have hy0 : y ≠ p0 := by
        intro e
        have h1 : (ccwArc mL)[0]? = some p0 := by rw [← List.head?_eq_getElem?]; exact E.hp0
        have h2 : (ccwArc mL)[i + 1]? = some p0 := by
          rw [List.getElem?_eq_getElem hlast, ← hyP, e]
        have := (List.Nodup.getElem?_inj (by omega) G.nodupP).1 (h2.trans h1.symm)
        omega
      rcases hL with ⟨_, a1, a2⟩ | ⟨_, a1, a2⟩ | ⟨_, a1, a2⟩ | ⟨d, _, _, _, _, a2⟩
      · exact a1 hyP'
      · exact hy0 a1
      · exact he0 (a1 ▸ hyP')
      · exact hy0 a2
    · have hpp : p = pl := hPlast hPi (by omega)
      subst hpp
      have hye : y = e0 mL p := by
        apply G.hL.permOn_sig.2 y hy _ (G.hL.sigInv_mem (G.hL.alp_mem hpd))
        rw [hw]; exact (G.hL.sig_sigInv (G.hL.alp_mem hpd)).symm
      have hy0 : y ≠ p0 := fun e => he0 (by rw [← hye, e]; exact hp0P)
      rcases hL with ⟨_, a1, a2⟩ | ⟨_, a1, a2⟩ | ⟨_, a1, a2⟩ | ⟨d, _, _, _, _, a2⟩
      · exact a2 hye
      · exact hy0 a1
      · have hsl : mR.sig u = mR.alp ql := by
          have := congrArg mR.alp (hQlast hQi (by omega))
          rwa [G.hR.alp_alp hsu] at this
        have huq : u = mR.alp ql :=
          G.hR.permOn_sig.2 u hu _ (G.hR.alp_mem hqld) (by rw [hsl]; exact a2.symm)
        rcases hR with ⟨i', p', ez', hP', hQ', hc'⟩ | ⟨ez', hu', hne'⟩ | ⟨ez', he', hne'⟩
        · exact hnot (huq ▸ List.mem_of_getElem? hQ')
        · exact hne' (by rw [huq]; exact a2)
        · have hk : mR.baSeg[i]? = some ql := by
            rw [hQi, hQlast hQi (by omega)]
          have := embR_aQ G hk hPi
          rw [huq] at he'
          rw [this] at he'
          simp at he'
      · exact hy0 a2

end Inj

section Fin

variable (G : GlueGood mL mR)
include G

theorem embR_inj {d d' : D'} (hd : d ∈ mR.dom) (hd' : d' ∈ mR.dom)
    (h : embR mL mR d = embR mL mR d') : d = d' := by
  rcases h1 : embR mL mR d with w | e
  · rw [h1] at h
    obtain ⟨i, c1⟩ := embR_eq_inl h1
    obtain ⟨j, c2⟩ := embR_eq_inl h.symm
    rcases c1 with ⟨hQ, hP⟩ | ⟨hQ, p, hP, hw⟩ <;>
    rcases c2 with ⟨hQ', hP'⟩ | ⟨hQ', p', hP', hw'⟩
    · have : i = j := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hP).1 G.nodupP).1
        (hP.trans hP'.symm)
      subst this
      rw [hQ] at hQ'; exact Option.some.inj hQ'
    · exact absurd (hw' ▸ List.mem_of_getElem? hP) (G.alpP (List.mem_of_getElem? hP'))
    · exact absurd (hw ▸ List.mem_of_getElem? hP') (G.alpP (List.mem_of_getElem? hP))
    · have hpp : mL.alp p = mL.alp p' := hw.symm.trans hw'
      have hpp' : p = p' := by
        have := congrArg mL.alp hpp
        rwa [G.hL.alp_alp (G.mem_domP (List.mem_of_getElem? hP)),
          G.hL.alp_alp (G.mem_domP (List.mem_of_getElem? hP'))] at this
      subst hpp'
      have : i = j := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hP).1 G.nodupP).1
        (hP.trans hP'.symm)
      subst this
      rw [hQ] at hQ'
      have := congrArg mR.alp (Option.some.inj hQ')
      rwa [G.hR.alp_alp hd, G.hR.alp_alp hd'] at this
  · rw [h1] at h
    have := embR_eq_inr_left h1
    have := embR_eq_inr_left h.symm
    subst_vars
    rfl

theorem embR_mem_dom {d : D'} (hd : d ∈ mR.dom) : embR mL mR d ∈ (glue mL mR).dom := by
  rcases h : embR mL mR d with w | d'
  · rw [mem_glue_dom]
    left
    refine ⟨w, ?_, rfl⟩
    rcases embR_eq_inl h with ⟨i, ⟨hQ, hP⟩ | ⟨hQ, p, hP, hw⟩⟩
    · exact G.mem_domP (List.mem_of_getElem? hP)
    · rw [hw]; exact G.hL.alp_mem (G.mem_domP (List.mem_of_getElem? hP))
  · rw [mem_glue_dom]
    right
    have := embR_eq_inr_left h
    subst this
    exact ⟨d', hd, h, rfl⟩

theorem glueSig_mem_dom {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) :
    glueSig mL mR z ∈ (glue mL mR).dom := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have E : Ends mL mR p0 pl q0 ql := ⟨hp0, hpl, hq0, hql⟩
  rcases glueSig_char G E hz with ⟨y, hy, he, -⟩ | ⟨u, hu, he, -⟩
  · rw [he, mem_glue_dom]; exact Or.inl ⟨_, G.hL.sig_mem hy, rfl⟩
  · rw [he]; exact embR_mem_dom G (G.hR.sig_mem hu)

theorem glueSig_inj {z z' : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) (hz' : z' ∈ (glue mL mR).dom)
    (h : glueSig mL mR z = glueSig mL mR z') : z = z' := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have E : Ends mL mR p0 pl q0 ql := ⟨hp0, hpl, hq0, hql⟩
  rcases glueSig_char G E hz with ⟨y, hy, he, hs⟩ | ⟨u, hu, he, hs⟩ <;>
  rcases glueSig_char G E hz' with ⟨y', hy', he', hs'⟩ | ⟨u', hu', he', hs'⟩ <;>
  rw [he, he'] at h
  · have : y = y' := G.hL.permOn_sig.2 y hy y' hy' (Sum.inl.inj h)
    subst this
    exact LSrc_inj G E hs hs'
  · exact (LR_ne G E hy hu' hs hs' h).elim
  · exact (LR_ne G E hy' hu hs' hs h.symm).elim
  · have := embR_inj G (G.hR.sig_mem hu) (G.hR.sig_mem hu') h
    have : u = u' := G.hR.permOn_sig.2 u hu u' hu' this
    subst this
    exact RSrc_inj G E hs hs'

/-! #### Laws of the glued data -/

theorem glue_permOn_sig : PermOn (glue mL mR) (glue mL mR).sig :=
  ⟨fun _ hd => glueSig_mem_dom G hd, fun _ hd _ he h => glueSig_inj G hd he h⟩

omit G in
theorem glue_sigInv_eq (w : D ⊕ D') : (glue mL mR).sigInv w =
    ((glue mL mR).dom.find? fun y => decide (glueSig mL mR y = w)).getD w := rfl

theorem glue_sigInv_spec {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) :
    ∃ y ∈ (glue mL mR).dom, glueSig mL mR y = z ∧ (glue mL mR).sigInv z = y := by
  obtain ⟨y0, hy0⟩ := (glue_permOn_sig G).toPerm.surjective ⟨z, hz⟩
  have hy0' : glueSig mL mR y0.1 = z := congrArg Subtype.val hy0
  have hsome : ((glue mL mR).dom.find? fun y => decide (glueSig mL mR y = z)).isSome := by
    rw [List.find?_isSome]
    exact ⟨y0.1, y0.2, by simpa using hy0'⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have hp := List.find?_some hy
  refine ⟨y, List.mem_of_find?_eq_some hy, by simpa using hp, ?_⟩
  rw [glue_sigInv_eq, hy]; rfl

theorem glue_sig_sigInv {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) :
    (glue mL mR).sig ((glue mL mR).sigInv z) = z := by
  obtain ⟨y, hy, h1, h2⟩ := glue_sigInv_spec G hz
  rw [h2]; exact h1

theorem glue_sigInv_mem {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) :
    (glue mL mR).sigInv z ∈ (glue mL mR).dom := by
  obtain ⟨y, hy, h1, h2⟩ := glue_sigInv_spec G hz
  rw [h2]; exact hy

theorem glue_sigInv_sig {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) :
    (glue mL mR).sigInv ((glue mL mR).sig z) = z := by
  obtain ⟨y, hy, h1, h2⟩ := glue_sigInv_spec G (glueSig_mem_dom G hz)
  change (glue mL mR).sigInv (glueSig mL mR z) = z
  rw [h2]
  exact glueSig_inj G hy hz h1

theorem embR_alp_rest {d : D'} (hd : d ∈ mR.dom) (he : embR mL mR d = Sum.inr d) :
    embR mL mR (mR.alp d) = Sum.inr (mR.alp d) := by
  obtain ⟨-, h1, h2⟩ := embR_eq_inr G hd he
  apply embR_rest
  · intro hm
    apply h2 hm
  · rw [G.hR.alp_alp hd]; exact h1

theorem glue_alp_mem {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) :
    (glue mL mR).alp z ∈ (glue mL mR).dom := by
  rcases mem_glue_dom.1 hz with ⟨x, hx, rfl⟩ | ⟨d, hd, he, rfl⟩
  · exact mem_glue_dom.2 (Or.inl ⟨_, G.hL.alp_mem hx, rfl⟩)
  · exact embR_mem_dom G (G.hR.alp_mem hd)

theorem glue_alp_alp {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) :
    (glue mL mR).alp ((glue mL mR).alp z) = z := by
  rcases mem_glue_dom.1 hz with ⟨x, hx, rfl⟩ | ⟨d, hd, he, rfl⟩
  · show Sum.inl (mL.alp (mL.alp x)) = Sum.inl x
    rw [G.hL.alp_alp hx]
  · show (glue mL mR).alp (embR mL mR (mR.alp d)) = Sum.inr d
    rw [embR_alp_rest G hd he]
    change embR mL mR (mR.alp (mR.alp d)) = Sum.inr d
    rw [G.hR.alp_alp hd]; exact he

theorem glue_tree {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) (ht : (glue mL mR).tree z = true) :
    (glue mL mR).tree ((glue mL mR).alp z) = true ∧ (glue mL mR).alp z ≠ z := by
  rcases mem_glue_dom.1 hz with ⟨x, hx, rfl⟩ | ⟨d, hd, he, rfl⟩
  · have h1 := G.hL.tree_alp hx ht
    have h2 := G.hL.alp_ne_of_tree hx ht
    exact ⟨h1, fun e => h2 (Sum.inl.inj e)⟩
  · have h1 := G.hR.tree_alp hd ht
    have h2 := G.hR.alp_ne_of_tree hd ht
    change (glue mL mR).tree (embR mL mR (mR.alp d)) = true ∧ embR mL mR (mR.alp d) ≠ Sum.inr d
    rw [embR_alp_rest G hd he]
    exact ⟨h1, fun e => h2 (Sum.inr.inj e)⟩

theorem glue_c1_mem : (glue mL mR).c1 ∈ (glue mL mR).dom :=
  mem_glue_dom.2 (Or.inl ⟨_, G.hL.c1_mem, rfl⟩)

theorem glue_c2_mem : (glue mL mR).c2 ∈ (glue mL mR).dom := by
  change (mL.baSeg.getLast?).elim (Sum.inl mL.c2) (fun b => glueSig mL mR (Sum.inl (mL.alp b))) ∈ _
  rcases hb : mL.baSeg.getLast? with _ | b
  · exact mem_glue_dom.2 (Or.inl ⟨_, G.hL.c2_mem, rfl⟩)
  · exact glueSig_mem_dom G (mem_glue_dom.2 (Or.inl ⟨_,
      G.hL.alp_mem (G.hL.baSeg_subset_dom (List.mem_of_getLast? hb)), rfl⟩))

theorem glue_nodup : (glue mL mR).dom.Nodup := by
  change (mL.dom.map Sum.inl ++ (mR.dom.filter fun d => embR mL mR d = Sum.inr d).map Sum.inr).Nodup
  rw [List.nodup_append]
  refine ⟨G.hL.nodup.map Sum.inl_injective,
    ((G.hR.nodup).filter _).map Sum.inr_injective, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at ha hb
  obtain ⟨x, -, rfl⟩ := ha
  obtain ⟨d, -, rfl⟩ := hb
  simp

end Fin

end Src

end Good

section Classes

/-- the intrinsic data of a nonempty walk is an intrinsic Mullin map -/
theorem isMullin_of_mullinMap {a : List Step} {m : MData MDart} (h : mullinMap a = .proper m) :
    m.IsMullin := by
  unfold mullinMap at h
  by_cases ha : a.isEmpty = true
  · simp only [ha] at h; exact absurd h (by simp)
  · simp only [ha] at h
    have hm : (MullinTriangulation.ofWalk a).toData = m := MMap.proper.inj h
    rw [← hm]
    exact ofWalk_isMullin a (by simpa using ha)

/-- The classes `M^L_{ℓ,s}`, `M^R_{s,r}` provide the hypotheses of the glue (this is the
satisfiability of `GlueGood` by the real objects). -/
theorem GlueGood.of_classes {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a)
    (hb : IsRightClass s r b) {mL mR : MData MDart} (hL : mullinMap a = .proper mL)
    (hR : mullinMap b = .proper mR) : GlueGood mL mR := by
  obtain ⟨hs, -, m, hm, hgeo, hlen, -⟩ := ha
  obtain ⟨-, -, m', hm', hgeo', hlen'⟩ := hb
  have e1 : mL = m := MMap.proper.inj (hL.symm.trans hm)
  have e2 : mR = m' := MMap.proper.inj (hR.symm.trans hm')
  subst e1 e2
  exact ⟨isMullin_of_mullinMap hL, isMullin_of_mullinMap hR, hgeo, hgeo', hlen.trans hlen'.symm,
    by omega⟩

end Classes

section Final

/-- **The glue of an `M^L_{ℓ,s}` map and an `M^R_{s,r}` map satisfies the rotation-system laws**
(conjuncts 1, 2, 4 and the `c1`/`c2` part of `IsMullin (glue mL mR)`; the Euler, tree-spanning and
boundary conjuncts are packet LG10). -/
theorem glue_laws {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a)
    (hb : IsRightClass s r b) {mL mR : MData MDart} (hL : mullinMap a = .proper mL)
    (hR : mullinMap b = .proper mR) :
    (glue mL mR).dom.Nodup ∧
    (∀ d ∈ (glue mL mR).dom, (glue mL mR).alp d ∈ (glue mL mR).dom ∧
      (glue mL mR).sig d ∈ (glue mL mR).dom ∧ (glue mL mR).sigInv d ∈ (glue mL mR).dom ∧
      (glue mL mR).alp ((glue mL mR).alp d) = d ∧
      (glue mL mR).sig ((glue mL mR).sigInv d) = d ∧
      (glue mL mR).sigInv ((glue mL mR).sig d) = d) ∧
    (∀ d ∈ (glue mL mR).dom, (glue mL mR).tree d = true →
      (glue mL mR).tree ((glue mL mR).alp d) = true ∧ (glue mL mR).alp d ≠ d) ∧
    (glue mL mR).c1 ∈ (glue mL mR).dom ∧ (glue mL mR).c2 ∈ (glue mL mR).dom := by
  have G := GlueGood.of_classes ha hb hL hR
  exact ⟨glue_nodup G, fun d hd => ⟨glue_alp_mem G hd, glueSig_mem_dom G hd,
    glue_sigInv_mem G hd, glue_alp_alp G hd, glue_sig_sigInv G hd, glue_sigInv_sig G hd⟩,
    fun d hd ht => glue_tree G hd ht, glue_c1_mem G, glue_c2_mem G⟩

/-- `σ` of the glue is a permutation of its dart list, with inverse `sigInv` -/
theorem glue_permOn_sig_of_classes {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a)
    (hb : IsRightClass s r b) {mL mR : MData MDart} (hL : mullinMap a = .proper mL)
    (hR : mullinMap b = .proper mR) : PermOn (glue mL mR) (glue mL mR).sig ∧
      PermOn (glue mL mR) (glue mL mR).sigInv ∧ PermOn (glue mL mR) (glue mL mR).alp := by
  have G := GlueGood.of_classes ha hb hL hR
  refine ⟨glue_permOn_sig G, ⟨fun d hd => glue_sigInv_mem G hd, fun d hd e he h => ?_⟩,
    ⟨fun d hd => glue_alp_mem G hd, fun d hd e he h => ?_⟩⟩
  · rw [← glue_sig_sigInv G hd, h, glue_sig_sigInv G he]
  · rw [← glue_alp_alp G hd, h, glue_alp_alp G he]

end Final

end DirectedUST.Mullin
