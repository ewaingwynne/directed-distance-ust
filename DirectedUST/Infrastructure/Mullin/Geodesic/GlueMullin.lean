module

public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueMullinFace
public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueTree
public import DirectedUST.Infrastructure.Mullin.Procedure.Stacks
public import DirectedUST.Infrastructure.Mullin.Procedure.Size

/-!
# The glue of `m^L ∈ M^L_{ℓ,s}` and `m^R ∈ M^R_{s,r}` is an intrinsic Mullin map (packet LG10)

`glue_isMullin` (Lemma 2.19, `#gluing`): all fourteen conjuncts of `MData.IsMullin` hold for
`glue mL mR`.  The rotation-system laws, `c1`, `c2 ∈ dom`, the tree-edge law are `glue_laws`
(packet LG9); the boundary conjuncts are `GlueMullinArcs`; the vertex-simplicity of `ba` is
`GlueMullinVert`; the spanning tree conjuncts are `GlueTree`.

The Euler characteristic is obtained from three counts: `V(glue) + s + 1 ≥ V(m^L) + V(m^R)`
(`glue_V_ge`, an invariant taking that many values), `F(glue) + 1 ≥ F(m^L) + F(m^R)`
(`glue_F_ge`), `E(glue) + s = E(m^L) + E(m^R)` (`glue_nfc`), together with the bound
`V + F ≤ E + 2` for the connected rotation system `glue` (`orbCount_sig_add_phi_le`, using
`glue_rconn`) and `χ(m^L) = χ(m^R) = 2`: the three inequalities are then equalities
(`glue_counts`, `glue_euler`).  The tree count (`glue_conj5`) follows from `V(glue)` and the
count of the tree darts (`glue_ntree`).  `m^L` has no half edge because its walk has `#∂_R = 0`
(`rst_nil_of_isA`, `noHalf_of_leftClass`).
-/

@[expose] public section

namespace DirectedUST.Mullin.GM

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

section NoHalf

theorem listWalkAt_mem_walkPos (xs : List Step) (j : ℕ) : listWalkAt xs j ∈ walkPos xs := by
  unfold listWalkAt
  have h1 : walkPos (xs.take j) = (walkPos xs).take (j + 1) := by
    unfold walkPos
    rw [List.take_scanl]
  rw [h1, List.getLastD_eq_getLast?]
  have hne : (walkPos xs).take (j + 1) ≠ [] := by
    rw [← h1]; unfold walkPos; simp
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (by simpa [List.getLast?_eq_none_iff] using hne :
    ((walkPos xs).take (j + 1)).getLast? ≠ none)
  rw [hy]
  exact List.mem_of_mem_take (List.mem_of_getLast? hy)

theorem rst_nil_of_isA {ℓ : ℕ} {a : List Step} (ha : IsA ℓ 0 a) (hne : a ≠ []) :
    (MullinTriangulation.ofWalk a).rst = [] := by
  have hinv := ofWalk_rst_inv a
  obtain ⟨c, d, hm, hc, hd⟩ := hinv
  have hlast : (listWalkAt a a.length).2 = 0 := by
    unfold listWalkAt
    rw [List.take_length]
    have := ha.1
    rw [this]; simp
  have hmin : walkMinR a = 0 := by
    unfold walkMinR
    apply le_antisymm
    · have h0 : (listWalkAt a 0).2 = 0 := by simp [listWalkAt, walkPos]
      exact (Finset.inf'_le (fun j => (listWalkAt a j).2) (b := 0) (by simp)).trans (le_of_eq h0)
    · apply Finset.le_inf'
      intro j _
      have := (ha.2 _ (listWalkAt_mem_walkPos a j)).2
      simpa using this
  rw [hlast, hmin] at hc
  rw [hmin] at hd
  have hc0 : c = 0 := by omega
  have hd0 : d = 0 := by omega
  subst hc0 hd0
  simpa using hm

end NoHalf

section Final2

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem glue_counts (G : GlueGood mL mR) :
    (glue mL mR).orbCount (glue mL mR).sig + (mR.baSeg.length + 1) =
      mL.orbCount mL.sig + mR.orbCount mR.sig ∧
    (glue mL mR).orbCount (glue mL mR).phi + 1 = mL.orbCount mL.phi + mR.orbCount mR.phi ∧
    nfcOf (glue mL mR) + 2 * mR.baSeg.length = nfcOf mL + nfcOf mR := by
  have hV := glue_V_ge G
  have hF := glue_F_ge G
  have hE := glue_nfc G
  have hb := orbCount_sig_add_phi_le (glue_rotSys G) (glue_rconn G)
  have e1 := (rotSys_of_isMullin G.hL).two_dvd_nfcOf
  have e2 := (rotSys_of_isMullin G.hR).two_dvd_nfcOf
  have e3 := (glue_rotSys G).two_dvd_nfcOf
  obtain ⟨-, -, hχL, -⟩ := G.hL
  obtain ⟨-, -, hχR, -⟩ := G.hR
  have hs : (glue mL mR).sig = glueSig mL mR := rfl
  unfold nfcOf at *
  omega

theorem glue_euler (G : GlueGood mL mR) :
    (((glue mL mR).orbCount (glue mL mR).sig : ℕ) : ℤ) -
      (((glue mL mR).dom.filter fun d => (glue mL mR).alp d ≠ d).length / 2 : ℕ) +
      (glue mL mR).orbCount (glue mL mR).phi = 2 := by
  obtain ⟨hV, hF, hE⟩ := glue_counts G
  have e1 := (rotSys_of_isMullin G.hL).two_dvd_nfcOf
  have e2 := (rotSys_of_isMullin G.hR).two_dvd_nfcOf
  have e3 := (glue_rotSys G).two_dvd_nfcOf
  obtain ⟨-, -, hχL, -⟩ := G.hL
  obtain ⟨-, -, hχR, -⟩ := G.hR
  unfold nfcOf at *
  omega

theorem glue_conj5 (G : GlueGood mL mR) :
    ((glue mL mR).dom.filter fun d => (glue mL mR).tree d).length / 2 + 1 =
      (glue mL mR).orbCount (glue mL mR).sig := by
  obtain ⟨hV, hF, hE⟩ := glue_counts G
  have hT := glue_ntree G
  have hL5 := G.hL.card_tree
  have hR5 := G.hR.card_tree
  obtain ⟨a, ha⟩ := even_length_filter_tree G.hL
  obtain ⟨b, hb⟩ := even_length_filter_tree G.hR
  omega

end Final2

section Final3

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem glue_isMullin_of_good (G : GlueGood mL mR) (hnoL : ∀ x ∈ mL.dom, mL.alp x ≠ x) :
    (glue mL mR).IsMullin :=
  ⟨glue_nodup G,
   fun d hd => ⟨glue_alp_mem G hd, glueSig_mem_dom G hd, glue_sigInv_mem G hd, glue_alp_alp G hd,
     glue_sig_sigInv G hd, glue_sigInv_sig G hd⟩,
   glue_euler G,
   fun d hd ht => glue_tree G hd ht,
   glue_conj5 G,
   glue_conj6 G,
   glue_c1_mem G,
   glue_c2_mem G,
   glue_conj8 G,
   glue_conj9 G,
   (by
     obtain ⟨bl, hbl, -⟩ := ba_getLast G.hL (gg_ba_ne G)
     have hgl : (glue mL mR).baSeg.getLast? = some (Sum.inl bl) := by
       rw [glue_baSeg G, List.getLast?_map, hbl]; rfl
     rw [hgl]
     exact glue_conj10_some G hbl),
   glue_conj11 G,
   glue_conj12 G hnoL,
   Or.inl rfl⟩

end Final3

theorem noHalf_of_leftClass {ℓ s : ℕ} {a : List Step} (ha : IsLeftClass ℓ s a) {mL : MData MDart}
    (hL : mullinMap a = .proper mL) : ∀ x ∈ mL.dom, mL.alp x ≠ x := by
  obtain ⟨-, hA, -⟩ := ha
  have hne : a ≠ [] := by
    rintro rfl
    simp [mullinMap] at hL
  have hm : (MullinTriangulation.ofWalk a).toData = mL := by
    unfold mullinMap at hL
    have : a.isEmpty = false := by simpa using hne
    simp only [this] at hL
    exact MMap.proper.inj hL
  have hmull : mL.IsMullin := isMullin_of_mullinMap hL
  have hhal : mL.halves = [] := by
    rw [← hm, ofWalk_halves a hne, rst_nil_of_isA hA hne]; rfl
  intro x hx hfix
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := hmull
  have hrs := h12 x hx hfix
  have : x ∈ mL.halves := by
    unfold MData.halves
    exact List.mem_filter.2 ⟨hrs, by simpa using hfix⟩
  rw [hhal] at this
  simp at this


end DirectedUST.Mullin.GM

namespace DirectedUST.Mullin

open DirectedUST

/-- **The glue of `m^L ∈ M^L_{ℓ,s}` and `m^R ∈ M^R_{s,r}` is an intrinsic Mullin map** (Lemma 2.19,
`#gluing`): the fourteen conjuncts of `MData.IsMullin` for `glue mL mR`. -/
theorem glue_isMullin {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a)
    (hb : IsRightClass s r b) {mL mR : MData MDart} (hL : mullinMap a = .proper mL)
    (hR : mullinMap b = .proper mR) : (glue mL mR).IsMullin :=
  GM.glue_isMullin_of_good (GlueGood.of_classes ha hb hL hR) (GM.noHalf_of_leftClass ha hL)

end DirectedUST.Mullin
