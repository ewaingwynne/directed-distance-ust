module

public import DirectedUST.Internal.Lemma219.PhiInj
public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueCutMullin

/-!
# Cutting the glue back along `P` (packet LG18, step 1)

For `GlueGood mL mR` (e.g. from the classes `IsLeftClass`, `IsRightClass`, `GlueGood.of_classes`) with
`glue mL mR` intrinsic Mullin and `Pg = (ccwArc mL).map Sum.inl`:

* `glue_isCut`: `IsCut hg Pg SL SR` with `SL = mL.dom.map inl`, `SR = mR.dom.map embR` (the dart lists
  of the left and right sets of `Pg`);
* `glue_cut_left`, `glue_cut_right`: the generic cut maps `injCutL`, `injCutR` of the glue are
  isomorphic (unmarked) to `mL`, `mR` (partial inverses of `Sum.inl`, `embR`), and are Mullin.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens DirectedUST.Mullin.GM

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

/-- **Step 1a.** `Pg` is a geodesic cut of the glue with left set `inl mL.dom` and right set the
glued darts of `mR`. -/
theorem glue_isCut (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    IsCut hg (glueP mL mR) (glueSL mL mR) (glueSR mL mR) :=
  ⟨glue_isPath12 G hg, by simp [glueP]; exact List.ne_nil_of_length_pos (lenP_pos G),
    glue_pSimple G hg, glueSL_nodup G, glueSR_nodup G, mem_glueSL G hg, mem_glueSR G hg⟩

/-- **Step 1b (left).** `injCutL (glue mL mR) SL ≅ mL` (unmarked), and it is Mullin. -/
theorem glue_cut_left (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    MData.IsUnmarkedIso (unl mL mR) (injCutL (glue mL mR) (glueSL mL mR)) mL ∧
      (injCutL (glue mL mR) (glueSL mL mR)).IsMullin :=
  ⟨glue_iso_left G, glue_left_isMullin G hg⟩

/-- **Step 1b (right).** `injCutR (glue mL mR) Pg SR trR ≅ mR` (unmarked) for every tree indicator
`trR` of the generic cut, and it is Mullin. -/
theorem glue_cut_right (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    {trR : D ⊕ D' → Bool}
    (htr : ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨ (glue mL mR).alp d ∈ glueP mL mR)) :
    MData.IsUnmarkedIso (unemb mL mR)
      (injCutR (glue mL mR) (glueP mL mR) (glueSR mL mR) trR) mR ∧
      (injCutR (glue mL mR) (glueP mL mR) (glueSR mL mR) trR).IsMullin :=
  ⟨glue_iso_right G htr, glue_right_isMullin G hg htr⟩

/-- a tree indicator satisfying the generic requirement exists (non-vacuity) -/
theorem exists_trR (mL : MData D) (mR : MData D') :
    ∃ trR : D ⊕ D' → Bool, ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨ (glue mL mR).alp d ∈ glueP mL mR) := by
  classical
  exact ⟨fun d => decide ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨
    (glue mL mR).alp d ∈ glueP mL mR), fun d _ => by simp⟩

end DirectedUST.Internal
