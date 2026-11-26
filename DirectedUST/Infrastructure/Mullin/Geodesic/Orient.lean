module

public import DirectedUST.Infrastructure.Mullin.Geodesic.Transfer
public import DirectedUST.Infrastructure.Mullin.Geodesic.Classes
public import DirectedUST.Infrastructure.Mullin.Orientation.Characterize

/-!
# Orientation of a restriction (packet LG3)

`restrict_orient_left`, `restrict_orient_right`: the orientation of an intrinsic restriction `m'`
of `m` is the restriction of the orientation of `m` (left form), resp. the same with the darts of
the geodesic `P = ba(m')` singly oriented along `P` (right form).  Proved by Lemma 2.12
(`orient_unique`) on `m'`, the clockwise condition (4) coming from `isCW_transfer` and
`no_cw_cycle` on `m`.

Both statements carry a hypothesis `hbaS` relative to the design (Appendix A of the Lemma 2.19
design): no dart of `S` lies on an edge of `ba(m)` unless that edge is the edge of a dart of `P`
(resp. `ba(m') = ba(m)` in the left form).  Without it the statements are false (a tree edge of
`ba(m)` kept in `S` but outside `P` is oriented one way in `m` and is two-way in `m'`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D]

/-- (O-L) the orientation of the left restriction is the restriction of the orientation. -/
theorem restrict_orient_left {m m' : MData D} (h : m.IsMullin) (h' : m'.IsMullin)
    {S : List D} {c1 c2 : D} {v : ℕ} (hm' : m' = restrict m S m.tree c1 c2 v) (hS : S ⊆ m.dom)
    (hba : m'.baSeg = m.baSeg)
    (hext : ∀ C : List D, (∀ x ∈ C, x ∈ S) → FReach h C {fc h m.c1} (fc h c1)) :
    ∀ d ∈ S, d ∈ m'.orient ↔ d ∈ m.orient := by
  have hO := orient_isOrientationL212 h
  subst hm'
  have hα : ∀ x ∈ S, m.alp x ∈ S := fun x hx => h'.alp_mem hx
  have hE : IsOrientationL212 h' (fun d => d ∈ S ∧ d ∈ m.orient) := by
    refine ⟨fun x hx => ⟨hx.1, (hO.subset x hx.2).2⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx ht hb hab
      exact ⟨hx, hO.tree_off_ba x (hS hx) ht (by rwa [hba] at hb) (by rwa [hba] at hab)⟩
    · intro x hx
      have hxS : x ∈ S := h'.baSeg_subset_dom hx
      rw [hba] at hx
      exact ⟨⟨hxS, (hO.ba_single x hx).1⟩, fun hn => (hO.ba_single x hx).2 hn.2⟩
    · intro x hx ht hab
      have hax := hα x hx
      have := hO.nontree_single x (hS hx) ht hab
      constructor
      · intro hh hh'
        exact (this.1 hh.2) hh'.2
      · intro hh
        refine ⟨hx, ?_⟩
        by_contra hn
        exact hh ⟨hax, by_contra fun h2 => hn (this.2 h2)⟩
    · intro C hC hCE hcw
      have hCS : ∀ x ∈ C, x ∈ S := fun x hx => (hC.mem_dom x hx).1
      obtain ⟨hc, hcw'⟩ := isCW_transfer h h' rfl hS hC (hext C hCS) hcw
      exact no_cw_cycle h hc (fun x hx => (hCE x hx).2) hcw'
  intro d hd
  rw [← orient_unique h' hE d]
  exact ⟨fun hh => hh.2, fun hh => ⟨hd, hh⟩⟩

end DirectedUST.Mullin
