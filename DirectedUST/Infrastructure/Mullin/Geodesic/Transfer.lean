module

public import DirectedUST.Infrastructure.Mullin.Geodesic.Restrict
public import DirectedUST.Infrastructure.Mullin.Orientation.Cycle

/-!
# The transfer lemma TR and the `FReach` API (packet LG3)

* `FReach` API: monotonicity in the seed set and in the forbidden list, transitivity, symmetry.
* `freach_restrict_orbit`: two darts of a restriction on one face of the restriction are joined by
  dual steps of the ambient map avoiding every dart list contained in the dart set.
* `isCW_transfer` (TR): a clockwise simple cycle of a restriction is a clockwise simple cycle of the
  ambient map, provided the external face of the restriction is dual-reachable from the external
  face of the ambient map avoiding the cycle (hypothesis `hext`, (H1)).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

namespace FReach

variable {h : m.IsMullin} {C C' : List D} {S T : Set (Fc h)} {f : Fc h}

/-- monotonicity in the seed set -/
theorem mono_seed (hST : S ⊆ T) (hf : FReach h C S f) : FReach h C T f := by
  induction hf with
  | seed hf => exact FReach.seed (hST hf)
  | step x _ hx hfc hxC haxC ih => exact FReach.step x ih hx hfc hxC haxC

/-- monotonicity in the forbidden list: fewer forbidden darts, more faces reached -/
theorem mono_forbid (hCC : C ⊆ C') (hf : FReach h C' S f) : FReach h C S f := by
  induction hf with
  | seed hf => exact FReach.seed hf
  | step x _ hx hfc hxC haxC ih =>
    exact FReach.step x ih hx hfc (fun hx' => hxC (hCC hx')) (fun hx' => haxC (hCC hx'))

/-- transitivity: if every seed of `S` reaches into `T` then so does everything reached from `S` -/
theorem trans (hS : ∀ g ∈ S, FReach h C T g) (hf : FReach h C S f) : FReach h C T f := by
  induction hf with
  | seed hf => exact hS _ hf
  | step x _ hx hfc hxC haxC ih => exact FReach.step x ih hx hfc hxC haxC

/-- symmetry of dual reachability between two single faces -/
theorem symm {a b : Fc h} (hab : FReach h C {a} b) : FReach h C {b} a := by
  induction hab with
  | seed hf =>
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact FReach.seed rfl
  | @step f x _ hx hfc hxC haxC ih =>
    have hax : m.alp x ∈ m.dom := h.alp_mem hx
    have h1 : FReach h C {fc h (m.alp x)} (fc h (m.alp (m.alp x))) :=
      FReach.step (m.alp x) (FReach.seed rfl) hax rfl haxC (by rw [h.alp_alp hx]; exact hxC)
    rw [h.alp_alp hx, hfc] at h1
    exact trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact h1) ih

end FReach

/-- Two darts of `S` on one face of the restriction to `S` are joined by dual steps of the ambient
map avoiding every dart list `C ⊆ S`. -/
theorem freach_restrict_orbit (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ)
    (hm' : (restrict m S tr c1 c2 v).IsMullin) {C : List D} (hC : ∀ x ∈ C, x ∈ S) {y z : D}
    (hy : y ∈ S) (hz : z ∈ S) (hyz : fc hm' y = fc hm' z) :
    FReach hm C {fc hm z} (fc hm y) := by
  have hy' : y ∈ (restrict m S tr c1 c2 v).dom := hy
  have hz' : z ∈ (restrict m S tr c1 c2 v).dom := hz
  obtain ⟨k, hk⟩ := (fc_eq_iff hm' hy' hz').1 hyz
  have key : ∀ k, ∀ y ∈ S, FReach hm C {fc hm y} (fc hm ((restrict m S tr c1 c2 v).phi^[k] y)) ∧
      (restrict m S tr c1 c2 v).phi^[k] y ∈ S := by
    intro k
    induction k with
    | zero => intro y hy; exact ⟨FReach.seed rfl, hy⟩
    | succ k ih =>
      intro y hy
      have hphi : (restrict m S tr c1 c2 v).phi y ∈ S := hm'.permOn_phi.1 y hy
      obtain ⟨h1, h2⟩ := ih _ hphi
      rw [Function.iterate_succ_apply]
      refine ⟨FReach.trans (fun g hg => ?_) h1, h2⟩
      · rw [Set.mem_singleton_iff.1 hg]
        exact phi_restrict_freach m hm hS hα tr c1 c2 v hy hC
  have := (key k y hy).1
  rw [hk] at this
  exact FReach.symm this

/-- **TR, the transfer lemma.**  A simple cycle of a restriction that is clockwise there is a
simple cycle of the ambient map and is clockwise there, provided the external face of the
restriction is dual-reachable from the external face of the ambient map avoiding the cycle. -/
theorem isCW_transfer {m m' : MData D} (h : m.IsMullin) (h' : m'.IsMullin)
    {S : List D} {tr : D → Bool} {c1 c2 : D} {v : ℕ}
    (hm' : m' = restrict m S tr c1 c2 v) (hS : S ⊆ m.dom) {C : List D}
    (hC : IsSimpleCycle h' C)
    (hext : FReach h C {fc h m.c1} (fc h c1)) (hcw : IsCW h' C) :
    IsSimpleCycle h C ∧ IsCW h C := by
  subst hm'
  have hα : ∀ x ∈ S, m.alp x ∈ S := fun x hx => h'.alp_mem hx
  have hCS : ∀ x ∈ C, x ∈ S := fun x hx => (hC.mem_dom x hx).1
  have hvt : ∀ x ∈ S, ∀ y ∈ S, vt h x = vt h y ↔ vt h' x = vt h' y := by
    intro x hx y hy
    rw [vt_eq_iff h (hS hx) (hS hy), vt_eq_iff h' hx hy]
    have := orbit_sigOn m h hS hx tr c1 c2 v (y := y)
    rw [mem_orbit_iff_of_permOn (permOn_sigOn m h hS tr c1 c2 v) (m := restrict m S tr c1 c2 v) hx,
      mem_orbit_iff_of_permOn h.permOn_sig (hS hx)] at this
    constructor
    · rintro ⟨k, hk⟩
      exact (this.2 ⟨hy, k, hk⟩)
    · rintro ⟨k, hk⟩
      exact (this.1 ⟨k, hk⟩).2
  have hcyc : IsSimpleCycle h C := by
    refine ⟨hC.ne_nil, fun x hx => ⟨hS (hCS x hx), (hC.mem_dom x hx).2⟩, fun i hi => ?_, ?_,
      hC.edges_nodup⟩
    · have hN : 0 < C.length := List.length_pos_iff.2 hC.ne_nil
      have := hC.chain i hi
      exact (hvt _ (hα _ (hCS _ (List.getElem_mem hi))) _
        (hCS _ (List.getElem_mem (Nat.mod_lt _ hN)))).2 this
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hC.nodup
      exact List.inj_on_of_nodup_map hC.vertices_nodup hx hy
        ((hvt x (hCS x hx) y (hCS y hy)).1 hxy)
  refine ⟨hcyc, ?_⟩
  -- every face of `LHat h' C` carries a dart whose ambient face lies in `LHat h C`
  have claim : ∀ f : Fc h', FReach h' C {g | ∃ x ∈ C, fc h' x = g} f →
      ∀ y ∈ S, fc h' y = f → fc h y ∈ LHat h C := by
    intro f hf
    induction hf with
    | @seed f hf =>
      obtain ⟨x, hxC, rfl⟩ := hf
      intro y hy hyx
      have hx : fc h x ∈ LHat h C := FReach.seed ⟨x, hxC, rfl⟩
      have := freach_restrict_orbit m h hS hα tr c1 c2 v h' hCS hy (hCS x hxC) hyx
      exact FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact hx) this
    | @step f x _ hx hfc hxC haxC ih =>
      intro y hy hyx
      have hx1 : fc h x ∈ LHat h C := ih x hx hfc
      have hx2 : fc h (m.alp x) ∈ LHat h C :=
        FReach.step x hx1 (hS hx) rfl hxC haxC
      have hax : m.alp x ∈ S := hα x hx
      have := freach_restrict_orbit m h hS hα tr c1 c2 v h' hCS hy hax hyx
      exact FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact hx2) this
  have h1 : fc h c1 ∈ LHat h C := claim _ hcw c1 h'.c1_mem rfl
  exact FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact h1) hext.symm

end DirectedUST.Mullin
