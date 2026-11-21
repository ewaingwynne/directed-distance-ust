module

public import DirectedUST.Infrastructure.Mullin.Generic.Tree
public import DirectedUST.Frozen.MullinMap.MData_contour
public import DirectedUST.Frozen.MullinMap.MData_baSeg
public import DirectedUST.Frozen.MullinMap.MData_restSeg
public import DirectedUST.Frozen.MullinMap.MData_cstep
public import DirectedUST.Frozen.MullinMap.MData_phi

/-!
# Closure laws of Mullin data

The part of the laws of `MData.IsMullin` that the fuel-window definitions (`orbit`, `baSeg`,
`restSeg`, `contour`, ...) need in order to stay inside `dom`: the dart list is duplicate-free and
closed under `alp`, `sig`, `sigInv`.  This predicate `Closed` is the generic hypothesis of the
transport API (`Transport.lean`); it is weaker than `IsMullin`, so the transport results also
apply to the partial data of the Lemma 2.19 cut maps.  The dart-permutation facts
(`PermOn` of `sig`, `sigInv`, `alp`, `phi`, `cstep`) are in `Tree.lean`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type}

/-- The dart list is duplicate-free and closed under `alp`, `sig`, `sigInv`. -/
def Closed (m : MData D) : Prop :=
  m.dom.Nodup ∧ ∀ d ∈ m.dom, m.alp d ∈ m.dom ∧ m.sig d ∈ m.dom ∧ m.sigInv d ∈ m.dom

/-- Iterating a map that preserves `dom` stays in `dom`. -/
theorem iterate_mem_dom {m : MData D} {g : D → D} (hg : ∀ d ∈ m.dom, g d ∈ m.dom) {x : D}
    (hx : x ∈ m.dom)
    (k : ℕ) : g^[k] x ∈ m.dom := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (hg x hx)

/-- Every entry of `iterList g n x` lies in `dom` if `g` preserves `dom`. -/
theorem iterList_mem_dom {m : MData D} {g : D → D} (hg : ∀ d ∈ m.dom, g d ∈ m.dom) {x : D}
    (hx : x ∈ m.dom)
    (n : ℕ) {y : D} (hy : y ∈ iterList g n x) : y ∈ m.dom := by
  obtain ⟨k, -, rfl⟩ := mem_iterList.1 hy
  exact iterate_mem_dom hg hx k

namespace Closed

variable {m : MData D}

theorem alp_mem (h : Closed m) {d : D} (hd : d ∈ m.dom) : m.alp d ∈ m.dom := (h.2 d hd).1
theorem sig_mem (h : Closed m) {d : D} (hd : d ∈ m.dom) : m.sig d ∈ m.dom := (h.2 d hd).2.1
theorem sigInv_mem (h : Closed m) {d : D} (hd : d ∈ m.dom) : m.sigInv d ∈ m.dom :=
  (h.2 d hd).2.2
theorem nodup (h : Closed m) : m.dom.Nodup := h.1

theorem phi_mem (h : Closed m) {d : D} (hd : d ∈ m.dom) : m.phi d ∈ m.dom :=
  h.sig_mem (h.alp_mem hd)

theorem cstep_mem (h : Closed m) {d : D} (hd : d ∈ m.dom) : m.cstep d ∈ m.dom := by
  unfold MData.cstep
  split
  · exact h.sigInv_mem (h.alp_mem hd)
  · exact h.sigInv_mem hd

theorem contour_subset [DecidableEq D] (h : Closed m) (hc : m.c1 ∈ m.dom) {d : D}
    (hd : d ∈ m.contour) : d ∈ m.dom := by
  unfold MData.contour at hd
  exact iterList_mem_dom (fun d hd => h.cstep_mem hd) (h.sigInv_mem hc) _ (List.mem_of_mem_take hd)

theorem baSeg_subset [DecidableEq D] (h : Closed m) (hc : m.c1 ∈ m.dom) {d : D}
    (hd : d ∈ m.baSeg) : d ∈ m.dom := by
  unfold MData.baSeg at hd
  exact iterList_mem_dom (fun d hd => h.phi_mem hd) hc _ (List.mem_of_mem_take hd)

theorem restSeg_subset [DecidableEq D] (h : Closed m) (hc : m.c2 ∈ m.dom) {d : D}
    (hd : d ∈ m.restSeg) : d ∈ m.dom := by
  unfold MData.restSeg at hd
  exact iterList_mem_dom (fun d hd => h.phi_mem hd) hc _ (List.mem_of_mem_take hd)

end Closed

/-- `IsMullin` data are `Closed`. -/
theorem _root_.DirectedUST.MData.IsMullin.closed [DecidableEq D] {m : MData D}
    (h : m.IsMullin) : Closed m :=
  ⟨h.1, fun d hd => ⟨(h.2.1 d hd).1, (h.2.1 d hd).2.1, (h.2.1 d hd).2.2.1⟩⟩

end DirectedUST.Mullin
