module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.TakeWhile
public import DirectedUST.Infrastructure.Mullin.Generic.Orbit
public import DirectedUST.Frozen.MullinMap.MData_baSeg
public import DirectedUST.Frozen.MullinMap.MData_restSeg
public import DirectedUST.Frozen.MullinMap.MData_phi

/-!
# The arcs `ba` and `restSeg` of a datum with an explicit face path (packet PR3)
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D]

/-- If the arc `ba` is shorter than the dart list, `c2` lies on the `φ̂`-orbit of `c1`. -/
theorem c2_mem_orbit_of_baSeg_lt (m : MData D) (h : m.baSeg.length < m.dom.length) :
    m.c2 ∈ m.orbit m.phi m.c1 := by
  by_contra hc
  unfold MData.baSeg at h
  dsimp only at h
  have hall : (iterList m.phi m.dom.length m.c1).takeWhile (fun x => decide (x ≠ m.c2)) =
      iterList m.phi m.dom.length m.c1 := by
    rw [List.takeWhile_eq_self_iff]
    intro x hx
    simp only [decide_eq_true_eq]
    exact fun e => hc (e ▸ hx)
  rw [hall, List.take_length, length_iterList] at h
  exact lt_irrefl _ h

/-- The arc `restSeg` is the face path from `c2` to just before `c1`. -/
theorem restSeg_of_chain (m : MData D) (R : List D) (hR : R ≠ [])
    (hchain : List.IsChain (fun a b => m.phi a = b) (R ++ [m.c1]))
    (hhead : R.head? = some m.c2) (hne : ∀ x ∈ R.tail, x ≠ m.c1)
    (hlen : R.length ≤ m.dom.length) : m.restSeg = R := by
  obtain ⟨R', hRR⟩ : ∃ R', R = m.c2 :: R' := by
    cases R with
    | nil => exact absurd rfl hR
    | cons a R' => exact ⟨R', by simpa using hhead⟩
  subst hRR
  simp only [List.tail_cons] at hne
  set T := (m.c2 :: R') ++ [m.c1] with hT
  have hTlen : T.length = R'.length + 2 := by simp [hT]
  have key : ∀ i (hi : i < T.length), m.phi^[i] m.c2 = T[i] := by
    intro i
    induction i with
    | zero => intro hi; simp [hT]
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact (List.isChain_iff_getElem.1 hchain) i hi
  set N := m.dom.length with hN
  set st := iterList m.phi (N + 1) m.c2 with hst_def
  have hst : ∀ i (hi : i < T.length), st[i]? = some T[i] := by
    intro i hi
    rw [hst_def, getElem?_iterList, if_pos (by simp at hlen; omega), key i hi]
  have hpre : st.take T.length = T := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < T.length
    · rw [List.getElem?_take_of_lt hi, hst i hi, List.getElem?_eq_getElem hi]
    · rw [List.getElem?_take, if_neg hi, List.getElem?_eq_none (by omega)]
  have hdec : st = T ++ st.drop T.length := by
    conv_lhs => rw [← List.take_append_drop T.length st, hpre]
  have hdrop : st.drop 1 = (R' ++ [m.c1]) ++ st.drop T.length := by
    conv_lhs => rw [hdec]
    simp [hT]
  have hlen' : (R' ++ [m.c1]).length ≤ N := by simp at hlen ⊢; omega
  have htake : (st.drop 1).take N = (R' ++ [m.c1]) ++ (st.drop T.length).take (N - (R' ++ [m.c1]).length) := by
    rw [hdrop, List.take_append, List.take_of_length_le hlen']
  have htw : (((st.drop 1).take N).takeWhile (fun x => decide (x ≠ m.c1))).length = R'.length := by
    rw [htake, List.append_assoc, List.takeWhile_append]
    have h1 : R'.takeWhile (fun x => decide (x ≠ m.c1)) = R' := by
      rw [List.takeWhile_eq_self_iff]
      intro x hx; simpa using hne x hx
    rw [h1, if_pos rfl]
    simp
  have hgoal : m.restSeg = st.take ((((st.drop 1).take N).takeWhile
      (fun x => decide (x ≠ m.c1))).length + 1) := rfl
  rw [hgoal, htw]
  have : st.take (R'.length + 1) = T.take (R'.length + 1) := by
    conv_lhs => rw [hdec]
    rw [List.take_append_of_le_length (by omega)]
  rw [this]
  simp [hT, List.take_append]

end DirectedUST.Mullin
