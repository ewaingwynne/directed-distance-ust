/-
Adapted from DLQG1-bipolar-triangulations-Lean, DirectedDistances.Probability
and DirectedDistances.DirectedPath.Distance (shortest path definition).
Copyright 2026 Jacopo Borga.
Copyright (c) 2026 DirectedDistances contributors. All rights reserved.
Released under the Apache License, Version 2.0.
Changes for Palomar include expanding both J1 distance formulas on unbundled paths
and presenting metric constructions and càdlàg proofs as compared obligations.
-/
module

public meta import Lean.Meta.Tactic.AuxLemma
public meta import Lean.Elab.Command
meta import all Lean.Meta.Match.Match
meta import all Lean.Meta.Constructions.SparseCasesOn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Sort
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag

/-!
# Directed distance in planar UST

Statements for arXiv:2609.22514v2. Definitions follow DirectedUST at 362c270.
The last section gives the twenty paper claims. Five path lemmas and six
metric, topological and measurable instances support Theorem 1.6.
-/
@[expose] public section
namespace DirectedDistances
open Quiver
universe u v
variable {V : Type u} [Quiver.{v} V] {a b c : V}
/-- Infimum of directed path lengths, infinite for unreachable vertices. -/
noncomputable def sdp (a b : V) : ℕ∞ := ⨅ p : Path a b, (p.length : ℕ∞)
end DirectedDistances

namespace DirectedDistances.Probability
open MeasureTheory

/-- The closed time interval from zero to T. -/
abbrev J1Window (T : ℝ) := Set.Icc (0 : ℝ) T
/-- An increasing bijection of the closed time interval. -/
abbrev J1TimeChange (T : ℝ) := OrderIso (J1Window T) (J1Window T)
/-- Real càdlàg paths on the nonnegative half-line. -/
abbrev CadlagLocal := {x : Set.Ici (0 : ℝ) → ℝ // IsCadlag x}
/-- Real càdlàg paths on the real line. -/
abbrev WholeLineCadlag := {f : ℝ → ℝ // IsCadlag f}

/- The compared formulas below determine both metric instances uniquely by
MetricSpace.ext. In particular, they fix the topologies and Borel σ-algebras. -/
/-- The half-line metric determined by palomarLocalDist_eq below. -/
@[instance_reducible] noncomputable instance j1LocalMetricSpace : MetricSpace CadlagLocal := by sorry
/-- The two-sided metric determined by palomarWholeDist_eq below. -/
@[instance_reducible] noncomputable instance wholeLineLocalMetricSpace : MetricSpace WholeLineCadlag := by sorry

/-- Window J1 distance using increasing bijections of the time interval. -/
noncomputable def palomarWindowDist {T : ℝ} (f g : J1Window T → ℝ) : ℝ := ⨅ φ : J1TimeChange T,
    max (⨆ t : J1Window T, |((φ t : ℝ) - (t : ℝ))|)
        (⨆ t : J1Window T, |f (φ t) - g t|)

/-- On the half-line, taper linearly to zero between n and n + 1. -/
noncomputable def palomarLocalWindow (n : ℕ) (x : CadlagLocal) : J1Window ((n : ℝ) + 1) → ℝ :=
  fun t => x.1 ⟨t.1, t.2.1⟩ * max 0 (min 1 ((n : ℝ) + 1 - (t : ℝ)))

/-- Shift the two-sided cutoff window to start at zero. -/
noncomputable def palomarWholeWindow (m : ℕ) (f : WholeLineCadlag) : J1Window (2 * ((m : ℝ) + 1)) → ℝ :=
  fun u =>
    let t := (u : ℝ) - ((m : ℝ) + 1)
    max 0 (min 1 ((m : ℝ) + 1 - |t|)) * f.1 t

/-- The precise local J1 metric on paths on the nonnegative half-line. -/
theorem palomarLocalDist_eq (x y : CadlagLocal) : @dist _ j1LocalMetricSpace.toDist x y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
        min 1 (palomarWindowDist (palomarLocalWindow n x) (palomarLocalWindow n y)) := by sorry

/-- The precise local J1 metric on paths on the whole line. -/
theorem palomarWholeDist_eq (f g : WholeLineCadlag) : @dist _ wholeLineLocalMetricSpace.toDist f g = ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) *
        min 1 (palomarWindowDist (palomarWholeWindow m f) (palomarWholeWindow m g)) := by sorry

/-- Half-line metric topology, specified in palomarPathStructures_eq. -/
@[instance_reducible] noncomputable instance j1LocalTopologicalSpace : TopologicalSpace CadlagLocal := by sorry
/-- Its Borel sets, specified in palomarPathStructures_eq. -/
@[instance_reducible] noncomputable instance j1LocalMeasurableSpace : MeasurableSpace CadlagLocal := by sorry
/-- Whole-line metric topology, specified in palomarPathStructures_eq. -/
@[instance_reducible] noncomputable instance wholeLineLocalTopologicalSpace : TopologicalSpace WholeLineCadlag := by sorry
/-- Its Borel sets, specified in palomarPathStructures_eq. -/
@[instance_reducible] noncomputable instance wholeLineLocalMeasurableSpace : MeasurableSpace WholeLineCadlag := by sorry
/-- The metric topologies and their Borel measurable structures on both path spaces. -/
theorem palomarPathStructures_eq : j1LocalTopologicalSpace = j1LocalMetricSpace.toUniformSpace.toTopologicalSpace ∧
    wholeLineLocalTopologicalSpace = wholeLineLocalMetricSpace.toUniformSpace.toTopologicalSpace ∧
    j1LocalMeasurableSpace = borel CadlagLocal ∧ wholeLineLocalMeasurableSpace = borel WholeLineCadlag := by sorry
/-- The Borel property used by convergence in law, derived from the compared equality. -/
instance (priority := high) palomarWholeLineBorelSpace : BorelSpace WholeLineCadlag := ⟨palomarPathStructures_eq.2.2.2⟩
/-- Half-line paths starting at zero. -/
abbrev CadlagLocalZero := {x : CadlagLocal // x.1 ⟨0, le_rfl⟩ = 0}
/-- Càdlàg paths parametrized by nonnegative time. -/
abbrev CadlagNonnegative := {f : Set.Ici (0 : ℝ) → ℝ // IsCadlag f}
/-- Left limits used for the negative-time branch. -/
noncomputable def leftLimitReversal (y : CadlagNonnegative) : Set.Ici (0 : ℝ) → ℝ := fun s => y.1.leftLim s
/- In a single file Lean can reuse a proof auxiliary from an earlier definition.
Clear auxiliary proof or pattern matcher caches at selected source boundaries.
This does not change any declaration, mathematical assumption or kernel check. -/
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Use the first path at nonnegative times and the second path's left limits in reverse. -/
noncomputable def wholeLineGlue (x y : CadlagNonnegative)
    (_hx0 : x.1 ⟨0, le_rfl⟩ = 0) (_hy0 : y.1 ⟨0, le_rfl⟩ = 0) : ℝ → ℝ :=
  fun t => if ht : t ∈ Set.Ici (0 : ℝ) then x.1 ⟨t, ht⟩ else
    leftLimitReversal y ⟨-t, neg_nonneg.mpr
      (le_of_lt (lt_of_not_ge (by simpa using ht)))⟩
/-- Gluing paths that start at zero gives a càdlàg path. -/
theorem wholeLineGlue_isCadlag (x y : CadlagNonnegative)
    (hx0 : x.1 ⟨0, le_rfl⟩ = 0) (hy0 : y.1 ⟨0, le_rfl⟩ = 0) : IsCadlag (wholeLineGlue x y hx0 hy0) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Bundle the glued function with its path regularity. -/
noncomputable def wholeLineGlueCadlag (x y : CadlagNonnegative)
    (hx0 : x.1 ⟨0, le_rfl⟩ = 0) (hy0 : y.1 ⟨0, le_rfl⟩ = 0) : WholeLineCadlag := ⟨wholeLineGlue x y hx0 hy0, wholeLineGlue_isCadlag x y hx0 hy0⟩
/-- Glue a pair of half-line paths at their common starting value zero. -/
noncomputable def wholeLineGlueZero
    (p : CadlagLocalZero × CadlagLocalZero) : WholeLineCadlag := wholeLineGlueCadlag p.1.val p.2.val p.1.property p.2.property
/-- A rescaled step path with positive time scale is càdlàg. -/
theorem floorStep_isCadlag (X : ℤ → ℝ) (a b : ℝ) (hb : 0 < b) : IsCadlag (fun t : ℝ => a * X ⌊b * t⌋) := by sorry

end DirectedDistances.Probability

noncomputable section
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST
/-- A step of the Mullin walk: the four increments `(1,0)`, `(0,1)`, `(-1,0)`, `(0,-1)` of Definition 2.1, equation (2.2). `e1 = (1,0)`, `e2 = (0,1)`, `n1 = (-1,0)`, `n2 = (0,-1)`. -/
inductive Step
  | e1 | e2 | n1 | n2
  deriving DecidableEq, Repr, Inhabited
/-- The increment of a step as a vector of `ℤ²`. -/
def Step.vec : Step → ℤ × ℤ
  | .e1 => (1, 0)
  | .e2 => (0, 1)
  | .n1 => (-1, 0)
  | .n2 => (0, -1)
/-- The positions `W(0), …, W(n)` of the walk with increments `xs`, started at the origin. -/
def walkPos (xs : List Step) : List (ℤ × ℤ) := xs.scanl (fun p x => (p.1 + x.vec.1, p.2 + x.vec.2)) (0, 0)
/-- The first `n` increments `W|[0,n]` of an infinite walk, as a list. -/
def prefixList (Z : ℕ → Step) (n : ℕ) : List Step := (List.range n).map Z
/-- The position `W(n)` of the one-sided infinite walk with increments `Z 0, Z 1, …` (so that `W(j) - W(j-1)` is `Z (j-1)`), started at the origin. -/
def walkAt (Z : ℕ → Step) (n : ℕ) : ℤ × ℤ := (walkPos (prefixList Z n)).getLastD (0, 0)
/-- The position `W(j)` of the walk with increments `xs` (`W(j) = W(n)` for `j ≥ n = |xs|`), started at the origin. -/
def listWalkAt (xs : List Step) (j : ℕ) : ℤ × ℤ := (walkPos (xs.take j)).getLastD (0, 0)
/-- The colours of edges of a Mullin triangulation (Property (1)). -/
inductive EdgeColor
  | red | yellow | blue | purple | green
  deriving DecidableEq, Repr, Inhabited
/-- An edge of a Mullin triangulation: colour, tail vertex, head vertex and the step of the Mullin procedure at which it was created. Edge number `k` of the list owns the darts `2k` (tail to head) and `2k+1` (head to tail). -/
structure TEdge where
  col : EdgeColor
  tail : ℕ
  head : ℕ
  birth : ℕ
  deriving DecidableEq, Repr, Inhabited
/-- A triangle `Δ_j` of a Mullin triangulation: its three darts in the cyclic order of the face (interior on the left) and the step `j` at which it was added. -/
structure TTri where
  d1 : ℕ
  d2 : ℕ
  d3 : ℕ
  birth : ℕ
  deriving DecidableEq, Repr, Inhabited
/-- A finite Mullin triangulation `t_n` (Definition 2.1) as an append-only dart structure: the colour of each vertex (`true` = red; vertex `0` is `u_0`, vertex `1` is `v_0`), the edges and the triangles in order of creation, the active dart `u_n → v_n`, and the two boundary stacks of darts (`lst`: left, nearest the active edge first, yellow at the bottom; `rst`: right, nearest the active edge first, purple at the bottom). Boundary darts have the external face on their left, so the boundary cycle is `λ_0` (dart `1`), `lst.reverse`, the active dart, `rst`. -/
structure MullinTriangulation where
  vred : List Bool
  edges : List TEdge
  tris : List TTri
  act : ℕ
  lst : List ℕ
  rst : List ℕ
  deriving Repr, Inhabited
/-- The reverse of a dart: `2k ↔ 2k+1`. -/
def dartRev (d : ℕ) : ℕ :=
  if d % 2 = 0 then d + 1 else d - 1
/-- The triangulation `t_0`: one green edge `λ_0` from the red vertex `u_0` to the blue vertex `v_0`, which is the active edge (Definition 2.1). -/
def MullinTriangulation.init : MullinTriangulation :=
  { vred := [true, false], edges := [⟨.green, 0, 1, 0⟩], tris := [], act := 0, lst := [], rst := [] }
/-- The tail vertex of a dart. -/
def MullinTriangulation.dtail (s : MullinTriangulation) (d : ℕ) : ℕ :=
  if d % 2 = 0 then (s.edges[d / 2]!).tail else (s.edges[d / 2]!).head
/-- The head vertex of a dart. -/
def MullinTriangulation.dhead (s : MullinTriangulation) (d : ℕ) : ℕ := s.dtail (dartRev d)
/-- The colour of the edge carrying a dart. -/
def MullinTriangulation.dcol (s : MullinTriangulation) (d : ℕ) : EdgeColor := (s.edges[d / 2]!).col
/-- Cases `(1,0)` and `(-1,0)`(ii) of Definition 2.1: add a red vertex `w`, an edge `u → w` of colour `c` (red or yellow) pushed on the left stack, and the new active green edge `w → v`. -/
def MullinTriangulation.pushL (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) : MullinTriangulation :=
  let a := s.act
  let u := s.dtail a
  let v := s.dhead a
  let w := s.vred.length
  let k1 := s.edges.length
  { s with
    vred := s.vred ++ [true]
    edges := s.edges ++ [⟨c, u, w, j⟩, ⟨.green, w, v, j⟩]
    tris := s.tris ++ [⟨a, 2 * (k1 + 1) + 1, 2 * k1 + 1, j⟩]
    act := 2 * (k1 + 1)
    lst := (2 * k1) :: s.lst }
/-- Case `(-1,0)`(i) of Definition 2.1: the preceding boundary edge `p` is red with endpoints `x`, `u`; add the green edge `x → v` closing a triangle and pop `p` from the left stack. -/
def MullinTriangulation.popL (s : MullinTriangulation) (j p : ℕ) (rest : List ℕ) : MullinTriangulation :=
  let a := s.act
  let x := s.dtail p
  let v := s.dhead a
  let k := s.edges.length
  { s with
    edges := s.edges ++ [⟨.green, x, v, j⟩]
    tris := s.tris ++ [⟨p, a, 2 * k + 1, j⟩]
    act := 2 * k
    lst := rest }
/-- Cases `(0,1)` and `(0,-1)`(ii) of Definition 2.1: add a blue vertex `w`, an edge `w → v` of colour `c` (blue or purple) pushed on the right stack, and the new active green edge `u → w`. -/
def MullinTriangulation.pushR (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) : MullinTriangulation :=
  let a := s.act
  let u := s.dtail a
  let v := s.dhead a
  let w := s.vred.length
  let k1 := s.edges.length
  { s with
    vred := s.vred ++ [false]
    edges := s.edges ++ [⟨c, w, v, j⟩, ⟨.green, u, w, j⟩]
    tris := s.tris ++ [⟨a, 2 * k1 + 1, 2 * (k1 + 1) + 1, j⟩]
    act := 2 * (k1 + 1)
    rst := (2 * k1) :: s.rst }
/-- Case `(0,-1)`(i) of Definition 2.1: the following boundary edge `q` is blue with endpoints `y`, `v`; add the green edge `u → y` closing a triangle and pop `q` from the right stack. -/
def MullinTriangulation.popR (s : MullinTriangulation) (j q : ℕ) (rest : List ℕ) : MullinTriangulation :=
  let a := s.act
  let u := s.dtail a
  let y := s.dhead q
  let k := s.edges.length
  { s with
    edges := s.edges ++ [⟨.green, u, y, j⟩]
    tris := s.tris ++ [⟨a, q, 2 * k + 1, j⟩]
    act := 2 * k
    rst := rest }
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- One step `j` of the Mullin procedure (Definition 2.1): the colour of the top of the relevant stack decides between pushing a new triangle and popping. The top of an empty stack stands for `λ_0`, which is green, hence not red/blue (the `j = 1` convention). -/
def MullinTriangulation.step (s : MullinTriangulation) (j : ℕ) : Step → MullinTriangulation
  | .e1 => s.pushL j .red
  | .e2 => s.pushR j .blue
  | .n1 =>
    match s.lst with
    | p :: rest => if s.dcol p = .red then s.popL j p rest else s.pushL j .yellow
    | [] => s.pushL j .yellow
  | .n2 =>
    match s.rst with
    | q :: rest => if s.dcol q = .blue then s.popR j q rest else s.pushR j .purple
    | [] => s.pushR j .purple
/-- The Mullin triangulation `t_n` encoded by the walk with increments `xs` (`f₁` of Proposition 2.7; Definition 2.1): `t_0` followed by the steps `1, …, n`. -/
def MullinTriangulation.ofWalk (xs : List Step) : MullinTriangulation :=
  (xs.foldl (fun (p : MullinTriangulation × ℕ) x => (p.1.step (p.2 + 1) x, p.2 + 1))
    (MullinTriangulation.init, 0)).1
/-- The red endpoint `u_n` of the active edge `λ_n`. -/
def MullinTriangulation.u (s : MullinTriangulation) : ℕ := s.dtail s.act
/-- The lower-left boundary `∂_{LL} t` (the yellow arc): the darts of the yellow edges on the boundary, clockwise from `u_0` (Property (2)). -/
def MullinTriangulation.lowerLeft (s : MullinTriangulation) : List ℕ := s.lst.reverse.filter fun d => s.dcol d = .yellow
/-- The upper-right boundary `∂_{UR} t` (the blue arc): the darts of the blue edges on the boundary, clockwise from the active edge (Property (2)). -/
def MullinTriangulation.upperRight (s : MullinTriangulation) : List ℕ := s.rst.filter fun d => s.dcol d = .blue
/-- The clockwise boundary cycle of the external face of `t` as a list of darts, starting at the starting edge `λ_0` (dart `1`): `λ_0`, the left arcs, the active edge, the right arcs. -/
def MullinTriangulation.bdry (s : MullinTriangulation) : List ℕ := [1] ++ s.lst.reverse ++ [s.act] ++ s.rst
/-- The successor of `d` in a cyclic list of darts (junk `0` if `d` is not in the list). -/
def cycNext (l : List ℕ) (d : ℕ) : ℕ := l[(l.findIdx (· == d) + 1) % l.length]!
/-- The triangle containing a dart in its cyclic order, if any. -/
def MullinTriangulation.triOf (s : MullinTriangulation) (d : ℕ) : Option TTri := s.tris.find? fun t => d == t.d1 || d == t.d2 || d == t.d3
/-- The face permutation `φ`: the next dart around the face on the left (a triangle, or the external face whose boundary is `bdry`). -/
def MullinTriangulation.phi (s : MullinTriangulation) (d : ℕ) : ℕ :=
  match s.triOf d with
  | some t => if d == t.d1 then t.d2 else if d == t.d2 then t.d3 else t.d1
  | none => cycNext s.bdry d
/-- The vertex rotation: the next dart clockwise around the tail of `e`, `φ ∘ α`. -/
def MullinTriangulation.rotCW (s : MullinTriangulation) (e : ℕ) : ℕ := s.phi (dartRev e)
/-- The darts of the Mullin map `M̄` built from a Mullin triangulation (Definition 2.4): `inl d` is a dart of a red or yellow edge of `t`, `inr j` is the dart at the red vertex of the black half edge of the blue/purple triangle `Δ_j`. -/
abbrev MDart : Type := ℕ ⊕ ℕ
/-- Is the dart carried by a red or yellow edge (so that it is a dart of `T` in `M̄`)? -/
def MullinTriangulation.isRY (s : MullinTriangulation) (d : ℕ) : Bool := s.dcol d == .red || s.dcol d == .yellow
/-- The darts of a triangle. -/
def TTri.darts (t : TTri) : List ℕ := [t.d1, t.d2, t.d3]
/-- The non-green dart of a triangle (every triangle has exactly two green edges, Property (1)). -/
def MullinTriangulation.ng (s : MullinTriangulation) (t : TTri) : ℕ := (t.darts.find? fun d => s.dcol d != .green).getD 0
/-- Is the triangle blue or purple (its non-green edge has two blue vertices)? -/
def MullinTriangulation.isBlueTri (s : MullinTriangulation) (t : TTri) : Bool := !(s.isRY (s.ng t))
/-- The triangle `Δ_j` added at step `j ≥ 1`. -/
def MullinTriangulation.tri (s : MullinTriangulation) (j : ℕ) : TTri := s.tris[j - 1]!
/-- The unique red vertex of a triangle with a blue/purple edge. -/
def MullinTriangulation.redV (s : MullinTriangulation) (t : TTri) : ℕ := ((t.darts.map s.dtail).find? fun v => s.vred[v]!).getD 0
/-- The dart of a triangle leaving its red vertex (the dart whose rotation corner holds the half edge of a blue/purple triangle). -/
def MullinTriangulation.outD (s : MullinTriangulation) (t : TTri) : ℕ := (t.darts.find? fun d => s.dtail d == s.redV t).getD 0
/-- The recursion fuel for rotations: the number of darts of `t` plus a constant. -/
def MullinTriangulation.fuel (s : MullinTriangulation) : ℕ := 2 * s.edges.length + 3
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The next dart of `M̄` clockwise around the tail of the dart `e` of `t`, after `e`: green darts are skipped and a corner inside a blue/purple triangle yields the half-edge dart of that triangle. The first argument is a recursion fuel (at least the vertex degree). -/
def MullinTriangulation.nextFromAux (s : MullinTriangulation) : ℕ → ℕ → MDart
  | 0, _ => Sum.inl 0
  | fuel + 1, e =>
    let e1 := s.rotCW e
    match s.triOf e1 with
    | some t =>
      if s.isBlueTri t then Sum.inr t.birth
      else if s.isRY e1 then Sum.inl e1 else s.nextFromAux fuel e1
    | none => if s.isRY e1 then Sum.inl e1 else s.nextFromAux fuel e1
/-- `nextFromAux` with the fuel `fuel`: the first `M̄`-dart clockwise after the dart `e` of `t`. -/
def MullinTriangulation.nextFrom (s : MullinTriangulation) (e : ℕ) : MDart := s.nextFromAux s.fuel e
/-- The clockwise rotation `σ̂` of `M̄` (Definition 2.4). -/
def MullinTriangulation.sig (s : MullinTriangulation) : MDart → MDart
  | .inl d => s.nextFrom d
  | .inr j => s.nextFrom (s.outD (s.tri j))
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The edge involution `α̂` of `M̄`: red/yellow darts are reversed, the half edges of two blue/purple triangles sharing their blue/purple edge are paired into a black edge, all other half edges are fixed points (Definition 2.4). -/
def MullinTriangulation.alp (s : MullinTriangulation) : MDart → MDart
  | .inl d => .inl (dartRev d)
  | .inr j =>
    match s.triOf (dartRev (s.ng (s.tri j))) with
    | some t' => .inr t'.birth
    | none => .inr j
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The vertex (red vertex of `t`) at the tail of a dart of `M̄`. -/
def MullinTriangulation.tailM (s : MullinTriangulation) : MDart → ℕ
  | .inl d => s.dtail d
  | .inr j => s.redV (s.tri j)
/-- The vertex at the head of a dart of `M̄` (the tail of its reverse; for a half edge the tail). -/
def MullinTriangulation.headM (s : MullinTriangulation) (x : MDart) : ℕ := s.tailM (s.alp x)
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The spanning tree `T` of `M̄`: the red and yellow darts (yellow edges are red in `M̄`). -/
def MullinTriangulation.inT (s : MullinTriangulation) : MDart → Bool
  | .inl d => s.isRY d
  | .inr _ => false
/-- All darts of `M̄`: the red and yellow darts of `t` and one half-edge dart per blue/purple triangle (Definition 2.4). -/
def MullinTriangulation.mdarts (s : MullinTriangulation) : List MDart := ((List.range (2 * s.edges.length)).filter fun d => s.isRY d).map Sum.inl ++
    (s.tris.filter fun t => s.isBlueTri t).map fun t => Sum.inr t.birth
/-- The inverse `σ̂⁻¹` of the clockwise rotation (junk identity outside the darts of `M̄`). -/
def MullinTriangulation.sigInv (s : MullinTriangulation) (y : MDart) : MDart := (s.mdarts.find? fun x => s.sig x == y).getD y
/-- The corner `C¹` of the external face of `M̄` containing the starting edge `λ_0`, named by the dart following it clockwise (Definition 2.4). -/
def MullinTriangulation.startM (s : MullinTriangulation) : MDart :=
  let e1 := s.phi 1
  if s.isRY e1 then .inl e1 else s.nextFrom e1
/-- The corner `C²` of the external face of `M̄` containing the active edge `λ_n`, named by the dart following it clockwise (Definition 2.4). -/
def MullinTriangulation.endM (s : MullinTriangulation) : MDart := s.nextFrom s.act
/-- The index along `ba` of the marked vertex `v̄`: the number of yellow edges of the arc `ba` (`v̄` is the common vertex of the yellow and red arcs; `x¹` if there is no yellow edge, `x²` if there is no red edge) (Definition 2.4). -/
def MullinTriangulation.vidx (s : MullinTriangulation) : ℕ := s.lowerLeft.length
/-- The marked half edge `ē`: the half edge of the last blue triangle incident to `∂t` when going clockwise from the active edge, i.e. of the blue-arc triangle nearest `λ_0`; `none` if there is no blue triangle on the boundary (Definition 2.4). -/
def MullinTriangulation.ebar (s : MullinTriangulation) : Option MDart :=
  (s.upperRight.getLast?).bind fun q => (s.triOf (dartRev q)).map fun t => Sum.inr t.birth
/-- The first `n` iterates `x, f x, …, f^{n-1} x` (computed in one pass); used for the bounded loops of the contour exploration, boundary arcs, orbits and rotations. -/
def iterList {α : Type*} (f : α → α) (n : ℕ) (x : α) : List α := ((List.range n).scanl (fun y _ => f y) x).take n
/-- The data of a Mullin map `(M̄, T, C¹, C², v̄, ē)` (Definition 2.4) in intrinsic form (Definition 2.5): a finite set `dom` of darts with the edge involution `alp` (fixed points are the half edges), the clockwise rotation `sig` with inverse `sigInv`, the spanning tree `tree` (a set of darts closed under `alp`), the corners `c1`, `c2` of the external face named by the dart following the corner clockwise, the marked vertex `v̄` given by its index `vidx` along the arc `ba` (so `v̄` is canonical) and the marked half edge `ē` (`none` = empty). The laws are collected in `MData.IsMullin`, not in the structure. -/
structure MData (D : Type) where
  dom : List D
  alp : D → D
  sig : D → D
  sigInv : D → D
  tree : D → Bool
  c1 : D
  c2 : D
  vidx : ℕ
  ebar : Option D
/-- A Mullin map: either the one-vertex map of size 0 (a Boltzmann sample for `ℓ = r = 0`, the left geodesic map when `x¹ = x²`; its encoding walk is empty) or a map with at least one dart. -/
inductive MMap (D : Type)
  | point
  | proper (m : MData D)
/-- The face permutation `φ̂ = σ̂ ∘ α̂` (the next dart around the face on the left). -/
def MData.phi {D : Type} (m : MData D) (d : D) : D := m.sig (m.alp d)
/-- One step of the contour exploration: from the state `x` (the next dart met going counterclockwise) visit the tree edge to its head if `x ∈ T`, otherwise cross `x`. -/
def MData.cstep {D : Type} (m : MData D) (x : D) : D :=
  if m.tree x then m.sigInv (m.alp x) else m.sigInv x
/-- The contour exploration `η` of a Mullin map: the darts visited or crossed, in order, starting from the corner `C¹` and stopping when the next state is `C²` (at least one step; a full tour if `C¹ = C²`). Bounded by the number of darts. -/
def MData.contour {D : Type} [DecidableEq D] (m : MData D) : List D :=
  let st := iterList m.cstep (m.dom.length + 2) (m.sigInv m.c1)
  let n := (((st.drop 1).take m.dom.length).takeWhile fun x => x ≠ m.sigInv m.c2).length
  st.take (n + 1)
/-- The clockwise boundary arc `ba` of `∂M̄` from the apex of `C¹` to the apex of `C²`, as the list of its darts (empty if `C¹ = C²`; Definition 2.4(3)). -/
def MData.baSeg {D : Type} [DecidableEq D] (m : MData D) : List D :=
  let st := iterList m.phi m.dom.length m.c1
  st.take (st.takeWhile fun x => x ≠ m.c2).length
/-- The boundary segment of the external face clockwise from `C²` to `C¹` (the whole boundary cycle if `C¹ = C²`): the part of `∂M̄` that carries all the half edges. -/
def MData.restSeg {D : Type} [DecidableEq D] (m : MData D) : List D :=
  let st := iterList m.phi (m.dom.length + 1) m.c2
  let n := (((st.drop 1).take m.dom.length).takeWhile fun x => x ≠ m.c1).length
  st.take (n + 1)
/-- The half edges of `M̄` met when going clockwise from `C²` around the boundary, in order (the darts of `restSeg` fixed by `α̂`). -/
def MData.halves {D : Type} [DecidableEq D] (m : MData D) : List D := m.restSeg.filter fun x => m.alp x = x
/-- The encoding walk `f₃(m)` (Definition 2.6; Proposition 2.7): the `j`-th step is read off the `j`-th visit or crossing of the contour exploration. A tree edge of `ba` before `v̄` (in `∂_L`) gives `(-1,0)`, after `v̄` (in `∂^L`) gives `(1,0)`; a tree edge outside `ba` gives `(1,0)` the first time and `(-1,0)` the second time; a half edge up to and including `ē` (in `∂^R`) gives `(0,1)`, after `ē` (in `∂_R`) gives `(0,-1)` (all half edges are `(0,-1)` if `ē` is empty); a non-tree edge gives `(0,1)` the first time and `(0,-1)` the second time. -/
def MData.encodingWalk {D : Type} [DecidableEq D] (m : MData D) : List Step :=
  let c := m.contour
  let ba := m.baSeg
  let hs := m.halves
  c.mapIdx fun i x =>
    if ba.contains x then (if ba.idxOf x < m.vidx then Step.n1 else Step.e1)
    else if m.tree x then (if (c.take i).contains (m.alp x) then Step.n1 else Step.e1)
    else if m.alp x = x then
      (match m.ebar with
       | some e => if hs.idxOf x ≤ hs.idxOf e then Step.e2 else Step.n2
       | none => Step.n2)
    else (if (c.take i).contains (m.alp x) then Step.n2 else Step.e2)
/-- The size `s(m)` of a Mullin map: twice the number of edges plus the number of half edges minus the number of edges of `ba` (Definition 2.5). -/
def MData.size {D : Type} [DecidableEq D] (m : MData D) : ℕ :=
  2 * ((m.dom.filter fun x => m.alp x ≠ x).length / 2) + (m.dom.filter fun x => m.alp x = x).length -
    m.baSeg.length
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The size of a Mullin map (`0` for the point map). -/
def MMap.size {D : Type} [DecidableEq D] : MMap D → ℕ
  | .point => 0
  | .proper m => m.size
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The encoding walk `f₃` of a Mullin map (empty for the point map; Definition 2.6). -/
def MMap.encodingWalk {D : Type} [DecidableEq D] : MMap D → List Step
  | .point => []
  | .proper m => m.encodingWalk
/-- The orbit list of `f` through `x` (long enough to contain the whole orbit of a permutation of `dom`). -/
def MData.orbit {D : Type} (m : MData D) (f : D → D) (x : D) : List D := iterList f m.dom.length x
/-- A canonical index of the orbit of `f` through `x`: the least position in `dom` of an element of the orbit. -/
def MData.orbKey {D : Type} [DecidableEq D] (m : MData D) (f : D → D) (x : D) : ℕ := ((m.orbit f x).map m.dom.idxOf).foldl min (m.dom.idxOf x)
/-- The number of orbits of `f` on `dom`. -/
def MData.orbCount {D : Type} [DecidableEq D] (m : MData D) (f : D → D) : ℕ := (m.dom.map (m.orbKey f)).eraseDups.length
/-- The darts of the vertices reachable from the vertex of `c1` through edges of the tree `T`: `dom.length` rounds of closure under `T`-edges. -/
def MData.treeReach {D : Type} [DecidableEq D] (m : MData D) : List D := (fun S : List D =>
    (S ++ ((S.filter fun d => m.tree d).map m.alp).flatMap (m.orbit m.sig)).eraseDups)^[m.dom.length]
    (m.orbit m.sig m.c1)
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The intrinsic definition of a Mullin map (Definition 2.5, where `ba` is a simple path): `dom` has no repeated dart and is closed under `α̂`, `σ̂`, `σ̂⁻¹`, which satisfy the laws of a rotation system; the map is connected and planar (`V - E + F = 2`, half edges not counted as edges); `T` is a set of full edges forming a spanning tree; `C¹`, `C²` are corners of one face, the external face; the clockwise arc `ba` from `C¹` to `C²` consists of `T`-edges and has no repeated vertex; `v̄` lies on `ba`; every half edge lies in the external face (on the boundary from `C²` to `C¹`), and `ē` is empty or a half edge. -/
def MData.IsMullin {D : Type} [DecidableEq D] (m : MData D) : Prop := m.dom.Nodup ∧
  (∀ d ∈ m.dom, m.alp d ∈ m.dom ∧ m.sig d ∈ m.dom ∧ m.sigInv d ∈ m.dom ∧ m.alp (m.alp d) = d ∧ m.sig (m.sigInv d) = d ∧ m.sigInv (m.sig d) = d) ∧
  ((m.orbCount m.sig : ℤ) - ((m.dom.filter fun d => m.alp d ≠ d).length / 2 : ℕ) +
    m.orbCount m.phi = 2) ∧ (∀ d ∈ m.dom, m.tree d = true → m.tree (m.alp d) = true ∧ m.alp d ≠ d) ∧
  ((m.dom.filter fun d => m.tree d).length / 2 + 1 = m.orbCount m.sig) ∧ (∀ d ∈ m.dom, d ∈ m.treeReach) ∧
  m.c1 ∈ m.dom ∧ m.c2 ∈ m.dom ∧ m.c2 ∈ m.orbit m.phi m.c1 ∧ (∀ d ∈ m.baSeg, m.tree d = true) ∧ ((m.baSeg.map (m.orbKey m.sig)) ++
    (match m.baSeg.getLast? with
     | some d => [m.orbKey m.sig (m.alp d)]
     | none => [])).Nodup ∧ m.vidx ≤ m.baSeg.length ∧ (∀ d ∈ m.dom, m.alp d = d → d ∈ m.restSeg) ∧
  (m.ebar = none ∨ ∃ e ∈ m.dom, m.ebar = some e ∧ m.alp e = e)
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- A Mullin map in the intrinsic sense: the point map, or proper data satisfying `MData.IsMullin` (Definition 2.5). -/
def MMap.IsMullin {D : Type} [DecidableEq D] : MMap D → Prop
  | .point => True
  | .proper m => m.IsMullin
/-- `f` is an isomorphism of the unmarked data `(M̄, T, C¹, C²)` of two Mullin data: a bijection of the dart sets commuting with the rotation, the edge involution and the tree, preserving the two corners (the marks `v̄`, `ē` are ignored; Lemma 2.10). -/
def MData.IsUnmarkedIso {D D' : Type} (f : D → D') (m₁ : MData D) (m₂ : MData D') : Prop := Set.BijOn f {d | d ∈ m₁.dom} {d | d ∈ m₂.dom} ∧
  (∀ d ∈ m₁.dom, f (m₁.alp d) = m₂.alp (f d) ∧ f (m₁.sig d) = m₂.sig (f d) ∧ m₂.tree (f d) = m₁.tree d) ∧ f m₁.c1 = m₂.c1 ∧ f m₁.c2 = m₂.c2
/-- `f` is an isomorphism of Mullin data `m₁ → m₂`: an isomorphism of the unmarked data (`MData.IsUnmarkedIso`) preserving also the marked index and the marked half edge (the isomorphism notion of Proposition 2.7). -/
def MData.IsIso {D D' : Type} (f : D → D') (m₁ : MData D) (m₂ : MData D') : Prop :=
  MData.IsUnmarkedIso f m₁ m₂ ∧ m₁.vidx = m₂.vidx ∧ m₁.ebar.map f = m₂.ebar
/-- Two Mullin data are isomorphic. -/
def MData.Iso {D D' : Type} (m₁ : MData D) (m₂ : MData D') : Prop := ∃ f : D → D', MData.IsIso f m₁ m₂
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- Two Mullin maps are isomorphic: both are the point map, or both proper and isomorphic. -/
def MMap.Iso {D D' : Type} : MMap D → MMap D' → Prop
  | .point, .point => True
  | .proper m₁, .proper m₂ => m₁.Iso m₂
  | _, _ => False
run_cmd Lean.modifyEnv fun env => Lean.Meta.sparseCasesOnCacheExt.setState (log := .unlogged) env {}
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- Two Mullin maps have isomorphic unmarked data `(M̄, T, C¹, C²)`: both are the point map, or both proper with an isomorphism of the unmarked data (Lemma 2.10). -/
def MMap.UnmarkedIso {D D' : Type} : MMap D → MMap D' → Prop
  | .point, .point => True
  | .proper m₁, .proper m₂ => ∃ f : D → D', MData.IsUnmarkedIso f m₁ m₂
  | _, _ => False
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The index of the marked vertex `v̄` along the arc `ba` of a Mullin map, `0 ≤ · ≤ |ba|` (`0` for the point map; Lemma 2.10). -/
def MMap.vIdx {D : Type} : MMap D → ℕ
  | .point => 0
  | .proper m => m.vidx
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The index of the marked half edge `ē`: `0` if `ē` is empty (and for the point map), otherwise `1 +` its rank among the half edges met clockwise from `C²` (Lemma 2.10). -/
def MMap.eIdx {D : Type} [DecidableEq D] : MMap D → ℕ
  | .point => 0
  | .proper m =>
    match m.ebar with
    | none => 0
    | some e => m.halves.idxOf e + 1
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The number `|ba|` of edges of the arc `ba` of a Mullin map (`0` for the point map; the arc has `|ba| + 1` vertices; Lemma 2.10). -/
def MMap.arcLen {D : Type} [DecidableEq D] : MMap D → ℕ
  | .point => 0
  | .proper m => m.baSeg.length
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The number of half edges of a Mullin map (`0` for the point map; Lemma 2.10). -/
def MMap.halfCount {D : Type} [DecidableEq D] : MMap D → ℕ
  | .point => 0
  | .proper m => m.halves.length
/-- The literal Mullin map of a nonempty Mullin triangulation as intrinsic data (Definition 2.4): the darts `MullinTriangulation.mdarts`, `α̂`, `σ̂`, `σ̂⁻¹`, `T`, the corners `C¹`, `C²` and the canonical marks `v̄`, `ē`. -/
def MullinTriangulation.toData (s : MullinTriangulation) : MData MDart where
  dom := s.mdarts
  alp := s.alp
  sig := s.sig
  sigInv := s.sigInv
  tree := s.inT
  c1 := s.startM
  c2 := s.endM
  vidx := s.vidx
  ebar := s.ebar
/-- The Mullin map `m_n = f₂(f₁(xs))` encoded by the walk with increments `xs` (Definitions 2.1, 2.4; Proposition 2.7): the point map for the empty walk. -/
def mullinMap (xs : List Step) : MMap MDart :=
  if xs.isEmpty then .point else .proper (MullinTriangulation.ofWalk xs).toData
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The lower-left boundary `∂_L m` of a Mullin map: the edges of `ba` before `v̄` (as darts, in order along `ba`). -/
def MData.lowerLeft {D : Type} [DecidableEq D] (m : MData D) : List D := m.baSeg.take m.vidx
/-- The upper-left boundary `∂^L m`: the edges of `ba` after `v̄`. -/
def MData.upperLeft {D : Type} [DecidableEq D] (m : MData D) : List D := m.baSeg.drop m.vidx
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The upper-right boundary `∂^R m`: the half edges visited up to and including `ē` when going clockwise from `C²` (none if `ē` is empty). -/
def MData.upperRight {D : Type} [DecidableEq D] (m : MData D) : List D :=
  match m.ebar with
  | some e => m.halves.take (m.halves.idxOf e + 1)
  | none => []
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The lower-right boundary `∂_R m`: the half edges visited after `ē` (all of them if `ē` is empty). -/
def MData.lowerRight {D : Type} [DecidableEq D] (m : MData D) : List D :=
  match m.ebar with
  | some e => m.halves.drop (m.halves.idxOf e + 1)
  | none => m.halves
/-- The orientation `E_m` of a Mullin map (Definition 2.9), as the list of oriented darts: both darts of a tree edge outside `ba`; the dart of `ba` along the clockwise boundary for edges of `ba`; for a non-tree edge the dart crossed first by the contour exploration. Half edges are not oriented. -/
def MData.orient {D : Type} [DecidableEq D] (m : MData D) : List D :=
  let c := m.contour
  let ba := m.baSeg
  m.dom.filter fun x =>
    if m.tree x then (ba.contains x || !ba.contains (m.alp x))
    else m.alp x ≠ x && decide (c.idxOf x < c.idxOf (m.alp x))
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The orientation `E_m` of a Mullin map (`[]` for the point map; Definition 2.9). -/
def MMap.orient {D : Type} [DecidableEq D] : MMap D → List D
  | .point => []
  | .proper m => m.orient
/-- The oriented darts of the directed Mullin map `(m_n, E_{m_n})` encoded by the walk `xs`. -/
def orientation (xs : List Step) : List MDart := (MullinTriangulation.ofWalk xs).toData.orient
/-- The vertices of the Mullin map `m_n` encoded by `xs`: the red vertices of `t_n` (vertex `0 = u_0` is always red). -/
structure MullinVertex (xs : List Step) where
  val : ℕ
  property : val = 0 ∨ (MullinTriangulation.ofWalk xs).vred[val]? = some true
/-- The directed Mullin map `(m_n, E_{m_n})` (Definition 2.9) as a quiver on its vertices: one arrow for each oriented dart (doubly oriented edges give two arrows, half edges give none). The shortest directed path distance `DirectedDistances.sdp` of this quiver is `SDP` of Definition 1.3. -/
instance instQuiverMullinVertex (xs : List Step) : Quiver (MullinVertex xs) where
  Hom a b := {x : MDart // x ∈ orientation xs ∧ (MullinTriangulation.ofWalk xs).tailM x = a.1 ∧ (MullinTriangulation.ofWalk xs).headM x = b.1}
/-- The vertex `u_t` of `m_n`, `0 ≤ t ≤ n`: the red endpoint of the `t`-th active edge `λ_t`; the index is a `Fin (n+1)`, so no out-of-range value is observable. (The fallback `u_0` in the proof field is never used: `u_t` is a red vertex of `t_t`, a lemma.) -/
def MullinVertex.u (xs : List Step) (t : Fin (xs.length + 1)) : MullinVertex xs :=
  if h : (MullinTriangulation.ofWalk xs).vred[(MullinTriangulation.ofWalk (xs.take t.val)).u]? = some true
  then ⟨_, Or.inr h⟩ else ⟨0, Or.inl rfl⟩
/-- The set `V(m)` of vertices (`LV` in the paper's notation `V(m)`): `x¹` together with the vertices incident to an edge of `∂_L m` or a half edge of `∂_R m`. -/
def MullinTriangulation.lowerVertices (s : MullinTriangulation) : List ℕ :=
  let m := s.toData
  ([s.tailM m.c1] ++ m.lowerLeft.flatMap (fun x => [s.tailM x, s.headM x]) ++
    m.lowerRight.map s.tailM).eraseDups
/-- The set `V̄(m)` of vertices (`UV` in the paper's notation `V̄(m)`): `x²` together with the vertices incident to an edge of `∂^L m` or a half edge of `∂^R m`. -/
def MullinTriangulation.upperVertices (s : MullinTriangulation) : List ℕ :=
  let m := s.toData
  ([s.tailM m.c2] ++ m.upperLeft.flatMap (fun x => [s.tailM x, s.headM x]) ++
    m.upperRight.map s.tailM).eraseDups
/-- The directed distance `sdp` between two vertex ids of the directed Mullin map of `xs`, as a natural number, `none` if it is infinite (no directed path) or an id is not a vertex: the distance function used to define geodesic arrows (`DirectedDistances.sdp` of `MullinVertex`). -/
def MullinVertex.dist (xs : List Step) (a b : ℕ) : Option ℕ :=
  if ha : a = 0 ∨ (MullinTriangulation.ofWalk xs).vred[a]? = some true then
    if hb : b = 0 ∨ (MullinTriangulation.ofWalk xs).vred[b]? = some true then
      (if DirectedDistances.sdp (⟨a, ha⟩ : MullinVertex xs) ⟨b, hb⟩ = ⊤ then none
       else some (DirectedDistances.sdp (⟨a, ha⟩ : MullinVertex xs) ⟨b, hb⟩).toNat)
    else none
  else none
/-- The first dart of the list `S` met by `z, σ̂ z, σ̂² z, …` (the first element of `S` clockwise at or after `z` around its vertex). -/
def MullinTriangulation.firstIn (s : MullinTriangulation) (S : List MDart) (z : MDart) : Option MDart :=
  (iterList s.sig (s.mdarts.length + 2) z).find? fun d => S.contains d
/-- The arrows of `E_m` lying on some directed geodesic from vertex `x` to vertex `y`, for a distance function `dist` (`none` = infinite; instantiated with `MullinVertex.dist` for the definition): arrows `a` with `dist x (tail a) + 1 + dist (head a) y = dist x y`, all finite (Definition 2.14). -/
def geodesicArrows (dist : ℕ → ℕ → Option ℕ) (xs : List Step) (x y : ℕ) : List MDart := (orientation xs).filter fun a =>
    match dist x ((MullinTriangulation.ofWalk xs).tailM a), dist ((MullinTriangulation.ofWalk xs).headM a) y,
        dist x y with
    | some p, some q, some c => decide (p + 1 + q = c)
    | _, _, _ => false
run_cmd Lean.modifyEnv fun env => Lean.Meta.sparseCasesOnCacheExt.setState (log := .unlogged) env {}
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The leftmost directed geodesic from `x¹ = u_0` to `x² = u_n` of the directed Mullin map of `xs`, for the distance function `dist`, in the literal form of Definition 2.14: the clockwise boundary arc, from the corner `C¹` to the corner `C²`, of the union of all directed geodesics from `u_0` to `u_n` (restricting the rotation `σ̂` to the geodesic arrows and their reverses and following the face permutation), as its list of arrows; the empty list when `u_0 = u_n` (the union is a single vertex). `none` if there is no directed path from `u_0` to `u_n`. No greedy rule is involved: "greedy = boundary arc" is a lemma, not part of the definition. -/
def leftmostBoundaryArcWith (dist : ℕ → ℕ → Option ℕ) (xs : List Step) : Option (List MDart) :=
  let s := MullinTriangulation.ofWalk xs
  match dist 0 s.u with
  | none => none
  | some len =>
    if len = 0 then some [] else
    let G := geodesicArrows dist xs 0 s.u
    let D := G ++ G.map s.alp
    let sigU := fun z => (s.firstIn D (s.sig z)).getD z
    let phiU := fun z => sigU (s.alp z)
    match s.firstIn D s.startM, s.firstIn D s.endM with
    | some st, some en =>
      let o := iterList phiU (s.mdarts.length + 2) st
      some (o.take (o.takeWhile fun x => x ≠ en).length)
    | _, _ => none
/-- The leftmost directed geodesic from `x¹` to `x²` of the directed Mullin map of `xs` (Definition 2.14), as its list of arrows. -/
def leftmostGeodesic (xs : List Step) : Option (List MDart) := leftmostBoundaryArcWith (MullinVertex.dist xs) xs
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The key of a dart of `M̄` (an injective encoding into `ℕ`). -/
def MDart.key : MDart → ℕ
  | .inl d => 2 * d
  | .inr j => 2 * j + 1
/-- The face permutation `φ̂ = σ̂ ∘ α̂` of `M̄`. -/
def MullinTriangulation.phiM (s : MullinTriangulation) (x : MDart) : MDart := s.sig (s.alp x)
/-- A canonical identifier of the face of `M̄` on the left of a dart: the least key in its `φ̂`-orbit. -/
def MullinTriangulation.faceId (s : MullinTriangulation) (x : MDart) : ℕ := ((iterList s.phiM (s.mdarts.length + 1) x).map MDart.key).foldl min x.key
/-- A canonical identifier of the edge or half edge of a dart of `M̄`. -/
def MullinTriangulation.edgeId (s : MullinTriangulation) (y : MDart) : ℕ := min y.key (s.alp y).key
/-- The faces of `M̄` reachable from the face `start` by dual steps across full edges whose identifier is not in `blocked` (flood fill over the dual map; the dual steps are symmetric). -/
def MullinTriangulation.floodFaces (s : MullinTriangulation) (blocked : List ℕ) (start : ℕ) : List ℕ :=
  let adj := (s.mdarts.filter fun y => s.alp y != y && !blocked.contains (s.edgeId y)).map
    fun y => (s.faceId y, s.faceId (s.alp y))
  (fun seen : List ℕ => (seen ++ adj.flatMap fun p =>
    (if seen.contains p.1 then [p.2] else []) ++ (if seen.contains p.2 then [p.1] else [])).eraseDups)^[
      s.mdarts.length + 2] [start]
/-- The restriction of the clockwise rotation to a set `S` of darts: the first dart of `S` clockwise after `z` (junk `z` if none). -/
def MullinTriangulation.sigOn (s : MullinTriangulation) (S : List MDart) (z : MDart) : MDart := (s.firstIn S (s.sig z)).getD z
/-- The inverse of the restricted rotation on `S` (junk identity outside `S`). -/
def MullinTriangulation.sigInvOn (s : MullinTriangulation) (S : List MDart) (y : MDart) : MDart := (S.find? fun x => s.sigOn S x == y).getD y
run_cmd Lean.modifyEnv fun env => Lean.Meta.sparseCasesOnCacheExt.setState (log := .unlogged) env {}
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The left and right geodesic maps `(m^L, m^R)` of the Mullin map of `xs` cut by its leftmost directed geodesic `P = leftmostGeodesic xs` from `x¹` to `x²` (Definitions 2.14 and 2.15): let `I = ba ∪ P`; the left set is `I` together with the faces not reachable from the external face across edges not in `I`, the right set is `P` together with the faces reachable from the external face (so `ba ∖ P` is not in the right set); `m^L` is the restriction of `M̄`, `T` to the left set (corners: the first dart of `ba`, and the corner after its last dart; marked vertex `x²` = index `|ba|`, no marked half edge), `m^R` is the restriction to the right set with `T^R = P ∪ (T ∩ right set)` (corners from `P` likewise, marked vertex index `|P|`). When `x¹ = x²` (`P` empty) the left map is the point map and the right map is `m`. The case `leftmostGeodesic xs = none` is degenerate (the pair `(point, m)`) and never occurs for any walk: by Definition 2.9 every edge of the clockwise boundary arc `ba = ∂M(C¹, C²)` is oriented clockwise, so `ba` is a directed path from `x¹` to `x²` and a directed geodesic exists (as noted in Lemma 2.16). -/
def geodesicCutMaps (xs : List Step) : MMap MDart × MMap MDart :=
  match leftmostGeodesic xs with
  | none => (.point, mullinMap xs)
  | some P =>
    let t := MullinTriangulation.ofWalk xs
    let baD : List MDart := t.lst.reverse.map Sum.inl
    match baD.head?, baD.getLast?, P.head?, P.getLast? with
    | some b1, some bl, some p1, some pl =>
      let IE := (baD ++ P).map t.edgeId
      let PE := P.map t.edgeId
      let R := t.floodFaces IE (t.faceId t.endM)
      let inR := fun y => R.contains (t.faceId y)
      let DL := t.mdarts.filter fun y => IE.contains (t.edgeId y) || !(inR y)
      let DR := t.mdarts.filter fun y => PE.contains (t.edgeId y) || (!(IE.contains (t.edgeId y)) && inR y)
      (.proper
        { dom := DL, alp := t.alp, sig := t.sigOn DL, sigInv := t.sigInvOn DL, tree := t.inT,
          c1 := b1, c2 := t.sigOn DL (t.alp bl), vidx := baD.length, ebar := none },
       .proper
        { dom := DR, alp := t.alp, sig := t.sigOn DR, sigInv := t.sigInvOn DR,
          tree := fun y => t.inT y || PE.contains (t.edgeId y),
          c1 := p1, c2 := t.sigOn DR (t.alp pl), vidx := P.length, ebar := none })
    | _, _, _, _ => (.point, mullinMap xs)
/-- The left geodesic map `m^L` of the Mullin map of `xs` cut by its leftmost directed geodesic (Definition 2.15). -/
def leftGeodesicMap (xs : List Step) : MMap MDart := (geodesicCutMaps xs).1
/-- The right geodesic map `m^R` of the Mullin map of `xs` cut by its leftmost directed geodesic (Definition 2.15; the geodesic itself is singly oriented and in the tree `T^R`). -/
def rightGeodesicMap (xs : List Step) : MMap MDart := (geodesicCutMaps xs).2
/-- The weight support `A_{ℓ,r}`: walks ending at the simultaneous running minimum `(-ℓ,-r)`, i.e. the encoding walks of the Mullin maps of Definition 2.17: `w(len) = (-ℓ,-r)` with both coordinates never below their final value. -/
def IsA (ℓ r : ℕ) (w : List Step) : Prop := (walkPos w).getLastD (0, 0) = (-(ℓ : ℤ), -(r : ℤ)) ∧ ∀ p ∈ walkPos w, -(ℓ : ℤ) ≤ p.1 ∧ -(r : ℤ) ≤ p.2
/-- The measurable structure on lists of steps (all subsets are measurable). -/
instance instMeasurableSpaceListStep : MeasurableSpace (List Step) := ⊤
open ENNReal Classical in
/-- The Boltzmann weight `4^{-|w|}` of the encoding walk `w` of a Mullin map with `#∂_L = ℓ`, `#∂_R = r`, `#∂^L = #∂^R = 0` (Definition 2.17); zero off `A_{ℓ,r}`. The size of the map is the length of `w`. -/
def boltzWeight (ℓ r : ℕ) (w : List Step) : ℝ≥0∞ :=
  if IsA ℓ r w then (4⁻¹ : ℝ≥0∞) ^ w.length else 0
open ENNReal in
/-- The normalizing constant `C_{ℓ,r} = ∑_{w ∈ A_{ℓ,r}} 4^{-|w|}` of Definition 2.17 (the sum of the Boltzmann weights over all encoding walks; never through the stopping time `τ`: Lemma 2.18 is false for `ℓ ≥ 1`). -/
def boltzC (ℓ r : ℕ) : ℝ≥0∞ := ∑' w : List Step, boltzWeight ℓ r w
open ENNReal in
/-- The Boltzmann law of parameter `(ℓ,r)` on the encoding walks of Mullin maps (Definition 2.17): the probability of `w` is `4^{-|w|} 1{w ∈ A_{ℓ,r}} / C_{ℓ,r}`. -/
def boltzmannLaw (ℓ r : ℕ) : MeasureTheory.Measure (List Step) :=
  (boltzC ℓ r)⁻¹ • MeasureTheory.Measure.sum fun w => boltzWeight ℓ r w • MeasureTheory.Measure.dirac w
open Classical in
/-- The first time `n` with `L(n) = -k` of the infinite walk (`τ_k` of equation (4.1)), `none` if there is none. -/
def hitTimeL (Z : ℕ → Step) (k : ℕ) : Option ℕ :=
  if h : ∃ n, (walkAt Z n).1 = -(k : ℤ) then some (Nat.find h) else none
open Classical in
/-- The first time `n` with `R(n) = -k` of the infinite walk (`η_k` of equation (4.1)), `none` if there is none. -/
def hitTimeR (Z : ℕ → Step) (k : ℕ) : Option ℕ :=
  if h : ∃ n, (walkAt Z n).2 = -(k : ℤ) then some (Nat.find h) else none
/-- A vertex of the FUI Mullin map `m_{0,∞}`: a red vertex id of some `t_{0,n}` (vertex `0 = u_0` is always red). -/
structure FutureVertex (Z : ℕ → Step) where
  val : ℕ
  property : val = 0 ∨ ∃ n, (MullinTriangulation.ofWalk (prefixList Z n)).vred[val]? = some true
/-- The directed FUI Mullin map `(m_{0,∞}, E_{0,∞})` as a quiver: the orientation `E_{0,∞}` is the increasing union of the orientations `E_{0,n}` (stable dart ids); one arrow for each oriented dart. -/
instance instQuiverFutureVertex (Z : ℕ → Step) : Quiver (FutureVertex Z) where
  Hom a b := {x : MDart // ∃ n, x ∈ orientation (prefixList Z n) ∧ (MullinTriangulation.ofWalk (prefixList Z n)).tailM x = a.val ∧
    (MullinTriangulation.ofWalk (prefixList Z n)).headM x = b.val}
/-- The vertex `x_k` of the directed FUI Mullin map as an element of `FutureVertex`, for `k ∈ ℤ` (`none` iff it does not exist, i.e. the hitting time is infinite). -/
def xVertex (Z : ℕ → Step) (k : ℤ) : Option (FutureVertex Z) :=
  match k with
  | .ofNat j =>
    if j = 0 then some ⟨0, Or.inl rfl⟩ else
    (hitTimeR Z j).bind fun n =>
      if h : (MullinTriangulation.ofWalk (prefixList Z n)).vred[(MullinTriangulation.ofWalk
          (prefixList Z n)).u]? = some true then some ⟨_, Or.inr ⟨n, h⟩⟩ else none
  | .negSucc j => (hitTimeL Z (j + 1)).bind fun n =>
      if h : (MullinTriangulation.ofWalk (prefixList Z n)).vred[(MullinTriangulation.ofWalk
          (prefixList Z n)).u]? = some true then some ⟨_, Or.inr ⟨n, h⟩⟩ else none
/-- The time `n ≥ 1` is a simultaneous running minimum time of the walk: both coordinates of `W(n)` are at their running minima (Definition 3.3, equation (3.2)). -/
def IsSimultaneousRunningMin (Z : ℕ → Step) (n : ℕ) : Prop := 1 ≤ n ∧ ∀ j ≤ n, (walkAt Z n).1 ≤ (walkAt Z j).1 ∧ (walkAt Z n).2 ≤ (walkAt Z j).2
/-- The set `S` of simultaneous running minimum times (Definition 3.3). -/
def simultaneousRunningMinTimes (Z : ℕ → Step) : Set ℕ := {n | IsSimultaneousRunningMin Z n}
run_cmd Lean.modifyEnv fun env => Lean.Meta.sparseCasesOnCacheExt.setState (log := .unlogged) env {}
/-- The triangles `Δ_a, Δ_b` (`a < b`) incident to the two darts of edge `k` of a Mullin triangulation, if both darts lie in a triangle (edge `k` is then an edge of the dual cubic map `t*` minus the external face). -/
def MullinTriangulation.dualEdge (s : MullinTriangulation) (k : ℕ) : Option (ℕ × ℕ) :=
  match s.triOf (2 * k), s.triOf (2 * k + 1) with
  | some t₁, some t₂ => some (min t₁.birth t₂.birth, max t₁.birth t₂.birth)
  | _, _ => none
/-- The vertices `i*` (`lo < i ≤ hi`) of the induced discrete mated map `t*_{lo,hi}` of the walk `xs`: the triangles `Δ_i` of `t_n`. -/
structure MatedVertex (xs : List Step) (lo hi : ℕ) where
  val : ℕ
  lo_lt : lo < val
  le_hi : val ≤ hi
/-- The (directed) induced discrete mated map `t*_{lo,hi}` of the walk `xs`: a multigraph with one arrow `i* → j*` (`i < j`) for every edge of the dual cubic map of `t_n` shared by the triangles `Δ_i`, `Δ_j` (so it has parallel arrows when two triangles share two edges). For `lo = 0`, `hi = n = |xs|` this is `t*_{0,n}` and its orientation; for `lo < hi ≤ n` it is the subgraph induced on `{lo+1, …, hi}`. Equations (7.4)-(7.6) describe its arrows by the walk. -/
instance instQuiverMatedVertex (xs : List Step) (lo hi : ℕ) : Quiver (MatedVertex xs lo hi) where
  Hom a b := {k : ℕ // (MullinTriangulation.ofWalk xs).dualEdge k = some (a.val, b.val) ∧ a.val < b.val}
/-- An arc diagram of size `n` (Definition 1.9): a non-crossing perfect matching of `{1, …, 2n}`, here of `Fin (2n)`, as a fixed-point-free involution with no crossing pair of arcs. -/
def ArcDiagram (n : ℕ) : Type := {U : Fin (2 * n) → Fin (2 * n) // (∀ i, U (U i) = i) ∧ (∀ i, U i ≠ i) ∧
    ∀ a b : Fin (2 * n), a < b → b < U a → U a < U b → False}
/-- A meandric system of size `n` (Definition 1.9): a pair of an upper and a lower arc diagram. -/
def MeandricSystem (n : ℕ) : Type := ArcDiagram n × ArcDiagram n
/-- The points `1, …, 2n` of a meandric system, as the vertices of the planar map `MS_n` (Definition 1.9). -/
structure MeandricPoint {n : ℕ} (M : MeandricSystem n) where
  pt : Fin (2 * n)
/-- The directed meandric system `(MS_n, E_{MS_n})` (Definition 1.9) as a quiver on the points `{1, …, 2n}`: an arrow `a → b` with `a < b` for each of the three kinds of edges joining them: the segment `[a, a+1]` (kind `0`), an arc of the upper diagram (kind `1`), an arc of the lower diagram (kind `2`); parallel edges give parallel arrows. -/
instance instQuiverMeandricPoint {n : ℕ} (M : MeandricSystem n) : Quiver (MeandricPoint M) where
  Hom a b := {e : Fin 3 // a.pt < b.pt ∧ (e = 0 → b.pt.val = a.pt.val + 1) ∧ (e = 1 → M.1.1 a.pt = b.pt) ∧ (e = 2 → M.2.1 a.pt = b.pt)}
/-- The two points `i < j` of `ℤ` are joined by an arc of the infinite arc diagram of the walk `S: ℤ → ℤ` (equation (7.7), `Universality.tex` Section 7.1): `S(i-1) = S(j) < min_{i ≤ k ≤ j-1} S(k)`. -/
def IsMeandricArc (S : ℤ → ℤ) (i j : ℤ) : Prop := i < j ∧ S (i - 1) = S j ∧ ∀ k, i ≤ k → k ≤ j - 1 → S j < S k
/-- The vertices `lo < k ≤ hi` of the induced open meandric system `IMS_{lo,hi}` of the pair of walks `(SL, SR)`. -/
structure OpenMeandricVertex (SL SR : ℤ → ℤ) (lo hi : ℤ) where
  val : ℤ
  lo_lt : lo < val
  le_hi : val ≤ hi
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The directed induced open meandric system `(IMS_{lo,hi}, E_{IMS_{lo,hi}})` of a pair `(SL, SR)` of two-sided walks (equation (7.7)): the subgraph of the infinite meandric system induced by `{lo+1, …, hi}`, with an arrow `a → b` (`a < b`) for each of the three kinds of edges joining them: the segment `[a, a+1]` (kind `0`), an upper arc (`SL`, kind `1`), a lower arc (`SR`, kind `2`). -/
instance instQuiverOpenMeandricVertex (SL SR : ℤ → ℤ) (lo hi : ℤ) : Quiver (OpenMeandricVertex SL SR lo hi) where
  Hom a b := {e : Fin 3 // a.val < b.val ∧ (e = 0 → b.val = a.val + 1) ∧
    (e = 1 → IsMeandricArc SL a.val b.val) ∧ (e = 2 → IsMeandricArc SR a.val b.val)}
/-- The measurable structure on `Step` (all subsets are measurable). -/
instance instMeasurableSpaceStep : MeasurableSpace Step := ⊤
/-- Every singleton of `Step` is measurable. -/
instance instMeasurableSingletonClassStep : MeasurableSingletonClass Step := ⟨fun _ => trivial⟩
/-- `Step` is a finite type (written by hand: `deriving Fintype` is unavailable in module files). -/
instance instFintypeStep : Fintype Step := ⟨{.e1, .e2, .n1, .n2}, by intro x; cases x <;> simp⟩
/-- The uniform law on the four steps `(±1,0)`, `(0,±1)` of the simple random walk on `ℤ²`. -/
def uniformStep : Measure Step := uniformOn (Set.univ : Set Step)
/-- `uniformStep` is a probability measure. -/
instance instIsProbabilityMeasureUniformStep : IsProbabilityMeasure uniformStep := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
/-- The law of the one-sided infinite simple random walk `Z = (L, R): ℤ≥0 → ℤ²` started at `(0,0)`, as the law of its increments on the canonical space `ℕ → Step`: the product of the uniform step law at). -/
def walkLaw : Measure (ℕ → Step) := Measure.infinitePi fun _ => uniformStep
/-- `walkLaw` is a probability measure. -/
instance instIsProbabilityMeasureWalkLaw : IsProbabilityMeasure walkLaw := by
  unfold walkLaw; infer_instance
/-- The law of the first `n` steps of a simple random walk on `ℤ²` as a measure on `Fin n → Step`: the uniform Mullin map of size `n` is the Mullin map of this walk (Proposition 2.7, Lemma 2.10). -/
def uniformWalk (n : ℕ) : Measure (Fin n → Step) := Measure.pi fun _ => uniformStep
/-- Quadrant excursions of length `m`: walks of `m` steps that stay in the closed first quadrant and end at `(0,0)`. -/
def IsQuadrantExcursion {m : ℕ} (w : Fin m → Step) : Prop :=
  (∀ p ∈ walkPos (List.ofFn w), 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ (walkPos (List.ofFn w)).getLastD (0, 0) = (0, 0)
/-- The law of the encoding walk of the directed UST map with `n` edges: the uniform law on the quadrant excursions of length `2n`. -/
def ustWalkLaw (n : ℕ) : Measure (Fin (2 * n) → Step) := uniformOn {w : Fin (2 * n) → Step | IsQuadrantExcursion w}
/-- The measurable structure on meandric systems of a given size (all subsets are measurable). -/
instance instMeasurableSpaceMeandricSystem (n : ℕ) : MeasurableSpace (MeandricSystem n) := ⊤
/-- The uniform law on meandric systems of size `n` (Definition 1.9): the uniform law on the pairs (upper, lower) of arc diagrams of size `n`. -/
def uniformMeandricSystem (n : ℕ) : Measure (MeandricSystem n) := uniformOn Set.univ
/-- The shortest directed distance `sdp` as an element of `ℝ≥0∞` (`⊤` for unreachable endpoints), so that real bounds compare correctly with infinite distances. -/
abbrev sdpE {V : Type*} [Quiver V] (a b : V) : ℝ≥0∞ := (DirectedDistances.sdp a b : ℕ∞)
/-- The edge condition (1.11) of the infinite `√2`-mated-CRT map for one Brownian coordinate `B` and two integer points `i, j`: `inf_{[i-1,i]} B ∨ inf_{[j-1,j]} B ≤ inf_{[i,j-1]} B`, with `sInf` of the image of the compact interval (a minimum for a continuous `B`). -/
def matedCond (B : ℝ → ℝ) (i j : ℤ) : Prop := max (sInf (B '' Set.Icc ((i : ℝ) - 1) i)) (sInf (B '' Set.Icc ((j : ℝ) - 1) j)) ≤
    sInf (B '' Set.Icc (i : ℝ) ((j : ℝ) - 1))
/-- The vertices `lo < k ≤ hi` of the induced `√2`-mated-CRT map `G_{lo,hi}` of a pair `(L, R)` of paths (Definition 1.11). -/
structure MatedCRTVertex (L R : ℝ → ℝ) (lo hi : ℤ) where
  val : ℤ
  lo_lt : lo < val
  le_hi : val ≤ hi
/-- The directed induced `√2`-mated-CRT map `(G_{lo,hi}, E_{G_{lo,hi}})` of a pair `(L, R)` of paths (Definition 1.11) as a quiver: an arrow `a → b` (`a < b`) for each of the two conditions of (1.11) that holds (`e = 0`: the condition for `L`; `e = 1`: for `R`); the orientation goes from the smaller to the larger point and parallel edges give parallel arrows. -/
instance instQuiverMatedCRTVertex (L R : ℝ → ℝ) (lo hi : ℤ) : Quiver (MatedCRTVertex L R lo hi) where
  Hom a b := {e : Fin 2 // a.val < b.val ∧ (e = 0 → matedCond L a.val b.val) ∧ (e = 1 → matedCond R a.val b.val)}
/-- The vertex `i` of `G_{0,n}` corresponding to the vertex `i*` of the discrete mated map `t*_{0,n}` (the same integer; Section 7.1). -/
def MatedVertex.toMatedCRT {xs : List Step} {n : ℕ} (a : MatedVertex xs 0 n) (L R : ℝ → ℝ) : MatedCRTVertex L R 0 n :=
  ⟨a.val, by exact_mod_cast a.lo_lt, by exact_mod_cast a.le_hi⟩
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The vertex `i` of `IMS_{0,n}` corresponding to the vertex `i*` of the discrete mated map `t*_{0,n}` (the same integer; Section 7.1). -/
def MatedVertex.toOpenMeandric {xs : List Step} {n : ℕ} (a : MatedVertex xs 0 n) (SL SR : ℤ → ℤ) : OpenMeandricVertex SL SR 0 n :=
  ⟨a.val, by exact_mod_cast a.lo_lt, by exact_mod_cast a.le_hi⟩
/-- The position at time `k ∈ ℤ` of the simple random walk on `ℤ` with steps `±1` given by `ε` (`+1` for `true`; empty sum, `0`, for `k ≤ 0`): the coordinate walks `Z̃ = (Z̃¹, Z̃²)` of Proposition 7.2. -/
def signWalk {n : ℕ} (ε : Fin n → Bool) (k : ℤ) : ℤ := ∑ j : Fin n with (j.val : ℤ) < k, (if ε j then 1 else -1)
/-- The uniform law on the four steps `(±1, ±1)` of the pair `Z̃` of independent simple random walks on `ℤ` (Proposition 7.2). -/
def uniformSignPair : Measure (Bool × Bool) := uniformOn (Set.univ : Set (Bool × Bool))
/-- The Euclidean distance on `ℝ²` (the norm `|·|` of equations (7.9)-(7.12)). -/
def eucl (a b : ℝ × ℝ) : ℝ := Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)
/-- `IsBrownianReal` restricted to the time interval `[0,T]`: the finite-dimensional laws at times `t ≤ T` are those of Brownian motion and the paths are a.s. continuous on `[0,T]` (the marginal premise of the couplings of Proposition 7.2, which only see `B|[0,n]`). -/
structure IsBrownianRealOn {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop where
  hasLaw : ∀ I : Finset ℝ≥0, (∀ t ∈ I, t ≤ T) → HasLaw (fun ω => I.restrict (B · ω)) (BrownianReal.projectiveFamily I) P
  cont : ∀ᵐ ω ∂P, ContinuousOn (B · ω) {t | t ≤ T}
/-- **Two-sided planar Brownian motion** (Def 1.11: `Z = (L, R)` with `L`, `R` independent bi-infinite Brownian motions, `L(0) = R(0) = 0`): the four one-sided paths `t ↦ L(t)`, `t ↦ L(-t)`, `t ↦ R(t)`, `t ↦ R(-t)` on `ℝ≥0` are Brownian motions, and they are independent as elements of `ℝ≥0 → ℝ`. The index `(c, s): Bool × Bool` selects `L` (`c = true`) or `R`, and forward time (`s = true`) or backward time. -/
structure IsTwoSidedPlanarBM {Ω : Type*} [MeasurableSpace Ω] (L R : ℝ → Ω → ℝ)
    (P : Measure Ω) : Prop where
  brownian : ∀ (c s : Bool), IsBrownianReal
    (fun (t : ℝ≥0) ω => (if c then L else R) (if s then (t : ℝ) else -(t : ℝ)) ω) P
  indep : iIndepFun (fun (i : Bool × Bool) ω (t : ℝ≥0) => (if i.1 then L else R) (if i.2 then (t : ℝ) else -(t : ℝ)) ω) P
/-- Condition (3) of the event `E^n` of Proposition 7.2 / Lemma 7.3 for one coordinate `b` in (7.13): for all `0 ≤ i₁ < i₂ ≤ n` with `inf_{[i₁,i₂]} (b - b(i₁)) ≥ -6c log n` and `|b(i₂) - b(i₁)| ≤ 6c log n`, the number of unit cells `[j-1, j] ⊆ [0, n]` with `j ∈ [i₁, i₂]` on which `inf (b - b(i₁)) ≤ 7c log n` is at most `c³ (log n)³` (cells inside `[0,n]`). -/
def Cond3 (n : ℕ) (c : ℝ) (b : ℝ≥0 → ℝ) : Prop := ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ ≤ n →
    (∀ t : ℝ≥0, (i₁ : ℝ) ≤ t → (t : ℝ) ≤ i₂ → -(6 * c * Real.log n) ≤ b t - b i₁) →
    |b i₂ - b i₁| ≤ 6 * c * Real.log n → (((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => b t - b i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * Real.log n)).card : ℝ)
      ≤ c ^ 3 * (Real.log n) ^ 3
/-- A sequence of couplings of `Z|[0,n]` (a simple random walk on `ℤ²`), `Z̃|[0,n]` (a pair of independent simple random walks on `ℤ`) and `B|[0,n]` (a planar Brownian motion `(L, R)`), labelled by `n ∈ ℤ₊` (Proposition 7.2): the `n`-th coupling lives on a probability space `(Ω n, P n)` carrying the steps `Z n` and `S n` (laws `uniformWalk n` and the product of `uniformSignPair`) and two coordinates `L n`, `R n` which are Brownian on `[0,n]` and independent as paths on `[0,n]` (the source couples only `B|[0,n]`). The coupling is not required to be an independent product. -/
structure IsCouplingSeq {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) : Prop where
  prob : ∀ n, IsProbabilityMeasure (P n)
  hZ : ∀ n, HasLaw (Z n) (uniformWalk n) (P n)
  hS : ∀ n, HasLaw (S n) (Measure.pi fun _ : Fin n => uniformSignPair) (P n)
  hL : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (L n) (P n)
  hR : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (R n) (P n)
  hLR : ∀ n : ℕ, IndepFun (fun ω (t : Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) => L n t ω)
    (fun ω (t : Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) => R n t ω) (P n)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The exponential-moment property (7.8) of a sequence of couplings: for the two walks `√2 Z` and `Z̃`, `E[exp(b₀ max_{j ≤ n} |· (j) - B(j)|)] ≤ C n^{b₁}` for all large `n` (Lebesgue integral in `ℝ≥0∞`, so that a non-integrable moment does not satisfy it). -/
def KMTMoment {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) (b₀ b₁ : ℝ) : Prop := (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      eucl (Real.sqrt 2 * ((listWalkAt (List.ofFn (Z n ω)) j).1 : ℝ),
          Real.sqrt 2 * ((listWalkAt (List.ofFn (Z n ω)) j).2 : ℝ))
        (L n ((j : ℕ) : ℝ≥0) ω, R n ((j : ℕ) : ℝ≥0) ω))) ∂(P n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ b₁)) ∧
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      eucl ((signWalk (fun i => (S n ω i).1) j : ℝ), (signWalk (fun i => (S n ω i).2) j : ℝ))
        (L n ((j : ℕ) : ℝ≥0) ω, R n ((j : ℕ) : ℝ≥0) ω))) ∂(P n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ b₁))
/-- The event of Proposition 7.2 at level `n` and constant `c`: for all `1 ≤ i < j ≤ n`, `c⁻¹ (log n)⁻³ sdp_{DM_{0,n}}(i*, j*) ≤ sdp_{IMS_{0,n}}(i, j) ≤ c (log n)³ sdp_{DM_{0,n}}(i*, j*)`, and the same with `G_{0,n}` (the induced mated-CRT map of the Brownian paths `bl`, `br`) in place of `IMS_{0,n}`. The discrete mated map is that of the walk `z`, the open meandric system that of the two `±1` walks of `s` (equation (7.7)); vertices `i*`, `i` are matched by the integer `i`. -/
def CompEvent (n : ℕ) (c : ℝ) (z : Fin n → Step) (s : Fin n → Bool × Bool) (bl br : ℝ≥0 → ℝ) : Prop :=
  ∀ a b : MatedVertex (List.ofFn z) 0 n, a.val < b.val → ((ENNReal.ofReal (c⁻¹ * ((Real.log n) ^ 3)⁻¹) * sdpE a b ≤
        sdpE (a.toOpenMeandric (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2)))
          (b.toOpenMeandric (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2))) ∧
      sdpE (a.toOpenMeandric (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2)))
          (b.toOpenMeandric (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2))) ≤
        ENNReal.ofReal (c * (Real.log n) ^ 3) * sdpE a b) ∧ (ENNReal.ofReal (c⁻¹ * ((Real.log n) ^ 3)⁻¹) * sdpE a b ≤
        sdpE (a.toMatedCRT (fun t => bl t.toNNReal) (fun t => br t.toNNReal))
          (b.toMatedCRT (fun t => bl t.toNNReal) (fun t => br t.toNNReal)) ∧ sdpE (a.toMatedCRT (fun t => bl t.toNNReal) (fun t => br t.toNNReal))
          (b.toMatedCRT (fun t => bl t.toNNReal) (fun t => br t.toNNReal)) ≤
        ENNReal.ofReal (c * (Real.log n) ^ 3) * sdpE a b))
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The good event `E^n(c)` of Lemma 7.3, conditions (7.9)-(7.13): (1) for every integer `j ≤ n`, `|√2 Z(j) - B(j)|` and `|Z̃(j) - B(j)|` are at most `(c/10) log n` (Euclidean norm); (2) for `i ∈ [1,n]` and `u, v ∈ [i-1,i]`, `|B(u) - B(v)| ≤ log n`; (3) `Cond3` for each of the two coordinates (the count over the cells inside `[0,n]`). -/
def GoodEvent (n : ℕ) (c : ℝ) (z : Fin n → Step) (s : Fin n → Bool × Bool) (bl br : ℝ≥0 → ℝ) : Prop := (∀ j : ℕ, j ≤ n →
      eucl (Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).1 : ℝ), Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).2 : ℝ))
          (bl j, br j) ≤ c / 10 * Real.log n ∧ eucl ((signWalk (fun i => (s i).1) j : ℝ), (signWalk (fun i => (s i).2) j : ℝ)) (bl j, br j) ≤
        c / 10 * Real.log n) ∧ (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i → (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i →
      eucl (bl u, br u) (bl v, br v) ≤ Real.log n) ∧ Cond3 n c bl ∧ Cond3 n c br
/-- The orientation `E^L` of the left geodesic map, as a set of darts of the left map: the restriction to the left map of the orientation `E_m` of the Mullin map of `xs` (Definition 2.15). -/
def leftRestrictedOrient (xs : List Step) : List MDart :=
  match leftGeodesicMap xs with
  | .point => []
  | .proper m => m.dom.filter fun d => d ∈ orientation xs
run_cmd Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}
/-- The orientation `E^R` of the right geodesic map, as a set of darts of the right map: the restriction to the right map of `E_m`, except that every edge of the leftmost directed geodesic `P` is singly oriented along `P` (Definition 2.15); for `leftmostGeodesic xs = none` (which never occurs) the geodesic is taken empty. -/
def rightRestrictedOrient (xs : List Step) : List MDart :=
  match rightGeodesicMap xs with
  | .point => []
  | .proper m => m.dom.filter fun d =>
    let P := (leftmostGeodesic xs).getD []
    if d ∈ P ∨ (MullinTriangulation.ofWalk xs).alp d ∈ P then d ∈ P else d ∈ orientation xs
/-- The predicate of Theorem 1.5 on a function `X: ℤ → ℤ`: `X 0 = 0`, and for all `k, k' ∈ ℤ` and every sequence `(w_j)` of distinct vertices of `M_{0,∞}` such that each of `x_k`, `x_{k'}` can be joined to each `w_j` by a directed path, `X k' - X k = sdp(x_{k'}, w_j) - sdp(x_k, w_j)` for all large `j`. (A non-existing `x_k` imposes no condition; the almost sure uniqueness in `thm_1_5` forces all `x_k` to exist.) -/
def IsBusemann (ω : ℕ → Step) (X : ℤ → ℤ) : Prop := X 0 = 0 ∧ ∀ (k k' : ℤ) (a b : FutureVertex ω), xVertex ω k = some a → xVertex ω k' = some b →
    ∀ w : ℕ → FutureVertex ω, Function.Injective w → (∀ j, DirectedDistances.sdp a (w j) ≠ ⊤ ∧ DirectedDistances.sdp b (w j) ≠ ⊤) → ∃ J : ℕ, ∀ j ≥ J,
        X k' - X k = ((DirectedDistances.sdp b (w j)).toNat : ℤ) - ((DirectedDistances.sdp a (w j)).toNat : ℤ)
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The value at time `t` of a cadlag path on `[0,∞)` (`0` is used for `t < 0`, so that this is a total function; only `t ≥ 0` is observed). -/
def evalAt (t : ℝ) (x : DirectedDistances.Probability.CadlagLocalZero) : ℝ := x.1.1 ⟨max t 0, le_max_right _ _⟩
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- `μ` is the law, on cadlag paths `[0,∞) → ℝ` started at `0`, of a strictly `α`-stable mean zero Lévy process with only upward jumps (Theorem 1.6): independent increments over every finite partition, stationary increments, strict stability `X_t =d t^{1/α} X_1`, non-degeneracy, integrable with zero mean, and almost surely no negative jump (`leftLim ≤ value`). -/
structure IsStrictStableUpwardLevyLaw (α : ℝ) (μ : Measure DirectedDistances.Probability.CadlagLocalZero) : Prop where
  isProb : IsProbabilityMeasure μ
  indepIncr : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → iIndepFun (fun (j : Fin n) (x : DirectedDistances.Probability.CadlagLocalZero) =>
      evalAt (t j.succ) x - evalAt (t j.castSucc) x) μ
  stationaryIncr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h → μ.map (fun x => evalAt (s + h) x - evalAt s x) = μ.map (evalAt h)
  strictlyStable : ∀ t : ℝ, 0 < t → μ.map (evalAt t) = μ.map (fun x => t ^ (1 / α) * evalAt 1 x)
  nondegenerate : μ {x | evalAt 1 x ≠ 0} ≠ 0
  meanZero : Integrable (evalAt 1) μ ∧ ∫ x, evalAt 1 x ∂μ = 0
  upwardJumps : ∀ᵐ x ∂μ, ∀ t : Set.Ici (0 : ℝ), Function.leftLim x.1.1 t ≤ x.1.1 t
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
-- Match ScalingPath.lean’s choice of NeZero.one for (1 : ℝ) in the positivity proof.
attribute [-instance] NeZero.charZero_one in
/-- The rescaled floor path `t ↦ k^{-2/3} X(⌊k t⌋)` of a function `X: ℤ → ℤ` as a cadlag path on `ℝ`, with `k` replaced by `k + 1` so that the scale is positive (Theorem 1.6). -/
def scalingPath (X : ℤ → ℤ) (k : ℕ) : DirectedDistances.Probability.WholeLineCadlag :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * (X ⌊((k + 1 : ℕ) : ℝ) * t⌋ : ℝ),
    DirectedDistances.Probability.floorStep_isCadlag (fun j => (X j : ℝ)) _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩
end DirectedUST

namespace DirectedUST.Palomar
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Theorem 1.5: almost surely there is a unique `X: ℤ → ℤ` satisfying the Busemann predicate `IsBusemann`, and there is a measurable version `ω ↦ X ω` of it. -/
theorem thm_1_5 : (∀ᵐ ω ∂walkLaw, ∃! X : ℤ → ℤ, IsBusemann ω X) ∧
    ∃ X : (ℕ → Step) → ℤ → ℤ, Measurable X ∧ ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω) := by sorry
/-- Theorem 1.6: for every measurable almost sure Busemann function `X`, the rescaled paths `k^{-2/3} X(⌊k ·⌋)` converge in law, in the local Skorokhod J1 topology, to the whole-line path obtained by gluing two independent copies, with the left-limit reversal of `wholeLineGlueZero`, of a strictly `3/2`-stable mean zero Lévy process `μ` with only upward jumps. -/
theorem thm_1_6 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : ∃ μ : ProbabilityMeasure DirectedDistances.Probability.CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure DirectedDistances.Probability.CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Step) => scalingPath (X ω) k) atTop
        DirectedDistances.Probability.wholeLineGlueZero (fun _ => walkLaw)
        ((μ : Measure DirectedDistances.Probability.CadlagLocalZero).prod
          (μ : Measure DirectedDistances.Probability.CadlagLocalZero)) := by sorry
/-- Theorem 1.7(1): the increments `X(k) - X(k-1)`, `k ∈ ℤ`, of the Busemann function are mutually independent. -/
theorem thm_1_7_1 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => X ω k - X ω (k - 1)) walkLaw := by sorry
/-- Theorem 1.7(2): the increments for `k ≥ 1` have the same distribution, and the increments for `k ≤ 0` have the same distribution. -/
theorem thm_1_7_2 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : (∀ k : ℤ, 1 ≤ k →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 1 - X ω 0) walkLaw walkLaw) ∧ (∀ k : ℤ, k ≤ 0 →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 0 - X ω (-1)) walkLaw walkLaw) := by sorry
/-- Theorem 1.7(3): there is `c₁ > 0` with `P[X(1) - X(0) ≤ -x] ≤ exp(-c₁ x)` for all `x ≥ 0`. -/
theorem thm_1_7_3 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → walkLaw.real {ω | ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x} ≤ Real.exp (-(c * x)) := by sorry
/-- Theorem 1.7(4): almost surely `X(k) - X(k-1) ≤ 1` for all `k ≤ 0`. -/
theorem thm_1_7_4 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → X ω k - X ω (k - 1) ≤ 1 := by sorry
/-- Theorem 1.8: `X(1) - X(0)` and `X(0) - X(-1)` are integrable with mean `0`, and with one constant `c₂ > 0`, `P[X(1) - X(0) ≥ x] = c₂ x^{-3/2} + o(x^{-3/2})` and `P[X(0) - X(-1) ≤ -x] = c₂ x^{-3/2} + o(x^{-3/2})` as `x → ∞`. -/
theorem thm_1_8 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    (Integrable (fun ω => ((X ω 1 - X ω 0 : ℤ) : ℝ)) walkLaw ∧ ∫ ω, ((X ω 1 - X ω 0 : ℤ) : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => ((X ω 0 - X ω (-1) : ℤ) : ℝ)) walkLaw ∧ ∫ ω, ((X ω 0 - X ω (-1) : ℤ) : ℝ) ∂walkLaw = 0) ∧ ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ ((X ω 1 - X ω 0 : ℤ) : ℝ)} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧ ((fun x : ℝ => walkLaw.real {ω | ((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) := by sorry
/-- Theorem 1.10: for the directed uniform meandric system `(MS_n, E_{MS_n})` of size `n`, for every `p > 0`, `P[n^{1/3} (log n)^{-5} ≤ max_{i ≤ j} sdp(i,j) ≤ n^{1/3} (log n)^8] = 1 - O_n(n^{-p})`. -/
theorem thm_1_10 (p : ℝ) (hp : 0 < p) : (fun n : ℕ => (uniformMeandricSystem n).real {M | ¬ (
        (∃ a b : MeandricPoint M, a.pt ≤ b.pt ∧ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MeandricPoint M, a.pt ≤ b.pt → sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := by sorry
/-- Theorem 1.12: for the induced `√2`-mated-CRT map `(G_{0,n}, E_{G_{0,n}})` of a two-sided planar Brownian motion `(L, R)`, for every `p > 0`, `P[n^{1/3} (log n)^{-5} ≤ max_{i ≤ j} sdp(i,j) ≤ n^{1/3} (log n)^8] = 1 - O_n(n^{-p})`. -/
theorem thm_1_12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L R : ℝ → Ω → ℝ) (hB : IsTwoSidedPlanarBM L R P) (p : ℝ) (hp : 0 < p) : (fun n : ℕ => P.real {ω | ¬ (
        (∃ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val ∧ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val → sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := by sorry
/-- Proposition 2.7: `f₂ ∘ f₁` maps every walk to an intrinsic Mullin map of the same size with `f₃ ∘ f₂ ∘ f₁ = id`, and every intrinsic Mullin map (over any dart type) has an encoding walk of length its size and is isomorphic to `f₂ (f₁ (f₃ m))`; so `f₁`, `f₂`, `f₃` are bijections between walks of length `n`, Mullin triangulations of size `n` and isomorphism classes of Mullin maps of size `n`; the encoding walk is invariant under isomorphism (the third conjunct: `f₃` is well defined on isomorphism classes, so `f₂ ∘ f₁` is injective up to isomorphism). -/
theorem prop_2_7 : (∀ xs : List Step, (mullinMap xs).IsMullin ∧ (mullinMap xs).size = xs.length ∧ (mullinMap xs).encodingWalk = xs) ∧
    (∀ (D : Type) [DecidableEq D] (m : MMap D), m.IsMullin → m.encodingWalk.length = m.size ∧ MMap.Iso m (mullinMap m.encodingWalk)) ∧
    (∀ (D D' : Type) [DecidableEq D] [DecidableEq D'] (m : MMap D) (m' : MMap D'),
      m.IsMullin → m'.IsMullin → MMap.Iso m m' → m.encodingWalk = m'.encodingWalk) := by sorry
/-- Lemma 2.10: for the uniform Mullin map `m_n` of size `n` (the Mullin map of the uniform walk `uniformWalk n`), (1) the orientation `E_m` depends only on the unmarked data `(M̄, T, C¹, C²)`: an isomorphism of unmarked data maps oriented darts to oriented darts; (2) conditionally on the isomorphism class of the unmarked data of a walk `w₀`, the pair of indices of `(v̄, ē)` is uniform on `{0..|ba|} × {0..H}` (`|ba| + 1` vertices of the arc and `H` half edges plus the empty mark), which is uniformity of each and independence of the two. -/
theorem lemma_2_10 (n : ℕ) : (∀ (w w' : Fin n → Step) (m m' : MData MDart), mullinMap (List.ofFn w) = .proper m →
      mullinMap (List.ofFn w') = .proper m' → ∀ f : MDart → MDart, MData.IsUnmarkedIso f m m' → ∀ d ∈ m.dom, (d ∈ m.orient ↔ f d ∈ m'.orient)) ∧
    (∀ (w₀ : Fin n → Step) (i j : ℕ), i ≤ (mullinMap (List.ofFn w₀)).arcLen → j ≤ (mullinMap (List.ofFn w₀)).halfCount →
        (uniformWalk n)[| {w | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}]
            {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j} =
          ((((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) : ℕ) : ℝ≥0∞)⁻¹) := by sorry
/-- The unnormalized Boltzmann mass in Definition 2.17 is finite for all boundary sizes. -/
theorem lemma_2_18_v2 (ℓ r : ℕ) : boltzC ℓ r < ⊤ := by sorry
/-- Lemma 2.19: for the Boltzmann Mullin map with parameter `(ℓ, r)`, whose leftmost directed geodesic `P` (literal boundary arc, Definition 2.14; `|P|` is the length of `leftmostGeodesic w`) cuts it into the left and right geodesic maps (Definition 2.15): the intrinsic orientation of each cut map is the restriction `E^L`, `E^R` (so `m^L` determines `E^L` and `m^R` determines `E^R`), and the encoding walks of `m^L` and `m^R` are conditionally independent given `|P| = s`. -/
theorem lemma_2_19 (ℓ r s : ℕ) : (∀ w : List Step, IsA ℓ r w → (∀ d, d ∈ (leftGeodesicMap w).orient ↔ d ∈ leftRestrictedOrient w) ∧
      (∀ d, d ∈ (rightGeodesicMap w).orient ↔ d ∈ rightRestrictedOrient w)) ∧ (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
          {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (rightGeodesicMap w).encodingWalk = b}) := by sorry
/-- Proposition 3.5: almost surely the one-sided simple random walk has infinitely many simultaneous running minimum times (Definition 3.3). -/
theorem prop_3_5 : ∀ᵐ ω ∂walkLaw, (simultaneousRunningMinTimes ω).Infinite := by sorry
/-- Theorem 6.1: there are `c₃, c₄ > 0` such that for all `n ≥ 2` and `C > 0`, for the directed uniform Mullin map of size `n`, `P[max_{0≤i≤j≤n} sdp(u_i, u_j) ≥ C n^{1/3} (log n)²] ≤ c₃ exp(-c₄ C^{3/4})`. -/
theorem thm_6_1 : ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C → walkLaw.real {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} ≤
      c₃ * Real.exp (-(c₄ * C ^ (3 / 4 : ℝ))) := by sorry
/-- Theorem 6.2: there are `c₅, c₆ > 0` such that for all `n ≥ 2` and `C > 0`, for the directed UST map with `n` edges, `P[max_{x,x'} sdp(x,x') ≥ C n^{1/3} (log n)²] ≤ c₅ exp(-c₆ C^{3/4})`. -/
theorem thm_6_2 : ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C → (ustWalkLaw n).real {w | ∃ x y : MullinVertex (List.ofFn w),
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤ sdpE x y} ≤
      c₅ * Real.exp (-(c₆ * C ^ (3 / 4 : ℝ))) := by sorry
/-- Theorem 6.4: for each `δ ∈ (0,1)` there are `A > 1` and `N` such that for all `n ≥ N`, with probability at least `1 - δ` for the directed uniform Mullin map of size `n`: (1) every vertex of `V(m)` is within directed distance `A n^{1/3}` of some vertex of `V̄(m)`, and (2) some vertex of `V(m)` has directed distance at least `A⁻¹ n^{1/3}` from `u_0`. -/
theorem thm_6_4 : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → walkLaw.real {ω | ¬ (
      (∀ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices → ∃ w : MullinVertex (prefixList ω n),
            w.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧ sdpE v w ≤ ENNReal.ofReal (A * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∃ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices ∧
          ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ sdpE (MullinVertex.u (prefixList ω n) 0) v))} ≤ δ := by sorry
/-- Proposition 7.1: for every `p ≥ 0` there is `c_pd > 0` such that with probability `1 - O_n(n^{-p})`: `sdp_{DM_{0,n}}(i*, j*) ≥ sdp_{m_{0,n}}(u_i, u_j)` for all `1 ≤ i < j ≤ n`, and `sdp_{DM_{0,n}}(1*, n*) ≤ c_pd log n (sdp_{m_{0,n}}(u_0, u_n) + 1)`. -/
theorem prop_7_1 (p : ℝ) (hp : 0 ≤ p) : ∃ c : ℝ, 0 < c ∧ (fun n : ℕ => walkLaw.real {ω | ¬ (
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length, a.val < b.val →
        sdpE (MullinVertex.u (prefixList ω n) ⟨a.val, Nat.lt_succ_of_le a.le_hi⟩)
            (MullinVertex.u (prefixList ω n) ⟨b.val, Nat.lt_succ_of_le b.le_hi⟩) ≤ sdpE a b) ∧
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length,
        a.val = 1 → b.val = (prefixList ω n).length → sdpE a b ≤ ENNReal.ofReal (c * Real.log n) *
            (sdpE (MullinVertex.u (prefixList ω n) 0)
              (MullinVertex.u (prefixList ω n) (Fin.last (prefixList ω n).length)) + 1)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := by sorry
/-- Proposition 7.2: there is a sequence of couplings of `Z|[0,n]`, `Z̃|[0,n]` and `B|[0,n]` such that for every `p > 0` there is `c_du > 0` with `P_n[CompEvent] = 1 - O_n(n^{-p})`. -/
theorem prop_7_2 : ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R ∧ ∀ p : ℝ, 0 < p → ∃ c : ℝ, 0 < c ∧ (fun n : ℕ => (P n).real {ω | ¬ CompEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := by sorry
/-- Lemma 7.3: for `b₀ > 0`, `b₁` and `p > 0` there is `c₀ > 0`, depending only on `(p, b₀, b₁)`, such that for every sequence of couplings with the exponential moment (7.8) and every `c ≥ c₀`, `P_n[E^n(c)] = 1 - O_n(n^{-p})` (condition (3) counted inside `[0,n]`). -/
theorem lemma_7_3 (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R → KMTMoment P Z S L R b₀ b₁ → ∀ c : ℝ, c₀ ≤ c →
        (fun n : ℕ => (P n).real {ω | ¬ GoodEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := by sorry

end DirectedUST.Palomar
end
end
