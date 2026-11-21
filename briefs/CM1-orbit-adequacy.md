# Brief CM1: combinatorial core, packet C1-A (orbit adequacy and cycle counts for the frozen list-bounded orbit computations)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-17),
and the design `P/review/plans/COMB-design.md` §1.1 (the table of frozen definitions, their fuel windows and the adequacy lemmas they
force), §2.1–2.2, §3 A, §5 (row C1-A and what later packets need from it: P3/PR3 uses the cycle-count insertion/pairing deltas,
C2-B the single-cycle argument), §7 R5 (list-vs-`Perm` friction: do one transfer to `Equiv.Perm {d // d ∈ dom}`), and Appendix A
(section A: `PermOn`, `iterate_mem_orbit`, `orbKey_eq_iff`, `orbCount_eq_card`, verbatim elaborated statements). Frozen definitions
(read-only; import them): `P/DirectedUST/Frozen/MullinMap/{MData,MData_orbit,MData_orbKey,MData_orbCount}.lean`,
`P/DirectedUST/Frozen/Triangulation/IterList.lean` (check the exact files). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): generic adequacy layer under every Mullin packet (design Layer A); no draft anchor.

## Goal (bounded, ≈1.8k lines)

New files `P/DirectedUST/Infrastructure/Mullin/Generic/Orbit.lean` and `.../Generic/OrbCount.lean` (namespace `DirectedUST.Mullin`):
1. `getElem_iterList`, `PermOn`, the transfer `PermOn m f → Equiv.Perm {d // d ∈ m.dom}` (with `m.dom.Nodup`), `iterate_mem_orbit`,
   `mem_orbit_iff` (`y ∈ m.orbit f x ↔ ∃ k, f^[k] x = y`), `orbKey_eq_iff`, `orbCount_eq_card` (number of cycles of the induced
   permutation, as `Nat.card` of the orbit quotient or `Fintype.card` of `Equiv.Perm.cycleType`-style data — pick the form the later
   packets need and say why).
2. The cycle-count **delta lemmas** the procedure side will use (design §2.4: orbit-count deltas per step type): inserting a new dart
   into a cycle (count unchanged), adding a new fixed point (count +1), splitting/merging by composing with a transposition (count ±1),
   pairing two fixed points of an involution — stated for permutations of a finite set and transported to `orbCount` on lists
   (`dom ++ [new]`). Read §2.4 and the step cases to choose the exact forms.

Statements of Appendix A are binding where given (strengthen if needed, never weaken; say so).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Generic.OrbCount`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (~13 GB free).

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Generic/` (≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Generic/{WordMatching,Reconstruct*}.lean`; do not touch those. Hard rules: `P/briefs/_hard_rules.md`,
verbatim (importing frozen DEFINITION files is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively
in `P/.lake/probes/CM1/`; copy into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do
not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free
and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations from the design; build/axiom/gate outputs; the API later packets should use.
