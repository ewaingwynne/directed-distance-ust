# Brief LG5: Lemma 2.19 packet LG5 — orbit counts of restricted rotations and Euler additivity (`euler_add`, `isMullin_euler_of_add`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-17 (ii) DLQG1 Euler bound, AUTO-22), and the design `P/review/plans/L219-design.md` §2 idea
**(I2)** (Euler by additivity, not surgery: DLQG1's `eulerChar_le_two_of_isConnected` gives `χ ≤ 2` for connected rotation systems; counting orbits — vertices = `σ`-orbits met by the dart set, faces = `φ`-orbits —
gives `χ(m) = χ(m^L) + χ(m^R) − 2`, so `χ(m) = 2` forces `χ(m^L) = χ(m^R) = 2`; the same count for the glue gives `χ(glue) = 2` with equality; the counting needs the sector structure), §3 row EUL, §5 row LG5 (the
sector structure enters as an explicit `Prop` package `CutSplit`, proved later in LG12/LG14 with its non-vacuity lemma — **LG12 has now landed**, so you may prove `CutSplit` for the real cut maps here if it follows
from `sig_glue`, `sep_lr`, `vertex_corr_*`), and Appendix A (verbatim: `euler_add` generic form, `isMullin_euler_of_add`, `CutSplit`). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Generic/*.lean`
(`Orbit`, `OrbCount` — `orbCount_eq_cycCount`, `PermOn.toPerm`, the delta lemmas —, `EulerBridge` — the doubled map into DLQG's `CombinatorialMap` and the use of `eulerChar_le_two_of_isConnected` —, `Tree`,
`Laws`), `P/DirectedUST/Infrastructure/Mullin/Geodesic/*.lean` (`restrict`, `sigOn`, `orbit_sigOn`, `restrict_closed`, `phi_restrict_fan`), `P/DirectedUST/Internal/Lemma219/*.lean` (`Sector`, `Sep`: `sig_glue`
(corrected: two corner cases at `x¹`, `x²`), `sep_lr`, `vertex_corr_left/right`; `Sets`: `darts_cover`, `darts_inter`). DLQG1 (import only): `DirectedDistances.PlanarMap.CombinatorialMapEulerBound` (built). Do not
spawn subagents.

## Goal (bounded, ≈1.6k lines)

New file(s) `P/DirectedUST/Infrastructure/Mullin/Geodesic/EulerAdd.lean` (generic; namespace `DirectedUST.Mullin`) and, if you prove the real instance, `P/DirectedUST/Internal/Lemma219/CutSplit.lean`:
1. Orbit counts of the restricted rotations `σ_S`, `φ_S` (via `orbit_sigOn`, `phi_restrict_fan`, `orbCount_eq_cycCount`).
2. `euler_add` (generic, under the hypothesis package `CutSplit` = the sector/separation facts the count needs) and `isMullin_euler_of_add` (with DLQG1's `χ ≤ 2` for each connected piece: `χ(m) = 2` ⇒
   `χ(m^L) = χ(m^R) = 2`).
3. If cheap: `CutSplit` for the real cut maps of `w ∈ A_{ℓ,r}` from LG12's lemmas (otherwise leave it to LG14 and say what is missing). `CutSplit` must come with a non-vacuity lemma (hard rule 3) — the real
   instance is the natural one.

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). Check the count identities numerically on small walks first.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`.
Check `df -h ~` before building (disk is tight: 13 GB).

## Ownership and rules

New files only (`Geodesic/EulerAdd.lean`, `Internal/Lemma219/CutSplit.lean`, + splits; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Section5/`; do not touch it. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG5/`; copy a file
into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land
what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim), in particular `CutSplit`; deviations; build/axiom/gate outputs; what LG10 and LG14 can now consume.
