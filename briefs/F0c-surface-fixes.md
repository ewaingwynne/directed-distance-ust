# Brief F0c: apply the statement-review fixes to the surface probe (revision 2)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-1…AUTO-13), the two review reports `P/review/audits/AU-M1-surface-A.md` and `AU-M1-surface-B.md`, and the
candidate `P/.lake/probes/surface2/Surface.lean` (current sha256 `eb674f2b7c2b9cae5065f97bfea9ec90486271695c6817f91ee022840b77ee2f`).
Do not spawn subagents.

## Work in a copy

Copy `P/.lake/probes/surface2/` to `P/.lake/probes/surface3/` and edit only `surface3/` (never touch `surface/` or
`surface2/`). The deliverable is `surface3/Surface.lean` (revision 2), with the same freeze format as before (one
`namespace DirectedUST`, one paragraph per declaration, docstring with source locator, no blank lines inside declarations).

## Fixes (exactly these; nothing else changes)

1. **A-1 (`prop_2_7`).** Add the conjunct of AU-M1-surface-A §1.1: `∀ (D D' : Type) [DecidableEq D] [DecidableEq D']
   (m : MMap D) (m' : MMap D'), m.IsMullin → m'.IsMullin → MMap.Iso m m' → m.encodingWalk = m'.encodingWalk` (adapt to the
   exact signature of `MMap.Iso`; if `Iso` is only defined within one dart type, state it within one type and say so).
   Update the docstring.
2. **A-2 (cut maps).** Remove every frozen definition that takes an arbitrary dart list `P` and has off-source behaviour on
   non-geodesic `P`. Replace them by cut maps along the **leftmost** directed geodesic only: one definition computing
   both cut maps (and the restricted orientations `E^L`, `E^R` of Def 2.15, D1A-2) from `xs` by matching on
   `leftmostGeodesic xs` (`some P` → the cut along `P`, written inline in that definition, not as a separate public
   helper over arbitrary `P`; `none` → the degenerate pair, documenting that `none` never occurs for any walk because
   the boundary arc `ba` is a directed path — the existence of a geodesic is a lemma to be proved later), plus `.1`/`.2`
   projections if convenient. The degenerate case `x¹ = x²` (empty `P`) must still give (point, `m`) as in Def 2.15.
   Then restate `lemma_2_19` on these definitions (it no longer quantifies over `P`; `|P|` is the length of
   `leftmostGeodesic w`). Keep the mathematical content of `lemma_2_19` identical (orientation clause and conditional
   independence of the encoding walks given `|P| = s`).
3. **B-1 (`IsCouplingSeq.hLR`).** Restrict the independence of `L n` and `R n` to times in `[0, n]` (e.g. the maps
   `ω ↦ (t : Set.Icc (0:ℝ≥0) n) ↦ L n t ω`), matching that the source couples only `B|[0,n]`. Update the docstring.
4. **A-7.** Repair the garbled module docstring (lines ~30–38).
5. No other declaration may change. If a fix forces a change elsewhere (e.g. a consumer of a removed definition),
   make the minimal change and list it.

## Validation (report commands and outputs)

1. `cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/surface3/Surface.lean` —
   exactly 21 `declaration uses sorry` warnings, nothing else.
2. A `diff` of `surface2/Surface.lean` vs `surface3/Surface.lean` (saved as `surface3/rev2.diff`) touching only the
   declarations above.
3. Re-run the cut-map oracle battery (S2 / D1 cut-map checks of `surface2/CarriersTests.part.lean`, adapted to the new
   definitions) against `tools/ref/geodesic.py` on all walks of length ≤ 7: zero disagreements. Re-run the Lemma 2.19
   factorization check if it exists in the test file.
4. **Regenerate `surface3/DEPS.txt`** for the new bytes: write a test file that is `Surface.lean` plus an appended
   meta command printing, for every constant whose name starts with `DirectedUST.` and that is defined in this file,
   a line `DEP <name> :: [<comma-separated used constants of its type and value>]` (use `Lean.Environment`,
   `ConstantInfo.type.getUsedConstants`, `ConstantInfo.value?`; print with `IO.println`), matching the existing
   `DEPS.txt` format; keep the generator as `surface3/deps_probe.part.lean` + `surface3/gen_deps.sh`.
5. Update `surface3/SPEC.json` (remove dropped declarations, add new ones in dependency order, keep file paths
   `DirectedUST.Frozen.<Area>.<Name>`), and run `python3 -I tools/freeze_from_probe.py .lake/probes/surface3/Surface.lean
   .lake/probes/surface3/DEPS.txt .lake/probes/surface3/SPEC.json --dry-run` — it must pass.
6. `sha256sum surface3/Surface.lean`.

## Output

The `surface3/` files above and `P/review/plans/surface-rev2.md`: the list of changes with the exact new Lean text of
every changed or new declaration, removed declarations, validation outputs, the new sha256.

## Ownership and rules

Create only `P/.lake/probes/surface3/*` and `P/review/plans/surface-rev2.md`. Hard rules: `P/briefs/_hard_rules.md`,
verbatim (`sorry` only in the untracked probe). Another worker (K9) is writing `DirectedUST/Infrastructure/KMT/`; do not
touch it.

## Handoff

Files; new sha256; validation outputs; anything that could not be done as specified.
