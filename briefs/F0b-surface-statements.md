# Brief F0b: the complete statement-surface probe (part 2: laws, premises, theorem anchors)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/ERRATA.md` (R0–R3, **AUTO-1…AUTO-12**, E1), `P/review/plans/statements.md` (D2: the statement designs; §§2–5, Appendix
A), `P/review/plans/surface-carriers.md` (F0a: the carrier candidate and its open items), `P/review/plans/KMT-design.md`
§§2.1–2.4 (Brownian/KMT predicates), and the landed infrastructure `P/DirectedUST/Infrastructure/Brownian/Planar.lean`
(`IsTwoSidedPlanarBM`, `exists_twoSidedPlanarBM`), `.../Cond3.lean` (`Cond3`). Do not spawn subagents.

## Goal

Produce the single statement-surface probe `P/.lake/probes/surface2/Surface.lean` that will be reviewed, shown verbatim
to the author and frozen byte-for-byte (one declaration per file, `tools/freeze_from_probe.py`). It consists of:

1. **The carrier definitions** of `P/.lake/probes/surface/Carriers.lean` (copy it to `surface2/`; never edit the
   `surface/` directory), **pruned to the definition closure of the theorem anchors below** and revised per AUTO-12:
   - drop Def 3.7 / Def 4.1 / Prop 4.4 objects (`IsLeftmostInfGeodesic`, the refinement `RDart` and left/right sets,
     `leftInfGeodesicMap`, `rightInfGeodesicMap`, `leftGeoSub`, `rightGeoSub`, `DMapClass`, `canonDMap`, `finiteSubMap`, …)
     and anything else no anchor needs (list every dropped declaration in the report; they stay available as design
     material for later internal code);
   - "leftmost directed geodesic" must be the **literal** boundary-arc definition (`leftmostBoundaryArcWith` or a cleaned
     version) — the greedy version may stay only if an anchor needs it, as a separate definition, never as "the leftmost";
   - public index arguments typed as `Fin` where the source index is bounded (e.g. `u_i` for `0 ≤ i ≤ n`), so no
     out-of-range default value is observable through a public definition; internal `getD`/`[i]!` lookups are fine only
     where every use is provably in range — document each remaining one in the report.
2. **Probability carriers and premises**: the walk law (statements.md §2.1), uniform Mullin map of size n, UST law
   (uniform quadrant excursions), Boltzmann law (already in carriers), uniform meandric system, the mated-CRT relation
   from (1.11) on a two-sided planar Brownian motion and its induced maps, the coupling package (`IsCouplingSeq`,
   `KMTMoment`), the Lévy predicate of Thm 1.6 (`IsStrictStableUpwardLevyLaw`), `IsBusemann`. **Reuse, do not
   redefine,** `IsTwoSidedPlanarBM` and `Cond3` from the landed infrastructure: the probe imports
   `DirectedUST.Infrastructure.Brownian.Planar` and `...Cond3` (they are sorry-free tracked modules and will be part of the
   frozen definition closure; if you find either unsuitable, stop and report).
3. **The theorem anchors** (statements.md §3–4 with all corrections), each `theorem … := by sorry` (allowed only in this
   untracked probe): Thm 1.5 (a.s. ∃! **plus** the existence of a measurable version, AUTO-8), Thm 1.6, Thm 1.7 (1)–(4),
   Thm 1.8 (joint, one c₂), Thm 1.10, Thm 1.12, Thm 6.1, Thm 6.2, Thm 6.4 (joint), Prop 2.7 (full bijection per AUTO-1,
   with f3∘f2∘f1 = id), Lemma 2.10, Lemma 2.18 corrected (candidate (A)+(C) of statements.md §3.13 as the default anchor
   `lemma_2_18`; candidate (B) as a second anchor `lemma_2_18_restricted`), Lemma 2.19 (on encoding walks), Prop 3.5,
   Prop 7.1, Prop 7.2, Lemma 7.3 (with the literal-within-[0,n] reading of AUTO-10, i.e. `Cond3` as landed, and the
   "∀ c ≥ c₀" form). **Thms 1.6–1.8 are stated for every measurable `X : (ℕ → Step) → ℤ → ℤ` with
   `∀ᵐ ω, IsBusemann ω (X ω)` (AUTO-8)** — there is no `busemann` definition by choice.
4. A **non-vacuity map** in the report: for every premise-carrying anchor, which existing or planned theorem makes its
   premise satisfiable (e.g. `exists_twoSidedPlanarBM` is already landed).

## Format and validation

Same format rules as `P/briefs/F0a-surface-carriers.md` ("Format" section): one module, one `namespace DirectedUST`,
one paragraph per declaration with docstring (source locator), no blank lines inside declarations, `inductive` allowed
(the freeze tool now accepts it). Validation: (1) `lake env lean .lake/probes/surface2/Surface.lean` — only the
expected `sorry` warnings (one per theorem anchor); (2) regenerate the carrier test probe on the pruned/edited carrier
part (copy `surface/CarriersTests.part.lean`, drop the tests of removed declarations, adapt the `Fin` changes) and re-run
the oracle comparison `check_oracle.py` for S1, S2, S4, S5, S6 — zero disagreements; (3) a dependency printout: for every
declaration, the project constants its type/value uses (write a small Lean `#eval`/meta probe that prints lines
`DEP <const> :: [<const>, …]`, the format `tools/freeze_from_probe.py` reads — see its docstring) into
`surface2/DEPS.txt`; (4) `surface2/SPEC.json` for the freeze tool (header imports, decl list in dependency order with
`kind` definition/theorem, proposed file paths `DirectedUST.Frozen.<Area>.<Name>`, titles).

## Output

`P/.lake/probes/surface2/{Surface.lean, CarriersTests.part.lean, gen.sh, DEPS.txt, SPEC.json, check_oracle.py}` (keep them;
untracked) and `P/review/plans/surface-statements.md`: (a) per-anchor table (Lean name, source item and locator, the
exact statement, every reading/ruling it encodes — cite AUTO-n/E1/statements.md); (b) the definition closure table
(name, source locator, meaning) with the dropped list; (c) non-vacuity map; (d) validation outputs; (e) open questions
(split: obvious with recommendation / author decisions — expected author items: Thm 1.6 predicate, Lemma 2.18 anchor
choice).

## Ownership and rules

Create only the files above. Do not edit `P/.lake/probes/surface/`, `tools/`, `review/plans/{carriers,statements}.md`, or
anything under `DirectedUST/`. Hard rules: `P/briefs/_hard_rules.md`, verbatim (the probe is untracked; `sorry` is allowed
only there). If a design statement is wrong or cannot be elaborated, stop on that item, report, and continue.

## Handoff

Files; declaration counts (definitions / theorems); validation outputs; open questions.
