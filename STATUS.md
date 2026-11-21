# Status ledger

Phase: M1 (source audit + carrier design). M0 closed 2026-11-20.

DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 0

## Done
- 2026-11-20: source pinned (PDF, pdftotext transcript, arXiv TeX, GHS20 TeX); private repo created;
  PLAN.md, CLAUDE.md drafted; DLQG1 API survey `review/M0-dlqg1-api.md` (Sonnet, read-only).
- 2026-11-20: author accepted Q1–Q3 defaults (ERRATA R0–R3). R3 executed: deleted `.lake/build` of
  the five finished projects (disk 4 → 15 GB free).
- 2026-11-20 **M0 closed**: Lake module project (v4.36.0-rc2, Mathlib 9d581dff hard-linked from
  ~/meander-sublinear-crossings), DLQG1 Lake git dep @5c4602b; UNION-B closure (20 top modules,
  6955 jobs incl. Mathlib) built in 24 s, 189 MB; smoke import OK; tools copied (meander module
  versions + seal.py) and renamed; `tools/check.sh --quick` passes. Build log `.lake/logs/`.

## M1 (running)
- S1 source audit §§1–2.3 DONE (`review/source-audit/S1.md`): T3 P2 Q6 F0. P1 Thm 2.2(3) root dart not unique
  (repair: dart at corner C¹=C² containing λ₀); P2 Def 2.5(3) needs 'arc is simple'. Reference model
  `tools/ref/mullin.py` self-test PASSES (Prop 2.7 f3∘f2∘f1=id on all walks ≤ 8; literal Def 2.9 = time pairs).
- S2 source audit §§2.4–2.7 + `tools/ref/geodesic.py` (exhaustive Lemma 2.19 check) — running
- D1 carrier design DONE (`review/plans/carriers.md`, 1151 lines, Appendix A elaborates): append-only dart
  structure for t_n, literal Def 2.4/2.9, contour as σ̂/α̂ orbit; Lemma 2.19 via intrinsic Mullin-map theory
  (route b) → AUTO-1. Est. M4 ≈ 27k lines, M5 ≈ 12–17k.
- D1-A refute-first design audit (fresh Sonnet, brief `briefs/D1A-carrier-audit.md`, cross-checks the Python oracle) — running
- Queue: S2 (§§2.4–2.7), S3 (§§3–4), S4 (§5), S5 (§§6–7 + GHS20 lemmas), D1 audit (fresh Sonnet),
  D2 statement-shape design (probability spaces, Thms 1.5–1.12, 6.x), anchor probes, surface review.
