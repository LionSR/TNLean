# Proof-Debt Ledger

Ranked registry of the open structural proof debts. Process rules:
[`docs/proof_debt.md`](proof_debt.md). Entry ids are stable; weekly audits update
evidence and status rather than renumbering. Closed, retired and rejected entries
are removed when they close; git history keeps them.

Tracking issue: [#4529](https://github.com/LionSR/TNLean/issues/4529), with
each open debt attached as a native sub-issue.

## Metrics

Weekly snapshot from `python3 scripts/reports/loc_report.py` (see the shrink rhythm
in [`docs/proof_debt.md`](proof_debt.md)); every quantity should trend down.

| Date | Total lines | Dup 10-line windows | Sequel files (lines) | Cap-riding | Degenerate sites | Sorries |
|------|-------------|---------------------|----------------------|------------|------------------|---------|
| 2026-07-20 | 319,850 | 1,260 | 48 (20,500) | 29 | 1,934 | 4 |
| 2026-09-19 | 369,316 | 982 | 40 (17,963) | 15 | 2,190 | 1 |

## Active open debts

None. All ranked open structural proof debts have been closed and removed from
the active registry; git history retains their records.

## Honorable mentions (ranks 11-12)

- **D11 (plumbing tax)** — `finCongr`/`Fin.cast` transport sites and
  inference-redundant `(d := d) (D := D)` annotations (`matrix_entry_cases`
  was rejected in #4627 and retired from the open candidate list). Fix
  remaining plumbing as transport lemma packs, simp sets, and tactic
  promotion — not a Fin-generalization rewrite.
- **D12 (scope-restriction accumulation)** — Live scan (2026-12-07, after
  consolidating 135 redundant markers across 67 files in `MPS/AreaLaw/`
  (outside `QueryProgram/`), `MPS/CanonicalForm/`, `MPS/Examples/`, `MPS/MPU/`,
  `MPS/ParentHamiltonian/`, `MPS/Preparation/`, and `MPS/MPDO/`): 975
  `**Scope restriction**` markers across 834 files and 626 `**Local fix**`
  markers across 509 files (1,601 total across 1,179 files; top areas:
  `MPS/AreaLaw` 370, `MPS/MPDO` 139, `MPS/Examples` 124, `PEPS/Injectivity`
  115, `MPS/Symmetry` 110, `MPS/ParentHamiltonian` 108). Consolidate redundant
  per-declaration markers to module/definition level and eliminate remaining
  per-cluster mathematical scope restrictions.
