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
- **D12 (scope-restriction accumulation)** — Live scan (2026-12-06, after
  consolidating `TNLean/MPS/MPDO/` outside `CyclicActiveSector/`,
  `TNLean/MPS/Operator/PhysicalSector/`, and
  `TNLean/MPS/ParentHamiltonian/Commuting/SectorGraph/` by 94 redundant
  markers across 36 files): 982 `**Scope restriction**` markers across 764
  files and 670 `**Local fix**` markers across 495 files (1,652 total across
  1,105 files; top areas: `MPS/AreaLaw` 418, `MPS/MPDO` 143, `MPS/Examples`
  137, `MPS/ParentHamiltonian` 116, `PEPS/Injectivity` 115). Consolidate
  redundant per-declaration markers to module/definition level and eliminate
  remaining per-cluster mathematical scope restrictions.
