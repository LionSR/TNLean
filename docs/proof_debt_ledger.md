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
  has already been promoted in `TNLean/MPS/Tensor/Tactic.lean` and retired
  from the open candidate list). Fix remaining plumbing as transport lemma
  packs, simp sets, and tactic promotion — not a Fin-generalization rewrite.
- **D12 (scope-restriction accumulation)** — Live scan (2026-12-02, after
  consolidating `TNLean/MPS/MPDO/CyclicActiveSector/` from 153 to 18 markers):
  997 `**Scope restriction**` markers across 756 files and 734 `**Local fix**`
  markers across 489 files (1,731 total across 1,094 files; top areas:
  `MPS/AreaLaw` 416, `MPS/MPDO` 201, `MPS/Examples` 136,
  `MPS/ParentHamiltonian` 132, `PEPS/Injectivity` 114). Consolidate redundant
  per-declaration markers to module/definition level and eliminate remaining
  per-cluster mathematical scope restrictions.
