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

- **D11 (plumbing tax)** — 486 `finCongr`/`Fin.cast` sites in 91 files;
  435 inference-redundant `(d := d) (D := D)` annotations;
  `matrix_entry_cases` unpromoted at 10 occurrences. Fix as transport
  lemma packs, simp sets, and tactic promotion — not a Fin-generalization
  rewrite.
- **D12 (scope-restriction accumulation)** — 251 `**Scope restriction**`
  markers across 107 files (MPDO 82, ParentHamiltonian 46, RFP 38);
  headline results including
  `fundamentalTheorem_normalSquarePEPS_unconditional` are narrower than
  their cited sources. Mostly missing mathematics, not refactoring: track
  marker density, eliminate per-cluster definitional restrictions
  (closing-matrices and periodic-boundary families first).
