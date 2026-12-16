# Audit: Wave T-12b7 — Retire Square-Only Printed Blocking Stack onto `RectangularPrintedBlocking`

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/MPU/Symmetry/TimeReversal/`

## Summary

Wave T-12b7 retires the superseded square-only (`ℓ = r = d`) printed blocking contraction and
half-factor stack (`PrintedBlockingContraction.lean` and `PrintedBlockingHalfFactors.lean`) onto
the general rectangular construction in `RectangularPrintedBlocking.lean`, while keeping the
finite-spin circuit layer in `PrintedBlockingGates.lean` (used by
`SequentialBlockingUnwinding.lean`) and preserving the direct square-case entrywise agreement
between `rectangularPrintedBlocked{Input,Output}Gate` and `printed{Input,Output}Circuit`.

## Deleted Lean Modules (2 files)

1. `TNLean/MPS/MPU/Symmetry/TimeReversal/PrintedBlockingContraction.lean` (471L)
2. `TNLean/MPS/MPU/Symmetry/TimeReversal/PrintedBlockingHalfFactors.lean` (435L)

## Relocated Non-Duplicate Declarations (2 moved cleanly, same names)

- `MPOTensor.printedCellLayer_full_apply`, `MPOTensor.printedLinkLayer_full_apply` (together with
  their private helper `consecutive_pair_product_apply`) →
  `TNLean/MPS/MPU/Symmetry/TimeReversal/PrintedBlockingGates.lean` (uses
  `QICLean.ManyBody.Sites.PlacedConfiguration`, already imported by `PrintedBlockingGates.lean`).

## Retired Square-Only Declarations (no `@[deprecated]` aliases)

Per TNLean's no-alias policy (`AGENTS.md`, `docs/project_conventions.md`), all superseded
square-only (`ℓ = r = d` on `Fin d`) printed blocking duplicates were retired without deprecated
aliases in favor of their general rectangular counterparts in
`TNLean/MPS/MPU/Symmetry/TimeReversal/RectangularPrintedBlocking.lean`:

- **Open contraction duplicates** (`PrintedBlockingContraction.lean`):
  `printedOpenGateContraction`, `TwoSiteStandardFormData.evalWord_eq_printedOpenGateContraction`,
  `TwoSiteStandardFormData.blockOp_eq_printedOpenGateContraction`,
  `TwoSiteStandardFormData.evalWord_eq_printedInputCircuit`.
- **Half-word, blocked-gate, standard-form, and trace-parity duplicates**
  (`PrintedBlockingHalfFactors.lean`):
  `printedHalfWordEquiv`, `printedBlockedPhysicalEquiv`, `printedBlockedInputGate`,
  `printedBlockedOutputGate`, `printedBlockedHalfLeft`, `printedBlockedHalfRight`,
  `printedBlockedGates_isUnitaryBetween`, `printedBlockedOutputGate_apply`,
  `TwoSiteStandardFormData.printedBlocked_output_contraction`,
  `TwoSiteStandardFormData.printedBlocked_input_contraction`,
  `TwoSiteStandardFormData.printedBlock`,
  `TwoSiteStandardFormData.printedBlocking_trace_eq_intrinsic`,
  `TwoSiteStandardFormData.printed_blocking_trace_parity` →
  `rectangularHalfWordEquiv`, `rectangularPrintedBlockedPhysicalEquiv`,
  `rectangularPrintedBlockedInputGate`, `rectangularPrintedBlockedOutputGate`,
  `rectangularPrintedBlockedHalfLeft`, `rectangularPrintedBlockedHalfRight`,
  `rectangularPrintedBlockedGates_isUnitaryBetween`, `rectangularPrintedBlockedOutputGate_apply`,
  `TwoSiteStandardFormData.rectangularPrintedBlocked_output_contraction`,
  `TwoSiteStandardFormData.rectangularPrintedBlocked_input_contraction`,
  `TwoSiteStandardFormData.rectangularPrintedBlock`,
  `TwoSiteStandardFormData.rectangularPrintedBlocking_trace_eq_intrinsic`,
  `TwoSiteStandardFormData.rectangularPrintedBlocking_trace_parity`.
- **Superseded bridge** (`RectangularPrintedBlocking.lean`):
  `rectangularPrintedBlockedGates_eq_printedBlockedGates` replaced directly by
  `rectangularPrintedBlockedGates_eq_printedCircuits`, relating
  `rectangularPrintedBlocked{Input,Output}Gate` at `ℓ = r = d` directly to
  `printed{Input,Output}Circuit` in `PrintedBlockingGates.lean`.

## Caller, Blueprint, Paper-Gap & Aggregator Updates

- Updated `TNLean/MPS/MPU/Symmetry/TimeReversal/RectangularPrintedBlocking.lean` to import
  `PrintedBlockingGates`, `TimeReversalBlockingParity`, `TwoSiteStandardFormCircuit`, and
  `QICLean.Algebra.Matrix.MatrixCyclicPathSum` directly, replaced
  `rectangularPrintedBlockedGates_eq_printedBlockedGates` with
  `rectangularPrintedBlockedGates_eq_printedCircuits`, and switched
  `TwoSiteStandardFormData.exists_square_printedBlocking_of_even_mpo_eq_adjoint` and
  `IsMPUCanonicalFormII.exists_printedBlocking_of_even_mpo_eq_adjoint` onto
  `rectangularPrintedBlocked*`.
- Updated `TNLean/MPS/MPU/Symmetry/TimeReversal/GeneralPrintedBlockingUnwinding.lean`
  (`IsMPUSimple.exists_printedBlocking_of_blockOp_two_even_mpo_eq_adjoint` and
  `IsMPUSimple.exists_printedBlocking_of_even_mpo_eq_adjoint`) onto `rectangularPrintedBlocked*`.
- Regenerated `TNLean/MPS/MPU/Symmetry/TimeReversal.lean` via
  `python3 scripts/generate_import_aggregators.py`.
- Updated `blueprint/src/chapter/ch28_mpu_blocking_unwinding.tex`: moved
  `lem:mpu_printed_open_layer_entries` into the finite-circuits subsection, retired the seven dead
  square-only blueprint entries (`def:mpu_printed_open_contraction`,
  `lem:mpu_actual_printed_open_contraction`, `def:mpu_printed_blocked_half_factors`,
  `lem:mpu_printed_blocked_coordinates`, `lem:mpu_printed_blocked_contractions`,
  `lem:mpu_actual_printed_blocked_standard_form`, `lem:mpu_actual_printed_blocking_trace_parity`),
  and pointed `lem:mpu_rectangular_printed_blocking_trace_parity`,
  `thm:mpu_rectangular_printed_blocking_time_reversal`, and
  `thm:mpu_bare_simple_printed_blocking_unwinding` to the unified rectangular declarations.
- Updated `docs/paper-gaps/mpu_printed_blocking_square_scope.tex` to remove retired `\doclink`/
  `\leanid` references and cite `MPOTensor.rectangularPrintedBlockedGates_eq_printedCircuits`.
