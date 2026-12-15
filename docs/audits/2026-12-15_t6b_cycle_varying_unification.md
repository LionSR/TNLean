# Audit: Wave T-6b — Unified Varying-Dimension Cycle Overlapping-Window Stack

**Date:** 2026-12-15
**Scope:** `TNLean/PEPS/FundamentalTheorem/Cycle/`, `TNLean/PEPS/Injectivity/Region/CycleMPSChainArc.lean`, `TNLean/MPS/Tensor/VaryingBond/VaryingBondChain.lean`

## Summary

Eliminates the parallel uniform-dimension (`MPSChainTensor`) overlapping-window
Lemma 5 / insertion / capstone stack (`1,824` lines across 3 files plus `221`
lines of duplicated arc-spanning and stripping lemmas in `CycleMPSChainArc.lean`)
by unifying all uniform and translation-invariant closed-chain overlapping-window
results onto the varying-dimension stack (`VaryingChainOverlapWindow.lean` and
`VaryingChainOverlapCapstone.lean`). Also unifies the periodic varying-bond
tensor representation by moving `abbrev VaryingChainTensor` into
`TNLean/MPS/Tensor/VaryingBond/VaryingBondChain.lean` and backing
`VaryingBondChain.tensor` directly on it (with `VaryingChainTensor.coeff_eq_sum_cyclic`
and `VaryingChainTensor.coeff_varyingBondChain`).

Lowers the `PEPS/FundamentalTheorem` small-module ceiling from `7` to `6`
(repository total `244 → 243`).

## Deleted Files (3 superseded uniform-dimension Lean modules)

1. `TNLean/PEPS/FundamentalTheorem/Cycle/CycleMPSChainOverlapWindow.lean` (379 lines; previously counted as a small module)
2. `TNLean/PEPS/FundamentalTheorem/Cycle/CycleMPSChainOverlapInsertion.lean` (602 lines)
3. `TNLean/PEPS/FundamentalTheorem/Cycle/CycleMPSChainOverlapCapstone.lean` (843 lines)

## Relocated Declarations (same names preserved)

- `VaryingChainTensor` → `TNLean/MPS/Tensor/VaryingBond/VaryingBondChain.lean` (definitionally identical via `MPSChainTensor.cyclicSucc = finRotate n`, backing `VaryingBondChain.tensor` with zero downstream edits across `MPS/`).
- `TNLean.PEPS.fundamentalTheorem_normalMPSChain_of_overlap` → `VaryingChainOverlapCapstone.lean` (replacing the duplicate name `fundamentalTheorem_normalMPSChain_of_varying`, with bit-for-bit identical signature).
- `TNLean.PEPS.fundamentalTheorem_injectiveMPSChain_of_sameState`, `TNLean.PEPS.fundamentalTheorem_injectiveMPSChain_gauge_unique`, `TNLean.PEPS.fundamentalTheorem_injectiveMPSChain_cyclicShift`, `TNLean.PEPS.exists_gauge_to_first_of_cyclicShiftInvariantState` → `CycleMPSConstantDescription.lean`.
- `TNLean.PEPS.conj_eq_conj_of_span` → `CycleMPSOverlapCapstone.lean`.

## Retired Uniform-Dimension Public Declarations (no `@[deprecated]` aliases)

Per TNLean's no-alias policy (`CLAUDE.md`, `docs/project_conventions.md`), all
uniform-dimension duplicates superseded by `VaryingChainTensor.*` were retired
without deprecated aliases:

- From `CycleMPSChainArc.lean`: `MPSChainTensor.arcEval_add_n`, `MPSChainTensor.arcEval_mod`, `MPSChainTensor.arcEval_take_succ`, `MPSChainTensor.IsWindowInjective.arc_span`, `MPSChainTensor.SameState.trace_arcEval_eq`, `MPSChainTensor.eq_of_trace_pairing_span`, `MPSChainTensor.eq_of_span_mul_left`, `MPSChainTensor.eq_of_mul_span_right` → `VaryingChainTensor.IsWindowInjective.arc_span`, `VaryingChainTensor.trace_cycleEval_eq_of_coeff_eq`, `VaryingChainTensor.eq_of_trace_pairing_span_rect`, `VaryingChainTensor.eq_of_span_mul_left_rect`, `VaryingChainTensor.eq_of_mul_span_right_rect`.
- From `CycleMPSChainOverlapWindow.lean`: `MPSChainTensor.exists_bondOperator_of_intertwine_span`, `MPSChainTensor.overlapWindow_exists_bondOperator` → `VaryingChainTensor.exists_bondOperator_of_intertwine_span_rect`, `VaryingChainTensor.overlapWindow_exists_bondOperator`.
- From `CycleMPSChainOverlapInsertion.lean`: `MPSChainTensor.exists_arcTransport`, `MPSChainTensor.exists_insertionHom`, `MPSChainTensor.insertionHom_unique`, `MPSChainTensor.exists_conjugation_of_sameState` → `VaryingChainTensor.exists_arcTransport`, `VaryingChainTensor.exists_insertionAlgEquiv`, `VaryingChainTensor.insertionHom_unique` (added in full varying-dimension generality).
- From `VaryingChainOverlapCapstone.lean`: `TNLean.PEPS.fundamentalTheorem_normalMPSChain_of_varying` → renamed to `TNLean.PEPS.fundamentalTheorem_normalMPSChain_of_overlap` (eliminating the duplicate theorem name).
