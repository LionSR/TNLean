# Wave T-10b: GroundStateAlgorithm SSOT, Import Decoupling & Small-Module Collapse

Date: 2026-12-15
Scope: `TNLean/MPS/AreaLaw/GroundStateAlgorithm/`

## Summary

This cleanup eliminates mechanical-split import pollution, four parallel
`RationalViableMPSData` / `RationalCoordinateData` copy-paste theorem pairs,
three strictly subsumed unpacked-field / zero-slack certificate wrappers, two
zero-caller positivity lemmas, and all three remaining small modules inside
`GroundStateAlgorithm/` (`MPS/AreaLaw` small-module ceiling lowered by 3),
while preserving every distinct finite-precision, bit-complexity, power-iteration,
and counterexample theorem tracked by `ch35_lvv_size_trimming.tex` and
`docs/paper-gaps/lvv13_runtime_ground_energy.tex`.

No `@[deprecated]` aliases are retained per `docs/project_conventions.md`
(TNLean does not promise a stable public Lean API or keep dead compatibility
aliases).

## Deleted Files (5)

| Deleted file | Replacement / destination |
|---|---|
| `ApproximateProjector/RationalSampledErrorReduction.lean` | Folded unchanged into `OrthonormalRounding.lean` (`section RationalSampledErrorReduction`, preserving the `**Local fix**` marker) |
| `BoundaryState/TrimmingConstants.lean` | Folded unchanged into `BoundaryState/ViableLeadingVector.lean` (`section TrimmingConstants`) |
| `ViableVector/UniformCertificates.lean` | Folded into `ViableVector/ApproximateCertificates.lean` |
| `ViableVector/CanonicalSearch.lean` | Folded into `ViableVector/RationalSearch.lean` |
| `ViableVector/PowerIteration.lean` | Folded into `ViableVector/LeadingVectorPrecision.lean` |

## Retired / Unified Public Declarations

| Retired declaration | Replacement |
|---|---|
| `TNLean.MPS.AreaLaw.rationalObjectiveApproximationTarget_pos` | Zero callers, unreferenced in blueprint/paper-gaps |
| `TNLean.MPS.AreaLaw.rationalBoundaryCenterApproximationTarget_pos` | Zero callers, unreferenced in blueprint/paper-gaps |
| `ManyBody.ChainInteraction.exists_viable_vector_of_all_spectral_approx_sdp_certificate` | Subsumed by `exists_viable_vector_of_approx_sdp_error_budget_with_trace_slack` (at `eK = 0, eη = 0`) |
| `ManyBody.ChainInteraction.exists_viable_vector_of_approx_sdp_error_budget` | Subsumed by `exists_viable_vector_of_approx_sdp_error_budget_with_trace_slack` (at `eη = 0`) |
| `ManyBody.ChainInteraction.exists_viable_vector_of_uniformly_approx_sdp_certificate` | Unpacked duplicate of `exists_viable_vector_of_uniform_approx_sdp_feasible` |
| `ManyBody.ChainInteraction.exists_rationalViableMPSData_of_compressed_boundary_solution_with_slack`, `..._rationalCoordinateData_...` | Unified onto data-independent `ManyBody.ChainInteraction.exists_rationalSpanColumnFamily_of_compressed_boundary_solution_with_slack` |
| `ManyBody.ChainInteraction.exists_rationalViableMPSData_of_approx_sdp_error_budget_with_trace_slack`, `..._rationalCoordinateData_...` | Unified onto data-independent `ManyBody.ChainInteraction.exists_rationalSpanColumnFamily_of_approx_sdp_error_budget_with_trace_slack` |
| `ManyBody.ChainInteraction.exists_rationalViableMPSData_of_rational_search_result`, `..._rationalCoordinateData_...` | Unified onto data-independent `ManyBody.ChainInteraction.exists_rationalSpanColumnFamily_of_rational_search_result` |
| `ManyBody.ChainInteraction.exists_rationalViableMPSData_of_canonical_rational_search` | Unified onto data-independent `ManyBody.ChainInteraction.exists_rationalSpanColumnFamily_of_canonical_rational_search` (keeping `exists_rationalCoordinateData_of_canonical_rational_search` as an 8-line packaging corollary) |
| `ManyBody.ChainInteraction.nearby_glued_vector_viable_of_phase_distance` | Inlined into its sole caller `nearby_glued_vector_viable_of_density_and_vector_residual` |

## Additional Structural Improvements

- `SizeBondTrimming.lean` drops 7 unused `ViableVector.*` imports (retaining
  only `ViableVector.Selection`), decoupling `SuccessiveBudgets`,
  `SuccessiveConstruction`, and `QueryProgram/*` from the entire finite-precision
  SDP / power-iteration stack.
- `RationalTensor/RationalOutput.lean` factors data-independent
  `exists_rational_spanColumnFamily_of_mulVec_atError` and
  `exists_rational_spanColumnFamily_of_mulVec_atTarget`, reducing all four
  `exists_rational{Span,Coordinate}ViableMPSData_of_mulVec_at{Error,Target}`
  wrappers to 3-line packagings.
- `ViableVector/CompressedSolutions.lean` extracts
  `private theorem exists_compressed_leading_coordinates_with_slack`, removing
  three-way proof duplication across the exact-density viability and rational
  output theorems.
- `ViableVector/ApproximateCertificates.lean` makes
  `exists_boundary_coordinates_with_uniform_approx_sdp_soundness` call
  `exists_boundary_coordinates_with_zero_error_sdp_certificate` directly.
- Unused imports pruned across all modified `ViableVector/`, `BoundarySDP/`,
  and `BoundaryState/` modules.
