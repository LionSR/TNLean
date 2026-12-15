# Wave PR-L2a Audit Note: Rectangular `Matrix.traceNorm` Migration in TNLean

Date: 2026-12-15
Coordinated companion wave to QICLean Wave **PR-L2a** (generalizing `Matrix.traceNorm` to arbitrary finite rectangular matrices and retiring `Matrix.rectangularTraceNorm`).

## Renamed TNLean Declarations

In accordance with `docs/project_conventions.md` (no dead deprecated compatibility aliases), the 12 TNLean public declarations carrying `rectangularTraceNorm` in their names were renamed uniformly to `traceNorm`:

| Previous declaration | Canonical replacement | File |
|---|---|---|
| `card_boundary_rectangularTraceNormNet_le` | `card_boundary_traceNormNet_le` | `TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/BoundaryNet.lean` |
| `exists_finset_boundary_rectangularTraceNorm_net` | `exists_finset_boundary_traceNorm_net` | `TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/BoundaryNet.lean` |
| `exists_finset_hermitian_boundary_rectangularTraceNorm_net` | `exists_finset_hermitian_boundary_traceNorm_net` | `TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/BoundaryNet.lean` |
| `exists_finset_boundary_rectangularTraceNorm_net_polynomial` | `exists_finset_boundary_traceNorm_net_polynomial` | `TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/BoundaryNetPolynomial.lean` |
| `exists_finset_hermitian_boundary_rectangularTraceNorm_net_polynomial` | `exists_finset_hermitian_boundary_traceNorm_net_polynomial` | `TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/BoundaryNetPolynomial.lean` |
| `rectangularTraceNorm_terminalStackReadout_sub_le` | `traceNorm_terminalStackReadout_sub_le` | `TNLean/MPS/AreaLaw/SweepPreparation/ProtocolTerminalReference.lean` |
| `rectangularTraceNorm_regionState_interval_sub_le` | `traceNorm_regionState_interval_sub_le` | `TNLean/MPS/Tensor/OpenMPS/CutReducedState.lean` |
| `rectangularTraceNorm_groupFlattening_contraction_le_one` | `traceNorm_groupFlattening_contraction_le_one` | `TNLean/Network/DependentBond/GroupTruncation.lean` |
| `rectangularTraceNorm_flattening_le_one` | `traceNorm_flattening_le_one` | `TNLean/Network/DependentBond/WholeGroupContraction.lean` |
| `rectangularTraceNorm_flattening_network_le_one` | `traceNorm_flattening_network_le_one` | `TNLean/Network/DependentBond/WholeGroupNetwork.lean` |
| `exists_fixInput_of_rectangularTraceNorm_sub_pure_le` | `exists_fixInput_of_traceNorm_sub_pure_le` | `TNLean/Network/Party/PartyColumnInput.lean` |
| `rectangularTraceNorm_physicalDensity_sub_le` | `traceNorm_physicalDensity_sub_le` | `TNLean/PEPS/Approximation/Protocol/DyadicProtocol.lean` |
