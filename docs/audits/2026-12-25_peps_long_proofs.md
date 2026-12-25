# Long proofs in the two-dimensional area law and approximation files

This note lists the public declarations removed or restated while shortening proofs in
`TNLean/PEPS/AreaLaw/` and `TNLean/PEPS/Approximation/`, and the long proofs that were read and left
alone. No conclusion was weakened.

## Restated

`exists_local_planeConditions` moved to
`TNLean/PEPS/Approximation/FrameChanges/LocalRewrite.lean` and now treats an arbitrary set near which
a frame is changed; repainting, resize and point treatment are three uses of it.

## Removed

| Removed | Replacement |
|---------|-------------|
| `repairNextIter`, `exists_repairNextIter_eq`, `eq_of_forall_eq_next` in `BirthRegions/Stars/RepairStarModel.lean` | `eq_of_forall_eq_cellFanNext` in `BirthRegions/Fans/CellFanCycle.lean` |

## Read and left alone

No shorter mathematical argument was found for the following. Their length comes from independent
estimates or from genuinely different cases; cutting them into private lemmas would only move lines.

- `PEPS/Approximation/`: `DyadicProtocolAssembly`, `DyadicProtocolFromEvents`,
  `DyadicProtocolConsequences`, `DyadicLevelEvents`, `DyadicConicalFootprints`,
  `DyadicExchangeChange`, `TwoFamilyAssembly`, `LatticeAncillaTransport`,
  `SupportedPhysicalBufferGaussian`, `CellConditionalInformation`.
- `PEPS/AreaLaw/`: `RepairActualBirthTemplates`, `RepairStageStars`,
  `RepairReplacementLatticeCoverage`, `BirthSeparationInitial`, `InitialBoxEstimate`,
  `FinalSharpErrorBudget`, `GoodRealization`, `ActualRoundTransport`, `ActualSharpUpper`,
  `ActualSharpLowerPrevector`.

The estimates in `PEPS/AreaLaw/CollarEntropy/` were not audited beyond the last two files.
