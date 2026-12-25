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

A second reading covered long proofs in the two directories, including `PEPS/AreaLaw/CollarEntropy/`.
No shorter argument was found for the following, for the reason given.

Assembly of estimates proved elsewhere, each used once; the length is in matching constants and
thresholds:

- `exists_snakeGridMPS_of_uniformAreaLaw`, `sourceTarget_selected_actualCharge_sharp_energy_explicit`,
  `sourceTarget_finalScale_mutualInformation_explicit`, `scannerStatement`,
  `bootstrap_principal_energy_bound_of_threshold_le`, `restoringTransport_estimates`,
  `regionEntropy_rectRegion_le_of_children`, `finalSharpError_le_powerEnvelope`;
- `exists_isDistributionProtocol_of_frames`, `largeSizeDyadicProtocol_of_angularScale`,
  `exists_isDistributionProtocol_of_largeRepaintings_of_le`,
  `coarse_mutualInformation_le_of_sublinearCollarBoundAt`,
  `cell_conditionalMutualInformation_le_of_sublinearCollarBoundAt`.

Geometry with different cases, where no two cases share an argument:

- `exists_mem_repairReplacementOpenRegion_of_mem_repairSquare`,
  `isTwoFamilyDecompositionConstant_twoFamilyConstant`,
  `exists_unique_initialRegion_sector_assignment`, `RepairMetricHypotheses.contact_subset_marks`,
  `repairStage_birth_templates_of_le`, `beltNormalize_symm_mem_beltCellMarks`;
- `cell_twoFamily_partition`, `regional_physicalBuffer_filter_twoSheet`,
  `edgeExchange_hasPairChange_of`, `resize_hasSourceBoundedChange_of_le`,
  `hasTwoOwnerFootprints_reading_pointTreated`,
  `exists_squarePatch_of_mem_iSup_dependentRegionCylinder`.

The bound of the truncated target entropy, `S(X) ≤ C n^(1+e) + n^(-247)`, is derived three times in
these files. Each derivation takes two or three lines, so a common lemma would not shorten them.
