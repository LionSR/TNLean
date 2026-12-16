# Single Source of Truth Cleanup: On-Site SPT Pointwise Collapse and Retirement of 5 Unreachable Continuous-Realization / Physical-Path Stepping Stones

This note records the public declarations retired without `@[deprecated]` aliases as part of Wave
`T-12b3` of the TNLean single-source-of-truth campaign (following `docs/project_conventions.md`,
which specifies that TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases).

## Import flip and pointwise delegation (`TNLean/MPS/Symmetry/SPTClassification/`)

1. **`TNLean/MPS/Symmetry/SPTClassification/PointwiseExactMPSPhase.lean`** now imports
   `CommonPhysicalExactPhase.lean` directly (instead of `ExactMPSPhaseCohomologyObstruction.lean`),
   along with the direct modules needed after trimming `ExactGroundPathTransferClass.lean`, and
   inlines the three-line `mpv_rotatePhysical` rewrite in `exists_chain_character_pointwise`.
2. **`TNLean/MPS/Symmetry/SPTClassification/ExactMPSPhaseCohomologyObstruction.lean`** now imports
   `PointwiseExactMPSPhase.lean` and delegates `MPSTensor.IsSameExactMPSGappedPhase.cohomologousTo`
   directly to `hPhase.toPointwise.cohomologousTo hA₀ hA₁ ρ₀ ρ₁ hρ₀ hρ₁`, preserving 100% of its
   exact public theorem signatures (`IsSameExactMPSGappedPhase.cohomologousTo`,
   `isSameExactMPSGappedPhase_iff_cohomologous`, `IsSameExactMPSGappedPhase.of_smul_left`, and
   `isSameExactMPSGappedPhase_iff_cohomologous_of_character`).
3. **`TNLean/MPS/Symmetry/MPOSymmetry/Anomaly/MPOPointwiseGroundPathClass.lean`** adds the direct
   import `TNLean.MPS.Symmetry.GappedPath.ExactMPSPhaseGaugeInvariance` (previously inherited
   transitively through `ExactGroundPathTransferClass.lean`).

## Trimmed module (`TNLean/MPS/Symmetry/GroundPath/ExactGroundPathTransferClass.lean`)

Retained the three live transfer-bound theorems:
- `MPSTensor.ExactMPSGroundPath.exists_uniform_tracePreserving_transfer_bound`
- `MPSTensor.ExactMPSGroundPath.exists_uniform_unital_transfer_bound`
- `MPSTensor.GappedInteractionPath.exists_uniform_unital_normal_transfer_bound`

Retired the three continuous-realization ground-path class theorems superseded by
`MPSTensor.PointwiseExactMPSGroundPath.exists_constant_virtual_class` and
`MPSTensor.IsSamePointwiseExactMPSGappedPhase.cohomologousTo`:
- `MPSTensor.ExactMPSGroundPath.exists_constant_virtual_class_of_uniform_transfer_bound`
- `MPSTensor.ExactMPSGroundPath.exists_constant_virtual_class`
- `MPSTensor.ExactMPSGroundPath.cohomologousTo_endpoints`

## Retired stepping-stone modules (5 deleted Lean files, 24 public declarations)

Once `ExactMPSPhaseCohomologyObstruction.lean` delegates to `PointwiseExactMPSPhase.lean` and
`ExactGroundPathTransferClass.lean` is trimmed, the following five historical stepping-stone files
have zero live Lean callers and are deleted (while `PeriodicRay/PositiveRayFiniteTraceData.lean`
remains live and untouched):

1. **`TNLean/MPS/Symmetry/ContinuousFamily/ContinuousCanonicalNormalization.lean`** (5 declarations):
   - `MPSTensor.continuous_rightPerronDensity_of_isInjective`
   - `MPSTensor.exists_continuous_rightPerronPair_of_isInjective`
   - `MPSTensor.exists_local_continuous_unitalNormalization_of_isInjective`
   - `MPSTensor.exists_local_continuous_canonicalNormalization_of_isInjective`
   - `MPSTensor.exists_local_continuous_unitalTensor_of_samePositiveMpvRay`
2. **`TNLean/MPS/Symmetry/PeriodicRay/ContinuousMinimalRealization.lean`** (2 declarations; lowers
   the `MPS/Symmetry` small-module count from 13 to 12):
   - `MPSTensor.exists_local_continuous_minimalTensor_of_two_three_trace_eq`
   - `MPSTensor.exists_local_continuous_minimalTensor_of_samePositiveMpvRay`
3. **`TNLean/MPS/Symmetry/GroundPath/FixedBondPhysicalPathInvariance.lean`** (7 declarations):
   - `MPSTensor.mem_span_mpv_of_commute_ground_line`
   - `MPSTensor.ExactMPSGroundPath.exists_chain_character`
   - `MPSTensor.ExactMPSGroundPath.exists_chain_character_mpv`
   - `MPSTensor.ExactMPSGroundPath.exists_single_character_of_isInjective`
   - `MPSTensor.ExactMPSGroundPath.exists_exact_symmetry_of_isInjective`
   - `MPSTensor.ExactMPSGroundPath.exists_continuous_virtual_data_of_isInjective`
   - `MPSTensor.ExactMPSGroundPath.exists_rephasing_endpoint_cohomology_of_isInjective`
4. **`TNLean/MPS/Symmetry/GroundPath/VaryingBondPhysicalCharacter.lean`** (4 declarations):
   - `MPSTensor.mpv_twistedTensor_eq_piKronecker_mulVec`
   - `MPSTensor.SamePositiveMpvRay.symmetry_eigenvalue`
   - `MPSTensor.ExactMPSGroundPath.exists_single_character`
   - `MPSTensor.ExactMPSGroundPath.exists_exact_symmetry`
5. **`TNLean/MPS/Symmetry/GroundPath/PhysicalSchmidtSupport.lean`** (6 declarations):
   - `MPSTensor.twoSiteSchmidtMatrix`
   - `MPSTensor.rank_twoSiteSchmidtMatrix_of_isInjective`
   - `MPSTensor.twoSiteSchmidtMatrix_apply_eq_mpv`
   - `MPSTensor.continuous_twoSiteSchmidtMatrix`
   - `MPSTensor.SamePositiveMpvRay.rank_twoSiteSchmidtMatrix_eq`
   - `MPSTensor.ExactMPSGroundPath.eventually_minimalBondDimension_ge`

In total, 27 unreachable public declarations across 6 modules are retired.
