# Single Source of Truth Cleanup: Gapped Interaction Paths and Pointwise MPO Ground-Path Collapse

This note records the public declarations removed, unified, or relocated without `@[deprecated]`
aliases as part of Waves `T-5d1` and `T-5d2` of the TNLean single-source-of-truth campaign
(following `docs/project_conventions.md`, which specifies that TNLean does not promise a stable
public Lean API and does not retain otherwise dead declarations solely as deprecated compatibility
aliases).

## Unified path hierarchy (`TNLean/MPS/Operator/Interaction/GappedInteractionPath.lean`)

1. **`MPSTensor.GappedInteractionPath` (new base structure):**
   Factors the symmetry-free core of `SymmetricGappedInteractionPath`, the former
   `TNLean.MPS.MPOExactGroundPathClass.MPOSymmetricGappedInteractionPath`, and
   `MPSTensor.MPOSymmetry.FusionMPOSymmetricGappedPath`, together with `reverse`, `toPath`,
   `concatenatedInteraction`, `concatenatedInteraction_mem`, and `trans`.
   - `MPSTensor.SymmetricGappedInteractionPath` now `extends GappedInteractionPath` and delegates
     `reverse`, `toPath`, `concatenatedInteraction`, `concatenatedInteraction_mem`, and `trans`
     in `GappedInteractionPathComposition.lean`.
2. **`MPSTensor.MPOSymmetricGappedPath` (replaces two duplicate MPO-symmetric path structures):**
   Extends `GappedInteractionPath` with an indexed MPO symmetry family
   `O : ∀ a : ι, MPOTensor d (χ a)`, unifying both group-indexed families (`O = F.tensor`) and
   finite fusion families (`ι = Fin r`), together with `reverse`, `trans`, `trans_mem`, and
   `reindex`.
   - Retired `TNLean.MPS.MPOExactGroundPathClass.MPOSymmetricGappedInteractionPath` →
     `MPSTensor.MPOSymmetricGappedPath F.tensor`.
   - Retired `MPSTensor.MPOSymmetry.FusionMPOSymmetricGappedPath` →
     `MPSTensor.MPOSymmetricGappedPath O`.
   - Retired `MPSTensor.MPOSymmetry.FusionMPOSymmetricGappedPath.{reverse, trans, trans_mem}`
     (from `MultiBlockPeriodicAdjointUnitalization.lean`) →
     `MPSTensor.MPOSymmetricGappedPath.{reverse, trans, trans_mem}`.
   - Renamed `MPSTensor.MPOSymmetry.MPOSymmetricGappedInteractionPath.toFusionGappedPath` →
     `MPSTensor.MPOSymmetry.MPOSymmetricGappedInteractionPath.toMPOSymmetricGappedPath`
     (in `MPOSymmetricGappedPath.lean`, alongside `MPOSymmetricGappedInteractionPath.trans_mem`).
   - Generalized `MPOPointwiseNormalMPSGroundPath`, `MPOExactMPSGroundPath`, and their path
     invariance theorems to arbitrary `MPOSymmetricGappedPath O`, eliminating the `Unit`-group
     adapter hack (`trivialUnitGroupFamily`) in `FusionPointwisePhaseInvariance.lean` via
     `FusionPointwiseNormalMPSGroundPath.toPointwise`.

## Hoisted ground-line, trace-preserving gauge, and transfer-bound primitives

1. **`MPSTensor.IsUniqueGroundLine`** (moved from
   `TNLean.MPS.MPOPointwiseGroundPathClass.IsUniqueGroundLine` to
   `TNLean/MPS/Operator/Interaction/GappedInteractionPath.lean`, with helpers `mpv_ne_zero`,
   `span_mpv_eq`, `of_span_eq`, `of_posSemidef`, and `of_samePositiveMpvRay` in
   `ExactMPSGappedPhase.lean`):
   Eliminates duplicated ground-line predicates and private helpers across
   `ExactMPSGappedPhase.lean`, `ExactGroundPathGaussianFilter.lean`, `PointwiseExactMPSPhase.lean`,
   `MPOPointwiseGroundPathClass.lean`, `FusionPointwisePhaseInvariance.lean`,
   `GroupMPOPointwisePhaseClassification.lean`, and `FusionPointwisePhaseClassification.lean`.
2. **`MPSTensor.exists_faithful_adjoint_density_of_isNormal_unital` and
   `MPSTensor.exists_tpGauge_of_isNormal_unital`** (hoisted to
   `TNLean/MPS/Symmetry/GroundPath/InjectiveTracePreservingGauge.lean`):
   Eliminates duplicated private copies across `MPOExactGroundPathClass.lean`,
   `MPOPointwiseGroundPathClass.lean`, and `FusionPointwisePhaseInvariance.lean`.
3. **`MPSTensor.GappedInteractionPath.exists_uniform_unital_normal_transfer_bound`** (hoisted to
   `TNLean/MPS/Symmetry/GroundPath/ExactGroundPathTransferClass.lean`):
   Unifies the three verbatim zero-padded Hastings–Koma transfer-bound proofs in
   `PointwiseExactMPSPhase.lean`, `MPOPointwiseGroundPathClass.lean`, and
   `MPOExactGroundPathClass.lean`.

## Pointwise collapse of `MPOExactGroundPathClass.lean`

- Flipped the import direction so `MPOExactGroundPathClass.lean` imports
  `MPOPointwiseGroundPathClass.lean`, moved `MPOExactMPSGroundPath.toPointwise` into
  `MPOExactGroundPathClass.lean`, and delegated all four main theorems
  (`exists_uniform_unital_normal_transfer_bound`, `fixesMPV_of_zero`,
  `relative_lSymbol_endpoints_isMulCoboundary₂`, `relative_lSymbol_endpoints_H2π_eq_zero`)
  directly to `Q.toPointwise.*`, removing ~650 lines of duplicated proofs while preserving every
  public theorem name and signature.
