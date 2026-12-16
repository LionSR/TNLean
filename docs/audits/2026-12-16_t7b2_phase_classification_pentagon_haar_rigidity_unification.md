# Audit: Unify Single-Block Coupled Pentagon, Weighted Haar, and Ocneanu Rigidity onto Multi-Block SSOT (Wave `T-7b2`)

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/`

## Summary

Retired the superseded single-block coproduct and Ocneanu-rigidity parallel stack
(`FusionSingleBlockCoproduct.lean` and `FusionSingleBlockOcneanuRigidity.lean`)
and unified three duplicated layers onto the canonical multi-block single source
of truth:

1. **Coupled pentagon:** Extracted `FusionFSymbols`, `SatisfiesFusionSynthesisFMove`,
   and `satisfiesFusionSynthesisFMove_of_isNormal_separated` into a shared leaf
   `FusionFSymbols.lean` imported by `MultiBlockCoupledPentagon.lean`, and collapsed
   `SingleBlockCoupledPentagon.lean` to `s = 1` wrappers backed by
   `singleBlockToMultiBlockHomeomorph` and `MultiBlockCoupledPentagon.lean`.
2. **Weight-parameterized Haar cointegral:** Extracted the weight-parameterized
   multi-block Haar theory (`HasWeightedMultiBlockHaarCointegral`, Kadison–Schwarz
   unitary/unitarizable inclusion, `GL`-invariance, relative closedness, and
   coboundary-rescaled unitary gauge upgrade) into `FusionMultiBlockWeightedHaar.lean`
   without importing `IsFusionRing` and permitting zero-multiplicity sectors
   (`m c = 0` for `c ≠ e`), collapsing both `FusionMultiBlockHaarCointegral.lean`
   (at `w = multiBlockWeight Nf M`) and `FusionHaarCointegral.lean` (at `s = 1`,
   `w = singleBlockWeight m`) onto it.
3. **Unified matrix-weighted contracting homotopy and Ocneanu rigidity:**
   Generalized the four-line contracting homotopy in
   `FusionMultiBlockOcneanuRigidity.lean` to arbitrary normalized matrix-weighted
   cointegrals (`ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_matCointegral`),
   collapsing `FusionMultiBlockCanonicalRigidity.lean`'s duplicate homotopy, the
   weighted-Haar rigidity theorems, and the `s = 1` rigidity wrappers absorbed into
   `FusionHaarCointegral.lean`.

## Removed Modules and Declarations

- Deleted `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/FusionSingleBlockCoproduct.lean`:
  removed `SingleBlockBlockAlg`, `SingleBlockPairAlg`, `SingleBlockTripleAlg`,
  `SingleBlockLeftTree`, `SingleBlockRightTree`, `SingleBlockLSymbolInv`,
  `singleBlockFusDiag`, `singleBlockSeqKron`, `singleBlockCoprod`,
  `singleBlockCoprodLeft`, `singleBlockCoprodRight`, `singleBlockLeftCompose`,
  `singleBlockLeftComposeInv`, `singleBlockRightCompose`,
  `singleBlockRightComposeInv`, `singleBlockFBlock`, and their single-block
  coassociativity/counit/regauging lemmas (all superseded by
  `FusionMultiBlockCoproduct.lean` at `s = 1`; `card_fusionAction_eq_mul_of_isInvertible`
  preserved in `FusionHaarCointegral.lean`).
- Deleted `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/FusionSingleBlockOcneanuRigidity.lean`:
  removed `SingleBlockPentagonSpace`, `singleBlockExpGL`, `singleBlockOrbitMap`,
  `singleBlockCoupledPentagonResidual`, `singleBlockOrbitDeriv`,
  `singleBlockCoupledPentagonDeriv`, `singleBlockOrbitMap_zero`,
  `singleBlockCoupledPentagonResidual_eq_zero_iff`,
  `hasStrictFDerivAt_singleBlockOrbitMap`,
  `hasStrictFDerivAt_singleBlockCoupledPentagonResidual`, and
  `ker_singleBlockCoupledPentagonDeriv_eq_range_orbitDeriv` (all superseded by
  `FusionMultiBlockOcneanuRigidity.lean` at `s = 1`).
- Retired internal single-block trace helpers in `FusionHaarCointegral.lean`
  (`singleBlockBlockTraceState`, `singleBlockPairTraceState`,
  `singleBlockPartialTraceRight`, `singleBlockTriplePartialTraceRight`,
  `singleBlockLSymbolInv_unique`, `HasHaarCointegral.partialTraceRight_coprod`,
  and their trace/intertwining lemmas), superseded by `weighted*` in
  `FusionMultiBlockWeightedHaar.lean`.
- Updated `FusionSingleBlockWeakHopf.lean` (`mbSingleToAlg` → `mbSingleToExtAlg`,
  `coprod_eq_singleBlockCoprod` → `coprod_eq_multiBlockExtCoprod`) and
  `FusionHopfCointegral.lean` to target `multiBlockExtCoprod` and
  `weightedPartialTraceRight (singleBlockWeight m)` directly.

## Relocated Declarations

- Moved `FusionFSymbols`, `SatisfiesFusionSynthesisFMove`, and
  `satisfiesFusionSynthesisFMove_of_isNormal_separated` from
  `SingleBlockCoupledPentagon.lean` to `FusionFSymbols.lean`.
- Moved `multiBlockMatPartialTraceRight`, `multiBlockMatTriplePartialTraceRight`,
  and `multiBlockMatBlockTrace` from `FusionMultiBlockFrobeniusReciprocity.lean`,
  `multiBlockMatTriplePartialTraceRight_coprodLeft` from
  `FusionMultiBlockFrobeniusCointegral.lean`, and `multiBlockDiagScalar`,
  `IsUnitaryMultiBlockLSymbol`, `IsUnitarizableMultiBlockLSymbol`,
  `multiBlockLSymbolInv_unique`, and `isInvertibleMultiBlockLSymbol_of_isUnitary`
  from `FusionMultiBlockHaarCointegral.lean` to `FusionMultiBlockWeightedHaar.lean`.
- Moved `card_fusionAction_eq_mul_of_isInvertible` from
  `FusionSingleBlockCoproduct.lean` and
  `exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon`,
  `locallyRigidSingleBlockLSymbols_haarCoupledPentagonLocus`, and
  `closure_orbit_inter_coupledPentagon_eq_of_mem_haar` from
  `FusionSingleBlockOcneanuRigidity.lean` to `FusionHaarCointegral.lean`.

## Preserved Public API

Every downstream single-block coupled-pentagon, Haar-cointegral, local-rigidity,
and unconditional phase-classification API declaration (`SingleBlockCoupledPentagon.lean`,
`FusionHaarCointegral.lean`, `FusionUnconditionalPhaseClassification.lean`,
`FusionHopfCointegral.lean`, `FusionMultiBlockHaarCointegral.lean`,
`FusionMultiBlockOcneanuRigidity.lean`, `FusionMultiBlockCanonicalRigidity.lean`)
is preserved with identical type signatures and faithfulness guarantees (including
arbitrary non-fusion-ring `hasHaarCointegral_of_isUnitary`, zero-multiplicity
sectors `m c = 0` for `c ≠ e`, and `m = 0` in `HasHaarCointegral`).

## Rationale

TNLean does not maintain `@[deprecated]` compatibility aliases for superseded
parallel stacks (`CLAUDE.md`, `docs/project_conventions.md`). All single-block
coupled-pentagon, coproduct, Haar-cointegral, unitary-gauge-upgrade, and
Ocneanu-rigidity proofs are exact `s = 1` instances of the canonical multi-block
machinery once the Haar theory is parameterized by an arbitrary real weight family
and the contracting homotopy is parameterized by an arbitrary normalized
matrix-weighted cointegral.
