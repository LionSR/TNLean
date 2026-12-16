# Audit: Wave T-13e — Retire Abandoned `ExplicitEtaOperators` Proposition C.7 Prototype onto `PhysicalSectorFactorization`

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/MPDO/{CommutingForm,PhysicalSector}/`

## Summary

Wave T-13e retires the abandoned three-file `ExplicitEtaOperators` / `EtaRankOneTraceFactorization`
Proposition C.7 and fourth-region prototype stack (1,157 LOC, 87 public declarations, 0 live Lean
callers outside the three files and generated import aggregators) onto the general
`MPOTensor.PhysicalSectorFactorization` SSOT developed in `TNLean/MPS/Operator/PhysicalSector/` and
`TNLean/MPS/MPDO/CyclicActiveSector/`:

1. **Superseded one-step fourth-region boundary-trace prototype:**
   `TNLean/MPS/MPDO/CommutingForm/CommutingBondEtaBoundaryTrace.lean` assumed the unproved one-step
   rank-one factorization $\operatorname{tr}(\eta_{q,h}) = a_q b_h$ (`Matrix.EtaRankOneTraceFactorization`)
   to separate two boundary sums (`etaTwoBoundaryContraction_eq_separated`,
   `eta_fourth_region_trace_formula`). The actual proof of Proposition `4to2` / SAL from commuting
   form and source ZCL (`MPOTensor.CommutingForm.isSAL_of_isSourceZCL` and
   `MPOTensor.PhysicalSectorFactorization.isSAL_of_isSourceZCL`) works on cyclic-active sectors
   using the two-step coefficient $(\lambda^{-1} T_C)^2$ via
   `reindex_reducedBlockState_add_three_eq_cyclicActiveFourthRegionBlock` and
   `exists_cyclicActiveFourthRegion_formula_of_isSourceZCL`.
2. **Superseded `ExplicitEtaOperators` Proposition C.7 preparations:**
   `TNLean/MPS/MPDO/PhysicalSector/EtaPreparation.lean` duplicated the $\Omega_{k,h}$ direct-sum
   operator, zero-weight completion, and orthogonally controlled $\mathcal{S}_1 / \mathcal{T}_1$
   preparations against the narrower `EtaStructure` / `ExplicitEtaOperators` prototype. All live
   Proposition C.7 refinement and coarse-graining channels (`t1Map`, `s1Map`, `tMap`, `sMap` and
   their density/channel properties) are proved directly on
   `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization` under
   `TNLean/MPS/Operator/PhysicalSector/`.
3. **Superseded `ExplicitEtaOperators` subspin regroupings and shifts:**
   `TNLean/MPS/MPDO/PhysicalSector/RFPSubspinMaps.lean` duplicated the two- and three-site subspin
   regroupings (`t0RegroupEquiv`, `s2ShiftEquiv`, `s0RegroupEquiv`, `t2ShiftEquiv`) and global
   channels (`t0Map`, `s0Map`, `s2Map`, `t2Map`), together with unused fiberwise wrappers
   (`t0SectorMap`, `s0SectorMap`, `s2SectorMap`, `t2SectorMap`). All live subspin regroupings and
   channels are formalized directly on `MPOTensor.PhysicalSectorFactorization` in
   `TNLean/MPS/Operator/PhysicalSector/PhysicalSectorSubspinMaps.lean` and
   `TNLean/MPS/Operator/PhysicalSector/PhysicalSectorRefinementRegroupings.lean`.

Note that `MPOTensor.ExplicitEtaOperators` itself (together with `traceMatrix`, `traceMatrixRe`,
`ofHayashiMarkov`, and `ofSectorTensors` in `TNLean/MPS/Operator/Simple/`) remains live and
untouched.

## Deleted Lean Modules (3 files, 1,157 LOC, 87 declarations)

1. `TNLean/MPS/MPDO/CommutingForm/CommutingBondEtaBoundaryTrace.lean` (214L, 9 declarations) —
   retired `Matrix.EtaRankOneTraceFactorization`, `Matrix.EtaRetainedBulkIndex`,
   `Matrix.etaRetainedBulkProduct`, `Matrix.etaTwoBoundaryContraction`,
   `Matrix.etaSeparatedBoundary`, `Matrix.etaTwoBoundaryContraction_eq_separated`,
   `Matrix.etaRetainedFirstSector`, `Matrix.etaRetainedLastSector`,
   `Matrix.eta_fourth_region_trace_formula`.
2. `TNLean/MPS/MPDO/PhysicalSector/EtaPreparation.lean` (569L, 47 declarations) —
   retired `MPOTensor.ExplicitEtaOperators.{OmegaIndex, dR_nonempty, dL_nonempty, sector_nonempty,
   etaIndex_nonempty, omegaIndex_nonempty, omega, omega_pos, trace_omega, trace_omega_eq_mul,
   weight_nonneg, eta_eq_zero_of_mul_eq_zero, omega_eq_zero_of_mul_eq_zero, normalizedEta,
   normalizedOmega, normalizedEta_pos, trace_normalizedEta, normalizedOmega_pos,
   trace_normalizedOmega, normalizedEta_preparationMap_isChannel,
   normalizedOmega_preparationMap_isChannel, inactiveEtaDensity, inactiveEtaDensity_posDef,
   inactiveEtaDensity_trace, inactiveOmegaDensity, inactiveOmegaDensity_posDef,
   inactiveOmegaDensity_trace, completedEta, completedOmega, completedEta_pos, trace_completedEta,
   completedOmega_pos, trace_completedOmega, completedEta_eq_normalizedEta,
   completedOmega_eq_normalizedOmega, completedEtaPreparationMap, completedOmegaPreparationMap,
   completedEta_preparationMap_isChannel, completedOmega_preparationMap_isChannel,
   completedEtaPreparationMap_eq_normalized, completedOmegaPreparationMap_eq_normalized,
   completedEtaControlledMap, completedEtaControlledMap_sameBlock_apply,
   completedEtaControlledMap_isChannel, completedOmegaControlledMap,
   completedOmegaControlledMap_sameBlock_apply, completedOmegaControlledMap_isChannel}`.
3. `TNLean/MPS/MPDO/PhysicalSector/RFPSubspinMaps.lean` (374L, 31 declarations) —
   retired `MPOTensor.ExplicitEtaOperators.{PhysicalSectorIndex, OuterSubspinIndex,
   NeighborSubspinIndex, twoSiteTraceRegroupEquiv, threeSiteTraceRegroupEquiv, etaShiftEquiv,
   omegaShiftEquiv, SectorSiteIndex, BoundarySubspinIndex, EtaPreparationIndex,
   OmegaPreparationIndex, t0RegroupEquiv, s2ShiftEquiv, s0RegroupEquiv, t2ShiftEquiv, t0Map,
   t0Map_isChannel, s0Map, s0Map_isChannel, s2Map, s2Map_isChannel, t2Map, t2Map_isChannel,
   t0SectorMap, t0SectorMap_isChannel, s0SectorMap, s0SectorMap_isChannel, s2SectorMap,
   s2SectorMap_isChannel, t2SectorMap, t2SectorMap_isChannel}`.

## Blueprint, Paper-Gap & Aggregator Updates

- Regenerated `TNLean/MPS/MPDO/CommutingForm.lean` and `TNLean/MPS/MPDO/PhysicalSector.lean` via
  `python3 scripts/generate_import_aggregators.py`.
- Deleted `blueprint/src/chapter/ch21_mpdo_rfp_simple_local_normalized_preparations_completed_channels.tex`
  (retiring the 21 dead `ExplicitEtaOperators` / `EtaRankOneTraceFactorization` completed-channel
  entries and scope remark), updated `blueprint/src/chapter/ch21_mpdo_rfp_simple_local_normalized_preparations.tex`,
  and relocated its 5 surviving non-prototype entries (`def:mpdo_explicit_eta_trace_matrix`,
  `thm:matrix_pos_semidef_block_diagonal`, `lem:mpdo_trace_one_nonempty`,
  `def:mpdo_faithful_uniform_density`, `thm:mpdo_faithful_uniform_density`) to the top of
  `blueprint/src/chapter/ch21_mpdo_rfp_simple_local_normalized_preparations_controlled_partial_traces.tex`.
- In `blueprint/src/chapter/ch21_mpdo_rfp_simple_local_normalized_preparations_controlled_partial_traces.tex`,
  stripped all retired `MPOTensor.ExplicitEtaOperators.*` `\lean{...}` tags (retaining and
  completing the canonical `MPOTensor.PhysicalSectorFactorization.*` tags), dropped retired `\uses`
  edges (`def:mpdo_eta_structure`, `def:mpdo_eta_omega`), and retired the 4 dead fiberwise entries
  (`def:mpdo_fiberwise_partial_trace_maps`, `thm:mpdo_fiberwise_partial_trace_maps_cptp`,
  `def:mpdo_fiberwise_shifts`, `thm:mpdo_fiberwise_shifts_cptp`) and fiberwise diagram.
- In `blueprint/src/chapter/ch21_mpdo_rfp_commuting_form_cyclic_active_markov.tex`, retired
  `lem:mpdo_eta_two_boundary_contraction_separated`, `thm:mpdo_eta_fourth_region_trace_formula`,
  and the accompanying remark.
- Repointed `docs/paper-gaps/cpgsv17_mpdo_s0_trace_subspin_typo.tex` to
  `TNLean/MPS/Operator/PhysicalSector/PhysicalSectorSubspinMaps`
  (`MPOTensor.PhysicalSectorFactorization.{s0RegroupEquiv, s0Map}`).
- Updated `docs/paper-gaps/cpsv16_commuting_form_to_sal.tex` to remove the two retired
  `\leanid{Matrix.eta_fourth_region_trace_formula}` references while preserving equation
  `eq:cpsv16_commuting_form_to_sal_rank_one_eta_trace_assumption`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). None of
the 87 retired declarations had live callers outside the three deleted files and generated
aggregators.
