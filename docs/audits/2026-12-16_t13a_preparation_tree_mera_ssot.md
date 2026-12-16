# Audit: Wave T-13a — Retire Equal-Block `2^{k+1}` and 1-Site Tree/MERA Stack

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/Preparation/Circuit/`, `TNLean/MPS/Preparation/Tree/`,
`TNLean/MPS/Preparation/Normal/`

## Summary

Wave T-13a retires the superseded equal-block (`q = 2^{k+1}` and
`q = s 2^{k+1}`) and one-site tree/MERA prototype stack in
`TNLean/MPS/Preparation/` onto the strictly more general all-length
`UnequalRegisterTree` / `UnequalRegisterTreeState` / `UnequalTreePreparation` /
`UnequalMERA` single source of truth, removing **2,601 net lines of Lean**
(6 files deleted, +229 / −2,830) and **745 net lines of retired blueprint
prose** (3 subchapters deleted, +36 / −781), while keeping every modified
module ≤ 927 lines and at ≥ 3 public declarations.

## Faithfulness Protections Preserved

- `TNLean/MPS/Preparation/Tree/TreeFactorization.lean` (270L) is retained
  intact (`polarIsoMatrix_block_eq_treeIsoMatrix`, `pairPosTensor`,
  `treeLayers`, used by `PolarMerge.lean` and formalizing arXiv:2307.01696
  eq. (16) directly).
- All-length bounded-dimension MERA theorems in
  `TNLean/MPS/Preparation/Normal/TreeMERARegisters.lean`
  (`exists_unequalMERA_every_length`, `exists_unequalMERA_of_normal`) remain
  unchanged.
- All-length double-logarithmic measurement preparation theorems in
  `TNLean/MPS/Preparation/Normal/LogLogDepthPreparation.lean`
  (`exists_isMeasurementConversion_le_log_log_of_mpvState_ne_zero`,
  `exists_isMeasurementConversion_le_log_log`) remain unchanged.

## Deleted Lean Modules (6 files, 2,345 LOC)

1. `TNLean/MPS/Preparation/Circuit/TreeMeasurement.lean` (343L; 0 Lean callers):
   one-site binary-tree prototype superseded by multi-site register trees.
2. `TNLean/MPS/Preparation/Circuit/RegisterTree.lean` (663L): equal-block
   `q = s 2^{k+1}` register-tree placement; its 6 generic `BlockLayer` /
   pair-layer / injectivity helpers were relocated.
3. `TNLean/MPS/Preparation/Circuit/RegisterTreeState.lean` (670L): equal-block
   `q = s 2^{k+1}` register-tree state evaluation; its generic `extUnitary*`
   and `coarseOutput*` helpers were relocated.
4. `TNLean/MPS/Preparation/Tree/TreeAmplitude.lean` (147L): equal-block binary
   tree amplitude recursion; its 3 generic index-pairing helpers (`unpair`,
   `two_mul_add_lt_two_pow`, `unpair_apply`) were relocated.
5. `TNLean/MPS/Preparation/Tree/BinaryMERA.lean` (272L): equal-block
   `N = M 2^{k+1}` binary MERA structure, superseded by `UnequalMERA`.
6. `TNLean/MPS/Preparation/Tree/TreeMERA.lean` (250L): two-site-injective
   `N = M 2^{k+1}` MERA error theorems, superseded by `UnequalMERA` and
   `TreeMERARegisters`.

## Modified Lean Modules & Helper Relocations

1. **`TNLean/MPS/Preparation/Circuit/BlockStatePreparation.lean`**
   (647L → 758L, +111L; 39 public decls):
   - Absorbed `blockSite_add_natCast`, `blockLayerOp_mul`, `blockLayerOp_one`,
     `blockLayerOp_eq_list_prod`, `mul_self_le_pow_of_isInjective_block` from
     `RegisterTree.lean`, and `exists_unitary_apply_eq_extend`, `extUnitary`,
     `extUnitary_mem_unitary`, `extUnitary_apply` from
     `RegisterTreeState.lean` (zero new imports required).
2. **`TNLean/MPS/Preparation/Circuit/UnequalRegisterTree.lean`**
   (773L → 835L, +62L; 69 public decls):
   - Replaced `import TNLean.MPS.Preparation.Circuit.RegisterTree` with
     `BlockStatePreparation` + `QICLean.Circuit.Protocol.Teleportation.RegisterGates`.
   - Absorbed `isZeroOn_pairLayerOp_mulVec_productVector` from
     `RegisterTree.lean`, `coarseOutput` and `coarseOutput_injective` from
     `RegisterTreeState.lean`, and `MPSTensor.unpair`,
     `MPSTensor.two_mul_add_lt_two_pow`, `MPSTensor.unpair_apply` from
     `TreeAmplitude.lean` (keeping `UnequalRegisterTreeState.lean` ≤ 950L).
3. **`TNLean/MPS/Preparation/Circuit/UnequalRegisterTreeState.lean`**
   (928L → 927L, −1L; 34 public decls):
   - Dropped `import TNLean.MPS.Preparation.Circuit.RegisterTreeState`.
4. **`TNLean/MPS/Preparation/Normal/TreeMERARegisters.lean`**
   (463L → 258L, −205L; 5 public decls):
   - Retired the equal-block `N = M s 2^{k+1}` `BinaryMERA.registerState` first
     half and dropped imports `Circuit.RegisterTreeState` and `Tree.TreeMERA`.
   - Exposed the 3 clean all-length helpers (`exists_power_mul_bounds`,
     `tree_height_bound`, `exists_polarForest`) alongside the preserved
     `exists_unequalMERA_every_length` and `exists_unequalMERA_of_normal`.
5. **`TNLean/MPS/Preparation/Normal/LogLogDepthPreparation.lean`**
   (467L → 250L, −217L; 3 public decls):
   - Retired the equal-block `N = M s 2^{k+1}` divisibility-restricted first
     half and dropped `import TNLean.MPS.Preparation.Circuit.RegisterTreeState`.
   - Factored the bounded-depth envelope combination helper
     `natCast_le_add_div_mul_log_of_le_or_le` alongside the preserved
     `exists_isMeasurementConversion_le_log_log_of_mpvState_ne_zero` and
     `exists_isMeasurementConversion_le_log_log`.
6. Regenerated `TNLean/MPS/Preparation/Circuit.lean` and
   `TNLean/MPS/Preparation/Tree.lean` via
   `scripts/generate_import_aggregators.py`.

## Blueprint, Paper-Gap, and Glossary Updates

- Deleted retired blueprint subchapters
  `blueprint/src/chapter/ch32_log_depth_teleportation.tex`,
  `blueprint/src/chapter/ch32_log_depth_register_tree.tex`, and
  `blueprint/src/chapter/ch32_log_depth_mera.tex`, removing their `\input`
  lines from `ch32_log_depth_non_normal.tex` and
  `ch32_log_depth_preparation.tex`.
- Migrated surviving `\lean{...}` tags (`pairPosTensor`, `treeLayers` into
  `thm:ldp_tree_factorization`; relocated block-layer, unitary-extension,
  `coarseOutput`, `unpair`, and exposed all-length helper tags into
  `ch32_log_depth_unequal_trees.tex` and `ch32_log_depth_unequal_mera.tex`),
  eliminating all cross-references to deleted labels.
- Updated `docs/paper-gaps/mswc24_tree_mera_scope.tex`,
  `docs/paper-gaps/mswc24_tree_measurement_scope.tex`,
  `docs/paper-gaps/README.md`, and `docs/glossary.md` (replacing retired
  `exists_isMeasurementConversion_treeOp` and `isImplementationOn_treeRounds`
  references with the live unequal-tree SSOT declarations).

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). Every live helper needed by downstream modules
was relocated under its existing name, and none of the retired equal-block or
one-site declarations had live callers anywhere in `TNLean/`.
