# Audit: Paired TNLean PR-L4a — QICLean Bump (`0b7b1fae`) and Rectangular `Kraus.mapLM` Migration

Date: 2026-12-15  
Companion to: `LionSR/QICLean#1549` (`89b5bfb1`), plus pure-QICLean SSOT waves `#1543`, `#1545`, `#1548`, `#1544`, `#1550`, `#1551` (up to `QICLean/main` `0b7b1fae0999638767ab301a55b98832a3888e29`).

Per `CLAUDE.md` and `docs/project_conventions.md`, TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations solely as `@[deprecated]` compatibility aliases.

## Summary of Declaration Renames & Migrations

1. **QICLean pin bump (`lakefile.toml`, `lake-manifest.json`, `docbuild/lake-manifest.json`):**
   - Bumped `qiclean` from `ba3c72152e0146ef01a9adf694f8a592447618e1` to `0b7b1fae0999638767ab301a55b98832a3888e29`.
2. **Rectangular `Kraus.mapLM` migration (17 Lean files + 1 blueprint file):**
   - Migrated all remaining `Matrix.rectangularKrausMap*` call sites to the generalized rectangular `Kraus.mapLM`, `Kraus.isCPMap_mapLM`, `Kraus.isChannel_mapLM`, `Kraus.isChannel_mapLM_finCast`, `Kraus.mapLM_equiv`, `Matrix.mapLM_preparationKraus_eq`, `Kraus.mapLM_evalWord_ofFn`, `Kraus.mapLM_comp`, `Kraus.linearMap_trace_mapLM`, and `Kraus.Chain.mapLM_eval`.
   - Renamed `VaryingBondChain.rectangularKrausMap_block_cast_eq_channelInterval` → `VaryingBondChain.mapLM_block_cast_eq_channelInterval` in `TNLean/MPS/Preparation/Inhomogeneous/RectangularIntervalBlocks.lean` and updated `blueprint/src/chapter/ch32_log_depth_rectangular_windows.tex`.
   - Dropped explicit `(D := D)` argument on `Kraus.isChannel_mapLM` in `TNLean/MPS/Transfer/Irreducible/BlockingViaAdjoint.lean` and `TNLean/MPS/Transfer/Irreducible/DiagonalFixedPoint.lean`.
3. **Final cross-repo alias retirements (4 Lean files):**
   - `TNLean/MPS/MPDO/RFP/AlgebraStructure.lean`: `Kraus.fixedPoints_starSubalgebra` / `Kraus.mem_fixedPoints_starSubalgebra` → `Kraus.adjointFixedPointsStarSubalgebra` / `Kraus.mem_adjointFixedPointsStarSubalgebra`.
   - `TNLean/MPS/MPDO/Entropy/MutualInfoBondDimBound.lean`, `TNLean/MPS/MPDO/Purification/LocalPurificationAreaLaw.lean`, `TNLean/MPS/MPDO/RFP/RFPViaTSSAL.lean`: `Entropy.mutualInformation` → `mutualInformation`.
