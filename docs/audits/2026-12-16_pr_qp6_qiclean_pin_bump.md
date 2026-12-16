# Wave PR-Q-P6 Audit Note: Bump QICLean Pin (`e0bd6cbc` → `671b31d0`) and Migrate 33 TNLean Modules

**Date:** 2026-12-16  
**PR:** Companion to `LionSR/QICLean#1562` (`Q-P6a`), `#1563` (`Q-P6bcde`), `#1564` (`Q-P6-Kraus`), and `#1565` (`Q-P6-NonKraus`)  
**Policy reference:** `docs/project_conventions.md`, `docs/blueprint_style_guide.md`

## Summary

Updates the QICLean dependency pin across `lakefile.toml`, `lake-manifest.json`, and `docbuild/lake-manifest.json` from `e0bd6cbcbb9bcc818c738512b454b0b249597075` to `671b31d0515a8b1b25e5b8fb20fd543e7dd774cf`, syncing TNLean with all four Wave `Q-P6` QICLean refactors (21 retired QICLean modules, reducing QICLean's small-module count to its 3-module irreducible floor) and migrating all 33 affected TNLean `.lean` modules, the Perron--Frobenius blueprint chapter, `blueprint/qiclean_split_residual.json`, and 3 paper-gap notes.

## Migrations Applied in TNLean

### 1. Non-Kraus Import-Path Swaps (15 Import Lines, 100% Declaration Signatures Preserved)

| Retired QICLean Module | Canonical QICLean Module | TNLean Files Updated |
|---|---|---|
| `QICLean.Analysis.Norm.OrderedIdempotentTracePerturbation` | `QICLean.Analysis.Norm.IdempotentTracePerturbation` | `TNLean/MPS/Preparation/Normal/BlockApproximationError.lean` |
| `QICLean.Algebra.Combinatorics.NatSquarePlusOne` | `QICLean.Algebra.Combinatorics.NatPolynomialBound` | `TNLean/MPS/Examples/Fibonacci/FibonacciAnomaly.lean` |
| `QICLean.Algebra.Module.DirectSumBlockDiagonal` | `QICLean.Algebra.Module.FinSpanOfFinrank` | `TNLean/MPS/FundamentalTheorem/Compression/Splitting.lean`, `TNLean/PEPS/Injectivity/Multiplicity/SemiRegularBondIsometry.lean` |
| `QICLean.Analysis.Norm.HermitianPartNorm` | `QICLean.Analysis.Norm.MatrixOperatorSpace` | `TNLean/MPS/Operator/Periodic/TraceChainHermitian.lean` |
| `QICLean.Analysis.Norm.OperatorNormConvergence` | `QICLean.Analysis.Norm.MatrixOperatorSpace` | `TNLean/MPS/Transfer/Spectrum/MPVOverlapTrace.lean`, `TNLean/MPS/ParentHamiltonian/Uncle/UncleTrialTransferNorm.lean`, `TNLean/MPS/ParentHamiltonian/LocalExpectation/MixedObservableInsertion.lean` |
| `QICLean.Analysis.Norm.SquaredTriangle` | `QICLean.Analysis.Norm.ExpectationOverlap` | `TNLean/MPS/AreaLaw/ChebyshevAGSP/ClippedFilter.lean` |
| `QICLean.Analysis.Norm.WeightedSupertrace` | `QICLean.Analysis.Norm.FrobeniusHilbert` | `TNLean/MPS/ParentHamiltonian/ProjectorDefect/FNWBoundaryEstimate.lean` |
| `QICLean.Analysis.Topology.CompactUniformBounds` | `QICLean.Analysis.Topology.MatrixRankClosed` | `TNLean/MPS/ParentHamiltonian/Blocking/ResidueCoverGapCriterion.lean` |
| `QICLean.Analysis.Topology.ConvexWeightsCompactness` | `QICLean.Analysis.Topology.MatrixRankClosed` | `TNLean/MPS/ParentHamiltonian/QuasiLocalState/MultiblockQuasiLocalSupport.lean` |
| `QICLean.Analysis.Topology.GramMatrixLI` | `QICLean.Analysis.Topology.MatrixRankClosed` | `TNLean/MPS/CanonicalForm/BNT/Basic.lean`, `TNLean/MPS/CanonicalForm/Periodic/CyclicSectors/PeriodicSectorDecomposition.lean` |
| `QICLean.Channel.Choi.MatrixSylvesterBound` | `QICLean.Channel.Choi.OperatorNormFrobenius` | `TNLean/MPS/Preparation/BlockSum/RelativePositivePart.lean` |

### 2. Kraus Import-Path Swaps & Docstring Update (9 Files, 100% Declaration Signatures Preserved)

| Retired QICLean Module | Canonical QICLean Module | TNLean Files Updated |
|---|---|---|
| `QICLean.Kraus.Wielandt.RectangularSpan.UniversalityAux.NilpIndex` | `QICLean.Kraus.Wielandt.RectangularSpan.Growth` (deduplicated existing import) | `TNLean/MPS/Transfer/Primitivity/RectangularSpan.lean` |
| `QICLean.Kraus.ChoiRankSpan` | `QICLean.Kraus.Wielandt.KrausIterateChoi` | `TNLean/MPS/FundamentalTheorem/Refinement/{MultiThreeBlockRootRank,FaithfulBlockRootObstructions,RootRankCounterexample,QuarticRootRank,RefinableOfDivisible}.lean` |
| `QICLean.Kraus.Wielandt.Inequality.EigenvectorSpreading` | `QICLean.Kraus.Wielandt.QuantumWielandt` | `TNLean/MPS/Transfer/Primitivity/Bounds.lean` |
| `QICLean.Kraus.Wielandt.Primitivity.StronglyIrreducibleToFullWordSpan` | `QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive` | `TNLean/MPS/Symmetry/StringOrder/PhysicalStringBlockOrder.lean`, docstring in `TNLean/MPS/Transfer/Primitivity/Definitions.lean` |

### 3. Retirement of `QICLean.Kraus.PrimitiveFixedPoint.Assembly` (10 Files)

Migrated all 5 direct importers (`SelfOverlapNonrep.lean`, `PeriodicSectorDecomposition.lean`, `UnitaryGauge.lean`, `DiagonalFixedPoint.lean`, `Correlations.lean`) and 5 transitive callers (`StringOrderAux.lean`, `HLift.lean`, `IrreducibleFormII.lean`, `FlowLimit.lean`, `CyclicProjector.lean`) onto the positive-map SSOT declarations in `QICLean.Channel.Irreducible.*` and `QICLean.Channel.FixedPoint.MeanErgodic.Cesaro`:

- `Kraus.posSemidef_fixedPoint_isPosDef_of_irreducible` → `posDef_of_posSemidef_eigenvector_irreducible` (`DiagonalFixedPoint.lean`, `HLift.lean`, `CyclicProjector.lean`)
- `Kraus.posSemidef_fixedPoint_unique_of_irreducible` → `eigenvector_eq_smul_of_irreducible_positive` (`UnitaryGauge.lean`, `StringOrderAux.lean`, `IrreducibleFormII.lean`)
- `Kraus.exists_posSemidef_fixedPoint` → `IsPositiveMap.exists_posSemidef_fixedPoint` (`SelfOverlapNonrep.lean`, `PeriodicSectorDecomposition.lean`, `UnitaryGauge.lean`, `HLift.lean`)
- `Kraus.injective_transfer_unique_fixed_point'` → `IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible` composed with `Kraus.injective_implies_irreducibleCP` (`FlowLimit.lean`)
- Removed unused `QICLean.Kraus.PrimitiveFixedPoint.Assembly` import in `Correlations.lean`.

### 4. Strict-Linter Hygiene & Declaration Length Hygiene on Touched Files

Cleared pre-existing strict-linter warnings and `> 200L` declaration bodies on touched files so every directly changed module passes `-Dweak.linter.mathlibStandardSet=true -DwarningAsError=true` with all declaration bodies `≤ 200L`:

- Replaced disallowed `Subtype` numeric projections (`.1`/`.2` → `.val`/`.property`) in `SemiRegularBondIsometry.lean` and `Splitting.lean`.
- Replaced deprecated `Module.End.mul_apply` / `Module.End.pow_apply` with `mul_apply_eq_comp` / `pow_apply_eq_iterate` in `MixedObservableInsertion.lean`, `FlowLimit.lean`, and `BlockApproximationError.lean`.
- Omitted unused `[Fintype n]` section variable on `posSemidef_isoSum` in `RelativePositivePart.lean`.
- Extracted private helpers `offDiag_pow_supp_of_cyclic_shift` (`SelfOverlapNonrep.lean`) and `displaced_cyclicProj_ne_braRightMul` (`CyclicProjector.lean`).

### 5. Blueprint, Residual Manifest, and Paper-Gap Sync

- **`blueprint/src/chapter/ch06_qpf.tex`**: re-tagged `thm:transfer_psd_fp_pd_irred`, `thm:psd_fp_unique_irred`, `thm:psd_fp_exists`, and `thm:qpf` directly onto QICLean's positive-map SSOT declarations (`posDef_of_posSemidef_eigenvector_irreducible`, `eigenvector_eq_smul_of_irreducible_positive`, `IsPositiveMap.exists_posSemidef_fixedPoint`, `IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible`) with faithful positive-map statements, and removed the 3 superseded Kraus-only wrappers (`thm:psd_fp_pd`, `thm:psd_fp_unique`, `thm:qpf_irreducible`).
- **`blueprint/src/appendix/ft_mps/ch12_symmetry_transfer_and_limits.tex`** and **`blueprint/src/chapter/ch12_symmetry_string_order.tex`**: updated the 3 `\uses{...,thm:psd_fp_unique}` annotations to `thm:injective_irreducible,thm:psd_fp_unique_irred`.
- **`blueprint/qiclean_split_residual.json`**: updated the Chapter 6 Perron--Frobenius residual entries to match `ch06_qpf.tex`.
- **`docs/paper-gaps/cpsv16_ssa_equality_hayashi_markov.tex`**: updated the 3 footnotes citing 12 positive-definite stepping stones retired in `Q-P6a` (`#1562`) to cite the live general support-domain declarations in `QICLean/Entropy/Relative/SupportSourceDefect.lean`, `SupportIntegral.lean`, `QICLean/Entropy/Recovery/WeylSupportRelativeEntropyEquality.lean`, and `WeylSupportPetzRecovery.lean`.
- **`docs/paper-gaps/mswc24_repeated_overlap_small_weight_sum.tex`** and **`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`**: updated `\path{...}` file paths (`MatrixSylvesterBound.lean` → `OperatorNormFrobenius.lean`, `ChoiRankSpan.lean` → `KrausIterateChoi.lean`).

## Verification Summary

- **Isolated two-layer `.olean` overlay compilation (against QICLean `671b31d0`):**
  - Compiled `41 / 41` modified QICLean modules cleanly (`0` errors).
  - Compiled `33 / 33` modified TNLean modules with `-DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3 -DwarningAsError=true` (`0` errors, `0` warnings; individual compile times `2.50s–11.84s`, all `< 35s`).
  - Compiled `121 / 121` direct TNLean importers of the 33 modified modules (`0` errors).
- **Zero stale references:** Exhaustive `rg` across `TNLean/` (excluding `Archive/`) confirmed `0` remaining references to any of the 21 retired QICLean modules or retired `Assembly` declarations; `0` paper-gap `\leanid` or `docs/glossary.md` entries reference any removed QICLean declaration.
- **File, style, policy, and blueprint checks:**
  - All 33 modified files `≤ 1,000L`, all declaration bodies `≤ 200L`, `0` added lines `> 100` chars, `0` trailing whitespace, `0` `sorry`/`axiom`.
  - `check_docbuild_manifest.py`, `generate_import_aggregators.py --check`, `check_oversized_lean_files.py`, `check_import_layers.py`, `check_pass_through_declarations.py`, `check_small_lean_modules.py`, and all 4 policy/scanner test suites pass.
  - `latexindent -l blueprint/latexindent.yaml` + `check_latexindent_formatting.sh --one` + `chktex` clean on all 3 modified blueprint `.tex` files.
  - `blueprint_lean_sync.py` against QICLean `671b31d0` + Mathlib: `38,849 / 38,849 = 100.0%` (`0` missing, `0` `leanok_but_missing`, `0` duplicate tags, `0` changed declarations missing blueprint entries).
