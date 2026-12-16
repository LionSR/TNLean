# Audit: Wave T-14deg — Retire `GIsometricLinkContraction`, Torus-Closure Stepping-Stone Stack, `BondLocalWitness`, and `NormalSquarePEPSBlocking`

**Date:** 2026-12-16
**Scope:** `TNLean/PEPS/{Injectivity/GInjective,ParentHamiltonian/Torus,FundamentalTheorem/Torus/Window,Injectivity/Normal}/`

## Summary

Wave T-14deg combines Waves `T-14d`, `T-14e`, and `T-14g` into a single `TNLean/PEPS/` retirement
pass that deletes 6 dead Lean modules (1,723 LOC, 60 public declarations, 0 external Lean callers
outside generated import aggregators) and 4 obsolete blueprint chapter fragments (277 LOC) while
keeping every surviving SSOT and protected neighbor untouched:

1. **T-14d (`PEPS/Injectivity/GInjective`):** Retires the duplicate hardcoded `Pi.basisFun` / `ℂ^G`
   coordinate implementation `GIsometricLinkContraction.lean` (631L) of Lemma 6.2 of
   arXiv:1001.3807 onto the general orthonormal-basis SSOT `GIsometricConcatenation.lean`
   (`IsGIsometric.linkContraction_basis` and `IsGIsometric.linkContraction_fourLeg`).
2. **T-14e (`PEPS/ParentHamiltonian/Torus`):** Retires the 3-file `w, h ≥ 3` finite-closure-span
   stepping-stone chain left over from Wave T-8a2 (`#11332`) — `TorusParentFlatness.lean` (158L),
   `TorusClosureParentConstraint.lean` (221L), and `TorusClosureKernelIntersection.lean` (206L) —
   which only identified $\ker H \cap \mathcal{C} = \mathcal{C}_{\mathrm{comm}}$ inside the closure
   span, completely superseded by the full `w, h ≥ 2` labelled-bond parent ground-space theorem in
   `TNLean/PEPS/ParentHamiltonian/Torus/Labelled/` (in particular
   `TorusLabelledParentGroundSpace.lean`, `TorusLabelledPlaquetteParent.lean`,
   `TorusLabelledClosureMembership.lean`, and `TorusLabelledFluxDetection.lean`).
3. **T-14g (`PEPS/{FundamentalTheorem/Torus/Window,Injectivity/Normal}`):**
   - Retires `BondLocalWitness.lean` (307L), a conditional packaging of the 2D normal torus window
     witness requiring extra non-source inputs (`IsBondLocalTransferKernel` in both directions and
     forward multiplicativity), superseded by the unconditional staircase transfer in
     `CrossTensorTransfer.lean`.
   - Retires `NormalSquarePEPSBlocking.lean` (200L), an unused open-square wrapper assembling
     global `NormalPEPSBlockingHypotheses` from per-edge `NormalSquareEdgeMarginCover` data; the
     live open-square normal Fundamental Theorem (`NormalSquareUnconditionalFundamentalTheorem.lean`)
     operates directly on the interior comparison window via `NormalSquareEdgeCoeff.lean` and
     `NormalSquareComparisonRegion.lean`.

Protected neighbors `SingleCrossingObstruction.lean`, `NormalEdgeBlockingMargins.lean`, and
`NormalSquareUnconditionalFundamentalTheorem.lean` were not modified.

## Deleted Lean Modules (6 files, 1,723 LOC, 60 public declarations)

### Wave T-14d (`TNLean/PEPS/Injectivity/GInjective/`)
1. `TNLean/PEPS/Injectivity/GInjective/GIsometricLinkContraction.lean` (631L, 0 non-aggregator
   callers; 35 public declarations):
   `leftRegularFun`, `leftRegularFun_apply`, `coeff_leftRegular`, `toMatrix'_leftRegularFun`,
   `toMatrix'_leftRegularFun_mem_unitaryGroup`, `kroneckerRep`, `toMatrix'_kroneckerRep`,
   `toMatrix'_kroneckerRep_mem_unitaryGroup`, `star_averageMap_dotProduct`,
   `conjTranspose_toMatrix'_mul_toMatrix'`, `linkContractionMatrix`, `linkContractionCoord`,
   `conjTranspose_linkContractionMatrix`, `conjTranspose_linkContractionMatrix_mul`,
   `toMatrix'_averageMap`, `conjTranspose_linkContractionMatrix_mul_eq`,
   `linkContractionCoord_comp_kroneckerRep`, `star_linkContractionCoord_dotProduct`,
   `toLin'_conjTranspose_comp_linkContractionCoord`, `IsGIsometric.linkContractionCoord`,
   `dualTensorHom_sum_coord_tmul`, `linkVector_eq_sum_basis`, `linkLeftCoord`, `linkRightCoord`,
   `pairCoord`, `linkLeftCoord_single`, `linkRightCoord_single`, `pairCoord_single`,
   `tensorCoord`, `tensorCoord_tmul`, `tensorCoord_comp_linkContraction_comp_pairCoord`,
   `linkLeftCoord_comp_kroneckerRep`, `linkRightCoord_comp_kroneckerRep`,
   `pairCoord_comp_kroneckerRep`, `IsGIsometric.linkContraction`.
   Superseded by `TNLean/PEPS/Injectivity/GInjective/GIsometricConcatenation.lean`.

### Wave T-14e (`TNLean/PEPS/ParentHamiltonian/Torus/`)
2. `TNLean/PEPS/ParentHamiltonian/Torus/TorusParentFlatness.lean` (158L, sole non-aggregator
   caller was `TorusClosureParentConstraint.lean`; 5 public declarations):
   `IsGInjective.torusPlaquetteHolonomy_eq_one_of_parent_annihilates`,
   `IsGInjective.regionParent_not_annihilates_torusPlaquetteFlux`,
   `IsGInjective.torusPlaquetteHolonomy_eq_one_of_parentHamiltonian_annihilates`,
   `torusPlaquetteHolonomy_eq_one_iff_squareTransport`,
   `IsGInjective.isTorusFlat_of_parentHamiltonian_annihilates_twistedState`.
3. `TNLean/PEPS/ParentHamiltonian/Torus/TorusClosureParentConstraint.lean` (221L, sole
   non-aggregator caller was `TorusClosureKernelIntersection.lean`; 5 public declarations):
   `IsGInjective.commute_of_cornerParent_annihilates_torusGClosure`,
   `IsGInjective.regionParent_annihilates_torusGClosure_of_isSimplyConnected`,
   `IsGInjective.hamiltonian_ofPlace_mulVec_torusGClosure_eq_zero`,
   `IsGInjective.span_torusGClosure_commuting_le_parentKernel`,
   `IsGInjective.card_commutingPairConjugacyClass_le_finrank_parentKernel`.
4. `TNLean/PEPS/ParentHamiltonian/Torus/TorusClosureKernelIntersection.lean` (206L, 0
   non-aggregator callers; 4 public declarations):
   `torusPlaquetteHolonomy_closure_corner_eq_one_iff_commute`,
   `IsGInjective.exists_torusClosureCommutationFilter`,
   `IsGInjective.inf_parentKernel_span_torusGClosureClass_eq_commutingSpan`,
   `IsGInjective.finrank_parentKernel_inf_closureSpan`.
   All three modules are superseded by `TNLean/PEPS/ParentHamiltonian/Torus/Labelled/`.

### Wave T-14g (`TNLean/PEPS/{FundamentalTheorem/Torus/Window,Injectivity/Normal}/`)
5. `TNLean/PEPS/FundamentalTheorem/Torus/Window/BondLocalWitness.lean` (307L, 0 non-aggregator
   callers; 3 public declarations):
   `windowCoeffTransferAB_of_bondLocal`, `windowCoeffTransferBA_of_bondLocal`,
   `exists_windowEdgeCoeffIdentityWitness_of_bondLocal`.
   Superseded by `TNLean/PEPS/FundamentalTheorem/Torus/Window/CrossTensorTransfer.lean`.
6. `TNLean/PEPS/Injectivity/Normal/NormalSquarePEPSBlocking.lean` (200L, 0 non-aggregator
   callers; 8 public declarations):
   `normalSquarePEPSBlockingHypotheses_of_marginCovers`,
   `normalSquarePEPSBlockingHypotheses_edgeBlocking_of_marginCovers`,
   `normalSquarePEPSBlockingHypotheses_blockingData_of_marginCovers`,
   `normalSquarePEPSBlockingHypotheses_oneSiteSeparation_of_marginCovers`,
   `normalSquarePEPSBlockingHypotheses_injective_chain_of_marginCovers`,
   `normalSquarePEPSBlockingHypotheses_endpoint_disjoint_cover_of_marginCovers`,
   `normalSquarePEPSBlockingHypotheses_endpoint_injective_disjoint_cover_of_marginCovers`,
   `normalSquarePEPSBlockingHypotheses_mem_withSite_iff_of_marginCovers`.

## Caller, Aggregator & Blueprint Updates

- **Lean updates:**
  - Updated the module docstring reference in `TNLean/PEPS/Injectivity/GInjective/GIsometric.lean`
    from `TNLean.PEPS.IsGIsometric.linkContraction` in `GIsometricLinkContraction` to
    `TNLean.PEPS.IsGIsometric.linkContraction_basis` and `IsGIsometric.linkContraction_fourLeg` in
    `TNLean.PEPS.Injectivity.GInjective.GIsometricConcatenation`; cleared pre-existing Mathlib
    `Matrix.toLin'_apply` / `Matrix.toLin'_toMatrix'` deprecation warnings in the proofs of
    `IsGIsometric.exists_unitary_comp_eq` and `IsGIsometric.exists_comp_eq_of_unitary` so
    `GIsometric.lean` compiles cleanly under `-DwarningAsError=true`.
  - Regenerated the 4 affected import aggregators via `scripts/generate_import_aggregators.py`:
    - `TNLean/PEPS/Injectivity/GInjective.lean`
    - `TNLean/PEPS/ParentHamiltonian/Torus.lean`
    - `TNLean/PEPS/FundamentalTheorem/Torus/Window.lean`
    - `TNLean/PEPS/Injectivity/Normal.lean`
- **Blueprint deletions (4 `.tex` files, 277 LOC):**
  - `blueprint/src/chapter/ch24_peps_torus_parent_flatness.tex` (49L)
  - `blueprint/src/chapter/ch24_peps_torus_closure_parent_constraint.tex` (55L)
  - `blueprint/src/chapter/ch24_peps_torus_closure_kernel_intersection.tex` (45L)
  - `blueprint/src/chapter/ch24_peps_ft_torus_bond_local.tex` (128L)
- **Blueprint edits (4 `.tex` files, all formatted with `scripts/latexindent` and verified with
  `check_latexindent_formatting.sh --one`, `chktex`, and `tenkz_lint.py`):**
  - `blueprint/src/chapter/ch24_peps_g_injective_contraction.tex`: pruned the 35 retired
    `GIsometricLinkContraction` `\lean{...}` tags from `thm:peps_g_isometric_link_contraction`
    (retaining all 7 `GIsometricConcatenation` tags and the SCP10 Lemma 6.2 `tenkz` diagram) and
    streamlined the surrounding statement/proof to the orthonormal-basis formulation.
  - `blueprint/src/chapter/ch24_peps_parent_hamiltonians.tex`: removed the 3 deleted `\input`
    lines under `\section{Holonomy and flatness from regular parent constraints}`.
  - `blueprint/src/chapter/ch24_peps_ft_torus_single_bond_peeling.tex`: removed
    `\input{chapter/ch24_peps_ft_torus_bond_local}`.
  - `blueprint/src/chapter/ch24_peps_ft_normal_capstone_normal_peps.tex`: pruned
    `thm:peps_normalSquarePEPSBlockingHypotheses_of_marginCovers` and its proof.
- **Paper-gap & glossary check:** None of the 60 retired declarations were cited in
  `docs/paper-gaps/` or `docs/glossary.md`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). None of
the 60 retired declarations had live callers outside the deleted files and generated aggregators.

## Verification

- **Isolated symlink-overlay Lean build** (`-DautoImplicit=false -DrelaxedAutoImplicit=false
  -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3
  -DwarningAsError=true`, with all 6 deleted `.olean`s excluded from `LEAN_PATH`):
  - `TNLean/PEPS/Injectivity/GInjective/GIsometric.lean` (5.61s) — 0 errors, 0 warnings
  - `TNLean/PEPS/ParentHamiltonian/GInjective/GIsometricParentHamiltonian.lean` (3.86s) — 0 errors, 0 warnings
  - `TNLean/PEPS/Injectivity/GInjective.lean` (2.25s) — 0 errors, 0 warnings
  - `TNLean/PEPS/Injectivity/Normal.lean` (1.94s) — 0 errors, 0 warnings
  - `TNLean/PEPS/Injectivity.lean` (2.57s) — 0 errors, 0 warnings
  - `TNLean/PEPS/ParentHamiltonian/Torus.lean` (2.17s) — 0 errors, 0 warnings
  - `TNLean/PEPS/ParentHamiltonian.lean` (2.74s) — 0 errors, 0 warnings
  - `TNLean/PEPS/FundamentalTheorem/Torus/Window.lean` (2.15s) — 0 errors, 0 warnings
  - `TNLean/PEPS/FundamentalTheorem/Torus.lean` (1.82s) — 0 errors, 0 warnings
  - `TNLean/PEPS/Injectivity/GInjective/GIsometricConcatenation.lean` (unmodified direct caller,
    4.15s) — 0 errors (only pre-existing Mathlib deprecation warnings on `Matrix.toLin'_apply`)
- **All 7 repository policy checks + blueprint lints pass:**
  - `PYTHONPATH=scripts python3 scripts/generate_import_aggregators.py --check` (337 aggregators,
    3,581 production modules)
  - `python3 scripts/check_small_lean_modules.py --root . --base-ref origin/main` (35/35)
  - `PYTHONPATH=scripts python3 scripts/check_oversized_lean_files.py --root . --import-only-aggregator TNLean.lean` (0 nonexempt files > 1000L)
  - `python3 scripts/check_import_layers.py --root . --base-ref origin/main` (0 violations)
  - `python3 scripts/check_pass_through_declarations.py --root . --base-ref origin/main` (0 violations)
  - `python3 scripts/paper_gap_leanid_sync.py --root .` (7,228 declaration heads, 0 retired heads)
  - `python3 scripts/blueprint_lean_sync.py --root . --ci --report-duplicate-tags` (39,214 / 39,214
    = 100.0%, 0 sync issues, 0 duplicate tags) and `--warn-missing-blueprint` (0 missing)
  - `CHECK_TMPDIR=/tmp bash scripts/check_latexindent_formatting.sh --one <file>`, `chktex`, and
    `tenkz_lint.py` all pass on all 4 modified `.tex` files (0 dangling `\input`/`\uses`/`\ref`).
