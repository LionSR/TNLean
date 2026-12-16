# Wave T-10a3: CollarEntropy Redundant Wrapper-Tier Elimination & File Consolidation

Date: 2026-12-15
Scope: `TNLean/PEPS/AreaLaw/CollarEntropy/`

## Summary

Across nine internal pipeline modules of `CollarEntropy/`, each stage previously
repeated its 50–175 line theorem statement three or four times (`*_explicit`,
`*_of_finiteFamilyTransportBound`, `*_of_threshold_le`, and `exists_*`). Every
downstream Lean caller invokes only `*_explicit`, while every blueprint entry
corresponds faithfully to the unconditional `exists_*` theorem.

This wave eliminates all 14 zero-caller intermediate wrapper declarations
(6 `*_of_finiteFamilyTransportBound` + 8 `*_of_threshold_le`), routes each
unconditional `exists_*` theorem directly to `*_explicit` via
`exists_finiteFamilyTransportBound`, and consolidates two thin pipeline modules
into their sole downstream importers. No `@[deprecated]` aliases are retained
per `docs/project_conventions.md`.

## Deleted Files (2)

| Deleted file | Destination |
|---|---|
| `CollarInformation/SourceActualInformation.lean` | Merged into `CollarInformation/SourceFinalInformation.lean` |
| `CollarInformation/SourceRoundedInformation.lean` | Merged into `CollarInformation/TemplateFinalInformation.lean` |

## Retired Public Wrapper Declarations (14)

All 14 retired declarations had 0 Lean callers and 0 `docs/` citations; each
is directly subsumed by its surviving `*_explicit` (for parameterized transport
constants) and `exists_*` (unconditional blueprint-facing) counterparts:

- `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceTarget_selected_actualCharge_rough_comparison_of_finiteFamilyTransportBound`
- `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceTarget_selected_actualCharge_rough_comparison_of_threshold_le`
- `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceTarget_selected_actualCharge_sharp_comparison_of_finiteFamilyTransportBound`
- `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceTarget_selected_actualCharge_sharp_comparison_of_threshold_le`
- `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceTarget_selected_actualCharge_sharp_energy_of_threshold_le`
- `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceTarget_actual_mutualInformation_bound_of_threshold_le`
- `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceTarget_finalScale_mutualInformation_of_threshold_le`
- `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceTarget_finalScale_mutualInformation_of_rounded_scales_of_threshold_le`
- `TNLean.PEPS.AreaLaw.Scan.exists_template_final_mutualInformation_of_boxEntropy_of_threshold_le`
- `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceBootstrap_entropy_improvement_of_finiteFamilyTransportBound`
- `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_sourceBootstrap_entropy_improvement_of_threshold_le`
- `TNLean.PEPS.AreaLaw.Scan.exists_uniform_boxEntropy_improvement_of_finiteFamilyTransportBound`
- `TNLean.PEPS.AreaLaw.Scan.exists_uniform_boxEntropy_improvement_of_threshold_le`
- `TNLean.PEPS.AreaLaw.Scan.exists_boxEntropy_le_boxError_of_initial_of_finiteFamilyTransportBound`
