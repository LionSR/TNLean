# `MixedActiveMultiBlockFusionData` Consolidation Audit (2026-12-15)

This audit note records every public TNLean declaration removed without a
deprecated compatibility alias (per `docs/project_conventions.md`) when
collapsing the multiplicity-one (`m ≡ 1`) weak-Hopf realization structure
`MPSTensor.MPOSymmetry.MixedActiveMultiBlockFusionData` onto the general
arbitrary-multiplicity structure
`MPSTensor.MPOSymmetry.MixedActiveMultiplicityFusionData` via the new
constructor
`MPSTensor.MPOSymmetry.MixedActiveMultiplicityFusionData.ofScalarGramMultOne`.

All non-`Archive` Lean call sites, blueprint `\lean{...}` / `\uses{...}` tags
in `blueprint/src/chapter/ch30_mpo_multi_block_weak_hopf.tex`, and paper-gap
records (`docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`,
`docs/paper-gaps/README.md`) have been updated accordingly.

## Removed declarations and replacements

### `TNLean/MPS/Symmetry/MPOSymmetry/MixedPath/MPO/MixedActiveMultiBlockRealization.lean` (`MPSTensor.MPOSymmetry`)

| Removed declaration | Replacement (`MixedActiveMultiplicityRealization.lean`) |
|---|---|
| `MixedActiveMultiBlockFusionData` | `MixedActiveMultiplicityFusionData` (with `m := fun _ ↦ 1`) |
| `MixedActiveMultiBlockFusionData.ofEndpointDistinct` | `MixedActiveMultiplicityFusionData.ofScalarGramMultOne` |
| `MixedActiveMultiBlockFusionData.activeMixedMPO` | `MixedActiveMultiplicityFusionData.activeMixedMPO` |
| `MixedActiveMultiBlockFusionData.exists_positive_wordTupleSpanTop` | `MixedActiveMultiplicityFusionData.exists_positive_wordTupleSpanTop` |
| `MixedActiveMultiBlockFusionData.spanLength` | `MixedActiveMultiplicityFusionData.spanLength` |
| `MixedActiveMultiBlockFusionData.spanLength_pos` | `MixedActiveMultiplicityFusionData.spanLength_pos` |
| `MixedActiveMultiBlockFusionData.wordTupleSpanTop` | `MixedActiveMultiplicityFusionData.wordTupleSpanTop` |
| `MixedActiveMultiBlockFusionData.counitWitness` | `MixedActiveMultiplicityFusionData.counitWitness` |
| `MixedActiveMultiBlockFusionData.activeMixedMPO_unit_blockOp_apply` | `MixedActiveMultiplicityFusionData.activeMixedMPO_unit_blockOp_apply` |
| `MixedActiveMultiBlockFusionData.counitWitness_wordLetter` | `MixedActiveMultiplicityFusionData.counitWitness_wordLetter` |
| `MixedActiveMultiBlockFusionData.counitWitness_word_left` | `MixedActiveMultiplicityFusionData.counitWitness_word_left` |
| `MixedActiveMultiBlockFusionData.counitWitness_word_right` | `MixedActiveMultiplicityFusionData.counitWitness_word_right` |
| `MixedActiveMultiBlockFusionData.counitWitness_singleLetter` | `MixedActiveMultiplicityFusionData.counitWitness_singleLetter` |
| `MixedActiveMultiBlockFusionData.unitBlock_wordRowOrthonormal` | `MixedActiveMultiplicityFusionData.unitBlock_wordRowOrthonormal` |
| `MixedActiveMultiBlockFusionData.dualGauge` | `MixedActiveMultiplicityFusionData.dualGauge` (built inside `ofScalarGramMultOne` via `dualEndpointGaugeData_of_scalarGram_multOne`) |
| `MixedActiveMultiBlockFusionData.boundaryStar` | `MixedActiveMultiplicityFusionData.boundaryStar` |
| `MixedActiveMultiBlockFusionData.weakHopfRepresentation` | `MixedActiveMultiplicityFusionData.weakHopfRepresentation` |
| `MixedActiveMultiBlockFusionData.weakHopfRepresentation_tensor` | `MixedActiveMultiplicityFusionData.weakHopfRepresentation_tensor` |
| `MixedActiveMultiBlockFusionData.completedParent_eq` | `MixedActiveMultiplicityFusionData.completedParent_eq` |
| `MixedActiveMultiBlockFusionData.continuousOn_completedParent` | `MixedActiveMultiplicityFusionData.continuousOn_completedParent` |
| `MixedActiveMultiBlockFusionData.completedParent_posSemidef` | `MixedActiveMultiplicityFusionData.completedParent_posSemidef` |
| `MixedActiveMultiBlockFusionData.hamiltonian_completedParent_commute_total` | `MixedActiveMultiplicityFusionData.hamiltonian_completedParent_commute_total` |
| `MixedActiveMultiBlockFusionData.hamiltonian_completedParent_commute_label` | `MixedActiveMultiplicityFusionData.hamiltonian_completedParent_commute_label` |
| `MixedActiveMultiBlockFusionData.exists_uniform_completedParent_gap` | `MixedActiveMultiplicityFusionData.exists_uniform_completedParent_gap` |

### `TNLean/MPS/Symmetry/MPOSymmetry/MixedPath/MPO/MixedActiveWeakHopfAxioms.lean` (`MPSTensor.MPOSymmetry`)

| Removed declaration | Replacement (`MixedActiveWeakHopfAxioms.lean`) |
|---|---|
| `MixedActiveMultiBlockFusionData.weakUnit_comul` | `MixedActiveMultiplicityFusionData.weakUnit_comul` |
| `MixedActiveMultiBlockFusionData.comul_one_ne_tmul` | `MixedActiveMultiplicityFusionData.comul_one_ne_tmul` |
| `MixedActiveMultiBlockFusionData.weakCounit_mul_of_completeFusion` | `MixedActiveMultiplicityFusionData.weakCounit_mul_of_completeFusion` |
| `MixedActiveMultiBlockFusionData.weakHopfAxioms` | `MixedActiveMultiplicityFusionData.weakHopfAxioms` |

### Blueprint entries collapsed (`blueprint/src/chapter/ch30_mpo_multi_block_weak_hopf.tex`)

| Removed blueprint label | Consolidated entry |
|---|---|
| `thm:mpo_mixed_multi_block_weak_hopf` | `thm:mpo_mixed_multiplicity_weak_hopf` |
| `cor:mpo_mixed_multi_block_weak_hopf_parent` | `cor:mpo_mixed_multiplicity_weak_hopf_parent` |
| `cor:mpo_mixed_multi_block_bns_weak_hopf` | `thm:mpo_mixed_active_bns_weak_hopf` |
