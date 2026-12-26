# Statements that another statement gives in one step

Every theorem was compared with the theorems of TNLean, QICLean and Mathlib that prove it directly.
A public declaration that only restates another one, or a special case of it, is removed, and its
uses call the general statement. The pin moves to QICLean#1682, which made the same comparison
there.

| Removed declaration | Replacement |
|---------------------|-------------|
| `TNLean.PEPS.stateCoeff_eq_openRegionComplement_of_regularBonds`, `TNLean.PEPS.stateCoeff_eq_openRegionComplement_unconditional` | `TNLean.PEPS.stateCoeff_eq_openRegionComplement`, now without a hypothesis on the bond dimensions |
| `TNLean.PEPS.AreaLaw.FrustrationFree.frustrationFreeAreaLaw_of_uniformAreaLaw` | `TNLean.PEPS.AreaLaw.UniformAreaLaw.frustrationFreeAreaLaw` applied to `uniformAreaLaw` |
| `TNLean.MPS.AreaLaw.ALVV.rankUnitaryHaar_canonical_interval_word_image_failure_le_of_base` | `TNLean.MPS.AreaLaw.ALVV.rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested_base` with equal targets |
| `TNLean.MPS.AreaLaw.RationalStructuredCompressedSDPInputEncoding.bitSizeBound_le_max_order` | `TNLean.MPS.AreaLaw.structuredCompressedSDPInputBitSizeBound_le_max_order` |
| `TNLean.MPS.AreaLaw.traceNorm_regionState_interval_sub_le` | `Entropy.traceNorm_regionState_sub_le` (QICLean), for every region |
| `TNLean.MPS.AreaLaw.ChainSweep.rightAuxiliaryUpdate_spectator` | `Function.update_of_ne` (Mathlib) |
| `Matrix.le_of_smul_one_le_of_mulVec_eq` | `Matrix.le_eigenvalue_of_posSemidef_shift` (QICLean) |
| `Matrix.mul_kernelProjection_eq_zero` | `Matrix.mul_kernelProjection_self` (QICLean) |
| `Matrix.exists_one_sub_kernelProjection_eq_mul` | `Matrix.one_sub_kernelProjection_eq` (QICLean) |
| `Matrix.isStarProjection_kernelProjection_self` | `Matrix.isStarProjection_kernelProjection` (QICLean) |
| `Matrix.kernelProjection_mulVec_eq_self_of_mulVec_eq_zero` | `Matrix.kernelProjection_mulVec_eq_self_iff` (QICLean) |
| `ManyBody.card_filter_edist_cycleGraph_eq_le` | `ManyBody.card_edist_eq_cycleGraph_le` (QICLean) |
| `TNLean.MPS.AreaLaw.LocalSolution.radius_support_diameter` | `ManyBody.edist_le_two_mul_of_mem_graphBall` (QICLean) |
| `ManyBody.natCast_add_injOn` | `ManyBody.add_natCast_injective` (QICLean) |

About thirty private lemmas that repeated a lemma of another module are removed as well. Where the
other copy was private too, one copy is now public.

The blueprint entry for the cut of a PEPS coefficient along a region is stated for arbitrary bond
dimensions, and the entry for the case without nonvanishing bonds is merged into it. The entry for
the canonical word image at a node with equal targets is removed; the nested one is cited instead.
