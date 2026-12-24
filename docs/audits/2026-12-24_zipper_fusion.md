# One reconstruction identity for complete zipper fusion

A complete zipper fusion family has fusion tensors `X`, left inverses `X⁺` with `X⁺ X = 1`, and
letters `B` of a product operator with the reconstruction `B = X D X⁺`, where `D` is the direct sum
of the final blocks. The two zipper identities follow at once:

    B X = X D X⁺ X = X D,        X⁺ B = X⁺ X D X⁺ = D X⁺.

* `CompleteZipperFusionFamily` carried them as two further fields, although every construction of
  such a family derived them from the other two. They are now the theorems
  `pairLetter_mul_synthesis` and `analysis_mul_pairLetter`, with the same names and statements.
  The structure has fewer fields; no hypothesis is added.
* For three blocks the module `CompleteZipperFusionSupport` proved reconstruction, and separately,
  in four private stage lemmas, the two zipper identities. The stage lemmas are gone:
  `tripleProductLetter_mul_leftTripleSynthesisFull` and
  `rightTripleAnalysisFull_mul_tripleProductLetter` follow by the two lines above.
* The left and right multiplicity spaces play no role in reading an entry of a direct sum of final
  blocks. `blockLetter_mul_apply` and `mul_blockLetter_apply` state this once, for arbitrary
  multiplicity spaces, and replace eight copies of the same sum manipulation in the constructions
  of the F-matrix and of its inverse.
* The fixed-final corner of `L⁺ R` is the product of the fixed-final maps by definition, so
  `G F = 1` for the inverse F-matrix `G` follows from `R F = L` and `L⁺ L = 1`.

The hypothesis that the physical slices split over the sectors, written out in five theorems of
`SectorEtaOperator` and `SectorEtaPositivity`, is now `MPOTensor.IsSectorFactorization`.

`BNTFusionIsometryFamily.blockedFusionAnalysis_mul_pairLetter` and
`BNTFusionIsometryFamily.pairLetter_mul_blockedFusionSynthesis` in
`MPS/MPDO/Fusion/BlockedCompleteZipper.lean` were used only to fill the two removed fields and have
no use left. They belong to another directory and are left to its next sweep.
