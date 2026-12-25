# Long proofs on operators, networks and local gaps

Four proofs of more than 100 lines in `Algebra/`, `Network/`, `MPS/Operator/` and `MPS/Tensor/`
were read for a general lemma that shortens them.

## Shortened

- `Algebra/ActiveConfigurationGap.lean`. On active configurations the on-site deformation `R^⊗V`
  agrees with the operator that applies `R` on the sites of `S` and the identity elsewhere. That
  operator is a product operator, so its inverse, its norm and the preservation of labels are
  immediate. The proof used `R^⊗V Π + (1 - Π)` instead, with `Π` the projection onto active
  configurations.
  In `forall_hasEigenvalue_sum_placeAlong_of_active` and
  `forall_hasEigenvalue_sum_placeAlong_complementMatrix` the hypotheses that the inverse `R'`
  preserves the labels and fixes the label `c₀` are no longer needed, and the constant improves
  from `(max 1 ‖R'‖ ^ k + 1) ^ 2 * (max 1 ‖R‖ ^ k + 1) ^ 2` to
  `(max 1 ‖R'‖ ^ k) ^ 2 * (max 1 ‖R‖ ^ k) ^ 2`.
- `Network/DependentBond/ProductFormNetwork.lean`. `productFormTensor` is one sum over the indices
  that agree with every outgoing leg. It distinguished sites with and without an outgoing edge.
  The two definitions have the same values. The contraction exchanges two sums, and no
  splitting of the sites is needed.
- `Fusion/CompleteZipperFusionMixedOrientation.lean`. `printedFMatrix_mixed_pentagon` reads the
  entries of the five lifted matrices directly. It wrote them out a second time.

`MPSTensor.MPOSymmetry.IsCrossingMetric.inv` supplied the two hypotheses removed above and has no
other use. It is kept here because the files on mixed paths are being revised separately.

## Read and left as it is

- `exists_staircase_window` (`Tensor/VaryingBond/Staircase.lean`) carries out the induction in every
  longer chain. This covers encodings on no site, for which the empty chain has no window.
