/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.CorrelatedFlip.Correlations
public import TNLean.MPS.Examples.CorrelatedFlip.Entropy
public import TNLean.MPS.Examples.CorrelatedFlip.FlipWeights
public import TNLean.MPS.Examples.CorrelatedFlip.Operator
public import TNLean.MPS.Examples.CorrelatedFlip.Spectrum

/-!
# The correlated flip density operator

The density operator of CPSV16 Example 4.10 (arXiv:1606.00608, lines 897–905): a ring of Bell
pairs, one on each bond, whose spins are flipped independently with probability `p`.

**Local fix (left-right correlated flip, exception `p = 1`):** the printed channel repeats the
left-qubit label at lines 901–902; the modules flip the left and right qubits of the same spin, as
the Bell-pair network and the entropies printed at line 904 require. The operator has zero
correlation length for every `p`, and on four spins `I₁ < I₂` if and only if `p ∉ {0, 1/2, 1}`; the
source omits the exception `p = 1`. See
`docs/paper-gaps/cpsv16_examples_4_10_4_11_entropy.tex`.

The same tensor shows that correlation functions of a tensor with zero correlation length can
depend on the length of the ring.

## General theorems instantiated

* `MPOTensor.IsLPDO` and `MPOTensor.IsLPDO.isMPDO` (local purifications): the operator has a
  two-outcome local purification, hence is a matrix product density operator;
  arXiv:1606.00608, Section 4.3.
* `MPOTensor.isSourceZCL_of_physTraceTransfer_sq` (zero correlation length): the idempotent
  nonzero physical-trace transfer gives `MPOTensor.IsSourceZCL`; arXiv:1606.00608,
  Definition 4.2.
* `MPOTensor.blockEntropy_of_charpoly_roots_eq` (block entropies from spectra): the four block
  entropies on the ring of four sites.
* `MPOTensor.mutualInfoChain_eq_of_isSAL` (saturation of the area law): the strictly positive
  mutual-information difference shows that the operator is not `MPOTensor.IsSAL`;
  arXiv:1606.00608, Definition 4.6.
-/
