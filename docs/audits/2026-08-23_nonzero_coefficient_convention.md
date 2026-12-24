# Nonzero-coefficient convention for CPSV canonical forms

This note records the convention adopted by PR #6963. The tables of the declarations and
blueprint nodes that the convention made redundant are in the git history of this file.

## The convention

CPSV16 (arXiv:1606.00608) writes a canonical form as a weighted direct sum
$\bigoplus_k \mu_k A_k$ of normal blocks (eq. `II_CF1`, lines 237--244) and
normalizes the weights at line 246 so that the largest modulus is one. The
formalization previously allowed $\mu_k = 0$ in `CPSVCanonicalFormData` and
carried a parallel "active block" theory: a subtype `data.Active` of the block
indices with nonzero weight, an "active" basis-of-normal-tensors presentation,
and a family of refutations showing that the printed statements of
Proposition 2.7, Theorem 2.10, Corollary 2.11, Corollary 3.12, Lemma A.5,
and Corollary A.6 fail when a zero-weight block is adjoined.

The convention now in force is that every canonical-form coefficient is
nonzero: `CPSVCanonicalFormData` carries the field
`weights_ne_zero : ∀ k, weights k ≠ 0`, the sector decompositions used by the
BNT fundamental theorem already have nonzero copy weights, and every theorem
that previously quantified over `data.Active` quantifies over `Fin data.r`.
A zero-weight summand is invisible to every positive-length matrix-product
vector, so nothing is lost by excluding it, and the source statements listed
above become theorems under this reading. The convention is recorded for the
paper-facing side in `docs/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.tex`
and cited from the affected theorems by a one-line
`**Local fix (nonzero coefficients):**` marker.

The literal `MPSTensor.IsCPSVBasisOfNormalTensors` stays as the Definition 2.4 interface; the
grouped presentation predicate is `MPSTensor.IsBNTSectorPresentation`.

The "active sector" vocabulary of the MPDO inverse map
(`MPOTensor.PhysicalSectorFactorization.ActiveSector` and the declarations built on it) is a
different concept, sectors with a nonzero right tensor in the Case-I factorization, and is not
affected by this convention.
