/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.Periodic.Overlap.NormalizedSelfOverlap
import TNLean.MPS.MPDO.Coefficients.BNTTheoremData
import TNLean.MPS.CanonicalForm.VerticalForm.VerticalCF
import TNLean.MPS.Operator.PairAlphabet

/-!
# The BNT algebra clause attached to an MPO tensor

This file ties the algebra clause of arXiv:1606.00608, Theorem 4.14(ii), to a
chosen vertical canonical decomposition of an MPO tensor.  The length-
\(L\) operators are the closed MPOs of the chosen BNT tensors, and the scalar
\(m_\alpha\) is the sum of the diagonal entries of the corresponding positive
multiplicity matrix.

No comparison with the two-site vertical canonical form is included here.  In
particular, the definitions do not assume the eventual power-sum equality, a
multiplicity-spectrum comparison, fusion isometries, or renormalization maps.

## Main results

* `CPSVVerticalDecomposition`: a vertical canonical decomposition retaining the
  source basis-of-normal-tensors predicate.
* `BNTAlgebraTensorClause`: such a decomposition together with the algebra
  conditions of Theorem 4.14(ii).

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Theorem 4.14(ii), lines 972--993, and Appendix C.4, lines 2046--2064
-/

open scoped BigOperators ComplexOrder Matrix

noncomputable section

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The concrete operator family \(O_L(M_\alpha)\) of a chosen vertical BNT
family.

Source: arXiv:1606.00608, lines 962--978 and Appendix C.4, lines 2048--2058. -/
def verticalBNTOperatorFamily {g D : ℕ} {dim : Fin g → ℕ}
    (A : (α : Fin g) → MPOTensor D (dim α)) :
    BNTLabelOperatorFamily (Fin g)
      (fun L => Matrix (Fin L → Fin D) (Fin L → Fin D) ℂ) :=
  ⟨fun L α => mpo (A α) L⟩

@[simp]
theorem verticalBNTOperatorFamily_operator {g D : ℕ} {dim : Fin g → ℕ}
    (A : (α : Fin g) → MPOTensor D (dim α)) (L : ℕ) (α : Fin g) :
    (verticalBNTOperatorFamily A).operator L α = mpo (A α) L :=
  rfl

/-- The scalars \(m_\alpha=\operatorname{tr}(\mu_\alpha)\) of a chosen
vertical canonical decomposition.  Since \(\mu_\alpha\) is diagonal with
entries \(\omega_{\alpha,q}\), its trace is their sum.

Source: arXiv:1606.00608, Theorem 4.14(ii), lines 981--985, and Appendix C.4,
lines 2058--2064. -/
def verticalBNTTraceScalarFamily {g : ℕ} {mult : Fin g → ℕ}
    (ω : (α : Fin g) → Fin (mult α) → ℂ) :
    BNTLabelTraceScalarFamily (Fin g) :=
  ⟨fun α => ∑ q, ω α q⟩

@[simp]
theorem verticalBNTTraceScalarFamily_traceScalar {g : ℕ} {mult : Fin g → ℕ}
    (ω : (α : Fin g) → Fin (mult α) → ℂ) (α : Fin g) :
    (verticalBNTTraceScalarFamily ω).traceScalar α = ∑ q, ω α q :=
  rfl

/-- A chosen vertical canonical decomposition, as data.

The predicate `IsVerticalCF` asserts that such a decomposition exists.  The
comparison of the one-site and two-site decompositions in CPSV16, Appendix C.4,
works with one chosen decomposition, so this structure names its basis of normal
tensors, positive diagonal weights and both coisometric decomposition
identities.

Source: arXiv:1606.00608, Proposition 4.13, lines 943--951 and
lines 1863--1921. -/
structure CPSVVerticalDecomposition (M : MPTensor (α × α) (Fin D)) where
  /-- Number of BNT labels in the chosen vertical decomposition. -/
  labelCount : ℕ
  /-- Bond dimension of each vertical BNT tensor. -/
  bondDim : Fin labelCount → ℕ
  /-- Dimension of the positive diagonal matrix \(\mu_\alpha\). -/
  multiplicity : Fin labelCount → ℕ
  /-- Positive diagonal entries of \(\mu_\alpha\). -/
  weight : (k : Fin labelCount) → Fin (multiplicity k) → ℂ
  /-- The chosen vertical basis of normal tensors \(M_\alpha\). -/
  tensor : (k : Fin labelCount) → MPOTensor D (bondDim k)
  /-- The coisometry from the original physical space onto the retained
  vertical sectors. -/
  verticalCoisometry : Matrix
    (Fin (∑ q : Fin (∑ k : Fin labelCount, multiplicity k),
      verticalCopyDim bondDim multiplicity q)) α ℂ
  /-- Every BNT label occurs with a nonempty multiplicity space.

  Source: arXiv:1606.00608, Proposition 4.13, lines 948--951. -/
  multiplicity_pos : ∀ k, 0 < multiplicity k
  /-- Every diagonal entry of \(\mu_\alpha\) is positive.

  Source: arXiv:1606.00608, Proposition 4.13, lines 948--951. -/
  weight_pos : ∀ k q, (0 : ℂ) < weight k q
  /-- The chosen tensors form a CPSV16 basis of normal tensors of the vertical
  tensor.

  Source: arXiv:1606.00608, Proposition 4.13, lines 948--951. -/
  isBasisOfNormalTensors : MPSTensor.IsBasisOfNormalTensors (verticalTensor M)
    (fun k ↦ ⟨bondDim k, tensor k⟩)
  /-- The vertical change of basis is a coisometry onto the retained sectors.

  Source: arXiv:1606.00608, Proposition 4.13, lines 948--951. -/
  coisometry : verticalCoisometry * verticalCoisometryᴴ = 1
  /-- Conjugating the vertical tensor gives the weighted BNT direct sum.

  Source: arXiv:1606.00608, Proposition 4.13, lines 948--951. -/
  forward : ∀ ab, verticalCoisometry * verticalTensor M ab * verticalCoisometryᴴ =
    verticalAssembledTensor bondDim multiplicity weight tensor ab
  /-- The weighted BNT direct sum reconstructs the vertical tensor, including
  the possible zero-sector complement.

  Source: arXiv:1606.00608, Proposition 4.13, lines 948--951. -/
  reconstruction : ∀ ab, verticalTensor M ab = verticalCoisometryᴴ *
    verticalAssembledTensor bondDim multiplicity weight tensor ab * verticalCoisometry

/-- Bijective relabelling of the physical alphabet transports a vertical canonical
decomposition, reindexing only the columns of the coisometry.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1870. -/
def CPSVVerticalDecomposition.reindexPhysical {α' : Type*} [Fintype α'] [DecidableEq α']
    {M : MPTensor (α × α) (Fin D)} (dec : CPSVVerticalDecomposition M) (e : α' ≃ α) :
    CPSVVerticalDecomposition (reindexPhysical e M) where
  labelCount := dec.labelCount
  bondDim := dec.bondDim
  multiplicity := dec.multiplicity
  weight := dec.weight
  tensor := dec.tensor
  verticalCoisometry := dec.verticalCoisometry.submatrix (Equiv.refl _) e
  multiplicity_pos := dec.multiplicity_pos
  weight_pos := dec.weight_pos
  isBasisOfNormalTensors := dec.isBasisOfNormalTensors.of_sameMPV₂Pos
    (sameMPV₂_verticalTensor_reindexPhysical e M).toSameMPV₂Pos
  coisometry := by
    rw [Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv dec.verticalCoisometry dec.verticalCoisometryᴴ
        (Equiv.refl _) e (Equiv.refl _), dec.coisometry]
    rfl
  forward ab := by
    rw [Matrix.conjTranspose_submatrix, verticalTensor_reindexPhysical,
      Matrix.submatrix_mul_equiv dec.verticalCoisometry (verticalTensor M ab)
        (Equiv.refl _) e e,
      Matrix.submatrix_mul_equiv (dec.verticalCoisometry * verticalTensor M ab)
        dec.verticalCoisometryᴴ (Equiv.refl _) e (Equiv.refl _), dec.forward ab]
    rfl
  reconstruction ab := by
    rw [Matrix.conjTranspose_submatrix, verticalTensor_reindexPhysical,
      show verticalAssembledTensor dec.bondDim dec.multiplicity dec.weight dec.tensor ab =
        (verticalAssembledTensor dec.bondDim dec.multiplicity dec.weight dec.tensor ab).submatrix
          (Equiv.refl _) (Equiv.refl _) from rfl,
      Matrix.submatrix_mul_equiv dec.verticalCoisometryᴴ
        (verticalAssembledTensor dec.bondDim dec.multiplicity dec.weight dec.tensor ab)
        e (Equiv.refl _) (Equiv.refl _),
      Matrix.submatrix_mul_equiv
        (dec.verticalCoisometryᴴ *
          verticalAssembledTensor dec.bondDim dec.multiplicity dec.weight dec.tensor ab)
        dec.verticalCoisometry e (Equiv.refl _) e, ← dec.reconstruction ab]

/-- The algebra clause of Theorem 4.14(ii), attached to a chosen vertical
canonical decomposition of the MPO tensor \(M\).

The underlying `CPSVVerticalDecomposition M` is a witness of the vertical
canonical form
\[
  U\widetilde M U^\dagger
    = \bigoplus_\alpha \mu_\alpha\otimes M_\alpha,
  \qquad
  \widetilde M
    = U^\dagger\left(\bigoplus_\alpha
        \mu_\alpha\otimes M_\alpha\right)U.
\]
The final field requires the BNT algebra clause for the concrete operators
\(O_L(M_\alpha)\) and the concrete scalars
\(m_\alpha=\sum_q\omega_{\alpha,q}=\operatorname{tr}(\mu_\alpha)\).

This structure contains no one-site/two-site BNT comparison and no channel or
fusion hypothesis.  Those are conclusions of the remaining proof of the
implication (ii) to (i), not part of statement (ii).

Source: arXiv:1606.00608, Proposition 4.13, lines 943--951; Theorem 4.14(ii),
lines 972--993; and Appendix C.4, lines 2046--2064 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
structure BNTAlgebraTensorClause (M : MPTensor (α × α) (Fin D))
    extends CPSVVerticalDecomposition M where
  /-- The coefficient family \(c^{(L)}_{\alpha,\beta,\gamma}\). -/
  coeffs : BNTLabelCoefficientFamily (Fin labelCount)
  /-- The positive chi trace-power law, the concrete same-length product law,
  and the length-one idempotent law.

  Source: arXiv:1606.00608, Theorem 4.14(ii), lines 972--985, and Appendix C.4,
  lines 2046--2064. -/
  algebraClause : BNTAlgebraClause coeffs
    (verticalBNTOperatorFamily tensor) (verticalBNTTraceScalarFamily weight)

namespace BNTAlgebraTensorClause

variable {M : MPTensor (α × α) (Fin D)} (H : BNTAlgebraTensorClause M)

/-- The concrete BNT-label operator family carried by the tensor-attached
clause. -/
def operators : BNTLabelOperatorFamily (Fin H.labelCount)
    (fun L => Matrix (Fin L → Fin D) (Fin L → Fin D) ℂ) :=
  verticalBNTOperatorFamily H.tensor

/-- The concrete trace scalars carried by the tensor-attached clause. -/
def traceScalars : BNTLabelTraceScalarFamily (Fin H.labelCount) :=
  verticalBNTTraceScalarFamily H.weight

@[simp]
theorem traceScalars_traceScalar (k : Fin H.labelCount) :
    H.traceScalars.traceScalar k = ∑ q, H.weight k q :=
  rfl

end BNTAlgebraTensorClause

/-- Existence of the BNT algebra clause for a chosen vertical canonical
decomposition of \(M\).

The standing hypotheses that \(M\) is in horizontal canonical form and
generates MPDOs belong to the eventual equivalence theorem; they are not
duplicated in this predicate.

Source: arXiv:1606.00608, Theorem 4.14(ii), lines 972--993, and Appendix C.4,
lines 2046--2064. -/
def HasBNTAlgebraTensorClause (M : MPTensor (α × α) (Fin D)) : Prop :=
  Nonempty (BNTAlgebraTensorClause M)

end MPOTensor
