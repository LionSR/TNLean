/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.VerticalForm.VerticalCF
import TNLean.MPS.MPDO.Coefficients.BNTCoefficients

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

* `BNTAlgebraTensorClause`: a vertical canonical decomposition together with the
  algebra conditions of Theorem 4.14(ii).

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
