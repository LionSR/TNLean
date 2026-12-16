/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPDO.RFP.AlgebraStructure

/-!
# BNT-label coefficient statements and algebra clause for MPDO structures

This file records the BNT-label coefficient side and algebra clause of
arXiv:1606.00608, Theorem IV.13(ii).  It separates the paper's fixed BNT-label
coefficients from chosen blocked-basis coefficients attached to the support
algebras.

The declarations here state the coefficient, same-length product, trace-scalar,
idempotent, positive chi, and `BNTAlgebraClause` primitives.  Attaching the
algebra clause to a vertical canonical decomposition of an MPDO tensor is
recorded in `TNLean/MPS/MPDO/Coefficients/BNTAlgebraTensorClause.lean`.

The source comparison for these coefficient objects is recorded in
`docs/paper-gaps/cpgsv17_blocked_chi_uniformity.tex`, Section "BNT-label
coefficient objects".

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Theorem IV.13(ii) and Appendix C.3--C.4
-/

open scoped BigOperators ComplexOrder

namespace MPOTensor

/-- The BNT-label structure coefficients \(c_{\alpha,\beta,\gamma}^{(L)}\)
appearing in the same-length operator algebra of
arXiv:1606.00608, Theorem IV.13(ii).

Here `Λ` is the type of BNT labels.  The coefficient `coeff L α β γ` is the
scalar multiplying the length-`L` BNT operator with label `γ` in the product of
the length-`L` operators with labels `α` and `β`.

This structure only stores the coefficient system.  Its role is to keep the
BNT-label indices from the paper distinct from chosen blocked-basis indices.
The same-length product formula is recorded separately by
`BNTLabelOperatorFamily.HasSameLengthProductForm`:
\[
  O_L(M_\alpha)O_L(M_\beta)
    = \sum_\gamma c^{(L)}_{\alpha,\beta,\gamma}O_L(M_\gamma).
\]
Source: arXiv:1606.00608, Theorem IV.13(ii), eq:algebra, lines 972--985, and
Appendix C.4, lines 1925--1942 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
structure BNTLabelCoefficientFamily (Λ : Type*) where
  /-- The coefficient \(c_{\alpha,\beta,\gamma}^{(L)}\).

  Source: arXiv:1606.00608, Theorem IV.13(ii), eq:algebra, lines 972--985 of
  `Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
  coeff : ℕ → Λ → Λ → Λ → ℂ

namespace BNTLabelCoefficientFamily

variable {Λ : Type*} (c : BNTLabelCoefficientFamily Λ)

/-- The BNT-label coefficient family canonically determined by a diagonal
\(\chi_{\alpha,\beta,\gamma}\)-family.

This is the source-side specialization used after Appendix C.4 constructs the
positive diagonal matrices:
\[
  c^{(L)}_{\alpha,\beta,\gamma}
    = \operatorname{tr}(\chi_{\alpha,\beta,\gamma}^{L}).
\]
Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, and
Appendix C.4, lines 2015--2037 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
noncomputable def ofChi (χ : DiagonalChiFamily Λ) : BNTLabelCoefficientFamily Λ where
  coeff L α β γ := χ.tracePowerCoeff α β γ L

/-- Coefficients of the canonical BNT-label coefficient family associated to
a \(\chi\)-family.

Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, and
Appendix C.4, lines 2015--2037 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
theorem ofChi_coeff (χ : DiagonalChiFamily Λ) (L : ℕ) (α β γ : Λ) :
    (ofChi χ).coeff L α β γ = χ.tracePowerCoeff α β γ L :=
  rfl

/-- Coefficients of the canonical BNT-label coefficient family are traces of
powers of the corresponding diagonal \(\chi\)-matrices.

The source theorem uses this expression for positive chain lengths in the
same-length product formula; the canonical coefficient family is indexed by
all natural lengths, and this equality follows from the definition and the
diagonal trace identity.
Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, and
Appendix C.4, lines 2015--2037 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
theorem ofChi_coeff_eq_trace_matrix_pow
    (χ : DiagonalChiFamily Λ) (L : ℕ) (α β γ : Λ) :
    (ofChi χ).coeff L α β γ = (χ.matrix α β γ ^ L).trace := by
  rw [ofChi_coeff, χ.trace_matrix_pow]

/-- Positive-length trace-power compatibility for BNT-label coefficients.

This is the faithful quantifier shape of arXiv:1606.00608, Theorem IV.13(ii):
for every positive chain length `L`, the coefficient
`c^{(L)}_{\alpha,\beta,\gamma}` is the trace of the `L`-th power of the same
diagonal matrix `χ_{\alpha,\beta,\gamma}`.  The matrix family is independent of
`L`; only the exponent changes.  Unlike the unrestricted function-level
predicate `HasChiTracePowerForm`, this predicate has exactly the positive-length
quantifier used for Theorem IV.13(ii).

Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, and
Appendix C.4, lines 2015--2037 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
def HasPositiveLengthChiTracePowerForm (χ : DiagonalChiFamily Λ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ α β γ : Λ,
    c.coeff L α β γ = χ.tracePowerCoeff α β γ L

/-- Trace reformulation of positive-length BNT-label trace-power form.

Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, and
Appendix C.4, lines 2015--2037 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
lemma HasPositiveLengthChiTracePowerForm.eq_trace_matrix_pow
    {χ : DiagonalChiFamily Λ} (h : c.HasPositiveLengthChiTracePowerForm χ)
    (L : ℕ) (hL : 0 < L) (α β γ : Λ) :
    c.coeff L α β γ = (χ.matrix α β γ ^ L).trace := by
  rw [h L hL α β γ, χ.trace_matrix_pow]

/-- The coefficient family canonically associated to a \(\chi\)-family has the
positive-length trace-power form with respect to that same \(\chi\)-family.

Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, and
Appendix C.4, lines 2015--2037 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
lemma ofChi_hasPositiveLengthChiTracePowerForm (χ : DiagonalChiFamily Λ) :
    (ofChi χ).HasPositiveLengthChiTracePowerForm χ :=
  fun _ _ _ _ _ => rfl

end BNTLabelCoefficientFamily

/-- BNT-label operators \(O_L(M_\alpha)\) at each positive chain length.

Here `Λ` is the fixed BNT-label type, and `O L` is the ambient algebra of
length-`L` operators.  This structure records only the family
\(\alpha \mapsto O_L(M_\alpha)\) for each length; the product law is the
separate predicate `BNTLabelOperatorFamily.HasSameLengthProductForm`.
Source: arXiv:1606.00608, Theorem IV.13(ii), eq:algebra, lines 972--985 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
structure BNTLabelOperatorFamily (Λ : Type*) (O : ℕ → Type*) where
  /-- The length-`L` operator \(O_L(M_\alpha)\).

  Source: arXiv:1606.00608, Theorem IV.13(ii), eq:algebra, lines 972--985 of
  `Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
  operator : ∀ L : ℕ, Λ → O L

namespace BNTLabelOperatorFamily

variable {Λ : Type*} {O : ℕ → Type*} (op : BNTLabelOperatorFamily Λ O)

/-- Same-length BNT product formula from Theorem IV.13(ii).

For every positive length `L`, the product of the two length-`L` BNT operators
with labels `α` and `β` expands again in the length-`L` BNT operators, with
coefficients \(c^{(L)}_{\alpha,\beta,\gamma}\):
\[
  O_L(M_\alpha)O_L(M_\beta)
    = \sum_\gamma c^{(L)}_{\alpha,\beta,\gamma}O_L(M_\gamma).
\]
The predicate is abstract in the ambient length-`L` algebra.  Later comparison
theorems must relate this same-length algebra to the chosen blocked support
algebras.
Source: arXiv:1606.00608, Theorem IV.13(ii), eq:algebra, lines 972--985 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
def HasSameLengthProductForm [Fintype Λ]
    [∀ L : ℕ, AddCommMonoid (O L)] [∀ L : ℕ, Module ℂ (O L)]
    [∀ L : ℕ, Mul (O L)]
    (c : BNTLabelCoefficientFamily Λ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ α β : Λ,
    op.operator L α * op.operator L β =
      ∑ γ : Λ, c.coeff L α β γ • op.operator L γ

/-- Restatement of the same-length BNT product formula as an equality. -/
theorem HasSameLengthProductForm.eq_sum [Fintype Λ]
    [∀ L : ℕ, AddCommMonoid (O L)] [∀ L : ℕ, Module ℂ (O L)]
    [∀ L : ℕ, Mul (O L)]
    {c : BNTLabelCoefficientFamily Λ}
    (h : op.HasSameLengthProductForm c)
    (L : ℕ) (hL : 0 < L) (α β : Λ) :
    op.operator L α * op.operator L β =
      ∑ γ : Λ, c.coeff L α β γ • op.operator L γ :=
  h L hL α β

end BNTLabelOperatorFamily

/-- The trace scalars \(m_\alpha=\operatorname{tr}(\mu_\alpha)\) appearing in
the idempotent condition of Theorem IV.13(ii).

Here `Λ` is the fixed BNT-label type, and `traceScalar α` is the scalar
\(m_\alpha\) attached to the positive diagonal matrix \(\mu_\alpha\) in the
source proof.  The coefficient identity itself is the predicate
`BNTLabelTraceScalarFamily.HasIdempotentCoefficientForm`.
Source: arXiv:1606.00608, Theorem IV.13(ii), lines 981--985 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
structure BNTLabelTraceScalarFamily (Λ : Type*) where
  /-- The scalar \(m_\alpha=\operatorname{tr}(\mu_\alpha)\).

  Source: arXiv:1606.00608, Theorem IV.13(ii), lines 981--985 of
  `Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
  traceScalar : Λ → ℂ

namespace BNTLabelTraceScalarFamily

variable {Λ : Type*} (m : BNTLabelTraceScalarFamily Λ)

/-- Idempotent coefficient condition from Theorem IV.13(ii).

The length-one BNT coefficients reconstruct each trace scalar as
\[
  m_\gamma =
    \sum_{\alpha,\beta} c^{(1)}_{\alpha,\beta,\gamma} m_\alpha m_\beta.
\]
This predicate records only that scalar identity; constructing the scalars from
an MPDO tensor and comparing the coefficients with the blocked support-algebra
coefficients are separate obligations.
Source: arXiv:1606.00608, Theorem IV.13(ii), lines 981--985 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
def HasIdempotentCoefficientForm [Fintype Λ]
    (c : BNTLabelCoefficientFamily Λ) : Prop :=
  ∀ γ : Λ, m.traceScalar γ =
    ∑ α : Λ, ∑ β : Λ,
      c.coeff 1 α β γ * (m.traceScalar α * m.traceScalar β)

/-- Restatement of the BNT idempotent coefficient condition as an equality. -/
theorem HasIdempotentCoefficientForm.eq_sum [Fintype Λ]
    {c : BNTLabelCoefficientFamily Λ}
    (h : m.HasIdempotentCoefficientForm c) (γ : Λ) :
    m.traceScalar γ =
      ∑ α : Λ, ∑ β : Λ,
        c.coeff 1 α β γ * (m.traceScalar α * m.traceScalar β) :=
  h γ

end BNTLabelTraceScalarFamily

/-- A positive BNT-label chi witness for Theorem IV.13(ii).

The witness consists of the paper's positive diagonal matrices
\(\chi_{\alpha,\beta,\gamma}\), indexed by fixed BNT labels and independent of
the chain length, together with the positive-length trace-power identity for
the BNT-label coefficient system.

This structure records the coefficient statement alone; attaching it to a
vertical canonical decomposition of an MPDO tensor is handled by
`BNTAlgebraTensorClause`.
Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, and Appendix C.4,
lines 1925--1942 of `Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
structure PositiveBNTLabelChiTracePowerForm
    {Λ : Type*} (c : BNTLabelCoefficientFamily Λ) where
  /-- The length-independent BNT-label chi family.

  Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, and
  Appendix C.4, lines 1925--1942 of
  `Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
  chi : DiagonalChiFamily Λ
  /-- Positivity of every diagonal entry.

  Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985 of
  `Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
  posEntries : chi.PosEntries
  /-- Positive-length trace-power form for the BNT-label coefficients.

  Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985 of
  `Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
  tracePower : c.HasPositiveLengthChiTracePowerForm chi

namespace PositiveBNTLabelChiTracePowerForm

variable {Λ : Type*} {c : BNTLabelCoefficientFamily Λ}

/-- Build a positive BNT-label trace-power witness from a positive
\(\chi\)-family by taking the coefficient family to be
\(\operatorname{tr}(\chi_{\alpha,\beta,\gamma}^{L})\).

This records the coefficient part of the Appendix C.4 construction: once the
positive diagonal matrices \(\chi_{\alpha,\beta,\gamma}\) have been produced,
the corresponding coefficient system is their trace-power family.
Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, and
Appendix C.4, lines 2015--2037 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
def ofChi (χ : DiagonalChiFamily Λ) (hχ : χ.PosEntries) :
    PositiveBNTLabelChiTracePowerForm (BNTLabelCoefficientFamily.ofChi χ) where
  chi := χ
  posEntries := hχ
  tracePower := BNTLabelCoefficientFamily.ofChi_hasPositiveLengthChiTracePowerForm χ

/-- A positive BNT-label chi witness gives the trace formula at every positive
length. -/
lemma eq_trace_pow (h : PositiveBNTLabelChiTracePowerForm c)
    (L : ℕ) (hL : 0 < L) (α β γ : Λ) :
    c.coeff L α β γ = (h.chi.matrix α β γ ^ L).trace :=
  BNTLabelCoefficientFamily.HasPositiveLengthChiTracePowerForm.eq_trace_matrix_pow
    (c := c) h.tracePower L hL α β γ

end PositiveBNTLabelChiTracePowerForm

namespace BNTLabelOperatorFamily

variable {Λ : Type*} {O : ℕ → Type*} {c : BNTLabelCoefficientFamily Λ}
  {op : BNTLabelOperatorFamily Λ O}

/-- The same-length BNT product formula, after substituting the trace-power
formula supplied by a positive BNT-label chi witness.

This is the coefficient-level combination of the product identity in
arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, with the trace-power
formula for \(c^{(L)}_{\alpha,\beta,\gamma}\). -/
theorem HasSameLengthProductForm.eq_sum_chi_trace_pow [Fintype Λ]
    [∀ L : ℕ, AddCommMonoid (O L)] [∀ L : ℕ, Module ℂ (O L)]
    [∀ L : ℕ, Mul (O L)]
    (hop : op.HasSameLengthProductForm c)
    (hχ : PositiveBNTLabelChiTracePowerForm c)
    (L : ℕ) (hL : 0 < L) (α β : Λ) :
    op.operator L α * op.operator L β =
      ∑ γ : Λ, (hχ.chi.matrix α β γ ^ L).trace • op.operator L γ := by
  simpa only [hχ.eq_trace_pow L hL] using
    BNTLabelOperatorFamily.HasSameLengthProductForm.eq_sum (op := op) hop L hL α β

/-- The same-length BNT product formula for the canonical coefficient family
associated to a \(\chi\)-family, written directly with trace-power
coefficients.

This is the coefficient-level form of arXiv:1606.00608,
Theorem IV.13(ii), eq:algebra, lines 972--985, after choosing the canonical
coefficient family described in Appendix C.4, lines 2015--2037 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
theorem HasSameLengthProductForm.eq_sum_ofChi_trace_pow [Fintype Λ]
    [∀ L : ℕ, AddCommMonoid (O L)] [∀ L : ℕ, Module ℂ (O L)]
    [∀ L : ℕ, Mul (O L)]
    {χ : DiagonalChiFamily Λ}
    (hop : op.HasSameLengthProductForm (BNTLabelCoefficientFamily.ofChi χ))
    (L : ℕ) (hL : 0 < L) (α β : Λ) :
    op.operator L α * op.operator L β =
      ∑ γ : Λ, (χ.matrix α β γ ^ L).trace • op.operator L γ := by
  simpa only [BNTLabelCoefficientFamily.ofChi_coeff_eq_trace_matrix_pow] using
    BNTLabelOperatorFamily.HasSameLengthProductForm.eq_sum (op := op) hop L hL α β

end BNTLabelOperatorFamily

namespace BNTLabelTraceScalarFamily

variable {Λ : Type*} {c : BNTLabelCoefficientFamily Λ}
  {m : BNTLabelTraceScalarFamily Λ}

/-- The BNT idempotent scalar identity, after substituting the length-one
trace formula supplied by a positive BNT-label chi witness.

This is the coefficient-level combination of the idempotent condition in
arXiv:1606.00608, Theorem IV.13(ii), lines 981--985, with the trace-power
formula for \(c^{(1)}_{\alpha,\beta,\gamma}\). -/
theorem HasIdempotentCoefficientForm.eq_sum_chi_trace [Fintype Λ]
    (hm : m.HasIdempotentCoefficientForm c)
    (hχ : PositiveBNTLabelChiTracePowerForm c) (γ : Λ) :
    m.traceScalar γ =
      ∑ α : Λ, ∑ β : Λ,
        (hχ.chi.matrix α β γ).trace * (m.traceScalar α * m.traceScalar β) := by
  simpa only [hχ.eq_trace_pow 1 Nat.zero_lt_one, pow_one] using
    BNTLabelTraceScalarFamily.HasIdempotentCoefficientForm.eq_sum (m := m) hm γ

/-- The BNT idempotent scalar identity for the canonical coefficient family
associated to a \(\chi\)-family, written directly with length-one traces.

This is the coefficient-level form of arXiv:1606.00608,
Theorem IV.13(ii), idempotent equation, lines 981--985, after choosing the
canonical coefficient family described in Appendix C.4, lines 2015--2037 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
theorem HasIdempotentCoefficientForm.eq_sum_ofChi_trace [Fintype Λ]
    {χ : DiagonalChiFamily Λ}
    (hm : m.HasIdempotentCoefficientForm (BNTLabelCoefficientFamily.ofChi χ))
    (γ : Λ) :
    m.traceScalar γ =
      ∑ α : Λ, ∑ β : Λ,
        (χ.matrix α β γ).trace * (m.traceScalar α * m.traceScalar β) := by
  simpa only [BNTLabelCoefficientFamily.ofChi_coeff_eq_trace_matrix_pow, pow_one] using
    BNTLabelTraceScalarFamily.HasIdempotentCoefficientForm.eq_sum (m := m) hm γ

end BNTLabelTraceScalarFamily

/-- The algebra clause of arXiv:1606.00608, Theorem IV.13(ii), before comparison
with a chosen blocked basis.

The coefficient family remains an independent object.  The positive chi
witness identifies it with traces of powers of one length-independent family
of positive diagonal matrices at every positive chain length.  The remaining
conditions are the same-length product law and the length-one idempotent
scalar law.

Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985, and Appendix C.4,
lines 1929--1942 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
structure BNTAlgebraClause {Λ : Type*} [Fintype Λ] {O : ℕ → Type*}
    [∀ L : ℕ, AddCommMonoid (O L)] [∀ L : ℕ, Module ℂ (O L)]
    [∀ L : ℕ, Mul (O L)]
    (coeffs : BNTLabelCoefficientFamily Λ)
    (operators : BNTLabelOperatorFamily Λ O)
    (traceScalars : BNTLabelTraceScalarFamily Λ) where
  /-- The positive length-independent BNT-label chi witness.

  Source: arXiv:1606.00608, Theorem IV.13(ii), lines 972--985. -/
  positiveChi : PositiveBNTLabelChiTracePowerForm coeffs
  /-- The operators satisfy the same-length product law.

  Source: arXiv:1606.00608, Theorem IV.13(ii), lines 976--980. -/
  sameLengthProduct : operators.HasSameLengthProductForm coeffs
  /-- The trace scalars satisfy the length-one idempotent law.

  Source: arXiv:1606.00608, Theorem IV.13(ii), lines 981--985. -/
  idempotent : traceScalars.HasIdempotentCoefficientForm coeffs

namespace BNTAlgebraClause

variable {Λ : Type*} [Fintype Λ] {O : ℕ → Type*}
  [∀ L : ℕ, AddCommMonoid (O L)] [∀ L : ℕ, Module ℂ (O L)]
  [∀ L : ℕ, Mul (O L)]
  {c : BNTLabelCoefficientFamily Λ} {operators : BNTLabelOperatorFamily Λ O}
  {m : BNTLabelTraceScalarFamily Λ}
  (H : BNTAlgebraClause c operators m)

/-- The idempotent law of a BNT algebra clause may be transferred to the
canonical coefficient family determined by its chi matrices.

Source: arXiv:1606.00608, Theorem IV.13(ii), lines 1933--1942. -/
theorem idempotent_coefficient_form_ofChi :
    m.HasIdempotentCoefficientForm
      (BNTLabelCoefficientFamily.ofChi H.positiveChi.chi) := by
  intro γ
  simpa only [BNTLabelCoefficientFamily.ofChi_coeff,
    ← H.positiveChi.tracePower 1 Nat.zero_lt_one] using H.idempotent γ

end BNTAlgebraClause

end MPOTensor
