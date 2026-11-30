/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Combinatorics.TupleEquiv
import QICLean.Channel.KrausMap.KrausCPTP
import TNLean.MPS.Operator.DensityOperator.PhysicalClosure
import TNLean.MPS.Operator.DensityOperator.ZCL

/-!
# MPDO renormalization fixed point via trace-preserving CP maps (Definition 4.1)

This file states the source-faithful renormalization-fixed-point notion for
matrix product density operators, following
arXiv:1606.00608 (Cirac–Pérez-García–Schuch–Verstraete), Definition 4.1
(paper label RFPMixedTS, line 657, figures MPDO_XM, MPDO_XMM,
MPDO_TandS).

In the paper, a tensor `M` in canonical form generating MPDOs is a renormalization
fixed point when there exist two trace-preserving completely positive maps `T` and
`S` on the physical indices intertwining the one-site and two-site physical
operators obtained by contracting an arbitrary virtual operator into the tensor
ring:

* `S[M₂(X)] = M₁(X)`  (paper label eq:Smap);
* `T[M₁(X)] = M₂(X)`  (paper label eq:Tmap),

for all virtual operators `X`. Here, with the physical legs left open,

* `(M₁ X) i j = tr(M^{ij} X)` is the one-site physical operator (figure
  MPDO_XM), and
* `(M₂ X) (i₁,i₂) (j₁,j₂) = tr(M^{i₁j₁} M^{i₂j₂} X)` is the two-site physical
  operator (figure MPDO_XMM).

Following the convention used for `MPSTensor.IsTransferIdempotent`,
`IsRFPViaTS` is stated on a bare `MPOTensor`; the source's standing hypotheses
(canonical form, generating an MPDO) are carried at theorem level rather than in
the predicate.

## Main definitions

* `IsKrausCPTP`: the rectangular Kraus-form predicate for trace-preserving
  completely positive maps used in Definition 4.1.
* `MPOTensor.IsRFPViaTS`: Definition 4.1, the tp-CP-map renormalization
  fixed point.
* `MPOTensor.physTraceTransfer_sq_of_isRFPViaTS`: Definition 4.1 implies the
  physical-trace idempotence equation.
* `MPOTensor.isPhysicalTraceIdempotent_of_isRFPViaTS`: Definition 4.1 implies
  the literal Definition 4.2 predicate.
* `MPOTensor.isSourceZCL_of_isRFPViaTS`: the resulting broader scale-invariant
  physical-trace corollary when the physical-trace transfer is nonzero.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Definition 4.1
  (line 657)
-/

open scoped Matrix BigOperators

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### MPDO renormalization fixed point (Definition 4.1) -/

/-- `IsRFPViaTS M` is the source's MPDO **renormalization fixed point** of
arXiv:1606.00608 Definition 4.1 (paper label RFPMixedTS, line 657): there exist
two trace-preserving completely positive maps `S` and `T` on the physical indices
intertwining the one-site and two-site physical operators, namely

* `S[M₂(X)] = M₁(X)` for all `X`  (paper label eq:Smap), and
* `T[M₁(X)] = M₂(X)` for all `X`  (paper label eq:Tmap).

This is the source's tp-CP-map renormalization fixed point. It is *distinct* from
`MPSTensor.IsTransferIdempotent`, the doubled-index transfer-map idempotence
condition on the doubled-index completely positive map. Theorem
`physTraceTransfer_sq_of_isRFPViaTS` proves the source zero-correlation-length
identity for the physical-trace transfer. It does not identify this identity
with doubled-index transfer-map idempotence. -/
def IsRFPViaTS (M : MPTensor (α × α) (Fin D)) : Prop :=
  ∃ (S : Matrix (α × α) (α × α) ℂ →ₗ[ℂ] Matrix α α ℂ)
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix (α × α) (α × α) ℂ),
    IsKrausCPTP S ∧ IsKrausCPTP T ∧
    (∀ X, S (physClose2 M X) = physClose1 M X) ∧
    (∀ X, T (physClose1 M X) = physClose2 M X)

/-- Physical relabelling preserves the operational renormalization-fixed-point
property of arXiv:1606.00608, Definition 4.1. -/
theorem IsRFPViaTS.reindexPhysical {α' : Type*} [Fintype α'] [DecidableEq α']
    {M : MPTensor (α × α) (Fin D)} (h : IsRFPViaTS M) (e : α' ≃ α) :
    IsRFPViaTS (MPOTensor.reindexPhysical e M) := by
  obtain ⟨S, T, hS, hT, hSclose, hTclose⟩ := h
  let e₂ : α' × α' ≃ α × α := Equiv.prodCongr e e
  refine ⟨Matrix.equivReindexMap e.symm ∘ₗ S ∘ₗ Matrix.equivReindexMap e₂,
    Matrix.equivReindexMap e₂.symm ∘ₗ T ∘ₗ Matrix.equivReindexMap e, ?_, ?_, ?_, ?_⟩
  · exact isKrausCPTP_comp
      (isKrausCPTP_comp (Matrix.equivReindexMap_isKrausCPTP e₂) hS)
      (Matrix.equivReindexMap_isKrausCPTP e.symm)
  · exact isKrausCPTP_comp
      (isKrausCPTP_comp (Matrix.equivReindexMap_isKrausCPTP e) hT)
      (Matrix.equivReindexMap_isKrausCPTP e₂.symm)
  · intro X
    have h2 : Matrix.equivReindexMap e₂ (physClose2 (MPOTensor.reindexPhysical e M) X) =
        physClose2 M X := by
      ext i j
      simp [e₂, Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv, MPOTensor.reindexPhysical]
    have h1 : Matrix.equivReindexMap e.symm (physClose1 M X) =
        physClose1 (MPOTensor.reindexPhysical e M) X := by
      ext i j
      simp [Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv, MPOTensor.reindexPhysical]
    simp only [LinearMap.comp_apply, h2, hSclose, h1]
  · intro X
    have h1 : Matrix.equivReindexMap e (physClose1 (MPOTensor.reindexPhysical e M) X) =
        physClose1 M X := by
      ext i j
      simp [Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv, MPOTensor.reindexPhysical]
    have h2 : Matrix.equivReindexMap e₂.symm (physClose2 M X) =
        physClose2 (MPOTensor.reindexPhysical e M) X := by
      ext i j
      simp [e₂, Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv, MPOTensor.reindexPhysical]
    simp only [LinearMap.comp_apply, h1, hTclose, h2]

/-- Definition 4.1 implies literal idempotence of the physical-trace transfer.

This is the zero-correlation-length part of arXiv:1606.00608, lines 1333--1340:
trace preservation of the map from one site to
two sites identifies the traces of the one-site and two-site physical closures
for every virtual boundary matrix. For its interaction with the line-246
unit-weight convention on a fixed tensor representative, see
<https://sirui-lu.com/QICLean/paper-gaps/cpsv16_unit_weight_rfp_scale_tension.pdf>. -/
theorem physTraceTransfer_sq_of_isRFPViaTS (M : MPTensor (α × α) (Fin D)) (h : IsRFPViaTS M) :
    physTraceTransfer M * physTraceTransfer M = physTraceTransfer M := by
  obtain ⟨_, T, _, hT, _, hT_close⟩ := h
  apply sub_eq_zero.mp
  apply (Matrix.trace_mul_right_eq_zero_iff _).mp
  intro X
  rw [Matrix.sub_mul, Matrix.trace_sub, ← trace_physClose2_eq M X,
    ← trace_physClose1_eq M X, ← hT_close X, hT.trace_map, sub_self]

/-- Definition 4.1 implies the literal Definition 4.2 physical-trace
idempotence predicate.

This packages the physical-trace-square calculation from arXiv:1606.00608,
Appendix C, lines 1333--1340, as the source definition at lines 735--739. -/
theorem isPhysicalTraceIdempotent_of_isRFPViaTS (M : MPTensor (α × α) (Fin D))
    (h : IsRFPViaTS M) : IsPhysicalTraceIdempotent M :=
  (isPhysicalTraceIdempotent_iff M).2 (physTraceTransfer_sq_of_isRFPViaTS M h)

/-- Given a nonzero physical-trace transfer, Definition 4.1 implies the
project's broader scale-invariant physical-trace relation.

**Scope restriction (scale-invariant corollary):** CPSV16 Definition 4.2 is the
literal identity proved by `physTraceTransfer_sq_of_isRFPViaTS`. This theorem
records the resulting, broader `IsSourceZCL` relation for later uses. See
<https://sirui-lu.com/QICLean/paper-gaps/cpsv16_zcl_canonical_form_normalization.pdf>.

**Scope restriction (nonzero transfer):** The source assumes that the tensor is
in canonical form and generates normalized density operators. The bare
predicate `IsRFPViaTS` does not include these standing hypotheses, so the
nonzero transfer is stated explicitly. This restriction is documented in
<https://sirui-lu.com/QICLean/paper-gaps/cpsv16_zcl_canonical_form_normalization.pdf>.

Source: arXiv:1606.00608, lines 1333--1340. -/
theorem isSourceZCL_of_isRFPViaTS (M : MPTensor (α × α) (Fin D)) (h : IsRFPViaTS M)
    (h0 : physTraceTransfer M ≠ 0) : IsSourceZCL M :=
  (isPhysicalTraceIdempotent_of_isRFPViaTS M h).isSourceZCL h0

@[deprecated _root_.finThreeArrowEquiv (since := "2026-07-13")]
alias finThreeArrowEquiv := _root_.finThreeArrowEquiv

end MPOTensor
