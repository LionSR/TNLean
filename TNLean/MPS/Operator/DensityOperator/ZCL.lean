/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Defs
public import Mathlib.Analysis.Complex.Order
import QICLean.Algebra.Word.OrderedProduct
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Trace

/-!
# Zero correlation length for MPO tensors

Definitions of zero-correlation-length conditions for mixed-state tensor
networks, following arXiv:1606.00608, lines 736–741.

## Main definitions

* `MPOTensor.physTraceTransfer`: the physical-trace transfer
  `∑ i, M i i` obtained by closing the ket and bra physical legs of one tensor.
* `MPOTensor.IsPhysicalTraceIdempotent`: literal Definition 4.2 physical-trace
  idempotence.
* `MPOTensor.IsSourceZCL`: the scale-invariant nonzero physical-trace relation.
* `MPOTensor.IsSourceZCL.bondDim_ne_zero`: this relation forces a nonzero bond
  space.
* `MPOTensor.isSourceZCL_of_physTraceTransfer_sq`: literal idempotence of the
  physical-trace transfer gives the up-to-scalar relation.
* `MPOTensor.trace_mpo_eq_trace_physTraceTransfer_pow`: `tr H^{(N)} = tr (𝒯_M ^ N)`.
* `MPOTensor.trace_mpo_ne_zero_of_isSourceZCL`, `MPOTensor.trace_mpo_pos_of_isMPDO_isSourceZCL`:
  under this relation the operators at positive lengths have nonzero trace, and positive trace if
  the tensor generates density operators.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Section 4.3
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The **physical-trace transfer** `𝒯_M = ∑_i M^{ii}` of an MPO tensor: the
single bond matrix obtained by closing the ket and bra physical legs of one
tensor. This is the transfer object of the source zero-correlation-length
condition (arXiv:1606.00608, Definition 4.2, lines 735–739), as identified in
<https://sirui-lu.com/QICLean/paper-gaps/cpsv16_zcl_canonical_form_normalization.pdf>.
It is distinct
from the doubled-index completely positive map `transferMap`, which sums
`∑_{i,j} M^{ij} X (M^{ij})ᴴ` over both physical legs; the physical-trace transfer
instead contracts the two legs of a single tensor. -/
noncomputable def physTraceTransfer (M : MPTensor (α × α) (Fin D)) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ i : α, M (i, i)

/-- **Literal physical-trace idempotence.** An MPO tensor satisfies the
zero-correlation-length diagram of arXiv:1606.00608, Definition 4.2,
lines 735--739, when its physical-trace transfer is idempotent. This predicate
records the fixed-tensor equation from the source and is distinct from both the
scale-invariant relation `IsSourceZCL` and doubled-index transfer idempotence
`MPSTensor.IsTransferIdempotent`. -/
def IsPhysicalTraceIdempotent (M : MPTensor (α × α) (Fin D)) : Prop :=
  IsIdempotentElem (physTraceTransfer M)

/-- Literal physical-trace idempotence is the matrix equation
`𝒯_M * 𝒯_M = 𝒯_M` from arXiv:1606.00608, Definition 4.2, lines 735--739. -/
theorem isPhysicalTraceIdempotent_iff (M : MPTensor (α × α) (Fin D)) :
    IsPhysicalTraceIdempotent M ↔
      physTraceTransfer M * physTraceTransfer M = physTraceTransfer M :=
  isIdempotentElem_iff

/-- **Scale-invariant nonzero physical-trace relation.** An MPO tensor satisfies
this relation when its physical-trace transfer `𝒯_M = ∑_i M^{ii}` is nonzero and
idempotent up to a positive scalar:
`𝒯_M * 𝒯_M = λ • 𝒯_M` for some `λ > 0`. The condition is invariant under
positive real rescaling `M ↦ c M`, and literal idempotence
`𝒯_M * 𝒯_M = 𝒯_M` is the `λ = 1` physical-trace-normalized representative. The
nonzero clause excludes the degenerate zero transfer, which satisfies the
relation vacuously for every `λ`.

**Scope restriction (up-to-scalar interpretation):** The paper's diagram in
arXiv:1606.00608, Definition 4.2, lines 735--739, is the literal `λ = 1`
identity for a fixed tensor. This development's predicate is a broader,
scale-invariant repair at the level of the generated state family; it must not
be substituted unchanged into fixed-tensor implications such as Theorem 4.9.
Documented in <https://sirui-lu.com/QICLean/paper-gaps/cpsv16_zcl_canonical_form_normalization.pdf>.

The relation uses the paper's physical-trace transfer object `𝒯_M`, unlike
`MPSTensor.IsTransferIdempotent`, which records idempotence of the doubled-index map
`transferMap`. -/
def IsSourceZCL (M : MPTensor (α × α) (Fin D)) : Prop :=
  physTraceTransfer M ≠ 0 ∧
    ∃ lam : ℝ, 0 < lam ∧
      physTraceTransfer M * physTraceTransfer M = (lam : ℂ) • physTraceTransfer M

/-- A tensor satisfying the nonzero physical-trace relation has nonzero bond
dimension.

The required nonzero physical-trace transfer cannot be represented on an empty
bond space.

Scope: the up-to-scalar interpretation documented in
<https://sirui-lu.com/QICLean/paper-gaps/cpsv16_zcl_canonical_form_normalization.pdf>. -/
theorem IsSourceZCL.bondDim_ne_zero {M : MPTensor (α × α) (Fin D)} (h : IsSourceZCL M) :
    D ≠ 0 := by
  intro hD
  subst D
  exact h.1 (Subsingleton.elim _ _)

/-- Literal Definition 4.2 physical-trace idempotence, together with a nonzero
physical-trace transfer, implies the broader scale-invariant relation. The
nonzero hypothesis is not part of the literal source diagram and only excludes
the zero transfer from `IsSourceZCL`. -/
theorem IsPhysicalTraceIdempotent.isSourceZCL {M : MPTensor (α × α) (Fin D)}
    (h : IsPhysicalTraceIdempotent M) (h0 : physTraceTransfer M ≠ 0) :
    IsSourceZCL M :=
  ⟨h0, 1, one_pos, by
    rw [(isPhysicalTraceIdempotent_iff M).mp h, Complex.ofReal_one, one_smul]⟩

/-- The equation form of literal physical-trace idempotence gives the
scale-invariant relation, provided the transfer is nonzero. -/
theorem isSourceZCL_of_physTraceTransfer_sq
    (M : MPTensor (α × α) (Fin D)) (h0 : physTraceTransfer M ≠ 0)
    (hidem : physTraceTransfer M * physTraceTransfer M = physTraceTransfer M) :
    IsSourceZCL M :=
  (isPhysicalTraceIdempotent_iff M).2 hidem |>.isSourceZCL h0

/-- **The normalized transfer is idempotent under the up-to-scalar relation.**
If the physical-trace transfer satisfies
$\mathcal{T}_M^2 = \lambda\,\mathcal{T}_M$ with $\lambda > 0$, then
$\lambda^{-1}\mathcal{T}_M$ is idempotent. Hence the eigenvalues of
$\mathcal{T}_M$ lie in $\{0,\lambda\}$, and $\lambda$ is its leading
eigenvalue. -/
theorem IsSourceZCL.normalized_idempotent {M : MPTensor (α × α) (Fin D)} (h : IsSourceZCL M) :
    ∃ lam : ℝ, 0 < lam ∧ IsIdempotentElem ((lam : ℂ)⁻¹ • physTraceTransfer M) := by
  obtain ⟨_, lam, hlam, hidem⟩ := h
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hlam
  refine ⟨lam, hlam, ?_⟩
  change ((lam : ℂ)⁻¹ • physTraceTransfer M) * ((lam : ℂ)⁻¹ • physTraceTransfer M)
    = (lam : ℂ)⁻¹ • physTraceTransfer M
  rw [smul_mul_smul_comm, hidem, smul_smul, mul_assoc, inv_mul_cancel₀ hlamC, mul_one]

/-! ### Traces of the generated operators -/

/-- **Summing the diagonal word evaluations closes the vertical loops.** The
sum $\sum_\sigma M^{\sigma_0\sigma_0}\cdots M^{\sigma_{N-1}\sigma_{N-1}}$ over
all length-$N$ configurations $\sigma$ is the $N$-th
power of the single-site vertical loop.  This is the contraction pattern of
the closed diagrams in the proof of Proposition 4.13 of arXiv:1606.00608,
lines 1895--1902: each site contributes one loop, and the loops multiply
along the horizontal bond. -/
theorem sum_evalWord_diag_eq_physTraceTransfer_pow (M : MPTensor (α × α) (Fin D)) (N : ℕ) :
    ∑ σ : Fin N → α, evalWord M (List.ofFn σ) (List.ofFn σ) =
      physTraceTransfer M ^ N := by
  rw [physTraceTransfer, ← List.prod_replicate,
    ← List.ofFn_const, List.prod_ofFn_sum]
  exact Finset.sum_congr rfl fun σ _ => evalWord_ofFn M σ σ

/-- **The trace of the density operator is a chain of vertical loops:**
$\tr H^{(N)} = \tr(E^N)$ with `E` the single-site vertical loop.  This is the
fully closed diagram of the proof of Proposition 4.13 of arXiv:1606.00608,
lines 1895--1902, with no site marked. -/
theorem trace_mpo_eq_trace_physTraceTransfer_pow (M : MPTensor (α × α) (Fin D)) (N : ℕ) :
    Matrix.trace (mpo M N) = Matrix.trace (physTraceTransfer M ^ N) := by
  rw [← sum_evalWord_diag_eq_physTraceTransfer_pow M N, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag, mpo_apply, mpoMatrixEntry]

/-- Source zero correlation length forces the trace of every nonempty-chain
density operator to be nonzero.  Indeed, after dividing the physical-trace
transfer by its positive eigenvalue, one obtains a nonzero idempotent.  Its
trace is nonzero, and all its positive powers are equal to itself.

This supplies the strict normalization needed in the sector entropy identity;
it does not use the empty-chain convention.

Source: arXiv:1606.00608, Definition 4.2, lines 735--739, and Appendix C.2,
lines 1760--1780. -/
theorem trace_mpo_ne_zero_of_isSourceZCL (M : MPTensor (α × α) (Fin D))
    (hZCL : IsSourceZCL M) {N : ℕ} (hN : 0 < N) :
    Matrix.trace (mpo M N) ≠ 0 := by
  obtain ⟨lam, hlam, hidem⟩ := hZCL.normalized_idempotent
  let E := ((lam : ℂ)⁻¹) • physTraceTransfer M
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hlam
  have hEne : E ≠ 0 := by
    dsimp only [E]
    exact smul_ne_zero (inv_ne_zero hlamC) hZCL.1
  have hEtrace : Matrix.trace E ≠ 0 := by
    intro htrace
    have hLinIdem : IsIdempotentElem (Matrix.toLinAlgEquiv' E) :=
      hidem.map
        (Matrix.toLinAlgEquiv' : Matrix (Fin D) (Fin D) ℂ ≃ₐ[ℂ]
          Module.End ℂ (Fin D → ℂ)).toMonoidHom
    have hLinZero : E.toLin' = 0 :=
      LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hLinIdem
        (by simpa using htrace)
    exact hEne (Matrix.toLin'.injective (hLinZero.trans (map_zero _).symm))
  have hscale : physTraceTransfer M = (lam : ℂ) • E := by
    dsimp only [E]
    rw [smul_smul, mul_inv_cancel₀ hlamC, one_smul]
  rw [trace_mpo_eq_trace_physTraceTransfer_pow,
    hscale, smul_pow, hidem.pow_eq hN.ne', Matrix.trace_smul, smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero N hlamC) hEtrace

/-- An MPDO tensor with source zero correlation length has strictly positive
normalization on every nonempty chain.

Source: arXiv:1606.00608, Appendix C.2, lines 1760--1780.  This is the strict
form of the displayed inequality \(p_j\geq0\)
needed to divide each sector by its trace. -/
theorem trace_mpo_pos_of_isMPDO_isSourceZCL (M : MPTensor (α × α) (Fin D))
    (hM : IsMPDO M) (hZCL : IsSourceZCL M) {N : ℕ} (hN : 0 < N) :
    0 < Matrix.trace (mpo M N) :=
  lt_of_le_of_ne (hM N hN).trace_nonneg (trace_mpo_ne_zero_of_isSourceZCL M hZCL hN).symm

end MPOTensor
