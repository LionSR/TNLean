/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Overlap
public import TNLean.MPS.Operator.Defs
public import Mathlib.Analysis.Matrix.Normed
import TNLean.MPS.Operator.PairAlphabet
import QICLean.Algebra.Matrix.MatrixAux

/-!
# The pair-alphabet overlap identity for an MPO tensor

An MPO tensor `K : MPOTensor d D` is a tensor on the pair alphabet `Fin d × Fin d` of ket and
bra indices.  This file proves the project derivation identifying the self-overlap of its
matrix product vectors at chain length `N` with the Hilbert--Schmidt trace of the MPO:

```
MPTensor.mpvOverlap K K N = Matrix.trace (mpo K N * (mpo K N)ᴴ)
```

Both sides are sums over physical configurations: the left side runs over pair-alphabet
words `Fin N → Fin d × Fin d`, while the right side expands to the Frobenius
inner product `∑_{σ,τ} mpo K N σ τ * star (mpo K N σ τ)` over pairs `(σ, τ)`
of ket/bra configurations.  The proof is a finite reindexing along the currying
equivalence, using the entry formula `MPOTensor.mpv_pair`.

**Naming.**  The codebase has no separate purity predicate, so the results are
stated in trace form and in the Frobenius-norm vocabulary of
`QICLean.Algebra.Matrix.MatrixAux`.  Following the convention of the eta-local
structure paper-gap note
(<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>), the
unnormalized quantity `Matrix.trace (mpo K N * (mpo K N)ᴴ)` is called the
*raw squared Hilbert--Schmidt norm* of the MPO family; it is not a
normalized-state purity, which would require the trace normalization that has
not been established here.

## Main declarations

* `MPOTensor.pairCfgEquiv`: reindexing equivalence between pairs of ket/bra
  configurations and doubled-index configurations.
* `MPOTensor.mpvOverlap_self`: the pair-alphabet overlap identity.
* `MPOTensor.mpvOverlap_self_eq_trace_sq`: under the MPDO
  positivity hypothesis, Hermiticity identifies the overlap with
  `Matrix.trace (mpo K N * mpo K N)`.
* `MPOTensor.mpvOverlap_self_re_eq_frobenius_norm_sq`: the real
  part of the overlap is the squared Frobenius norm of the MPO.

## Source fidelity

These identities are auxiliary steps for the Lemma C.5 route of
the eta-local structure paper-gap note
(<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>)
(arXiv:1606.00608, Appendix C.2, Lemma `SALZCL`, lines
1473--1499; Case-I assumptions at lines 1374--1381; cyclic direct-sum form at
lines 1580--1593).  They are not statements from CPSV16, and no Lemma C.5
conclusion is claimed here.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Frobenius

namespace MPOTensor

variable {α : Type*} {d D : ℕ}

/-- Reindexing equivalence between pairs of ket/bra configurations of a chain
of length `N` and doubled-index configurations: the pair `(σ, τ)` corresponds
to the doubled-index word `n ↦ finProdFinEquiv (σ n, τ n)`.

This is the currying equivalence between functions into a product and pairs of
functions, composed with the pointwise product encoding `finProdFinEquiv`. -/
def pairCfgEquiv (d N : ℕ) :
    ((Fin N → Fin d) × (Fin N → Fin d)) ≃ (Fin N → Fin (d * d)) :=
  (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ Fin d) (fun _ ↦ Fin d)).symm.trans
    (Equiv.piCongrRight fun _ ↦ (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)))

@[simp] lemma pairCfgEquiv_apply {N : ℕ} (σ τ : Fin N → Fin d) :
    pairCfgEquiv d N (σ, τ) = fun n ↦ finProdFinEquiv (σ n, τ n) := rfl

/-- **Pair-alphabet overlap identity.**  The self-overlap of the matrix product vectors of
an MPO tensor on the pair alphabet at chain length `N` equals the Hilbert--Schmidt
trace of the MPO:
```
MPTensor.mpvOverlap K K N = Matrix.trace (mpo K N * (mpo K N)ᴴ).
```

The proof is a finite reindexing: the left side sums over pair-alphabet words
`Fin N → α × α`, the right side expands to the Frobenius inner product
`∑_{σ,τ} mpo K N σ τ * star (mpo K N σ τ)` over pairs of ket/bra
configurations, and `MPOTensor.mpv_pair` identifies the summands along the currying
equivalence.

This is a project derivation preparing the Lemma C.5 route of the eta-local
structure paper-gap note
(<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>)
(arXiv:1606.00608, Appendix C.2, Lemma `SALZCL`, lines 1473--1499); it is not
a claim from CPSV16.  Before trace normalization is established, the right
side is the raw squared Hilbert--Schmidt norm of the MPO family, not a
normalized-state purity. -/
theorem mpvOverlap_self [Fintype α] (K : MPTensor (α × α) (Fin D)) (N : ℕ) :
    MPTensor.mpvOverlap K K N = Matrix.trace (mpo K N * (mpo K N)ᴴ) := by
  have htrace : Matrix.trace (mpo K N * (mpo K N)ᴴ)
      = ∑ σ : Fin N → α, ∑ τ : Fin N → α,
          mpo K N σ τ * star (mpo K N σ τ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [htrace]
  symm
  calc ∑ σ : Fin N → α, ∑ τ : Fin N → α,
          mpo K N σ τ * star (mpo K N σ τ)
      = ∑ p : (Fin N → α) × (Fin N → α),
          MPTensor.mpv K (fun n ↦ (p.1 n, p.2 n)) *
            star (MPTensor.mpv K (fun n ↦ (p.1 n, p.2 n))) := by
        rw [Fintype.sum_prod_type]
        simp only [mpv_pair]
    _ = ∑ ρ : Fin N → α × α,
          MPTensor.mpv K ρ * star (MPTensor.mpv K ρ) :=
        Fintype.sum_equiv
          (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ α) (fun _ ↦ α)).symm
          _ _ fun _ ↦ rfl
    _ = MPTensor.mpvOverlap K K N := rfl

/-- **Hermitian corollary.**  For an MPDO, positivity on every nonempty chain
makes the density operator Hermitian, so the raw squared Hilbert--Schmidt norm
identifies with the trace of the square:
```
MPTensor.mpvOverlap K K N = Matrix.trace (mpo K N * mpo K N).
```

This is a project derivation preparing the Lemma C.5 route of the eta-local
structure paper-gap note
(<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>)
(arXiv:1606.00608, Appendix C.2, Lemma `SALZCL`, lines 1473--1499); it is not
a claim from CPSV16. -/
theorem mpvOverlap_self_eq_trace_sq [Fintype α]
    (K : MPTensor (α × α) (Fin D)) (hK : IsMPDO K)
    {N : ℕ} (hN : 0 < N) :
    MPTensor.mpvOverlap K K N = Matrix.trace (mpo K N * mpo K N) := by
  rw [mpvOverlap_self K N, (hK N hN).isHermitian.eq]

/-- **Frobenius-norm form.**  The real part of the pair-alphabet self-overlap
is the squared Frobenius norm of the MPO, that is, its raw squared
Hilbert--Schmidt norm in the vocabulary of `QICLean.Algebra.Matrix.MatrixAux`.

This is a project derivation preparing the Lemma C.5 route of the eta-local
structure paper-gap note
(<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>); it
is not a claim from CPSV16. -/
theorem mpvOverlap_self_re_eq_frobenius_norm_sq [Fintype α]
    (K : MPTensor (α × α) (Fin D)) (N : ℕ) :
    (MPTensor.mpvOverlap K K N).re = ‖mpo K N‖ ^ 2 := by
  rw [mpvOverlap_self K N, Matrix.trace_mul_comm]
  exact Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq (mpo K N)

end MPOTensor
