/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import TNLean.MPS.FundamentalTheorem.OperatorProduct.MultiBlockFusion
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor

/-!
# Matrix product operators and the bialgebra of their letters

Let `F` be the free algebra on symbols `x_{ij}`, one for every pair of physical indices. A matrix
product operator tensor `M` of bond dimension `D` is the same thing as a representation of `F` on
`ℂ^D`, `x_{ij} ↦ M^{ij}`. Stacking operators uses one more structure, the comultiplication and
counit of the coordinate ring of matrices,
`Δ x_{ij} = ∑_m x_{im} ⊗ x_{mj}` and `ε x_{ij} = δ_{ij}`, which make `F` a bialgebra. Then

* the stacked tensor `M · N` is the tensor product representation, `(ρ_M ⊗ ρ_N) ∘ Δ`;
* the coefficients of the periodic operators are the character `χ_M = tr ∘ ρ_M`, and the product
  of periodic operators is the convolution `χ_{M · N} = (χ_M ⊗ χ_N) ∘ Δ`;
* the counit is the tensor of bond dimension one that generates the identity.

For a finite family of admissible, pairwise gauge inequivalent tensors, suppose products of
periodic operators expand in that family at all positive lengths with the same coefficients.
Then these coefficients are nonnegative integers
(`MPOTensor.exists_isMPOFusionAlgebra_of_mpo_mul_mpo_eq_sum`). For the comultiplication to descend
to a quotient of the letters one must also check that the word relations hold on stacked
tensors. The Jordan extension in `Examples.MultiBlock.JordanStack` has the periodic operators
of two copies of the identity but admits no finite-dimensional quotient retaining all its
open coefficients and the comultiplication. For the pre-bialgebra framework see Molnár,
Ruiz de Alarcón, Garre-Rubio, Schuch, Cirac and Pérez-García, arXiv:2204.05940, §4.

## Main results

* `MPOTensor.letterBialgebra`: the bialgebra structure on `F`.
* `MPOTensor.wordEval_mulTensor`: stacking is the tensor product of representations.
* `MPOTensor.trace_wordEval_mulTensor`: products of periodic operators are convolutions.
-/

@[expose] public section

open MPTensor MPSTensor WordAlgebra

open scoped Matrix TensorProduct Kronecker

namespace MPOTensor

variable {α : Type*} [Fintype α]

/-- The comultiplication `Δ x_{ij} = ∑_m x_{im} ⊗ x_{mj}` on the free algebra on pairs. -/
noncomputable def letterComul :
    WordAlgebra (α × α) →ₐ[ℂ] WordAlgebra (α × α) ⊗[ℂ] WordAlgebra (α × α) :=
  MonoidAlgebra.lift ℂ _ _ <| FreeMonoid.lift fun p =>
    ∑ m, ofWord [(p.1, m)] ⊗ₜ ofWord [(m, p.2)]

/-- The counit `ε x_{ij} = δ_{ij}` on the free algebra on pairs. -/
noncomputable def letterCounit [DecidableEq α] : WordAlgebra (α × α) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ _ _ <| FreeMonoid.lift fun p => if p.1 = p.2 then 1 else 0

theorem letterComul_ofWord_singleton (i j : α) :
    letterComul (ofWord [(i, j)]) =
      ∑ m, (ofWord [(i, m)] : WordAlgebra (α × α)) ⊗ₜ[ℂ] ofWord [(m, j)] := by
  rw [letterComul, ofWord, MonoidAlgebra.lift_of]
  simp

omit [Fintype α] in
theorem letterCounit_ofWord_singleton [DecidableEq α] (i j : α) :
    letterCounit (ofWord [(i, j)] : WordAlgebra (α × α)) = if i = j then 1 else 0 := by
  rw [letterCounit, ofWord, MonoidAlgebra.lift_of]
  simp

omit [Fintype α] in
/-- Algebra maps out of the free algebra are determined by the letters. -/
theorem algHom_ext_letter {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : WordAlgebra (α × α) →ₐ[ℂ] A}
    (h : ∀ i j, f (ofWord [(i, j)]) = g (ofWord [(i, j)])) : f = g :=
  (MonoidAlgebra.lift ℂ A (FreeMonoid (α × α))).symm.injective <|
    FreeMonoid.hom_eq fun p => h p.1 p.2

/-- **The bialgebra of the letters of matrix product operators**: the free algebra on `x_{ij}` with
`Δ x_{ij} = ∑_m x_{im} ⊗ x_{mj}` and `ε x_{ij} = δ_{ij}`. It is not declared as an instance, because
the free algebra also carries the comultiplication `w ↦ w ⊗ w`, which corresponds to the entrywise
product of states. -/
noncomputable abbrev letterBialgebra [DecidableEq α] : Bialgebra ℂ (WordAlgebra (α × α)) :=
  Bialgebra.ofAlgHom letterComul letterCounit
    (algHom_ext_letter fun i j => by
      simpa [letterComul_ofWord_singleton, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
        using Finset.sum_comm)
    (algHom_ext_letter fun i j => by
      simp [letterComul_ofWord_singleton, letterCounit_ofWord_singleton, TensorProduct.ite_tmul])
    (algHom_ext_letter fun i j => by
      simp [letterComul_ofWord_singleton, letterCounit_ofWord_singleton, TensorProduct.tmul_ite])

variable {D₁ D₂ : ℕ}

omit [Fintype α] in
private theorem wordEval_ofWord_singleton {D : ℕ} (M : MPTensor (α × α) (Fin D)) (p : α × α) :
    M.wordEval (ofWord [p]) = M p := by
  simp [wordEval_ofWord]

/-- **Stacking is the tensor product of representations.** The representation of the stacked tensor
`M · N` is the comultiplication followed by the Kronecker product of those of `M` and `N`. -/
theorem wordEval_mulTensor (M : MPTensor (α × α) (Fin D₁)) (N : MPTensor (α × α) (Fin D₂)) :
    (mulTensor M N).wordEval =
      ((Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv).toAlgHom.comp
        ((Algebra.TensorProduct.rid ℂ ℂ ℂ).toAlgHom.mapMatrix.comp
          (Matrix.kroneckerTMulAlgEquiv (Fin D₁) (Fin D₂) ℂ ℂ ℂ ℂ).toAlgHom)).comp
        ((Algebra.TensorProduct.map M.wordEval N.wordEval).comp letterComul) := by
  refine algHom_ext_letter fun i j => ?_
  ext a b
  simp [wordEval_ofWord_singleton, letterComul_ofWord_singleton, Matrix.sum_apply, mul_comm]

/-- **Products of periodic operators are convolutions of characters**: the trace of an element `x`
of the free algebra on the stacked tensor `M · N` is `(tr ∘ ρ_M ⊗ tr ∘ ρ_N) (Δ x)`. -/
theorem trace_wordEval_mulTensor (M : MPTensor (α × α) (Fin D₁)) (N : MPTensor (α × α) (Fin D₂))
    (x : WordAlgebra (α × α)) :
    ((mulTensor M N).wordEval x).trace =
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Matrix.traceLinearMap (Fin D₁) ℂ ℂ ∘ₗ M.wordEval.toLinearMap)
        (Matrix.traceLinearMap (Fin D₂) ℂ ℂ ∘ₗ N.wordEval.toLinearMap) (letterComul x)) := by
  rw [wordEval_mulTensor]
  simp only [AlgHom.comp_apply]
  induction letterComul x with
  | add y z hy hz => simp only [map_add, Matrix.trace_add, hy, hz]
  | tmul y z =>
    simp only [Matrix.trace, Matrix.diag, LinearMap.mul'_apply, TensorProduct.map_tmul,
      LinearMap.comp_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp [Matrix.trace, Fintype.sum_mul_sum, ← Fintype.sum_prod_type', mul_comm]

end MPOTensor
