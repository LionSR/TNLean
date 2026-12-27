/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.MultiBlock.JordanBoundary
public import TNLean.MPS.FundamentalTheorem.OperatorProduct.LetterSpectrum
public import Mathlib.RingTheory.Bialgebra.Hom
import TNLean.MPS.Operator.PairAlphabet

/-!
# No finite-dimensional stacking quotient for the Jordan extension

For the tensor with letters `δᵢⱼ [[1,1],[0,1]]` on any nonempty physical alphabet,
the periodic operator is twice the identity. One boundary reads the length times
the identity. The latter already precludes a finite-dimensional linear quotient
retaining the coproduct on positive words, hence also a finite-dimensional quotient
of the letter bialgebra through which the bond representation factors.

The obstruction concerns the given reducible tensor. The split tensor gives
another realization of the same periodic operators.

## References

* For one physical letter compare the independence of grouplike elements in
  Duchamp, Grinberg and Minh, arXiv:2009.10970, Corollary 3.4.
* For the matrix-letter argument see `docs/new-results/open-boundaries-and-stacking.md`.
-/

@[expose] public section

open scoped TensorProduct
open MPTensor MPOTensor

namespace MPSTensor.JordanBoundary

/-- The periodic operators are the same as for two split copies of the identity. -/
theorem mpo_tensor_idTensor (d L : ℕ) :
    mpo (tensor (idTensor d)) L = (2 : ℂ) • (1 : Matrix (Fin L → Fin d) _ ℂ) := by
  rw [← mpo_idTensor d L]
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, mpo_apply_eq_trace_kraus_evalWord,
    trace_evalWord_tensor]

/-- The lower-left boundary reads the length on every diagonal and vanishes off it. -/
theorem boundary_tensor_idTensor {d L : ℕ} (σ τ : Fin L → Fin d) :
    Matrix.trace (boundary 1 * (tensor (idTensor d)).wordEval (pairWord σ τ)) =
      if σ = τ then (L : ℂ) else 0 := by
  rw [pairWord, wordEval_ofWord, boundary_trace_tensor, List.length_ofFn,
    ← mpo_apply_eq_trace_kraus_evalWord, mpo_idTensor, Matrix.one_apply]
  simp

/-- Even one fixed open coefficient on positive words cannot be retained by a
finite-dimensional linear quotient carrying the coproduct on those words. -/
theorem not_finite_boundary_quotient (d : ℕ) [NeZero d]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (q : WordAlgebra (Fin d × Fin d) →ₗ[ℂ] V) (δ : V →ₗ[ℂ] V ⊗[ℂ] V)
    (hδ : ∀ (n : ℕ) (σ τ : Fin (n + 1) → Fin d), δ (q (pairWord σ τ)) =
      TensorProduct.map q q (letterComul (pairWord σ τ))) :
    ¬ ∃ f : V →ₗ[ℂ] ℂ, ∀ (n : ℕ) (σ τ : Fin (n + 1) → Fin d),
      f (q (pairWord σ τ)) =
        Matrix.trace (boundary 1 * (tensor (idTensor d)).wordEval (pairWord σ τ)) := by
  rintro ⟨f, hf⟩
  have hfin := finite_range_scalar_of_letterComul q δ f hδ (fun n ↦ ((n + 1 : ℕ) : ℂ))
    (fun n σ τ ↦ (hf n σ τ).trans (boundary_tensor_idTensor σ τ))
  exact Set.infinite_range_of_injective
    (fun i j h ↦ Nat.succ.inj (Nat.cast_injective (R := ℂ) h)) hfin

/-- **Jordan obstruction for the letter bialgebra.** There is no bialgebra morphism
to a finite-dimensional bialgebra through which the bond representation factors.
Surjectivity of the proposed quotient is unnecessary. -/
theorem not_exists_bialgebra_factor (d : ℕ) [NeZero d]
    (B : Type*) [Ring B] [Bialgebra ℂ B] [FiniteDimensional ℂ B] :
    letI := letterBialgebra (α := Fin d)
    ¬ ∃ (q : WordAlgebra (Fin d × Fin d) →ₐc[ℂ] B)
        (ρ : B →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      ρ.comp q.toAlgHom = (tensor (idTensor d)).wordEval := by
  let _ := letterBialgebra (α := Fin d)
  rintro ⟨q, ρ, hρ⟩
  apply not_finite_boundary_quotient d q.toAlgHom.toLinearMap Coalgebra.comul
    (fun _ σ τ ↦ DFunLike.congr_fun q.map_comp_comulAlgHom.symm (pairWord σ τ))
  refine ⟨Matrix.traceLinearMap (Fin 2) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (boundary 1) ∘ₗ
    ρ.toLinearMap, fun n σ τ ↦ ?_⟩
  rw [← hρ]
  rfl

end MPSTensor.JordanBoundary
