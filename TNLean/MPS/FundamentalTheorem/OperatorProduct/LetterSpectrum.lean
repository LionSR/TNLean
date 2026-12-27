/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorProduct.LetterBialgebra
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Scalar boundary values of a finite-dimensional quotient

A quotient retaining the coproduct on positive words can give only finitely many different
scalar multiples of the identity at a fixed linear boundary. Indeed, each nonzero multiple is
an eigenvalue of a single endomorphism of the quotient. No counit or multiplication on the
quotient is needed for this obstruction.

## References

* Molnár et al., arXiv:2204.05940, Definition 4.1, for the pre-bialgebra setting.
  The scalar test here only uses the coproduct identity on positive words.
-/

@[expose] public section

open scoped TensorProduct
open WordAlgebra

namespace MPOTensor

variable {α : Type*}

/-- Basis element of the letter algebra with prescribed output and input configurations. -/
noncomputable def pairWord {L : ℕ} (σ τ : Fin L → α) : WordAlgebra (α × α) :=
  ofWord (List.ofFn fun k ↦ (σ k, τ k))

private theorem pairWord_succ {L : ℕ} (σ τ : Fin (L + 1) → α) :
    pairWord σ τ = ofWord [(σ 0, τ 0)] * pairWord (fun k : Fin L ↦ σ k.succ)
      (fun k ↦ τ k.succ) := by
  rw [pairWord, List.ofFn_succ, ofWord_cons]
  rfl

variable [Fintype α]

/-- The coproduct of a word sums over one intermediate configuration of the same length. -/
theorem letterComul_pairWord {L : ℕ} (σ τ : Fin L → α) :
    letterComul (pairWord σ τ) =
      ∑ ω : Fin L → α, pairWord σ ω ⊗ₜ[ℂ] pairWord ω τ := by
  induction L with
  | zero => simp [pairWord, Algebra.TensorProduct.one_def]
  | succ L ih =>
    rw [pairWord_succ, map_mul, letterComul_ofWord_singleton, ih,
      ← (Fin.consEquiv fun _ : Fin (L + 1) ↦ α).sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, pairWord_succ, pairWord_succ]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A scalar identity seen by a fixed boundary at every positive length has finite range
whenever the positive words and their stacked evaluations factor through a finite space.
The hypothesis on the coproduct is needed only on positive words. -/
theorem finite_range_scalar_of_letterComul [Nonempty α] [DecidableEq α]
    (q : WordAlgebra (α × α) →ₗ[ℂ] V) (δ : V →ₗ[ℂ] V ⊗[ℂ] V) (f : V →ₗ[ℂ] ℂ)
    (hδ : ∀ (n : ℕ) (σ τ : Fin (n + 1) → α), δ (q (pairWord σ τ)) =
      TensorProduct.map q q (letterComul (pairWord σ τ)))
    (c : ℕ → ℂ) (h : ∀ (n : ℕ) (σ τ : Fin (n + 1) → α),
      f (q (pairWord σ τ)) = if σ = τ then c n else 0) :
    (Set.range c).Finite := by
  let T : Module.End ℂ V :=
    (TensorProduct.lid ℂ V).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id ∘ₗ δ
  apply (T.finite_hasEigenvalue.insert 0).subset
  rintro _ ⟨n, rfl⟩
  by_cases hc : c n = 0
  · exact Or.inl hc
  apply Set.mem_insert_of_mem
  let σ : Fin (n + 1) → α := fun _ ↦ Classical.arbitrary α
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := q (pairWord σ σ))
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · simp [T, hδ, letterComul_pairWord, TensorProduct.map_tmul, h,
      ite_smul, Finset.sum_ite_eq]
  · intro hz
    have := h n σ σ
    simp [hz] at this
    exact hc this.symm

end MPOTensor
