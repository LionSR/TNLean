/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.NormalBlocks.TPGauge
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.Transfer.Scaling

/-!
# The translation-invariant canonical form with normalized weights

Theorem Th:TIcanonical of Pérez-García, Verstraete, Wolf, and Cirac for an arbitrary tensor, on
rings of positive length. The proof of the source normalizes the spectral radius without loss of
generality (lines 765--766). Here this means dividing all weights by the largest one, so the block
tensor has the coefficients of a positive multiple of the original tensor. The convention is
recorded in `docs/paper-gaps/pgvwc07_ti_canonical_form_scope.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

/-- **Translation-invariant canonical form.** After division by a positive number, every tensor has
on all rings of positive length the coefficients of a direct sum of unital blocks with positive
weights at most one. Each block has a diagonal positive definite dual fixed point and only scalar
fixed points, and the total bond dimension does not increase.

If there is a block, some weight is one. The family of blocks is empty when all coefficients at
positive lengths vanish.

Pérez-García, Verstraete, Wolf, and Cirac, Theorem Th:TIcanonical, lines 742--763, with the
normalization of lines 765--766. -/
theorem exists_pgvwc07_normalized_exact_form_after_rescaling_allow_empty
    (A : MPSTensor d D) :
    ∃ (scale : ℝ) (r : ℕ) (dim : Fin r → ℕ)
      (ν : Fin r → ℂ)
      (blocks : (k : Fin r) → MPSTensor d (dim k)),
      0 < scale ∧
      (∀ k,
        ∃ Λ : Matrix (Fin (dim k)) (Fin (dim k)) ℂ,
          Λ.PosDef ∧
          Λ.IsDiag ∧
          (∑ i : Fin d, blocks k i * (blocks k i)ᴴ = 1) ∧
          Kraus.mapLM (ι := Fin d) (n := Fin (dim k)) (fun i => (blocks k i)ᴴ) Λ = Λ) ∧
      (∀ k,
        ∀ X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ,
          Kraus.mapLM (ι := Fin d) (n := Fin (dim k)) (blocks k) X = X →
            ∃ c : ℂ, X = c • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) ∧
      (∀ k, ∃ a : ℝ, 0 < a ∧ ν k = (a : ℂ)) ∧
      (∀ k, ‖ν k‖ ≤ 1) ∧
      (0 < r → ∃ k, ‖ν k‖ = 1) ∧
      (∀ k, 0 < dim k) ∧
      SameMPV₂Pos
        (fun i => (((scale : ℂ)⁻¹) • A i))
        (toTensorFromBlocks (α := Fin d) (μ := ν) blocks) ∧
      ∑ k : Fin r, dim k ≤ D := by
  obtain ⟨r, dim, μ, blocks, hdual, hscalar, hμ, hdim, hSame, hbond⟩ :=
    exists_pgvwc07_unital_dualDiag_from_arbitrary A
  obtain rfl | hr := r.eq_zero_or_pos
  · refine ⟨1, 0, dim, μ, blocks, one_pos, hdual, hscalar, hμ, fun k ↦ k.elim0,
      fun h ↦ absurd h (lt_irrefl 0), hdim, ?_, hbond⟩
    simpa using hSame
  obtain ⟨m, hm, hle, hone, -⟩ := exists_weight_normalization hr μ fun k ↦ by
    obtain ⟨a, ha, h⟩ := hμ k
    exact h ▸ Complex.ofReal_ne_zero.mpr ha.ne'
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  refine ⟨m, r, dim, fun k ↦ μ k / m, blocks, hm, hdual, hscalar, fun k ↦ ?_, hle, fun _ ↦ hone,
    hdim, fun N hN σ ↦ ?_, hbond⟩
  · obtain ⟨a, ha, h⟩ := hμ k
    exact ⟨a / m, div_pos ha hm, by simp [h]⟩
  · have hμm : μ = fun k ↦ (m : ℂ) * (μ k / m) := funext fun k ↦ (mul_div_cancel₀ _ hm0).symm
    rw [mpv_smul, hSame N hN σ, hμm, mpv_toTensorFromBlocks_weight_mul_left, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ hm0, one_pow, one_mul]
    simp only [mul_div_cancel_left₀ _ hm0]

end MPSTensor
