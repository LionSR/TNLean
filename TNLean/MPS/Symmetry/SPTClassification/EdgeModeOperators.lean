/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
import TNLean.MPS.Symmetry.QuasiLocalFlow.ArcEdgeOperators
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# Physical operators for the edge modes of an open chain

The ground states of the parent Hamiltonian of a normal tensor on an open chain are the vectors
`Γ_N(X)`, with coefficients `tr (A^{i₁} ⋯ A^{i_N} X)`. Every linear map `X ↦ Y X` or `X ↦ X Y` on
the boundary matrix is the action of an operator on finitely many sites at one end of the chain.

## References

* arXiv:2011.12127, line 1174: edge modes "can actually be constructed by lifting operators acting
  on the virtual level to the physical level (which is always possible when the MPS is normal)".
-/

public section

open scoped Matrix
open MPTensor Matrix ManyBody

namespace MPSTensor

variable {d D L : ℕ} {A : MPSTensor d D}

/-- An operator on a window replaces the product of the matrices along the window. -/
private theorem exists_placeAlong_chainWindow_mulVec_groundSpaceMap (A : MPSTensor d D)
    (a t : ℕ) (σ : Fin (a + L + t) → Fin d) :
    ∃ τ : Fin L → Fin d, ∃ P Q : Matrix (Fin D) (Fin D) ℂ, (a = 0 → P = 1) ∧ (t = 0 → Q = 1) ∧
      Kraus.evalWord A (List.ofFn σ) = P * Kraus.block A L τ * Q ∧
      ∀ (O : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) (X : Matrix (Fin D) (Fin D) ℂ),
        (placeAlong (X := fun _ : Fin (a + L + t) ↦ Fin d)
          (chainWindow a (Nat.le_add_right (a + L) t)) O *ᵥ groundSpaceMap A _ X) σ =
            trace (P * rotatePhysical O (Kraus.block A L) τ * Q * X) := by
  set w := chainWindow a (Nat.le_add_right (a + L) t)
  set P := (List.ofFn fun i : Fin a ↦ A (σ (Fin.castAdd t (Fin.castAdd L i)))).prod with hP
  set Q := (List.ofFn fun i : Fin t ↦ A (σ (Fin.natAdd (a + L) i))).prod with hQ
  have key : ∀ ρ : Fin (a + L + t) → Fin d, (∀ v, (∀ k, w k ≠ v) → ρ v = σ v) →
      Kraus.evalWord A (List.ofFn ρ) = P * Kraus.block A L (fun k ↦ ρ (w k)) * Q := by
    intro ρ hρ
    rw [evalWord_ofFn_eq_prod, List.ofFn_add, List.ofFn_add, List.prod_append, List.prod_append,
      Kraus.block_apply, evalWord_ofFn_eq_prod]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) ?_ <;>
    · refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
      refine congrArg _ (hρ _ fun k hk ↦ ?_)
      have := congrArg Fin.val hk
      simp [w] at this
      omega
  refine ⟨fun k ↦ σ (w k), P, Q, ?_, ?_, key σ fun _ _ ↦ rfl, fun O X ↦ ?_⟩
  · rintro rfl; simp [hP]
  · rintro rfl; simp [hQ]
  rw [placeAlong_mulVec_apply_of w O _ σ
    (fun τ ↦ Function.extend w τ σ) (fun τ k ↦ w.injective.extend_apply τ σ k)
    (fun τ v hv ↦ Function.extend_apply' τ σ v fun ⟨k, hk⟩ ↦ hv k hk)]
  simp only [rotatePhysical_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, groundSpaceMap_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [key _ fun v hv ↦ Function.extend_apply' τ σ v fun ⟨k, hk⟩ ↦ hv k hk]
  simp only [w.injective.extend_apply]

/-- **Edge operators at the left end.** If the products of `L` matrices of `A` span the matrix
algebra, then for every `Y` there is an operator `O` on `L` sites such that, on every open chain of
at least `L` sites, `O` on the first `L` sites maps `Γ_N(X)` to `Γ_N(X Y)`.
Source: arXiv:2011.12127, line 1174. -/
theorem exists_leftEdgeOperator (hA : Kraus.IsNBlkInjective A L)
    (Y : Matrix (Fin D) (Fin D) ℂ) :
    ∃ O : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ, ∀ {N : ℕ} (hN : 0 + L ≤ N)
      (X : Matrix (Fin D) (Fin D) ℂ),
      placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow 0 hN) O *ᵥ groundSpaceMap A N X =
        groundSpaceMap A N (X * Y) := by
  obtain ⟨O, hO⟩ := exists_isLeftEdgeOp ((Kraus.isNBlkInjective_iff_isInjective_block A L).1 hA) Y
  refine ⟨O, fun hN X ↦ funext fun σ ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨τ, P, Q, hP, -, hσ, h⟩ := exists_placeAlong_chainWindow_mulVec_groundSpaceMap A 0 t σ
  rw [h, hO, groundSpaceMap_apply, hσ, hP rfl, Matrix.one_mul, Matrix.one_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ Y]
  simp only [Matrix.mul_assoc]

/-- **Edge operators at the right end.** If the products of `L` matrices of `A` span the matrix
algebra, then for every `Y` there is an operator `O` on `L` sites such that, on every open chain of
at least `L` sites, `O` on the last `L` sites maps `Γ_N(X)` to `Γ_N(Y X)`.
Source: arXiv:2011.12127, line 1174. -/
theorem exists_rightEdgeOperator (hA : Kraus.IsNBlkInjective A L)
    (Y : Matrix (Fin D) (Fin D) ℂ) :
    ∃ O : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ, ∀ (a : ℕ) (X : Matrix (Fin D) (Fin D) ℂ),
      placeAlong (X := fun _ : Fin (a + L) ↦ Fin d) (chainWindow a le_rfl) O *ᵥ
          groundSpaceMap A (a + L) X =
        groundSpaceMap A (a + L) (Y * X) := by
  obtain ⟨O, hO⟩ := exists_isRightEdgeOp ((Kraus.isNBlkInjective_iff_isInjective_block A L).1 hA) Y
  refine ⟨O, fun a X ↦ funext fun σ ↦ ?_⟩
  obtain ⟨τ, P, Q, -, hQ, hσ, h⟩ := exists_placeAlong_chainWindow_mulVec_groundSpaceMap A a 0 σ
  refine (h O X).trans ?_
  rw [groundSpaceMap_apply, show Kraus.evalWord A (List.ofFn σ) = _ from hσ, hO, hQ rfl]
  simp only [Matrix.mul_assoc, Matrix.one_mul]

end MPSTensor
