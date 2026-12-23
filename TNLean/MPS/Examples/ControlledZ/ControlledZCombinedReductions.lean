/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.Reduction.Reduction
import TNLean.MPS.Examples.ControlledZ.ControlledZCombinedSymmetry

/-!
# Explicit fusion reductions for the combined controlled-Z symmetry

The fusion reductions for the combined `ℤ₂ × ℤ₂` symmetry of arXiv:2502.20257, line 3970, are
given by finite rational matrices. Their local compression identities imply the reduction
equations on every word.
-/

noncomputable section

open scoped Matrix Kronecker BigOperators
open MPOTensor MPOTensor.GroupFamily MPSTensor MPTensor

namespace ControlledZGauging

/-- The rational matrices of the combined family, indexed by its two bits. -/
def combinedLabelRational : (p q : Fin 2) → Fin 2 → Fin 2 →
    Matrix (Fin (czBondDim q)) (Fin (czBondDim q)) ℚ
  | p, 0, i, j => Matrix.of fun _ _ ↦ if i = j then (-1) ^ (p.val * j.val) else 0
  | p, 1, i, j => Matrix.of fun l r ↦
      if i = j ∧ r.val = j.val then (-1) ^ (p.val * j.val + l.val * j.val) else 0

/-- The rational coefficient tensor for a group element of the combined symmetry. -/
def combinedRationalTensor (g : Multiplicative (ZMod 2 × ZMod 2)) :=
  combinedLabelRational g.toAdd.1 g.toAdd.2

/-- The rational stacked product of two actual combined tensors. -/
def combinedRationalProduct (g h : Multiplicative (ZMod 2 × ZMod 2)) (i j : Fin 2) :=
  (∑ k, combinedRationalTensor g i k ⊗ₖ combinedRationalTensor h k j).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

/-- Left fusion reductions; two controlled-Z factors reduce onto their identity tensor. -/
def combinedFusionV : (q r : Fin 2) →
    Matrix (Fin (czBondDim (q + r))) (Fin (czBondDim q * czBondDim r)) ℚ
  | 0, 0 => (1 : Matrix (Fin 1) (Fin 1) ℚ)
  | 0, 1 => (1 : Matrix (Fin 2) (Fin 2) ℚ)
  | 1, 0 => (1 : Matrix (Fin 2) (Fin 2) ℚ)
  | 1, 1 => !![1, 0, 0, 0]

/-- Right fusion reductions, in the same row-major bond order. -/
def combinedFusionW : (q r : Fin 2) →
    Matrix (Fin (czBondDim q * czBondDim r)) (Fin (czBondDim (q + r))) ℚ
  | 0, 0 => (1 : Matrix (Fin 1) (Fin 1) ℚ)
  | 0, 1 => (1 : Matrix (Fin 2) (Fin 2) ℚ)
  | 1, 0 => (1 : Matrix (Fin 2) (Fin 2) ℚ)
  | 1, 1 => !![1; 1; 1; 1]

/-- The rational tensor is exactly the previously constructed complex MPO tensor. -/
theorem complexOfRing_combinedRationalTensor (g : Multiplicative (ZMod 2 × ZMod 2))
    (i j : Fin 2) :
    Matrix.complexOfRing (Rat.castHom ℂ) (combinedRationalTensor g i j) =
      combinedFamily.tensor g (i, j) := by
  -- The pinned ZMod 2 is semireducibly Fin 2. This coefficient proof needs backward
  -- elaboration to unfold that identification throughout its dependent matrix indices.
  set_option backward.isDefEq.respectTransparency false in
    ext l r
    change (Rat.castHom ℂ) (combinedLabelRational g.toAdd.1 g.toAdd.2 i j l r) =
      (combinedZCharacter g j : ℂ) * czRepTensor g.toAdd.2 (i, j) l r
    revert g
    refine Multiplicative.forall_zmod_two_prod ?_ ?_ ?_ ?_ <;>
      dsimp only [toAdd_ofAdd] <;> intro l r <;>
      fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases r <;>
      norm_num [combinedLabelRational, combinedZCharacter, czRepTensor,
        czMPUTensor, czSign, idTensor, Matrix.one_apply, ZMod.val, czBondDim]

/-- The rational stacked product maps to the actual product of the complex MPO tensors. -/
theorem complexOfRing_combinedRationalProduct
    (g h : Multiplicative (ZMod 2 × ZMod 2)) (i j : Fin 2) :
    Matrix.complexOfRing (Rat.castHom ℂ) (combinedRationalProduct g h i j) =
      mulTensor (combinedFamily.tensor g) (combinedFamily.tensor h) (i, j) := by
  simp only [combinedRationalProduct, mulTensor_apply, Matrix.complexOfRing_submatrix,
    Matrix.complexOfRing_sum, Matrix.complexOfRing_kronecker, complexOfRing_combinedRationalTensor]
  rfl

private theorem combinedFusion_local : ∀ g h : Multiplicative (ZMod 2 × ZMod 2),
    let V := combinedFusionV g.toAdd.2 h.toAdd.2
    let W := combinedFusionW g.toAdd.2 h.toAdd.2
    let B := fun a : Fin 2 × Fin 2 ↦ combinedRationalProduct g h a.1 a.2
    let A := fun a : Fin 2 × Fin 2 ↦ combinedRationalTensor (g * h) a.1 a.2
    V * W = 1 ∧ (∀ i, V * B i * W = A i) ∧
      ∀ i j, B i * W * V * B j = B i * B j := by
  refine Multiplicative.forall_zmod_two_prod ?_ ?_ ?_ ?_
  all_goals refine Multiplicative.forall_zmod_two_prod ?_ ?_ ?_ ?_ <;> decide +kernel

/-- Explicit fusion reductions for the same combined family used by both invariant states. -/
def combinedFusionData : FusionData combinedFamily where
  V g h := Matrix.complexOfRing (Rat.castHom ℂ) (combinedFusionV g.toAdd.2 h.toAdd.2)
  W g h := Matrix.complexOfRing (Rat.castHom ℂ) (combinedFusionW g.toAdd.2 h.toAdd.2)
  isReduction g h := by
    have hc := combinedFusion_local g h
    have hr := isReduction_complexOfRing_of_local_compression (Rat.castHom ℂ)
      (fun a : Fin 2 × Fin 2 ↦ combinedRationalProduct g h a.1 a.2)
      (fun a : Fin 2 × Fin 2 ↦ combinedRationalTensor (g * h) a.1 a.2)
      _ _ hc.1 hc.2.1 hc.2.2
    simp only [complexOfRing_combinedRationalProduct,
      complexOfRing_combinedRationalTensor] at hr
    convert hr using 1
    rfl

end ControlledZGauging
