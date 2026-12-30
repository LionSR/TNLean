/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.Kraus.Transfer
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Algebra.Matrix.MatrixReindex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Independent layers of matrix product states

Stacking one tensor at each of finitely many layers amounts to taking Kronecker
products of the matrices, with one physical label for each layer. Both the ring
coefficients and the action of the transfer map on product matrices factor.

The physical and virtual spaces use finite integer labels, as in the definition
of refinement in arXiv:1708.00029, Section 4.1.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix MPTensor

namespace MPSTensor

variable {ι : Type*} [Fintype ι] {d D : ℕ}

/-- Number the configurations of the layers. -/
noncomputable def layerEquiv (ι : Type*) [Fintype ι] (d : ℕ) :
    (ι → Fin d) ≃ Fin (d ^ Fintype.card ι) := by
  classical
  exact Fintype.equivFinOfCardEq (by simp)

/-- A product of matrices in the virtual basis of the stacked tensor. -/
noncomputable def layerMatrix (X : ι → Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin (D ^ Fintype.card ι)) (Fin (D ^ Fintype.card ι)) ℂ :=
  reindex (layerEquiv ι D) (layerEquiv ι D) (piKronecker X)

/-- The tensor of finitely many independent layers with equal local dimensions. -/
noncomputable def layerProduct (A : ι → MPSTensor d D) :
    MPSTensor (d ^ Fintype.card ι) (D ^ Fintype.card ι) :=
  fun a ↦ layerMatrix fun i ↦ A i ((layerEquiv ι d).symm a i)

theorem layerMatrix_apply (X : ι → Matrix (Fin D) (Fin D) ℂ)
    (x y : Fin (D ^ Fintype.card ι)) :
    layerMatrix X x y =
      ∏ i, X i ((layerEquiv ι D).symm x i) ((layerEquiv ι D).symm y i) :=
  rfl

@[simp] theorem layerMatrix_one :
    layerMatrix (fun _ : ι ↦ (1 : Matrix (Fin D) (Fin D) ℂ)) = 1 := by
  classical
  rw [layerMatrix, piKronecker_one, reindex_apply, submatrix_one_equiv]

theorem layerMatrix_mul (X Y : ι → Matrix (Fin D) (Fin D) ℂ) :
    layerMatrix X * layerMatrix Y = layerMatrix fun i ↦ X i * Y i := by
  classical
  simp only [layerMatrix, reindex_apply, submatrix_mul_equiv, piKronecker_mul]

theorem isUnit_layerMatrix {X : ι → Matrix (Fin D) (Fin D) ℂ} (h : ∀ i, IsUnit (X i)) :
    IsUnit (layerMatrix X) := by
  choose Y hY using fun i ↦ isUnit_iff_exists_inv.mp (h i)
  exact isUnit_iff_exists_inv.mpr ⟨layerMatrix Y, by
    rw [layerMatrix_mul, funext hY, layerMatrix_one]⟩

theorem layerMatrix_diagonal (v : ι → Fin D → ℂ) :
    layerMatrix (fun i ↦ diagonal (v i)) =
      diagonal (fun x ↦ ∏ i, v i ((layerEquiv ι D).symm x i)) := by
  classical
  simp [layerMatrix, piKronecker_diagonal, reindex_apply, submatrix_diagonal_equiv,
    Function.comp_def]

theorem layerMatrix_smul (c : ι → ℂ) (X : ι → Matrix (Fin D) (Fin D) ℂ) :
    layerMatrix (fun i ↦ c i • X i) = (∏ i, c i) • layerMatrix X := by
  rw [layerMatrix, piKronecker_pi_smul]
  rfl

private theorem conjTranspose_layerMatrix (X : ι → Matrix (Fin D) (Fin D) ℂ) :
    (layerMatrix X)ᴴ = layerMatrix fun i ↦ (X i)ᴴ := by
  simp only [layerMatrix, reindex_apply, conjTranspose_submatrix, conjTranspose_piKronecker]

private theorem sum_layerMatrix [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (X : ∀ i, α i → Matrix (Fin D) (Fin D) ℂ) :
    ∑ f : ∀ i, α i, layerMatrix (fun i ↦ X i (f i)) =
      layerMatrix fun i ↦ ∑ j, X i j := by
  simp only [layerMatrix, reindex_apply, ← submatrix_sum, sum_piKronecker]

/-- Products of local spanning sets span all virtual matrices of the stack. -/
theorem eq_top_of_layerMatrix_mem (S : ι → Set (Matrix (Fin D) (Fin D) ℂ))
    (hS : ∀ i, Submodule.span ℂ (S i) = ⊤)
    (W : Submodule ℂ (Matrix (Fin (D ^ Fintype.card ι)) (Fin (D ^ Fintype.card ι)) ℂ))
    (hW : ∀ X, (∀ i, X i ∈ S i) → layerMatrix X ∈ W) : W = ⊤ := by
  classical
  let e := reindexLinearEquiv ℂ ℂ (layerEquiv ι D) (layerEquiv ι D)
  have htop : ⊤ ≤ W.comap e.toLinearMap := by
    rw [← span_range_piKronecker (ν := ι) (ι := fun _ ↦ Fin D) (κ := fun _ ↦ Fin D)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X, rfl⟩
    change layerMatrix X ∈ W
    choose m c M hM using fun i ↦ (Submodule.mem_span_set' (R := ℂ) (s := S i)
      (m := X i)).mp (by rw [hS]; exact Submodule.mem_top)
    rw [← funext hM, ← sum_layerMatrix (fun i j ↦ c i j • (M i j).val)]
    refine Submodule.sum_mem W fun f _ ↦ ?_
    rw [layerMatrix_smul]
    exact W.smul_mem _ (hW _ fun i ↦ (M i (f i)).property)
  refine top_unique fun Y _ ↦ ?_
  obtain ⟨X, rfl⟩ := e.surjective Y
  exact htop (Submodule.mem_top (x := X))

/-- The coefficient on a ring is the product of the layer coefficients. -/
theorem coeff_layerProduct (A : ι → MPSTensor d D) (w : List (Fin (d ^ Fintype.card ι))) :
    coeff (layerProduct A) w =
      ∏ i, coeff (A i) (w.map fun a ↦ (layerEquiv ι d).symm a i) := by
  classical
  have hw : Kraus.evalWord (layerProduct A) w =
      layerMatrix (fun i ↦ Kraus.evalWord (A i) (w.map fun a ↦ (layerEquiv ι d).symm a i)) := by
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [Kraus.evalWord_cons, List.map_cons, ih, layerProduct, layerMatrix_mul]
  simp only [coeff_eq, hw, layerMatrix, trace_reindex, trace_piKronecker]

/-- The transfer map acts independently on the layers of a product matrix. -/
theorem transferMap_layerProduct (A : ι → MPSTensor d D) (X : ι → Matrix (Fin D) (Fin D) ℂ) :
    Kraus.mapLM (layerProduct A) (layerMatrix X) =
      layerMatrix fun i ↦ Kraus.mapLM (A i) (X i) := by
  classical
  simp only [Kraus.transferMap_apply]
  rw [← Equiv.sum_comp (layerEquiv ι d)]
  simp only [layerProduct, Equiv.symm_apply_apply, conjTranspose_layerMatrix, layerMatrix_mul]
  exact sum_layerMatrix fun i j ↦ A i j * X i * (A i j)ᴴ

/-- Left-canonical normalization is preserved by stacking independent layers. -/
theorem isTP_layerProduct {A : ι → MPSTensor d D} (h : ∀ i, Kraus.IsTP (A i)) :
    Kraus.IsTP (layerProduct A) := by
  classical
  unfold Kraus.IsTP at h ⊢
  rw [← Equiv.sum_comp (layerEquiv ι d)]
  simp only [layerProduct, Equiv.symm_apply_apply, conjTranspose_layerMatrix, layerMatrix_mul]
  rw [sum_layerMatrix (fun i j ↦ (A i j)ᴴ * A i j), funext h, layerMatrix_one]

end MPSTensor
