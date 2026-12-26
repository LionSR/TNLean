/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.SemiRegular.GraphBondPhysicalCoordinates

/-!
# Composition of edge-dependent graph bond transformations

Products of edge-dependent bond maps, in the numbered physical coordinates of
the graph, compose independently on each bond.

Source: SCP10, arXiv:1001.3807, Section 7, lines 2977–3019.
-/

@[expose] public section

open ManyBody (Edge)

noncomputable section
open scoped BigOperators Matrix
namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {X Y : Type*} {p q : ℕ}

/-- The numbered edge-family matrix is the product matrix in the actual
head-tail bond coordinates. -/
theorem graphNumberedBondFamilyMatrix_eq_submatrix
    (eX : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Y) ≃ Fin q)
    (F : Edge Γ → Matrix (Y × Y) (X × X) ℂ) :
    graphNumberedBondFamilyMatrix eX eY F =
      (Matrix.of (fun (τ : Edge Γ → Y × Y) (σ : Edge Γ → X × X) =>
        ∏ f, F f (τ f) (σ f))).submatrix
        (graphBondConfigEquiv eY) (graphBondConfigEquiv eX) := rfl

/-- Numbered products of edge-dependent maps compose independently on each
actual graph bond. -/
theorem graphNumberedBondFamilyMatrix_mul {Z : Type*} {r : ℕ} [Fintype Y]
    (eX : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Y) ≃ Fin q)
    (eZ : (v : V) → (IncidentEdge Γ v → Z) ≃ Fin r)
    (F : Edge Γ → Matrix (Z × Z) (Y × Y) ℂ)
    (L : Edge Γ → Matrix (Y × Y) (X × X) ℂ) :
    graphNumberedBondFamilyMatrix eY eZ F * graphNumberedBondFamilyMatrix eX eY L =
      graphNumberedBondFamilyMatrix eX eZ (fun f => F f * L f) := by
  classical
  simp only [graphNumberedBondFamilyMatrix_eq_submatrix]
  rw [Matrix.submatrix_mul_equiv]
  ext τ σ
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (f : Edge Γ) (j : Y × Y) =>
    F f (graphBondConfigEquiv eZ τ f) j * L f j (graphBondConfigEquiv eX σ f))).symm

/-- Identity maps on all bonds give the identity in numbered coordinates. -/
@[simp] theorem graphNumberedBondFamilyMatrix_one [DecidableEq X]
    (e : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p) :
    graphNumberedBondFamilyMatrix e e (fun _ => (1 : Matrix (X × X) (X × X) ℂ)) = 1 := by
  classical
  rw [graphNumberedBondFamilyMatrix_eq_submatrix]
  ext τ σ
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply, Fintype.prod_boole,
    ← funext_iff, Equiv.apply_eq_iff_eq]

/-- Edgewise right inverses assemble into a right inverse on the full
numbered physical space. -/
theorem graphNumberedBondFamilyMatrix_mul_eq_one [Fintype X] [DecidableEq Y]
    (eX : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Y) ≃ Fin q)
    (F : Edge Γ → Matrix (Y × Y) (X × X) ℂ)
    (L : Edge Γ → Matrix (X × X) (Y × Y) ℂ)
    (h : ∀ f, F f * L f = 1) :
    graphNumberedBondFamilyMatrix eX eY F * graphNumberedBondFamilyMatrix eY eX L = 1 := by
  rw [graphNumberedBondFamilyMatrix_mul]
  simp only [h, graphNumberedBondFamilyMatrix_one]

end TNLean.PEPS
