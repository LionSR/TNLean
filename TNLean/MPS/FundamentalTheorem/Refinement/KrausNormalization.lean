/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausMap
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Kraus.Wielandt.KrausRectangularComposition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Normalizing a completely positive factorization

When the letters of the first factor have trivial common kernel, the
positive square root of their Gram sum gives a change of basis making
the first factor trace preserving. For a channel the other factor
is then automatically trace preserving as well.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.LayerCut

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat

/-- With trivial common kernel, a right change of basis can normalize the letters. -/
theorem exists_isTP_mul {α : Type*} [Fintype α] (K : α → Mat)
    (hK : ∀ v, (∀ i, K i *ᵥ v = 0) → v = 0) :
    ∃ U : Matˣ, Kraus.IsTP (fun i ↦ K i * (U : Mat)) := by
  let S := ∑ i, (K i)ᴴ * K i
  have hs : S.PosSemidef := Matrix.posSemidef_sum _ fun i _ ↦
    Matrix.posSemidef_conjTranspose_mul_self _
  have hd : S.PosDef := by
    apply hs.posDef_iff_mulVec_injective.mpr
    intro v w h
    apply sub_eq_zero.mp
    apply hK
    intro i
    exact (Matrix.conjTranspose_mul_self_mulVec_eq_zero (K i) _).mp <|
      Matrix.PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero
        (B := fun i ↦ (K i)ᴴ * K i) (fun _ ↦ Matrix.posSemidef_conjTranspose_mul_self _)
        ((Matrix.mulVec_sub S v w).trans (sub_eq_zero.mpr h)) i
  obtain ⟨R, hR⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hd.isUnit_det_cfc_sqrt
  have hr : S = (R : Mat)ᴴ * (R : Mat) := by
    rw [hR, Matrix.conjTranspose_cfc_sqrt, CFC.sqrt_mul_sqrt_self S hs.nonneg]
  refine ⟨R⁻¹, ?_⟩
  change ∑ i, (K i * (↑R⁻¹ : Mat))ᴴ * (K i * (↑R⁻¹ : Mat)) = 1
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (K _)ᴴ (K _) (↑R⁻¹ : Mat)]
  unfold S at hr
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, hr, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
    ← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]

theorem isChannel_right_of_product {E F G : End} (hE : IsChannel E) (hF : IsChannel F)
    (hG : IsCPMap G) (he : F * G = E) : IsChannel G := by
  refine ⟨hG, fun X ↦ ?_⟩
  rw [← hF.tp (G X), ← mul_apply_eq_comp, he, hE.tp]

/-- An invertible change of basis on the intermediate bond turns a CP
factorization into a channel factorization. -/
theorem normalize_pair {α β : Type*} [Fintype α] [Fintype β] (K : α → Mat) (H : β → Mat)
    (hK : ∀ v, (∀ i, K i *ᵥ v = 0) → v = 0) {E : End} (hE : IsChannel E)
    (he : Kraus.mapLM K * Kraus.mapLM H = E) :
    ∃ U : Matˣ,
      IsChannel (Kraus.mapLM (fun i ↦ K i * (U : Mat))) ∧
      IsChannel (Kraus.mapLM (fun j ↦ (↑U⁻¹ : Mat) * H j)) ∧
      Kraus.mapLM (fun i ↦ K i * (U : Mat)) * Kraus.mapLM (fun j ↦ (↑U⁻¹ : Mat) * H j) = E := by
  obtain ⟨U, hu⟩ := exists_isTP_mul K hK
  have hf := Kraus.isChannel_mapLM _ hu
  have hp : Kraus.mapLM (fun i ↦ K i * (U : Mat)) *
      Kraus.mapLM (fun j ↦ (↑U⁻¹ : Mat) * H j) = E := by
    rw [← he, Module.End.mul_eq_comp, Module.End.mul_eq_comp, Kraus.mapLM_comp, Kraus.mapLM_comp]
    simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
  exact ⟨U, hf, isChannel_right_of_product hE hf (Kraus.isCPMap_mapLM _) hp, hp⟩

end MPSTensor.LayerCut
