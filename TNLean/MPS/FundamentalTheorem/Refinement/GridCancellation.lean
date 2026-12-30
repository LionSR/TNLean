/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.GridRigidity
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.KrausMap.KrausMap
import Mathlib.LinearAlgebra.Matrix.Invertible

/-!
# Cancellation of completely positive factors of a product grid

Even for singular targets, a specified left or right factor has at most
one CP complement on the same space. This is a statement about factorizations
of the target. It does not require injectivity of either factor on matrices.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.LayerCut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat

/-- A specified first factor determines its CP complement. -/
theorem HasProductGrid.cancel_left {F G H : End} (h : HasProductGrid ι (F * G))
    (hF : IsCPMap F) (hG : IsCPMap G) (hH : IsCPMap H) (he : F * G = F * H) :
    G = H := by
  obtain ⟨P, Q, z, hz, hf⟩ := h
  obtain ⟨A, U, hU, hUG⟩ := (gridTensor_factors_iff P Q hz F G).mp ⟨hF, hG, hf⟩
  obtain ⟨B, V, hV, hVH⟩ := (gridTensor_factors_iff P Q hz F H).mp ⟨hF, hH, he.symm.trans hf⟩
  obtain ⟨rfl, c, hc, hu⟩ := gridTensor_left_unique P U V hz (hU.symm.trans hV)
  have hv : (↑V⁻¹ : Mat) = c • (↑U⁻¹ : Mat) := by
    apply V.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, Matrix.mul_smul, ← Matrix.smul_mul, ← hu, Units.mul_inv]
  rw [hUG, hVH, hv]
  ext X : 1
  simp only [Kraus.mapLM_apply, Kraus.map_apply, gridTensor, Matrix.smul_mul,
    Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul, hc, one_smul]

omit [Fintype ι] [DecidableEq ι] in
private theorem CoversGrid.conjugate {z : Fin D → ι → ℂ} (h : CoversGrid z) :
    CoversGrid (fun x i ↦ star (z x i)) := by
  classical
  obtain ⟨S, hs, hS⟩ := h
  refine ⟨fun i ↦ (S i).image star, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · rw [card_image_of_injective _ star_injective]
    exact hs i
  · choose u hu he using fun i ↦ mem_image.mp (hy i)
    obtain ⟨x, hx⟩ := hS u hu
    exact ⟨x, funext fun i ↦ by simpa only [hx] using he i⟩

/-- The adjoint has the conjugate probes, with the outer bases exchanged. -/
theorem HasProductGrid.adjoint {F : End} (h : HasProductGrid ι F) :
    HasProductGrid ι (traceAdjointMap F) := by
  obtain ⟨P, Q, z, hz, rfl⟩ := h
  let A := (Matrix.isUnit_conjTranspose _).mpr Q.isUnit
  let B := (Matrix.isUnit_conjTranspose _).mpr P.isUnit
  refine ⟨A.unit, B.unit, _, hz.conjugate, ?_⟩
  rw [Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose]
  apply congrArg Kraus.mapLM
  funext c
  simp only [gridTensor, IsUnit.unit_spec, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext x
  simp only [Pi.star_apply, probe, star_prod, apply_ite star, star_sub, star_one]

/-- A specified second factor likewise determines the first one. -/
theorem HasProductGrid.cancel_right {F G H : End} (h : HasProductGrid ι (F * G))
    (hF : IsCPMap F) (hG : IsCPMap G) (hH : IsCPMap H) (he : F * G = H * G) :
    F = H := by
  have hg := h.adjoint
  have hh := congrArg traceAdjointMap he
  simp only [Module.End.mul_eq_comp, traceAdjointMap_comp] at hg hh
  have hf := HasProductGrid.cancel_left (F := traceAdjointMap G) hg hG.traceAdjointMap
    hF.traceAdjointMap hH.traceAdjointMap hh
  simpa only [traceAdjointMap_traceAdjointMap] using congrArg traceAdjointMap hf

end MPSTensor.LayerCut
