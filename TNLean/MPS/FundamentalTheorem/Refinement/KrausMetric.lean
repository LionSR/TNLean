/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausMap
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Channel.OperatorMean.MeanDerivative
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Changing the metric on the Kraus coefficients

If an output operator acts on the Kraus list by a matrix \(B\), one
can take a small step with letters \(I,sA\) out of the channel. The
remaining list comes from an invertible mixing. The required positive
metric solves a linear equation on the coefficient space.
-/

@[expose] public section

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPSTensor.LayerCut

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "Mat" => Matrix α α ℂ
local notation "Op" => Mat →L[ℂ] Mat

/-- For all sufficiently small real \(s\) the equation
\(W+s^2 B^\dagger W B=I\) has a strictly positive solution. -/
theorem eventually_posDef_metric (B : Mat) :
    ∀ᶠ s : ℝ in 𝓝 0, ∃ W : Mat, W.PosDef ∧ W + ((s : ℂ) * s) • (Bᴴ * W * B) = 1 := by
  let L : Op := (Kraus.mapLM (fun _ : Fin 1 ↦ Bᴴ)).toContinuousLinearMap
  let T (s : ℝ) : Op := 1 + ((s : ℂ) * s) • L
  let W (s : ℝ) := Ring.inverse (T s) (1 : Mat)
  have ht (s : ℝ) (X : Mat) : T s X = X + ((s : ℂ) * s) • (Bᴴ * X * B) := by
    simp [T, L]
  have hc : Continuous T := by unfold T; fun_prop
  have ht₀ : T 0 = 1 := by simp [T]
  have htend : Tendsto T (𝓝 0) (𝓝 1) := ht₀ ▸ hc.tendsto 0
  have hu : ∀ᶠ s : ℝ in 𝓝 0, IsUnit (T s) := htend.eventually (Units.nhds (1 : (Op)ˣ))
  have he : ∀ᶠ s : ℝ in 𝓝 0, T s (W s) = 1 := by
    filter_upwards [hu] with s h
    change T s (Ring.inverse (T s) (1 : Mat)) = 1
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h]
    rfl
  have hh : ∀ᶠ s : ℝ in 𝓝 0, W s ∈ hermitianSet α := by
    filter_upwards [hu, he] with s h hw
    have hstar : T s (W s)ᴴ = 1 := by
      rw [ht] at hw ⊢
      simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_mul,
        Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.conjTranspose_one] using
          congrArg Matrix.conjTranspose hw
    change (W s)ᴴ = Ring.inverse (T s) (1 : Mat)
    conv_rhs => rw [← hstar]
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ h]
    rfl
  have hinv : Tendsto (fun s ↦ Ring.inverse (T s)) (𝓝 0) (𝓝 (1 : Op)) := by
    simpa only [Function.comp_def, Units.val_one, Ring.inverse_one] using
      (NormedRing.inverse_continuousAt (1 : (Op)ˣ)).tendsto.comp htend
  have hw : Tendsto W (𝓝 0) (𝓝 (1 : Mat)) := by
    have ha : Continuous (fun M : Op ↦ M (1 : Mat)) := by fun_prop
    exact (ha.tendsto 1).comp hinv
  have hp := (tendsto_nhdsWithin_iff.2 ⟨hw, hh⟩).eventually
    (Matrix.eventually_posDef_nhdsWithin Matrix.PosDef.one)
  filter_upwards [hp, he] with s h hw
  exact ⟨W s, h, (ht s (W s)).symm.trans hw⟩

/-- An invertible change of Kraus coordinates and a nonzero step make
the two stacked coefficient matrices a single isometry. -/
theorem exists_isometric_step (B : Mat) :
    ∃ (s : ℝ) (R : Matˣ), 0 < s ∧
      let V := Matrix.fromRows (R : Mat) ((s : ℂ) • ((R : Mat) * B))
      Vᴴ * V = 1 := by
  obtain ⟨s, hs, W, hW, he⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_posDef_metric B).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  obtain ⟨R, hR⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hW.isUnit_det_cfc_sqrt
  have hw : (R : Mat)ᴴ * (R : Mat) = W := by
    rw [hR, Matrix.conjTranspose_cfc_sqrt, CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg]
  refine ⟨s, R, hs, ?_⟩
  dsimp only
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
    hw, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Matrix.mul_assoc _ (R : Mat) B, Matrix.mul_assoc (Bᴴ), hw, he]

end MPSTensor.LayerCut
