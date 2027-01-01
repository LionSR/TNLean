/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Probe
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Transport of the local computation

Placement preserves dynamics, the filtered integral and the positive
square root. Thus the local test can be evaluated on a small patch
before choosing its ambient volume.
-/

@[expose] public section

open Matrix ManyBody SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusConstraints

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  (w : W ↪ V)
  {K A : Matrix (Config fun u ↦ X (w u)) (Config fun u ↦ X (w u)) ℂ}
  {δ J e : ℝ}

theorem place_path (t : ℝ) :
    placeAlong (X := X) w (hermitianUnitaryPath K t) =
      hermitianUnitaryPath (placeAlong (X := X) w K) t := by
  rw [hermitianUnitaryPath, hermitianUnitaryPath, placeAlong_exp, ← Complex.coe_smul,
    placeAlong_smul, placeAlong_smul, Complex.coe_smul]

theorem place_filter (hδ : 0 < δ) (hK : K.IsHermitian) :
    placeAlong (X := X) w (filterIntegral 1 δ K A) =
      filterIntegral 1 δ (placeAlong (X := X) w K) (placeAlong (X := X) w A) := by
  let L := LinearMap.toContinuousLinearMap (placeAlongHom (X := X) w).toLinearMap
  have hL (B) : L B = placeAlong (X := X) w B := rfl
  rw [filterIntegral, ← hL,
    ← L.integral_comp_comm (integrable_filterIntegrand le_rfl hδ hK A), filterIntegral]
  congr 1
  funext t
  rw [map_smul, hL, placeAlong_mul, placeAlong_mul, place_path, place_path]

theorem place_abs :
    placeAlong (X := X) w (CFC.abs A) = CFC.abs (placeAlong (X := X) w A) := by
  symm
  apply CFC.sqrt_unique
  · rw [← placeAlong_mul, CFC.abs_mul_abs, placeAlong_mul, star_eq_conjTranspose,
      placeAlong_conjTranspose, star_eq_conjTranspose]
  · exact nonneg_iff_posSemidef.mpr
      (posSemidef_placeAlong w (nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)))

theorem place_probe (hδ : 0 < δ) (hK : K.IsHermitian) :
    placeAlong (X := X) w (probe δ J e K A) =
      probe δ J e (placeAlong (X := X) w K) (placeAlong (X := X) w A) := by
  unfold probe positiveConstraint residual
  rw [← Complex.coe_smul, placeAlong_smul, Complex.coe_smul, place_abs, placeAlong_sub,
    placeAlong_smul, placeAlong_one, place_filter w hδ hK]

end TNLean.PEPS.TorusConstraints
