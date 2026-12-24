/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Endpoint.MixedEndpointSwap
public import QICLean.Kraus.Word

/-!
# Periodic states of the mixed interpolation at its endpoints

At the parameters zero and one the mixed interpolation tensor has the periodic states of the
embedded first and second endpoint tensors, on every ring of positive length.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, Section 5, `defAgamma`, lines 1586–1601.
-/

@[expose] public section

open MPTensor ManyBody

open scoped BigOperators Matrix

namespace MPSTensor
namespace MPOSymmetry

variable {D₀ D₁ N : ℕ}

/-- At parameter zero, every positive-length periodic vector of the actual
weighted mixed tensor is exactly the embedded first-endpoint vector. No
injectivity or state-equality hypothesis is needed.
Source: arXiv:2203.12563, Section 5, `defAgamma`, lines 1586–1601. -/
theorem mpv_mixedEndpointInterpolation_zero
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hN : 0 < N) :
    (mpv (mixedEndpointInterpolation A₀ A₁ 0) :
      NSiteSpace (Fin ((D₀ + D₁) * (D₀ + D₁))) N) =
      mpv (mixedEndpointLeftTensor A₀ D₁) := by
  let V := Matrix.coordinateInclusion (Fin.castAddEmb D₁ : Fin D₀ ↪ Fin (D₀ + D₁))
  have hiso : Vᴴ * V = 1 := Matrix.coordinateInclusion_isometry _
  have hweight : bondInterpolationMatrix D₀ D₁ 0 = V * Vᴴ :=
    coordinateInclusion_first_projection_eq_bondWeight.symm
  have habs (p : Fin ((D₀ + D₁) * (D₀ + D₁))) :
      mixedEndpointInterpolation A₀ A₁ 0 p * (V * Vᴴ) =
        mixedEndpointInterpolation A₀ A₁ 0 p := by
    simp only [mixedEndpointInterpolation, hweight]
    calc
      mixedEndpointBase A₀ A₁ p * (V * Vᴴ) * (V * Vᴴ) =
          mixedEndpointBase A₀ A₁ p * V * (Vᴴ * V) * Vᴴ := by
        simp only [Matrix.mul_assoc]
      _ = mixedEndpointBase A₀ A₁ p * (V * Vᴴ) := by
        rw [hiso, Matrix.mul_one, Matrix.mul_assoc]
  have hcompress (p : Fin ((D₀ + D₁) * (D₀ + D₁))) :
      Vᴴ * mixedEndpointInterpolation A₀ A₁ 0 p * V =
        mixedEndpointLeftTensor A₀ D₁ p := by
    simp only [mixedEndpointInterpolation, hweight]
    calc
      Vᴴ * (mixedEndpointBase A₀ A₁ p * (V * Vᴴ)) * V =
          (Vᴴ * mixedEndpointBase A₀ A₁ p * V) * (Vᴴ * V) := by
        simp only [Matrix.mul_assoc]
      _ = mixedEndpointLeftTensor A₀ D₁ p := by
        rw [hiso, Matrix.mul_one]
        exact mixedEndpointBase_first_compression A₀ A₁ p
  funext σ
  have hword : List.ofFn σ ≠ [] := by
    intro hnil
    have hlength := congrArg List.length hnil
    simp only [List.length_ofFn, List.length_nil] at hlength
    omega
  have htrace := Kraus.trace_evalWord_compress_of_right_absorb
    (mixedEndpointInterpolation A₀ A₁ 0) Vᴴ V habs (List.ofFn σ) hword
  rw [show (fun p => Vᴴ * mixedEndpointInterpolation A₀ A₁ 0 p * V) =
      mixedEndpointLeftTensor A₀ D₁ from funext hcompress] at htrace
  exact htrace.symm

/-- The actual weighted letters at the second endpoint become the first
endpoint of the reversed pair under the physical and virtual exchanges.
Source: arXiv:2203.12563, Section 5, `defAgamma`, lines 1586–1601. -/
theorem mixedEndpointInterpolation_one_swap
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (p : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    mixedEndpointInterpolation A₁ A₀ 0 (mixedEndpointPhysicalSwap D₀ D₁ p) =
      Matrix.reindexAlgEquiv ℂ ℂ (mixedEndpointBondSwap D₀ D₁)
        (mixedEndpointInterpolation A₀ A₁ 1 p) := by
  simp only [mixedEndpointInterpolation, mixedEndpointBase_swap,
    bondInterpolationMatrix_one_swap, map_mul]

/-- At parameter one, every positive-length periodic vector of the actual
weighted mixed tensor is exactly the embedded second-endpoint vector.
Source: arXiv:2203.12563, Section 5, `defAgamma`, lines 1586–1601. -/
theorem mpv_mixedEndpointInterpolation_one
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hN : 0 < N) :
    (mpv (mixedEndpointInterpolation A₀ A₁ 1) :
      NSiteSpace (Fin ((D₀ + D₁) * (D₀ + D₁))) N) =
      mpv (mixedEndpointRightTensor A₁ D₀) := by
  let e := mixedEndpointPhysicalSwap D₀ D₁
  let Φ := Matrix.reindexAlgEquiv ℂ ℂ (mixedEndpointBondSwap D₀ D₁)
  have hword (w : List (Fin ((D₀ + D₁) * (D₀ + D₁)))) :
      Kraus.evalWord (Kraus.reindexPhysical e (mixedEndpointInterpolation A₁ A₀ 0)) w =
        Φ (Kraus.evalWord (mixedEndpointInterpolation A₀ A₁ 1) w) := by
    induction w with
    | nil => simp only [Kraus.evalWord_nil, map_one]
    | cons p w ih =>
        rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih]
        change mixedEndpointInterpolation A₁ A₀ 0 (e p) * _ = _
        rw [mixedEndpointInterpolation_one_swap, map_mul]
  have htrace (X : Matrix (Fin (D₀ + D₁)) (Fin (D₀ + D₁)) ℂ) :
      Matrix.trace (Φ X) = Matrix.trace X := by
    unfold Matrix.trace
    exact Fintype.sum_equiv (mixedEndpointBondSwap D₀ D₁).symm _ _ fun _ => rfl
  funext σ
  calc
    mpv (mixedEndpointInterpolation A₀ A₁ 1) σ =
        mpv (Kraus.reindexPhysical e (mixedEndpointInterpolation A₁ A₀ 0)) σ := by
      rw [mpv_eq, mpv_eq, coeff_eq, coeff_eq, hword, htrace]
    _ = mpv (mixedEndpointRightTensor A₁ D₀) σ := by
      rw [mpv_reindexPhysical, mixedEndpointRightTensor, mpv_reindexPhysical]
      exact congrFun (mpv_mixedEndpointInterpolation_zero A₁ A₀ hN) _

end MPOSymmetry
end MPSTensor
