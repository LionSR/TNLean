/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.MajumdarGhosh.MajumdarGhosh
public import TNLean.MPS.Examples.AKLT.AKLT
public import TNLean.MPS.Tensor.Physical.PhysicalRotation
import TNLean.MPS.Tensor.Words.ScaledNormality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Majumdar–Ghosh state has projective symmetries

A singlet is an eigenvector of `u ⊗ u` with eigenvalue `det u`. Hence the periodic vectors of the
Majumdar–Ghosh tensor are invariant, up to scalars, under `u ^ {⊗ N}` for every invertible `u`. In
particular they are invariant under the Pauli matrices, a projective representation of the Klein
four-group whose factor system is not a coboundary. The vectors on odd rings vanish, so
`MPSTensor.factorSystem_eq_coboundary_of_consecutive` does not apply.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 1943–1952.
-/

public section

open Matrix MPTensor

namespace MPSTensor

/-- The Majumdar–Ghosh vectors are invariant under `u ^ {⊗ N}` up to a scalar, for every invertible
`u`. Source: arXiv:1010.3732, lines 1943–1952. -/
theorem majumdarGhosh_mpv_rotatePhysical (u : GL (Fin 2) ℂ) :
    ∃ c : ℂ, ∀ {N : ℕ} (s : Fin N → Fin 2),
    mpv (rotatePhysical (u : Matrix (Fin 2) (Fin 2) ℂ) majumdarGhoshTensor) s =
      c ^ N * mpv majumdarGhoshTensor s := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := u.val
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq M.det two_pos
  have hdet : M.det ≠ 0 := (GeneralLinearGroup.det u).ne_zero
  have hc0 : c ≠ 0 := by rintro rfl; exact hdet (by simpa using hc.symm)
  rw [det_fin_two] at hc hdet
  -- The bond gauge is `1 ⊕ c⁻¹ adj u`.
  let X : Matrix (Fin 3) (Fin 3) ℂ :=
    !![1, 0, 0; 0, c⁻¹ * M 1 1, -(c⁻¹ * M 0 1); 0, -(c⁻¹ * M 1 0), c⁻¹ * M 0 0]
  have hX : X.det ≠ 0 := by
    have : X.det = (c ^ 2)⁻¹ * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
      simp [X, det_fin_three]
      ring
    rw [this, ← hc, inv_mul_cancel₀ (pow_ne_zero 2 hc0)]
    exact one_ne_zero
  have hcomm (i : Fin 2) : (c⁻¹ • rotatePhysical M majumdarGhoshTensor i) * X =
      X * majumdarGhoshTensor i := by
    have h0 : c⁻¹ * c⁻¹ * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 1 := by
      rw [← hc]
      field_simp
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [X, rotatePhysical, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination h0
  refine ⟨c, fun {N} s ↦ ?_⟩
  have hgauge : GaugeEquiv majumdarGhoshTensor
      (fun i ↦ c⁻¹ • rotatePhysical M majumdarGhoshTensor i) := by
    refine ⟨GeneralLinearGroup.mkOfDetNeZero X hX, fun i ↦ ?_⟩
    refine (Units.eq_mul_inv_iff_mul_eq _).mpr ?_
    exact hcomm i
  have h := hgauge.sameMPV N s
  rw [mpv_smul, inv_pow] at h
  rw [h, mul_inv_cancel_left₀ (pow_ne_zero N hc0)]

end MPSTensor
