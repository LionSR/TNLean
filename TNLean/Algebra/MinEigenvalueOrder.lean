/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds

/-!
# The least eigenvalue as the largest scalar lower bound

A real number `c` is at most the least eigenvalue of a Hermitian matrix `A` exactly when
`c • 1 ≤ A`. Every comparison of least eigenvalues below is read off from this equivalence:
scalar shifts, perturbations in norm, and monotone functional calculus.

## Main results

* `Matrix.le_of_smul_one_le_of_mulVec_eq`: a scalar lower bound is at most each eigenvalue.
* `Matrix.IsHermitian.smul_one_le_iff_le_minEigenvalue`: the characterization.
* `Matrix.IsHermitian.minEigenvalue_mono`: a larger matrix has a larger least eigenvalue.
* `Matrix.IsHermitian.minEigenvalue_sub_smul_one`: a scalar shift.
* `Matrix.IsHermitian.abs_minEigenvalue_sub_le`: `|λ₁(A) - λ₁(B)| ≤ ‖A - B‖`.
* `Matrix.IsHermitian.minEigenvalue_cfc`: `λ₁(f(A)) = f(λ₁(A))` for `f` increasing above `λ₁(A)`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- A scalar lower bound of a matrix is at most each of its eigenvalues. -/
theorem Matrix.le_of_smul_one_le_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {a b : ℝ} {v : n → ℂ} (hA : (a : ℂ) • (1 : Matrix n n ℂ) ≤ A)
    (hv : A *ᵥ v = (b : ℂ) • v) (hunit : star v ⬝ᵥ v = 1) : a ≤ b :=
  sub_nonneg.mp <| (Matrix.le_iff.mp hA).nonneg_of_normalized_eigenvector (b - a) v
    (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, Complex.ofReal_sub,
      sub_smul]) hunit

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A B : Matrix n n ℂ}

/-- The least eigenvalue of a Hermitian matrix is its largest scalar lower bound. -/
theorem smul_one_le_iff_le_minEigenvalue (hA : A.IsHermitian) {c : ℝ} :
    (c : ℂ) • (1 : Matrix n n ℂ) ≤ A ↔ c ≤ minEigenvalue hA := by
  constructor
  · intro h
    have hspec := (algebraMap_le_iff_le_spectrum (a := A) (r := c) hA.isSelfAdjoint).mp (by
      simpa only [Algebra.algebraMap_eq_smul_one, Complex.coe_smul] using h)
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hA
    exact hi ▸ hspec _ (hA.eigenvalues_mem_spectrum_real i)
  · intro h
    have hmin : (minEigenvalue hA : ℂ) • (1 : Matrix n n ℂ) ≤ A :=
      Matrix.le_iff.mpr (sub_minEigenvalue_smul_one_posSemidef hA)
    refine le_trans ?_ hmin
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    exact PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr h)

/-- The least eigenvalue is monotone in the matrix order. -/
theorem minEigenvalue_mono (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    minEigenvalue hA ≤ minEigenvalue hB :=
  hB.smul_one_le_iff_le_minEigenvalue.mp <|
    (hA.smul_one_le_iff_le_minEigenvalue.mpr le_rfl).trans hAB

/-- Subtracting a scalar from a Hermitian matrix shifts its least eigenvalue. -/
theorem minEigenvalue_sub_smul_one (hA : A.IsHermitian) {p : ℝ}
    (hAp : (A - (p : ℂ) • 1).IsHermitian) :
    minEigenvalue hAp = minEigenvalue hA - p := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [← hAp.smul_one_le_iff_le_minEigenvalue, le_sub_iff_add_le (b := p),
    ← hA.smul_one_le_iff_le_minEigenvalue, Complex.ofReal_add, add_smul, ← le_sub_iff_add_le]

/-- The least eigenvalue is at most the norm in absolute value. -/
theorem abs_minEigenvalue_le_norm (hA : A.IsHermitian) : |minEigenvalue hA| ≤ ‖A‖ := by
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hA
  have h := spectrum.norm_le_norm_of_mem (𝕜 := ℝ) (hA.eigenvalues_mem_spectrum_real i)
  rwa [hi, Real.norm_eq_abs] at h

/-- Least eigenvalues of Hermitian matrices differ by at most the norm of the difference. -/
theorem abs_minEigenvalue_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |minEigenvalue hA - minEigenvalue hB| ≤ ‖A - B‖ := by
  have key : ∀ {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
      minEigenvalue hX - minEigenvalue hY ≤ ‖X - Y‖ := by
    intro X Y hX hY
    rw [sub_le_comm, ← hY.smul_one_le_iff_le_minEigenvalue, Complex.ofReal_sub, sub_smul,
      sub_le_iff_le_add]
    refine (hX.smul_one_le_iff_le_minEigenvalue.mpr le_rfl).trans ?_
    rw [← sub_le_iff_le_add']
    simpa only [Algebra.algebraMap_eq_smul_one, Complex.coe_smul] using
      (hX.sub hY).isSelfAdjoint.le_algebraMap_norm_self
  rw [abs_sub_le_iff]
  exact ⟨key hA hB, norm_sub_rev A B ▸ key hB hA⟩

/-- Functional calculus by a function increasing above the least eigenvalue acts on the least
eigenvalue by the function. -/
theorem minEigenvalue_cfc (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici (minEigenvalue hA))) (hfA : (cfc f A).IsHermitian) :
    minEigenvalue hfA = f (minEigenvalue hA) := by
  have hspec : spectrum ℝ (cfc f A) = f '' spectrum ℝ A :=
    cfc_map_spectrum f A (hf := A.finite_real_spectrum.continuousOn _) (ha := hA.isSelfAdjoint)
  have hle : ∀ x ∈ spectrum ℝ A, minEigenvalue hA ≤ x := by
    intro x hx
    obtain ⟨i, rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hx
    exact minEigenvalue_le hA i
  refine hfA.minEigenvalue_eq_of_mem_spectrum_of_le _ ?_ ?_
  · obtain ⟨i, hi⟩ := minEigenvalue_achieved hA
    exact hspec ▸ ⟨_, hi ▸ hA.eigenvalues_mem_spectrum_real i, rfl⟩
  · rw [hspec]
    rintro _ ⟨x, hx, rfl⟩
    exact hf Set.self_mem_Ici (hle x hx) (hle x hx)

end Matrix.IsHermitian
