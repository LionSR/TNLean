/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Correlation.Correlations
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import QICLean.Kraus.Transfer

/-!
# A qubit family with tunable correlation length

For real `g`, the bond-dimension-two qubit tensor
`A⁰ = !![0, 0; 1, 1]`, `A¹ = !![1, g; 0, 0]` has transfer map
`E(X) = A⁰ X (A⁰)ᴴ + A¹ X (A¹)ᴴ` with eigenvalues `1 + g`, `1 - g` and `0`, and no others.
Normalized by the leading eigenvalue, the subleading eigenvalue is `(1 - g)/(1 + g)`, so for
`0 < g` the correlation length is `ξ = |ln((1 - g)/(1 + g))|⁻¹`.

## Main results

* `MPSTensor.tunableTensor_hasEigenvalue_iff`: the eigenvalues of the transfer map.
* `MPSTensor.correlationLength_tunable`: the correlation length.

## References

* arXiv:2307.01696, Supplemental Material, eq. `g_mps` and the sentence after it
  (lines 1311–1320): the MPS class of Wolf, Ortiz, Verstraete and Cirac
  (Phys. Rev. Lett. 97, 110403 (2006)) with `ξ = |ln((1 - g)/(1 + g))|⁻¹`.
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

/-- The tensor `A⁰ = !![0, 0; 1, 1]`, `A¹ = !![1, g; 0, 0]` of arXiv:2307.01696, Supplemental
Material, eq. `g_mps`. -/
noncomputable def tunableTensor (g : ℝ) : MPSTensor 2 2
  | 0 => !![0, 0; 1, 1]
  | 1 => !![1, (g : ℂ); 0, 0]

/-- The transfer map in matrix entries: its range consists of diagonal matrices. -/
theorem tunableTensor_transferMap_apply (g : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Kraus.mapLM (tunableTensor g) X =
      !![X 0 0 + g * (X 0 1 + X 1 0) + g ^ 2 * X 1 1, 0;
        0, X 0 0 + X 0 1 + X 1 0 + X 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tunableTensor, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply] <;> ring

/-- **The transfer spectrum.** The eigenvalues of the transfer map of `tunableTensor g` are
exactly `0`, `1 + g` and `1 - g`. -/
theorem tunableTensor_hasEigenvalue_iff (g : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (Kraus.mapLM (tunableTensor g)) μ ↔
      μ = 0 ∨ μ = 1 + g ∨ μ = 1 - g := by
  constructor
  · intro hμ
    obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
    have hEX := Module.End.mem_eigenspace_iff.mp hX.1
    rw [tunableTensor_transferMap_apply] at hEX
    have e00 := congrFun (congrFun hEX 0) 0
    have e01 := congrFun (congrFun hEX 0) 1
    have e10 := congrFun (congrFun hEX 1) 0
    have e11 := congrFun (congrFun hEX 1) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.smul_apply, smul_eq_mul] at e00 e01 e10 e11
    by_contra hne
    push Not at hne
    obtain ⟨h0, h1, h2⟩ := hne
    have x01 : X 0 1 = 0 := by
      rcases mul_eq_zero.mp e01.symm with h | h
      · exact absurd h h0
      · exact h
    have x10 : X 1 0 = 0 := by
      rcases mul_eq_zero.mp e10.symm with h | h
      · exact absurd h h0
      · exact h
    rw [x01, x10] at e00 e11
    have hq : ((μ - 1) ^ 2 - (g : ℂ) ^ 2) * X 1 1 = 0 := by
      linear_combination (1 - μ) * e11 - e00
    have hroot : (μ - 1) ^ 2 - (g : ℂ) ^ 2 ≠ 0 := by
      intro h
      have : (μ - (1 + g)) * (μ - (1 - g)) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact h1 (sub_eq_zero.mp h')
      · exact h2 (sub_eq_zero.mp h')
    have x11 : X 1 1 = 0 := (mul_eq_zero.mp hq).resolve_left hroot
    have x00 : X 0 0 = 0 := by rw [x11] at e11; linear_combination e11
    exact hX.2 (by ext i j; fin_cases i <;> fin_cases j <;> simp [x00, x01, x10, x11])
  · have key : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X ≠ 0 →
        Kraus.mapLM (tunableTensor g) X = μ • X →
        Module.End.HasEigenvalue (Kraus.mapLM (tunableTensor g)) μ := fun X hX h =>
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h, hX⟩)
    rintro (rfl | rfl | rfl)
    · refine key !![0, 1; -1, 0] (fun h => by simpa using congrFun (congrFun h 0) 1) ?_
      rw [tunableTensor_transferMap_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · refine key !![(g : ℂ), 0; 0, 1] (fun h => by simpa using congrFun (congrFun h 1) 1) ?_
      rw [tunableTensor_transferMap_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    · refine key !![-(g : ℂ), 0; 0, 1] (fun h => by simpa using congrFun (congrFun h 1) 1) ?_
      rw [tunableTensor_transferMap_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The correlation length.** For `0 < g`, the eigenvalue `1 + g` has the largest modulus, the
ratio of the subleading eigenvalue to it is `(1 - g)/(1 + g)`, of modulus `< 1`, and the
correlation length is `|ln |(1 - g)/(1 + g)||⁻¹`.

arXiv:2307.01696, Supplemental Material, after eq. `g_mps` (line 1320):
`ξ = |ln((1 - g)/(1 + g))|⁻¹`. -/
theorem correlationLength_tunable {g : ℝ} (hg : 0 < g) :
    ‖((1 - g) / (1 + g) : ℂ)‖ < 1 ∧
      correlationLength ((1 - g) / (1 + g) : ℂ) =
        |Real.log ‖((1 - g) / (1 + g) : ℂ)‖|⁻¹ := by
  have hlt : ‖((1 - g) / (1 + g) : ℂ)‖ < 1 := by
    rw [show ((1 - g) / (1 + g) : ℂ) = (((1 - g) / (1 + g) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0:ℝ) < 1 + g),
      div_lt_one (by linarith)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨hlt, ?_⟩
  have hlog : Real.log ‖((1 - g) / (1 + g) : ℂ)‖ ≤ 0 :=
    Real.log_nonpos (norm_nonneg _) hlt.le
  rw [correlationLength, abs_of_nonpos hlog, neg_div, one_div, inv_neg]

end MPSTensor
