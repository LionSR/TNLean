/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Tensor
import QICLean.Algebra.Matrix.MatrixSingleSpan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The squared transfer map of a reflection and shift

On off-diagonal matrices the operator \(B=E_t^2-(1-t)^2 I\) satisfies
\(B^2=t^4 I\). Consequently \(E_t^2\) admits a spanning set of eigenvectors
even at \(t=1/2\). Its non-real eigenvalues are the squared clock eigenvalues.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace MPSTensor.ReflectionShift

open Refinement

local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ

variable {t : ℝ}

theorem coordNorm_clockRate (ht : t ∈ Set.Ioo 0 1) : coordNorm (clockRate t) = 1 := by
  simp [coordNorm, clockRate, abs_of_nonneg ht.1.le, abs_of_nonneg (sub_nonneg.mpr ht.2.le)]

theorem clockRate_sq_im_pos (ht : t ∈ Set.Ioo 0 1) : 0 < (clockRate t ^ 2).im := by
  have ha := sub_pos.mpr ht.2
  have hb := ht.1
  simp only [clockRate, pow_two, Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.sub_im,
    Complex.one_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
    zero_add, mul_one]
  positivity

theorem norm_clockRate_sq_ne (ht : t ∈ Set.Ioo 0 1) : ‖clockRate t ^ 2‖ ≠ 1 := by
  have h := coordNorm_sq (clockRate t)
  rw [coordNorm_clockRate ht, one_pow, abs_of_pos (clockRate_sq_im_pos ht)] at h
  linarith only [h, clockRate_sq_im_pos ht]

theorem clockRate_injective : Function.Injective clockRate := by
  intro t u h
  simpa [clockRate] using congrArg Complex.im h

theorem clockRate_sq_injective : Function.Injective (fun t ↦ clockRate t ^ 2) := by
  have hr (u : ℝ) : (clockRate u ^ 2).re = 1 - 2 * u := by
    simp [clockRate, pow_two]
    ring
  intro t u h
  have he := congrArg Complex.re h
  simp only [hr] at he
  linarith

private def pairSign (i j : Fin 4) : ℂ :=
  sign i * sign j + sign (i + 1) * sign (j + 1)

private theorem pairSign_off {i j : Fin 4} (h : i ≠ j) :
    pairSign i j * pairSign (i + 1) (j + 1) = 0 ∧
    pairSign (i + 1 + 1) (j + 1 + 1) = - pairSign i j := by
  fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | norm_num [pairSign, sign, show (3 : Fin 4) + 1 = 0 by decide]

private noncomputable def residual (t : ℝ) : Module.End ℂ Mat :=
  (Kraus.mapLM (tensor t)) ^ 2 - (1 - (t : ℂ)) ^ 2 • LinearMap.id

private theorem residual_apply (ht : t ∈ Set.Ioo 0 1) (X : Mat) (i j : Fin 4) :
    residual t X i j = (1 - t) * t * pairSign i j * X (i + 1) (j + 1) +
      (t : ℂ) ^ 2 * X (i + 1 + 1) (j + 1 + 1) := by
  have hs (k : Fin 4) : sign k ^ 2 = 1 := by fin_cases k <;> norm_num [sign]
  have hsq : (sign i * sign j) ^ 2 = 1 := by rw [mul_pow, hs, hs, one_mul]
  simp only [residual, pow_two (Kraus.mapLM _), mul_apply_eq_comp, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, transfer_apply ht, pairSign]
  linear_combination ((1 - t) ^ 2 * X i j) * hsq

private theorem residual_sq (ht : t ∈ Set.Ioo 0 1) (X : Mat) (hX : ∀ i, X i i = 0) :
    residual t (residual t X) = (t : ℂ) ^ 4 • X := by
  have hcycle : ∀ i : Fin 4, i + 1 + 1 + 1 + 1 = i := by decide
  ext i j
  simp only [residual_apply ht, Matrix.smul_apply, smul_eq_mul, hcycle]
  by_cases h : i = j
  · subst j
    simp [hX]
  obtain ⟨hp, hn⟩ := pairSign_off h
  rw [hn]
  linear_combination ((1 - t) ^ 2 * t ^ 2 * X (i + 1 + 1) (j + 1 + 1)) * hp

/-- A squared-transfer eigenvector with controls on its eigenvalue. At the unit
circle we keep just the identity. In the open upper half plane we keep the clock. -/
def IsSelectedMode (t : ℝ) (X : Mat) : Prop :=
  ∃ μ : ℂ, (Kraus.mapLM (tensor t) ^ 2) X = μ • X ∧ ‖μ‖ + |μ.im| ≤ 1 ∧
    (‖μ‖ = 1 → μ = 1 ∧ X = 1) ∧ (0 < μ.im → μ = clockRate t ^ 2 ∧ X = diagonal clock)

private theorem real_mode {r : ℝ} (hr : |r| < 1) {X : Mat}
    (he : (Kraus.mapLM (tensor t) ^ 2) X = (r : ℂ) • X) : IsSelectedMode t X := by
  refine ⟨r, he, ?_, ?_, ?_⟩
  · simpa using hr.le
  · simpa [Complex.norm_real, Real.norm_eq_abs] using fun h ↦ (hr.ne h).elim
  · simp

private theorem residual_mode {r : ℝ} (hr : |(1 - t) ^ 2 + r| < 1) {X : Mat}
    (he : residual t X = (r : ℂ) • X) : IsSelectedMode t X := by
  refine real_mode hr ?_
  simp only [residual, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at he
  rw [sub_eq_iff_eq_add.mp he, add_comm, ← add_smul]
  simp

private theorem offDiagonal_mem (ht : t ∈ Set.Ioo 0 1) (X : Mat) (hX : ∀ i, X i i = 0) :
    X ∈ Submodule.span ℂ {X | IsSelectedMode t X} := by
  let V := Submodule.span ℂ {X | IsSelectedMode t X}
  have hlt : (1 - t) ^ 2 + t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h₁ : residual t X + (t : ℂ) ^ 2 • X ∈ V := by
    refine Submodule.subset_span <| residual_mode (r := t ^ 2) ?_ ?_
    · rw [abs_of_nonneg (by positivity)]
      exact hlt
    · rw [map_add, residual_sq ht _ hX, map_smul, Complex.ofReal_pow]
      module
  have h₂ : residual t X - (t : ℂ) ^ 2 • X ∈ V := by
    refine Submodule.subset_span <| residual_mode (r := -t ^ 2) ?_ ?_
    · exact abs_lt.mpr ⟨by linarith [sq_nonneg (1 - t)], by linarith [sq_nonneg t]⟩
    · rw [map_sub, residual_sq ht _ hX, map_smul, Complex.ofReal_neg, Complex.ofReal_pow]
      module
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  apply (V.smul_mem_iff (by positivity : (2 : ℂ) * t ^ 2 ≠ 0)).mp
  convert V.sub_mem h₁ h₂ using 1
  module

private theorem sq_of_eigen {μ : ℂ} {X : Mat} (he : Kraus.mapLM (tensor t) X = μ • X) :
    (Kraus.mapLM (tensor t) ^ 2) X = μ ^ 2 • X := by
  rw [pow_two, mul_apply_eq_comp, he, map_smul, he, smul_smul, pow_two]

private theorem diag_mem (ht : t ∈ Set.Ioo 0 1) (i : Fin 4) :
    single i i 1 ∈ Submodule.span ℂ {X | IsSelectedMode t X} := by
  let V := Submodule.span ℂ {X | IsSelectedMode t X}
  have h₁ : (1 : Mat) ∈ V := by
    refine Submodule.subset_span ⟨1, ?_, by simp, by simp, by simp⟩
    rw [pow_two, mul_apply_eq_comp, transfer_one ht, transfer_one ht, one_smul]
  have h₂ : diagonal clock ∈ V := by
    refine Submodule.subset_span ⟨_, sq_of_eigen (transfer_clock ht), ?_, ?_, by simp⟩
    · rw [← coordNorm_sq, coordNorm_clockRate ht, one_pow]
    · exact fun he ↦ (norm_clockRate_sq_ne ht he).elim
  have h₃ : (diagonal fun k ↦ conj (clock k)) ∈ V := by
    refine Submodule.subset_span ⟨_, sq_of_eigen (transfer_clock_conj ht), ?_, ?_, ?_⟩
    · rw [← map_pow, Complex.norm_conj, Complex.conj_im, abs_neg, ← coordNorm_sq,
        coordNorm_clockRate ht, one_pow]
    · rw [← map_pow, Complex.norm_conj]
      exact fun he ↦ (norm_clockRate_sq_ne ht he).elim
    · rw [← map_pow, Complex.conj_im]
      exact fun he ↦ (not_lt_of_ge (neg_nonpos.mpr (clockRate_sq_im_pos ht).le) he).elim
  let L : Fin 4 → ℂ := ![1, -1, 1, -1]
  have h₄ : diagonal L ∈ V := by
    refine Submodule.subset_span <| real_mode (r := (1 - 2 * t) ^ 2) ?_ ?_
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [ht.1, ht.2]
    · simpa using sq_of_eigen (transfer_alternating ht)
  apply (V.smul_mem_iff (by norm_num : (4 : ℂ) ≠ 0)).mp
  convert V.add_mem (V.add_mem h₁ (V.smul_mem (conj (clock i)) h₂))
    (V.add_mem (V.smul_mem (clock i) h₃) (V.smul_mem (L i) h₄)) using 1
  ext j k
  by_cases h : j = k
  · subst k
    fin_cases i <;> fin_cases j <;> norm_num [single_apply, clock, L]
  · have hs : ¬ (i = j ∧ i = k) := fun hij ↦ h (hij.1.symm.trans hij.2)
    simp [h, hs]

/-- The squared local transfer map has a controlled spanning set, including
when the unsquared map is singular. -/
theorem span_isSelectedMode (ht : t ∈ Set.Ioo 0 1) :
    Submodule.span ℂ {X | IsSelectedMode t X} = ⊤ := by
  apply Submodule.eq_top_of_forall_single_mem
  intro i j
  by_cases h : i = j
  · subst j
    exact diag_mem ht i
  · exact offDiagonal_mem ht _ fun k ↦
      single_apply_of_ne i j 1 k k fun hs ↦ h (hs.1.trans hs.2.symm)

end MPSTensor.ReflectionShift
