/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.GroundCounts
public import TNLean.PEPS.Approximation.Empirical.ColorLayer
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Unweighted spatial averages

Taking a mean over anchors before evaluating a test is equivalent
to evaluating the raw sum of placed observables and dividing by the
number of anchors. The colors are bookkeeping only.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace BigOperators

namespace TNLean.PEPS.Approximation.Empirical

variable {V W A C Z : Type} [Fintype V] [LinearOrder V] [Fintype W] [DecidableEq W]
  [Fintype A] [Fintype C] [DecidableEq C] [DecidableEq Z]
  {q d R : ℕ} {G : SimpleGraph V} {w : A → W ↪ V}
  {ρ : Matrix (V → Fin d) (V → Fin d) ℂ} {τ : Matrix (W → Fin q) (W → Fin q) ℂ}
  {e : Fin q × Z ≃ Fin d}

/-- The labelled sample marginal on each placement, in dual form.
This is an equality of finite-state expectations. -/
def HasMarginals (e : Fin q × Z ≃ Fin d) (w : A → W ↪ V)
    (ρ : Matrix (V → Fin d) (V → Fin d) ℂ) (τ : Matrix (W → Fin q) (W → Fin q) ℂ) : Prop :=
  ∀ a (P : Matrix (W → Fin q) (W → Fin q) ℂ),
    (Sheet.extend e (placeAlong (X := Qudits V q) (w a) P) * ρ).trace = (P * τ).trace

/-- Mean of the labelled reduced density matrices. -/
noncomputable def mean (w : A → W ↪ V) (ψ : EuclideanSpace ℂ (V → Fin q)) :
    Matrix (W → Fin q) (W → Fin q) ℂ :=
  𝔼 a, (regionState (X := Qudits V q) ψ (Finset.univ.map (w a))).submatrix
    (windowConfigEquiv (X := Qudits V q) (w a)) (windowConfigEquiv (X := Qudits V q) (w a))

theorem mean_pairing (w : A → W ↪ V) (ψ : EuclideanSpace ℂ (V → Fin q))
    (P : Matrix (W → Fin q) (W → Fin q) ℂ) :
    (Fintype.card A : ℂ) * (P * mean w ψ).trace =
      ⟪ψ, toEuclideanLin (∑ a, placeAlong (X := Qudits V q) (w a) P) ψ⟫_ℂ := by
  rw [mean, ← nsmul_eq_mul, ← trace_smul, ← Matrix.mul_smul, Fintype.card_smul_expect,
    Matrix.mul_sum, trace_sum]
  simp only [map_sum, LinearMap.sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun a _ ↦ patch_trace (w a) (ψ := ψ) rfl P

theorem HasMarginals.sum (h : HasMarginals e w ρ τ)
    (P : Matrix (W → Fin q) (W → Fin q) ℂ) :
    (Fintype.card A : ℂ) * (P * τ).trace =
      (Sheet.extend e (∑ a, placeAlong (X := Qudits V q) (w a) P) * ρ).trace := by
  rw [Sheet.extend_sum, Matrix.sum_mul, trace_sum]
  simp only [h _ _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem Coloring.error_sum (F : Coloring G w C R) (h : HasMarginals e w ρ τ)
    (ψ : EuclideanSpace ℂ (V → Fin q))
    (P : Matrix (W → Fin q) (W → Fin q) ℂ) (hp : IsStarProjection P) :
    (Fintype.card A : ℂ) * (P * (mean w ψ - τ)).trace =
      ∑ c, (⟪ψ, toEuclideanLin (F.layer c P hp).data.hamiltonian ψ⟫_ℂ -
        (Sheet.extend e (F.layer c P hp).data.hamiltonian * ρ).trace) := by
  rw [mul_sub, trace_sub, mul_sub, mean_pairing, h.sum, ← F.sum_layers P hp]
  simp only [
    map_sum, LinearMap.sum_apply, inner_sum, Sheet.extend_sum, Matrix.sum_mul, trace_sum,
    Finset.sum_sub_distrib]

end TNLean.PEPS.Approximation.Empirical
