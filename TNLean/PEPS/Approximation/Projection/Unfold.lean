/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Fold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Reading an open approximation back on the torus

Unpack a normalized approximation on the four-spin alphabet. The
global phase and normalization are kept as a single scalar that
the later coherent sum can absorb at its root.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

namespace Fold

variable {q m : ℕ} [NeZero m] {C c : ℝ}

/-- The integer cap avoids any choice of an edge attaining the maximum. -/
noncomputable def cap (C c : ℝ) (m : ℕ) : ℕ := ⌊C * (m : ℝ) ^ c⌋₊ + 1

theorem unpack_approximation {Ω : Ket (Site (2 * m)) q}
    (h : HasPEPSApproximation C c m (q ^ 4) (ket m q Ω)) :
    ∃ (A : Tensor (squareLatticeGraph m m) (q ^ 4)) (a : ℂ) (ψ : Ket (Site (2 * m)) q),
      (∀ l, A.bondDim l ≤ cap C c m) ∧ (∀ σ, ψ σ = a * pepsVector A (pack m q σ)) ∧
      ‖ψ‖ = 1 ∧ ‖ψ - Ω‖ ≤ (m : ℝ)⁻¹ := by
  obtain ⟨A, -, hD, hne, θ, he⟩ := h
  let b : ℂ := (‖pepsVector A‖⁻¹ : ℝ)
  let t := Complex.exp ((θ : ℂ) * Complex.I)
  let v := t⁻¹ • (b • pepsVector A)
  have ht : ‖t‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  refine ⟨A, t⁻¹ * b, (ket m q).symm v, fun l ↦ ?_, fun σ ↦ ?_, ?_, ?_⟩
  · exact Nat.le_succ_of_le (Nat.le_floor (hD l))
  · rw [unpack_apply, show v = (t⁻¹ * b) • pepsVector A from (mul_smul ..).symm]
    rfl
  · have hv : ‖b • pepsVector A‖ = 1 := by
      unfold b
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    unfold v
    rw [LinearIsometryEquiv.norm_map, norm_smul, hv, norm_inv, ht,
      inv_one, mul_one]
  · have hn : t ≠ 0 := Complex.exp_ne_zero _
    rw [← (ket m q).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
    have hv : v - ket m q Ω = t⁻¹ • (b • pepsVector A - t • ket m q Ω) := by
      rw [smul_sub, inv_smul_smul₀ hn]
    rw [hv, norm_smul, norm_inv, ht, inv_one, one_mul]
    exact he

end Fold

end TNLean.PEPS.Approximation.Projection
