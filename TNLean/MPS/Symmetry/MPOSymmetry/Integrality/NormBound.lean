/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Perron–Frobenius dimensions bound the norms of symmetry operators

If operators `x_a` satisfy `‖x_a‖² ≤ ∑_c N_{a* a}^c ‖x_c‖`, as they do when `x_a† x_a` is the
fusion product of `a*` and `a` up to factors of norm one, then `‖x_a‖ ≤ d_a`. Hence the squared
entries of `x_a` on a space of dimension `n` sum to at most `d_a² n`.

## Main results

* `MPOTensor.IsFusionRing.le_perronFrobeniusDim_of_sq_le`.
* `MPOTensor.sum_norm_sq_apply_le`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace MPOTensor

/-- Nonnegative numbers with `t_a² ≤ ∑_c N_{a* a}^c t_c` are at most the Perron–Frobenius
dimensions. The largest ratio `ρ = t_a / d_a` satisfies `ρ² d_a² ≤ ρ d_a²`. -/
theorem IsFusionRing.le_perronFrobeniusDim_of_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι} (hN : IsFusionRing N e dual) {t : ι → ℝ}
    (h0 : ∀ a, 0 ≤ t a) (ht : ∀ a, t a ^ 2 ≤ ∑ c, (N (dual a) a c : ℝ) * t c) (a : ι) :
    t a ≤ perronFrobeniusDim N a := by
  have hpos := hN.perronFrobeniusDim_pos
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun b => t b / perronFrobeniusDim N b)
    ⟨e, Finset.mem_univ e⟩
  set ρ := t m / perronFrobeniusDim N m
  have hρ : ∀ b, t b ≤ ρ * perronFrobeniusDim N b := fun b =>
    (div_le_iff₀ (hpos b)).1 (hm b (Finset.mem_univ b))
  have hρ0 : 0 ≤ ρ := div_nonneg (h0 m) (hpos m).le
  have hmm : t m = ρ * perronFrobeniusDim N m := (div_mul_cancel₀ _ (hpos m).ne').symm
  have h1 : t m ^ 2 ≤ ρ * perronFrobeniusDim N m ^ 2 :=
    calc t m ^ 2 ≤ ∑ c, (N (dual m) m c : ℝ) * (ρ * perronFrobeniusDim N c) :=
          (ht m).trans <| Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (hρ c) (Nat.cast_nonneg _)
      _ = ρ * ∑ c, (N (dual m) m c : ℝ) * perronFrobeniusDim N c := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      _ = ρ * perronFrobeniusDim N m ^ 2 := by
          rw [← hN.isFusionCharacter_perronFrobeniusDim.2, hN.perronFrobeniusDim_dual, sq]
  have hρ1 : ρ ≤ 1 := by
    by_contra! hlt
    rw [hmm, mul_pow] at h1
    have := le_of_mul_le_mul_right h1 (pow_pos (hpos m) 2)
    nlinarith
  exact (hρ a).trans (mul_le_of_le_one_left (hpos a).le hρ1)

/-- The squared entries of an operator of norm at most `t` on a space of dimension `n` sum to at
most `t² n`. -/
theorem sum_norm_sq_apply_le {H : Type*} [Fintype H] [DecidableEq H] {M : Matrix H H ℂ} {t : ℝ}
    (h : ‖M‖ ≤ t) : ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ t ^ 2 * Fintype.card H := by
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, ‖M i j‖ ^ 2 ≤ ∑ _j : H, t ^ 2 := Finset.sum_le_sum fun j _ => by
        have := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j 1)
        rw [PiLp.norm_single, norm_one, mul_one] at this
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (this.trans h) 2
        rw [EuclideanSpace.norm_sq_eq] at h2
        simpa using h2
    _ = t ^ 2 * Fintype.card H := by simp [mul_comm]

end MPOTensor
