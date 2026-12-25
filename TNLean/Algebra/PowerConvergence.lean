/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.FixedPoint.MeanErgodic.FixedPointProjection
public import QICLean.Spectral.Radius.PowerDecay

/-!
# Geometric convergence of powers to an idempotent

If `a * p = p`, `p * a = p` and `p * p = p`, then `a ^ n - p = (a - p) ^ n * (1 - p)` for every
`n`, including `n = 0`. For endomorphisms of a finite-dimensional normed space the powers of `a`
therefore converge to `p` geometrically, at every rate above the spectral radius of `a - p`. The
estimate applies to a transfer map and its rank-one fixed-point projection, in any norm on the
matrix space.

## Main statements

* `pow_sub_eq_sub_pow_mul_one_sub` and `sub_pow_eq_pow_sub_of_ne_zero` — the algebraic identities.
* `exists_norm_pow_sub_le_of_spectralRadius_lt` and
  `exists_norm_pow_sub_le_of_spectralRadius_lt_one` — geometric convergence of the powers.
* `mul_fixedPointProj` and `fixedPointProj_mul` — a trace-preserving map and its fixed-point
  projection satisfy the hypotheses.
-/

public section

open scoped NNReal ENNReal

/-- Subtracting an absorbing idempotent from a power: `aⁿ - p = (a - p)ⁿ (1 - p)`. -/
theorem pow_sub_eq_sub_pow_mul_one_sub {R : Type*} [Ring R] {a p : R}
    (hap : a * p = p) (hpa : p * a = p) (hpp : p * p = p) (n : ℕ) :
    a ^ n - p = (a - p) ^ n * (1 - p) := by
  have hpow (n : ℕ) : p * a ^ n = p := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, hpa]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (a - p), mul_assoc, ← ih, pow_succ']
    simp only [sub_mul, mul_sub, hap, hpp, hpow, sub_self, sub_zero]

/-- Subtracting an absorbing idempotent commutes with positive powers. -/
theorem sub_pow_eq_pow_sub_of_ne_zero {R : Type*} [Ring R] {a p : R}
    (hap : a * p = p) (hpa : p * a = p) (hpp : p * p = p) {n : ℕ} (hn : n ≠ 0) :
    (a - p) ^ n = a ^ n - p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_sub_eq_sub_pow_mul_one_sub hap hpa hpp, mul_sub, mul_one, pow_succ, mul_assoc,
    sub_mul a p p, hap, hpp, sub_self, mul_zero, sub_zero]

section PowerConvergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E P : Module.End ℂ V}

/-- The powers of `E` converge in operator norm to an absorbing idempotent `P` at every rate above
the spectral radius of `E - P`. -/
theorem exists_norm_pow_sub_le_of_spectralRadius_lt
    (hEP : E * P = P) (hPE : P * E = P) (hPP : P * P = P) (r : ℝ≥0)
    (h : spectralRadius ℂ (Module.End.toContinuousLinearMap V (E - P)) < (r : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖Module.End.toContinuousLinearMap V (E ^ n - P)‖ ≤ C * (r : ℝ) ^ n := by
  have := FiniteDimensional.completeSpace ℂ V
  obtain ⟨C, hC, hpow⟩ := geometric_bound_of_spectralRadius_lt _ r h
  set K := ‖Module.End.toContinuousLinearMap V (1 - P)‖
  refine ⟨C * (1 + K), by positivity, fun n ↦ ?_⟩
  rw [pow_sub_eq_sub_pow_mul_one_sub hEP hPE hPP, map_mul, map_pow]
  calc _ ≤ C * (r : ℝ) ^ n * (1 + K) :=
        norm_mul_le_of_le (hpow n) (le_add_of_nonneg_left zero_le_one)
    _ = C * (1 + K) * (r : ℝ) ^ n := by ring

/-- If the spectral radius of `E - P` is below one, the powers of `E` converge geometrically in
operator norm to the absorbing idempotent `P`. -/
theorem exists_norm_pow_sub_le_of_spectralRadius_lt_one
    (hEP : E * P = P) (hPE : P * E = P) (hPP : P * P = P)
    (h : spectralRadius ℂ (Module.End.toContinuousLinearMap V (E - P)) < 1) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ n : ℕ,
      ‖Module.End.toContinuousLinearMap V (E ^ n - P)‖ ≤ C * r ^ n := by
  obtain ⟨r, hr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  obtain ⟨C, hC, hbound⟩ := exists_norm_pow_sub_le_of_spectralRadius_lt hEP hPE hPP r hr
  exact ⟨C, r, hC, NNReal.coe_pos.2 (ENNReal.coe_pos.1 (bot_le.trans_lt hr)),
    by exact_mod_cast hr1, hbound⟩

end PowerConvergence

section FixedPointProj

variable {D : ℕ} {E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
  {ρ : Matrix (Fin D) (Fin D) ℂ}

/-- A linear map fixes the range of the projection onto a fixed point: `E P = P`. -/
theorem mul_fixedPointProj (htr : ρ.trace ≠ 0) (hρ : E ρ = ρ) :
    E * fixedPointProj ρ htr = fixedPointProj ρ htr :=
  LinearMap.ext fun X ↦ by simp [fixedPointProj, hρ]

/-- The projection onto a fixed point absorbs a trace-preserving map: `P E = P`. -/
theorem fixedPointProj_mul (htr : ρ.trace ≠ 0) (hE : IsTracePreservingMap E) :
    fixedPointProj ρ htr * E = fixedPointProj ρ htr :=
  LinearMap.ext fun X ↦ by simp [fixedPointProj, hE X]

end FixedPointProj
