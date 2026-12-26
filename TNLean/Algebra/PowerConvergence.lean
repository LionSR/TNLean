/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.FixedPoint.MeanErgodic.FixedPointProjection
import QICLean.Spectral.Radius.PowerDecay
import QICLean.Spectral.Eigenvalue.EigenspaceMap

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
* `tendsto_pow_rankOne_of_simpleEigenvalue_one` — if the eigenvalue one is simple and all others are
  strictly inside the unit disk, the powers converge to the projection onto its eigenvector.
* `mul_fixedPointProj` and `fixedPointProj_mul` — a trace-preserving map and its fixed-point
  projection satisfy the hypotheses.
-/

public section

open Filter
open scoped NNReal ENNReal Topology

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

/-- Power iteration of any finite-dimensional complex operator with algebraically simple
eigenvalue one and all other eigenvalues strictly inside the open unit disk converges to its
rank-one spectral projection `x ↦ φ x • R`. -/
theorem tendsto_pow_rankOne_of_simpleEigenvalue_one
    (M : V →ₗ[ℂ] V) (hSimple : M.charpoly.rootMultiplicity 1 = 1)
    (hSpec : ∀ z : ℂ, Module.End.HasEigenvalue M z → z ≠ 1 → ‖z‖ < 1)
    {R : V} (hMR : M R = R) {φ : V →ₗ[ℂ] ℂ} (hφM : φ.comp M = φ) (hpair : φ R = 1) (x : V) :
    Tendsto (fun n : ℕ ↦ (M ^ n) x) atTop (𝓝 (φ x • R)) := by
  have hRne : R ≠ 0 := by rintro rfl; simp at hpair
  have : Nontrivial V := ⟨⟨R, 0, hRne⟩⟩
  let P : Module.End ℂ V := φ.smulRight R
  have hφ (v : V) : φ (M v) = φ v := LinearMap.congr_fun hφM v
  have hev : ∀ ν : ℂ, Module.End.HasEigenvalue (M - P) ν → ‖ν‖ < 1 := by
    intro ν hν
    obtain ⟨v, hv, hv0⟩ := hν.exists_hasEigenvector
    have hQv : M v - φ v • R = ν • v := Module.End.mem_eigenspace_iff.mp hv
    rcases eq_or_ne ν 0 with rfl | hν0
    · simp
    have hφv : φ v = 0 := by
      have h := congrArg φ hQv
      rw [map_sub, map_smul, hpair, hφ, smul_eq_mul, mul_one, sub_self, map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hν0
    have hMv : M v = ν • v := by rw [← hQv, hφv, zero_smul, sub_zero]
    refine hSpec ν (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hMv, hv0⟩) ?_
    rintro rfl
    have hgen : v ∈ Module.End.maxGenEigenspace M 1 :=
      Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hMv)
    rw [← LinearMap.span_singleton_eq_maxGenEigenspace_one_of_simple M R hRne hMR hSimple] at hgen
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hgen
    rw [map_smul, hpair, smul_eq_mul, mul_one] at hφv
    exact hv0 (by rw [hφv, zero_smul])
  obtain ⟨C, r, -, hr0, hr1, hbound⟩ := exists_norm_pow_sub_le_of_spectralRadius_lt_one
    (E := M) (P := P) (LinearMap.ext fun v ↦ by simp [P, hMR])
    (LinearMap.ext fun v ↦ by simp [P, hφ]) (LinearMap.ext fun v ↦ by simp [P, hpair])
    (spectralRadius_lt_one_of_eigenvalues_lt_one _ hev)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (Module.End.toContinuousLinearMap V (M ^ n - P)).le_of_opNorm_le (hbound n) x) ?_)
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C).mul_const ‖x‖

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
