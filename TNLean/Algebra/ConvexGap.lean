/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Gap.EigenvalueGap
public import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# Gaps of convex combinations of positive operators

Two positive operators with the same kernel are joined by the straight segment: every convex
combination has that kernel, and the smaller of the two gaps persists.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace LinearMap.IsPositive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {P Q : E →ₗ[ℂ] E} {t : ℝ}

private theorem re_inner_convex (v : E) :
    (⟪v, (((1 - t : ℝ) : ℂ) • P + (t : ℂ) • Q) v⟫_ℂ).re =
      (1 - t) * (⟪v, P v⟫_ℂ).re + t * (⟪v, Q v⟫_ℂ).re := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul]

theorem convex (hP : P.IsPositive) (hQ : Q.IsPositive) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (((1 - t : ℝ) : ℂ) • P + (t : ℂ) • Q).IsPositive :=
  (hP.smul_of_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr ht.2))).add
    (hQ.smul_of_nonneg (Complex.zero_le_real.mpr ht.1))

/-- A convex combination of two positive operators with one kernel has that kernel. -/
theorem ker_convex (hP : P.IsPositive) (hQ : Q.IsPositive)
    (hker : LinearMap.ker P = LinearMap.ker Q) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    LinearMap.ker (((1 - t : ℝ) : ℂ) • P + (t : ℂ) • Q) = LinearMap.ker P := by
  apply le_antisymm
  · intro v hv
    have h := re_inner_convex (P := P) (Q := Q) (t := t) v
    rw [LinearMap.mem_ker.mp hv, inner_zero_right, Complex.zero_re] at h
    have hPv : 0 ≤ (⟪v, P v⟫_ℂ).re := hP.re_inner_nonneg_right v
    have hQv : 0 ≤ (⟪v, Q v⟫_ℂ).re := hQ.re_inner_nonneg_right v
    have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) hPv
    have h₂ := mul_nonneg ht.1 hQv
    rcases ht.1.eq_or_lt with h0 | h0
    · refine LinearMap.mem_ker.mpr (hP.apply_eq_zero_of_re_inner_eq_zero ?_)
      rw [← inner_conj_symm, RCLike.conj_re]
      change (⟪v, P v⟫_ℂ).re = 0
      rw [← h0] at h; linarith
    · rw [hker]
      refine LinearMap.mem_ker.mpr (hQ.apply_eq_zero_of_re_inner_eq_zero ?_)
      rw [← inner_conj_symm, RCLike.conj_re]
      change (⟪v, Q v⟫_ℂ).re = 0
      exact (mul_eq_zero.mp (by linarith)).resolve_left h0.ne'
  · intro v hv
    have hv' : v ∈ LinearMap.ker Q := hker ▸ hv
    simp [LinearMap.mem_ker.mp hv, LinearMap.mem_ker.mp hv']

/-- A common gap of two positive operators with one kernel persists along the segment. -/
theorem forall_hasEigenvalue_convex [FiniteDimensional ℂ E] (hP : P.IsPositive)
    (hQ : Q.IsPositive) (hker : LinearMap.ker P = LinearMap.ker Q) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hP' : ∀ μ : ℂ, Module.End.HasEigenvalue P μ → μ = 0 ∨ (δ : ℂ) ≤ μ)
    (hQ' : ∀ μ : ℂ, Module.End.HasEigenvalue Q μ → μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (((1 - t : ℝ) : ℂ) • P + (t : ℂ) • Q) μ →
      μ = 0 ∨ (δ : ℂ) ≤ μ := by
  refine (hP.convex hQ ht).isSymmetric.forall_hasEigenvalue_of_re_inner fun v hv ↦ ?_
  rw [hP.ker_convex hQ hker ht] at hv
  have h₁ := hP.isSymmetric.mul_norm_sq_le_re_inner_of_forall_hasEigenvalue hP' hv
  have h₂ := hQ.isSymmetric.mul_norm_sq_le_re_inner_of_forall_hasEigenvalue hQ' (hker ▸ hv)
  rw [re_inner_convex]
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left h₂ ht.1]

end LinearMap.IsPositive
