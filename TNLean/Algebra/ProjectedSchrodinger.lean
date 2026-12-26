/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Conservation laws of the projected Schrödinger equation

The time-dependent variational principle replaces the Schrödinger equation on a manifold of states
by `i ψ' = P H ψ`, where `P` is the orthogonal projection onto the tangent space at `ψ`, so that `P`
depends on the time. The energy `⟨ψ, H ψ⟩` is conserved. So is `⟨ψ, K ψ⟩` for every self-adjoint
`K` that commutes with `H` and for which `K ψ` lies in the tangent space, that is, for which the
symmetry `exp (i s K)` moves the state inside the manifold to first order. For `K = 1` this is the
norm, if `ψ` itself lies in the tangent space.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section III, line 677]
-/

@[expose] public section

open scoped InnerProductSpace

namespace ProjectedSchrodinger

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H K : E →L[ℂ] E} {P : ℝ → E →L[ℂ] E} {ψ : ℝ → E}

/-- A solution of `i ψ' = P H ψ`. Of the orthogonal projections `P t` only the symmetry is used. -/
structure IsSolution (H : E →L[ℂ] E) (P : ℝ → E →L[ℂ] E) (ψ : ℝ → E) : Prop where
  symmetric (t : ℝ) : (P t).IsSymmetric
  hasDerivAt (t : ℝ) : HasDerivAt ψ (-Complex.I • P t (H (ψ t))) t

private lemma hasDerivAt_expectation (h : IsSolution H P ψ) (hK : K.IsSymmetric) (t : ℝ) :
    HasDerivAt (fun s ↦ (⟪ψ s, K (ψ s)⟫_ℂ).re) (2 * (⟪P t (K (ψ t)), H (ψ t)⟫_ℂ).im) t := by
  have h1 := (h.hasDerivAt t).inner ℂ ((K.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (h.hasDerivAt t))
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv ?_
  have hK' (x y : E) : ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := hK x y
  have hP (x y : E) : ⟪P t x, y⟫_ℂ = ⟪x, P t y⟫_ℂ := h.symmetric t x y
  change (⟪ψ t, K (-Complex.I • P t (H (ψ t)))⟫_ℂ +
    ⟪-Complex.I • P t (H (ψ t)), K (ψ t)⟫_ℂ).re = _
  rw [← inner_conj_symm (-Complex.I • P t (H (ψ t))), ← hK', inner_smul_right, ← hP]
  simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im]
  ring

/-- An expectation value with the derivative zero is constant. -/
private lemma expectation_const (hK : K.IsSymmetric)
    (hd : ∀ t, HasDerivAt (fun s ↦ (⟪ψ s, K (ψ s)⟫_ℂ).re) 0 t) (s t : ℝ) :
    ⟪ψ s, K (ψ s)⟫_ℂ = ⟪ψ t, K (ψ t)⟫_ℂ := by
  have him (t : ℝ) : (⟪ψ t, K (ψ t)⟫_ℂ).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [inner_conj_symm]
    exact hK _ _
  exact Complex.ext (is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) s t) ((him s).trans (him t).symm)

/-- **Conservation of a symmetry in the tangent space.** If `K` commutes with `H` and `K ψ` lies in
the range of the projection at all times, then `⟨ψ, K ψ⟩` is constant.
Source: CPGSV21, line 677. -/
theorem IsSolution.expectation_eq (h : IsSolution H P ψ) (hH : H.IsSymmetric)
    (hK : K.IsSymmetric) (hKH : Commute K H) (hT : ∀ t, P t (K (ψ t)) = K (ψ t)) (s t : ℝ) :
    ⟪ψ s, K (ψ s)⟫_ℂ = ⟪ψ t, K (ψ t)⟫_ℂ := by
  refine expectation_const hK (fun t ↦ (hasDerivAt_expectation h hK t).congr_deriv ?_) s t
  have hK' (x y : E) : ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := hK x y
  have hH' (x y : E) : ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ := hH x y
  have h1 : starRingEnd ℂ ⟪K (ψ t), H (ψ t)⟫_ℂ = ⟪K (ψ t), H (ψ t)⟫_ℂ := by
    rw [inner_conj_symm, hH', hK']
    exact congrArg _ (DFunLike.congr_fun hKH.eq.symm (ψ t))
  rw [hT, Complex.conj_eq_iff_im.mp h1, mul_zero]

/-- **Conservation of the energy.** Source: CPGSV21, line 677. -/
theorem IsSolution.energy_eq (h : IsSolution H P ψ) (hH : H.IsSymmetric) (s t : ℝ) :
    ⟪ψ s, H (ψ s)⟫_ℂ = ⟪ψ t, H (ψ t)⟫_ℂ := by
  refine expectation_const hH (fun t ↦ (hasDerivAt_expectation h hH t).congr_deriv ?_) s t
  have h1 : starRingEnd ℂ ⟪P t (H (ψ t)), H (ψ t)⟫_ℂ = ⟪P t (H (ψ t)), H (ψ t)⟫_ℂ := by
    rw [inner_conj_symm]
    exact (h.symmetric t _ _).symm
  rw [Complex.conj_eq_iff_im.mp h1, mul_zero]

/-- The norm is conserved if the state lies in the tangent space. -/
theorem IsSolution.norm_eq (h : IsSolution H P ψ) (hH : H.IsSymmetric)
    (hT : ∀ t, P t (ψ t) = ψ t) (s t : ℝ) : ‖ψ s‖ = ‖ψ t‖ := by
  have h1 := h.expectation_eq (K := 1) hH (fun _ _ ↦ rfl) (Commute.one_left H) hT s t
  simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h1)

end ProjectedSchrodinger
