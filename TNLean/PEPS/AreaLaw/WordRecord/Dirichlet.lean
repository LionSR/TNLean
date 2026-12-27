/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
import Mathlib.Analysis.InnerProductSpace.Positive
import QICLean.Analysis.Norm.ApproximateProjector

/-!
# Dirichlet inequality for real observables of orthogonal records

The positive operator `H - E I - Δ (I - |Ω⟩⟨Ω|)` annihilates the ground vector.
Its matrix of expectations between the components of `Ω` therefore has zero
row sums. Applying positivity to the superposition with coefficients `f`
bounds the variance of `f` in terms of its squared differences.
-/

@[expose] public section

open Finset Matrix ManyBody
open scoped InnerProductSpace ComplexOrder

namespace WordRecord

variable {U N : Type*} [Fintype U] [Fintype N] [DecidableEq N]
  {ψ : U → EuclideanSpace ℂ N} {Ω : EuclideanSpace ℂ N} {H : Matrix N N ℂ} {E Δ : ℝ}

private theorem dirichlet_nonpos (hH : H.PosSemidef)
    (hz : toEuclideanLin H (∑ u, ψ u) = 0) (f : U → ℝ) :
    ∑ u, ∑ v, (⟪ψ u, toEuclideanLin H (ψ v)⟫_ℂ).re * (f u - f v) ^ 2 ≤ 0 := by
  let K (u v) := (⟪ψ u, toEuclideanLin H (ψ v)⟫_ℂ).re
  have hc (u v) : K v u = K u v := by
    unfold K
    rw [← isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian (ψ v) (ψ u),
      ← inner_conj_symm, Complex.conj_re]
  have hr : ∑ u, ∑ v, K u v * (f u) ^ 2 = 0 := by
    refine sum_eq_zero fun u _ ↦ ?_
    unfold K
    rw [← sum_mul, ← Complex.re_sum, ← inner_sum, ← map_sum, hz, inner_zero_right, Complex.zero_re,
      zero_mul]
  have hp := (isPositive_toEuclideanLin_iff.mpr hH).re_inner_nonneg_right
    (∑ u, (f u : ℂ) • ψ u)
  rw [RCLike.re_to_complex] at hp
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.re_sum, Complex.conj_ofReal, Complex.re_ofReal_mul] at hp
  have he (u v) : K u v * (f u - f v) ^ 2 =
      K u v * f u ^ 2 + K v u * f v ^ 2 - 2 * (f u * (f v * K v u)) := by
    rw [hc u v]
    ring
  change ∑ u, ∑ v, K u v * (f u - f v) ^ 2 ≤ 0
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [sum_comm (f := fun u v ↦ K v u * f v ^ 2), hr, zero_add, sub_nonpos]
  exact mul_nonneg (by norm_num) hp

/-- The gap times twice the variance is bounded by the signed Dirichlet form.
No sign condition is imposed on the off-diagonal entries. -/
theorem gap_mul_variation_sq_le (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1)
    (hg : IsGapped H E Δ) (hl : groundSpace H E = Submodule.span ℂ {Ω})
    (hs : ∑ u, ψ u = Ω) (ho : Pairwise fun u v ↦ ⟪ψ u, ψ v⟫_ℂ = 0) (f : U → ℝ) :
    Δ * (∑ u, ∑ v, ‖ψ u‖ ^ 2 * ‖ψ v‖ ^ 2 * (f u - f v) ^ 2) ≤
      -(∑ u, ∑ v, (⟪ψ u, toEuclideanLin H (ψ v)⟫_ℂ).re * (f u - f v) ^ 2) := by
  classical
  let B := H - (E : ℂ) • 1 - (Δ : ℂ) • (1 - vecMulVec Ω.ofLp (star Ω.ofLp))
  have hz : toEuclideanLin B (∑ u, ψ u) = 0 := by
    have he : toEuclideanLin H Ω = (E : ℂ) • Ω :=
      mem_groundSpace_iff.mp (hl ▸ Submodule.mem_span_singleton_self Ω)
    simp only [hs, B, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      toLpLin_one, LinearMap.id_apply, toEuclideanLin_vecMulVec_star_self_apply,
      inner_self_eq_norm_sq_to_K, hΩ, he]
    simp
  have hi (u) : ⟪Ω, ψ u⟫_ℂ = (‖ψ u‖ ^ 2 : ℝ) := by
    rw [← hs, sum_inner, sum_eq_single_of_mem u (mem_univ _) (fun v _ hv ↦ ho hv),
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have he (u v) : (⟪ψ u, toEuclideanLin B (ψ v)⟫_ℂ).re * (f u - f v) ^ 2 =
      (⟪ψ u, toEuclideanLin H (ψ v)⟫_ℂ).re * (f u - f v) ^ 2 +
      Δ * (‖ψ u‖ ^ 2 * ‖ψ v‖ ^ 2 * (f u - f v) ^ 2) := by
    by_cases h : u = v
    · simp [h]
    have hi' : ⟪ψ u, Ω⟫_ℂ = (‖ψ u‖ ^ 2 : ℝ) := by
      rw [← inner_conj_symm, hi, Complex.conj_ofReal]
    simp only [B, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply, toEuclideanLin_vecMulVec_star_self_apply, inner_sub_right,
      inner_smul_right, ho h, hi, hi', Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.zero_re]
    ring
  have h := dirichlet_nonpos (hg.posSemidef_sub_smul_one hH hΩ hl) hz f
  change ∑ u, ∑ v, (⟪ψ u, toEuclideanLin B (ψ v)⟫_ℂ).re * (f u - f v) ^ 2 ≤ 0 at h
  simp_rw [he, sum_add_distrib, ← mul_sum] at h
  linarith only [h]

end WordRecord
