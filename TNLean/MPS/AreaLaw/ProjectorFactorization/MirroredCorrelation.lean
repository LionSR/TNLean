/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Connected correlations with a mirrored observable

For a Schmidt-diagonal contraction `D` one can act from either side of
the cut on the ground vector. This gives a bound on the norm discarded
by each lateral projection. Together with control of the adjoint boundary
operator the connected correlation is linear in the factorization error.
Project strengthening of Hastings, arXiv:0705.2024v4, Lemma 3, lines 627–692.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "T" => toEuclideanCLM (n := ι) (𝕜 := ℂ)

private theorem discard_left_le {D L : Matrix ι ι ℂ} {v : EuclideanSpace ℂ ι}
    (hD : ‖D‖ ≤ 1) (hc : Commute L D) :
    ‖T (1 - L) (T D v)‖ ≤ ‖T (1 - L) v‖ := by
  have h : Commute (1 - L) D := (Commute.one_left _).sub_left hc
  rw [← mul_apply_eq_comp, ← map_mul, h.eq, map_mul, mul_apply_eq_comp]
  exact ((T D).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hD)

/-- The two discarded terms are orthogonal. -/
private theorem discard_both_le {L R : Matrix ι ι ℂ} (hL : IsStarProjection L)
    (v : EuclideanSpace ℂ ι) {ε : ℝ} (hl : ‖T (1 - L) v‖ ≤ ε) (hr : ‖T (1 - R) v‖ ≤ ε) :
    ‖T (1 - L * R) v‖ ≤ Real.sqrt 2 * ε := by
  let x := T (1 - L) v
  let y := T (1 - R) v
  have h : ‖T L y‖ ≤ ε :=
    ((T L).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL.norm_le).trans hr)
  have ho : ⟪x, T L y⟫_ℂ = 0 := by
    have hh : L.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr hL.isSelfAdjoint
    rw [← hh.inner_toEuclideanCLM_left]
    dsimp only [x]
    rw [← mul_apply_eq_comp, ← map_mul, hL.mul_one_sub_self, map_zero]
    simp
  have he : T (1 - L * R) v = x + T L y := by
    rw [show 1 - L * R = 1 - L + L * (1 - R) by rw [Matrix.mul_sub, Matrix.mul_one]; abel,
      map_add, _root_.add_apply, map_mul, mul_apply_eq_comp]
  have hε := (norm_nonneg _).trans hl
  apply le_of_sq_le_sq _ (by positivity)
  rw [he, mul_pow, Real.sq_sqrt zero_le_two, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, ← sq, ← sq]
  change ‖x‖ ≤ ε at hl
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hl 2, pow_le_pow_left₀ (norm_nonneg _) h 2]

/-- **Linear correlation estimate.** Let `DΩ = D'Ω` with each
representative commuting with the projection on the opposite side. An
observable commuting with the boundary contraction has connected
correlation at most `δ+(1+√2)ε`, where `δ` is the adjoint error. -/
theorem norm_correlation_le_of_adjoint {Ω : EuclideanSpace ℂ ι} (hΩ : ‖Ω‖ = 1)
    {B L R A D D' : Matrix ι ι ℂ} {ε δ : ℝ}
    (hB : ‖B‖ ≤ 1) (hL : IsStarProjection L) (hR : IsStarProjection R)
    (hprod : ‖B * L * R - vecMulVec Ω.ofLp (star Ω.ofLp)‖ ≤ ε)
    (hadj : ‖Bᴴ * vecMulVec Ω.ofLp (star Ω.ofLp) - vecMulVec Ω.ofLp (star Ω.ofLp)‖ ≤ δ)
    (hA : ‖A‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hD' : ‖D'‖ ≤ 1)
    (hBA : Commute B A) (hRD : Commute R D) (hLD : Commute L D') (hLR : Commute L R)
    (hw : T D Ω = T D' Ω) :
    ‖⟪Ω, T (A * D) Ω⟫_ℂ - ⟪Ω, T A Ω⟫_ℂ * ⟪Ω, T D Ω⟫_ℂ‖ ≤
      δ + (1 + Real.sqrt 2) * ε := by
  let P := vecMulVec Ω.ofLp (star Ω.ofLp)
  have hp (v : EuclideanSpace ℂ ι) : T P v = ⟪Ω, v⟫_ℂ • Ω :=
    toEuclideanLin_vecMulVec_star_self_apply Ω v
  have hfix : T P Ω = Ω := by rw [hp, inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hb := norm_toEuclideanCLM_mul_sub_le hΩ hadj
  rw [hfix, norm_sub_rev] at hb
  have hr := norm_toEuclideanCLM_one_sub_le hΩ hR hprod
  have hl := norm_toEuclideanCLM_one_sub_le hΩ hL (OB := B * R) (ε := ε)
    (by rwa [Matrix.mul_assoc, ← hLR.eq, ← Matrix.mul_assoc])
  let v := T D Ω
  have hv : ‖v‖ ≤ 1 := ((T D).le_opNorm Ω).trans (by rw [hΩ, mul_one]; exact hD)
  have hx : ‖T (1 - L * R) v‖ ≤ Real.sqrt 2 * ε := by
    apply discard_both_le hL
    · unfold v
      rw [hw]
      exact (discard_left_le hD' hLD).trans hl
    · exact (discard_left_le hD hRD).trans hr
  have hv' : ‖T B v - T P v‖ ≤ (1 + Real.sqrt 2) * ε := by
    have hd : T B v - T P v = T (B * L * R - P) v + T B (T (1 - L * R) v) := by
      have e : B - P = B * L * R - P + B * (1 - L * R) := by
        rw [Matrix.mul_sub B, Matrix.mul_one, ← Matrix.mul_assoc]; abel
      rw [← _root_.sub_apply, ← map_sub, e, map_add, _root_.add_apply, map_mul (T) B,
        mul_apply_eq_comp]
    rw [hd, add_mul, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((T _).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hprod)
    · exact ((T B).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hB).trans hx)
  have e₁ : ⟪Ω, T A (T B v)⟫_ℂ = ⟪T Bᴴ Ω, T A v⟫_ℂ := by
    rw [← mul_apply_eq_comp, ← map_mul, ← hBA.eq, map_mul, mul_apply_eq_comp]
    change ⟪Ω, toEuclideanLin B (T A v)⟫_ℂ = ⟪toEuclideanLin Bᴴ Ω, T A v⟫_ℂ
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have e₂ : ⟪Ω, T A (T P v)⟫_ℂ = ⟪Ω, T A Ω⟫_ℂ * ⟪Ω, T D Ω⟫_ℂ := by
    rw [hp, map_smul, inner_smul_right, mul_comm]
  rw [map_mul, mul_apply_eq_comp, ← e₂]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪Ω, T A (T B v)⟫_ℂ _).trans (add_le_add ?_ ?_)
  · rw [e₁, ← inner_sub_left]
    have hv₁ := ((T A).le_opNorm v).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans hv)
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv₁).trans hb)
  · rw [← inner_sub_right, ← map_sub]
    refine (norm_inner_toEuclideanCLM_le _ _ _).trans ?_
    rw [hΩ, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans hv'

end Matrix
