/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Sharp overlap after an approximate projection

For a mixture with weight `P` on the target line, applying an operator
within `ε` of the line projector loses at most the fraction `ε²/P`
of the output weight. Compare eq. `hg` in Hastings, arXiv:0705.2024v4,
lines 315–331. The proof optimizes a single real scalar shared by the
whole mixture.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

variable {N : Type*} [Fintype N]

private theorem proj_distance_le {Ω : EuclideanSpace ℂ N} (hΩ : ‖Ω‖ = 1)
    (v : EuclideanSpace ℂ N) (a : ℂ) (t : ℝ) :
    t * (‖v‖ ^ 2 + ‖a‖ ^ 2 - ‖v - a • Ω‖ ^ 2) - t ^ 2 * ‖a‖ ^ 2 ≤
      ‖⟪Ω, v⟫_ℂ‖ ^ 2 := by
  have he : ‖v - ((t : ℂ) * a) • Ω‖ ^ 2 - ‖⟪Ω, v - ((t : ℂ) * a) • Ω⟫_ℂ‖ ^ 2 =
      ‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_sub_normSq_inner_eq hΩ,
      EuclideanSpace.norm_sq_sub_normSq_inner_eq hΩ, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hΩ]
    simp only [RCLike.ofReal_one, one_pow, mul_one, sub_smul]
    congr 2; abel
  have h : ‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2 ≤ ‖v - ((t : ℂ) * a) • Ω‖ ^ 2 :=
    he ▸ sub_le_self _ (sq_nonneg _)
  rw [@norm_sub_sq ℂ, inner_smul_right, mul_assoc, show RCLike.re ((t : ℂ) * (a * ⟪v, Ω⟫_ℂ)) =
      t * RCLike.re (a * ⟪v, Ω⟫_ℂ) from Complex.re_ofReal_mul _ _, norm_smul,
    hΩ, mul_one, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, hΩ, mul_one]
  linarith only [h]

/-- **Overlap bound for a weighted family.** Write `T` for its squared
norm, and `P` for the squared norm of the target coefficients. If the
weighted squared error is at most `E`, then the target overlap is at
least `(1-E/P)T`, and the output has positive weight if `E < P`. -/
theorem overlap_ge_of_weighted_error {Ω : EuclideanSpace ℂ N} (hΩ : ‖Ω‖ = 1)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → EuclideanSpace ℂ N)
    (a : ι → ℂ) (hw : ∀ i, 0 ≤ w i)
    {P E : ℝ} (hp : ∑ i, w i * ‖a i‖ ^ 2 = P) (hp₀ : 0 < P)
    (he : ∑ i, w i * ‖v i - a i • Ω‖ ^ 2 ≤ E) :
    (E < P → 0 < ∑ i, w i * ‖v i‖ ^ 2) ∧
      (1 - E / P) * ∑ i, w i * ‖v i‖ ^ 2 ≤ ∑ i, w i * ‖⟪Ω, v i⟫_ℂ‖ ^ 2 := by
  let T := ∑ i, w i * ‖v i‖ ^ 2
  let R := ∑ i, w i * ‖⟪Ω, v i⟫_ℂ‖ ^ 2
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  have htr : R ≤ T := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      simpa [hΩ] using norm_inner_le_norm (𝕜 := ℂ) Ω (v i)) 2
  have h (t : ℝ) (ht : 0 ≤ t) : t * (T + P - E) - t ^ 2 * P ≤ R := by
    have hsum : t * (T + P - ∑ i, w i * ‖v i - a i • Ω‖ ^ 2) - t ^ 2 * P ≤ R := by
      rw [← hp]
      unfold T R
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        linarith only [mul_le_mul_of_nonneg_left (proj_distance_le hΩ (v i) (a i) t) (hw i)]
    linarith only [hsum, mul_le_mul_of_nonneg_left he ht]
  constructor
  · intro he'
    let t := (P - E) / (2 * P)
    have ht : 0 < t := div_pos (sub_pos.mpr he') (by positivity)
    have heq : t * (P - E) - t ^ 2 * P = t * ((P - E) / 2) := by
      unfold t; field_simp; ring
    have h₁ := (h t ht.le).trans htr
    have h₂ := mul_pos ht (half_pos (sub_pos.mpr he'))
    change 0 < T
    linarith only [h₁, h₂, heq, mul_nonneg ht.le hT]
  · refine le_trans ?_ (h (T / P) (div_nonneg hT hp₀.le))
    change (1 - E / P) * T ≤ _
    exact le_of_eq (by field_simp; ring)

/-- **Projector bootstrap with coefficient one.** A trace-one mixture
of input overlap `P` yields normalized overlap at least `1-ε²/P`.
No positivity or self-adjointness of the approximant is needed.
Project strengthening of Hastings, arXiv:0705.2024v4, eq. `hg`. -/
theorem overlap_ge_of_projector_error [DecidableEq N] {Ω : EuclideanSpace ℂ N} (hΩ : ‖Ω‖ = 1)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (ψ : ι → EuclideanSpace ℂ N)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i * ‖ψ i‖ ^ 2 = 1) {P ε : ℝ}
    (hp : ∑ i, w i * ‖⟪Ω, ψ i⟫_ℂ‖ ^ 2 = P) (hp₀ : 0 < P) {O : Matrix N N ℂ}
    (hO : ‖O - vecMulVec Ω.ofLp (star Ω.ofLp)‖ ≤ ε) :
    (ε ^ 2 < P → 0 < ∑ i, w i * ‖toEuclideanLin O (ψ i)‖ ^ 2) ∧
      (1 - ε ^ 2 / P) * ∑ i, w i * ‖toEuclideanLin O (ψ i)‖ ^ 2 ≤
        ∑ i, w i * ‖⟪Ω, toEuclideanLin O (ψ i)⟫_ℂ‖ ^ 2 := by
  refine overlap_ge_of_weighted_error hΩ w (fun i ↦ toEuclideanLin O (ψ i))
    (fun i ↦ ⟪Ω, ψ i⟫_ℂ) hw hp hp₀ ?_
  calc
    _ ≤ ∑ i, ε ^ 2 * (w i * ‖ψ i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← toEuclideanLin_vecMulVec_star_self_apply, ← LinearMap.sub_apply, ← map_sub,
        mul_left_comm, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hO (norm_nonneg _))) 2) (hw i)
    _ = _ := by rw [← Finset.mul_sum, hnorm, mul_one]

end Matrix
