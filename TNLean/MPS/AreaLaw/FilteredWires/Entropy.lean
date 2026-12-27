/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Schmidt.MaximalOverlap
public import QICLean.Entropy.Renyi.VonNeumannBound
public import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import Mathlib.Algebra.Order.Chebyshev

/-!
# Rényi entropy from a coherent sector decomposition

For a sector of rank at most one before filtering, the operator Schmidt rank
of the filter bounds the rank afterwards. We sum the trace norms of the
coefficient matrices and divide by the norm of the actual coherent sum.
Orthogonality of the filtered sectors is neither used nor expected.
-/

@[expose] public section

noncomputable section

open Matrix Finset Real
open scoped Matrix ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {m n I : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The rank-sensitive Hilbert–Schmidt comparison for a rectangular cut matrix. -/
theorem traceNorm_le_sqrt_rank (A : Matrix m n ℂ) :
    A.traceNorm ≤ √(A.rank : ℝ) * ‖A.toEuclid‖ := by
  classical
  let h := posSemidef_conjTranspose_mul_self A
  let p := h.isHermitian.eigenvalues
  let S := univ.filter (fun i ↦ p i ≠ 0)
  have hc : S.card = A.rank := by
    rw [← rank_conjTranspose_mul_self A, h.isHermitian.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
  have hs : ∑ i ∈ S, √(p i) = A.traceNorm := by
    rw [traceNorm_eq_sum_sqrt_eigenvalues]
    exact sum_subset (subset_univ _) fun i hi hn ↦ by
      have hp : p i = 0 := by simpa [S] using hn
      exact (congrArg Real.sqrt hp).trans sqrt_zero
  have he : ∑ i ∈ S, √(p i) ^ 2 = ‖A.toEuclid‖ ^ 2 := by
    rw [normSq_toEuclid, h.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp only [Complex.coe_algebraMap, Complex.ofReal_re]
    refine (sum_congr rfl fun i _ ↦ sq_sqrt (h.eigenvalues_nonneg i)).trans ?_
    exact sum_subset (subset_univ _) fun i _ hn ↦ by simpa [S, p] using hn
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i ↦ √(p i))
  rw [hc, hs, he] at hcs
  apply (sq_le_sq₀ (traceNorm_nonneg _) (by positivity)).mp
  rwa [mul_pow, sq_sqrt (Nat.cast_nonneg _)]

variable [DecidableEq m]

/-- At order one half the entropy of the left marginal is twice the logarithm
of the trace norm of the coefficient matrix. -/
theorem renyiEntropy_half (A : Matrix m n ℂ) :
    renyiEntropy (A * Aᴴ) (posSemidef_self_mul_conjTranspose A).isHermitian (1 / 2) =
      2 * log A.traceNorm := by
  rw [renyiEntropy, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num, ← traceNorm_conjTranspose A,
    traceNorm_eq_sum_sqrt_eigenvalues]
  simp only [conjTranspose_conjTranspose]
  congr 2
  let h := (posSemidef_self_mul_conjTranspose A).isHermitian
  change RCLike.re ((h.cfc (fun x ↦ x ^ (1 / 2 : ℝ))).trace) = _
  rw [h.trace_cfc_eq_sum_re]
  simp only [Real.sqrt_eq_rpow]

omit [DecidableEq m] [DecidableEq n] in
/-- The unnormalized coefficient matrix after filtering. -/
def filtered (W : Matrix (m × n) (m × n) ℂ) (ψ : m × n → ℂ) : Matrix m n ℂ :=
  schmidtCoeffMatrix (W *ᵥ ψ)

omit [DecidableEq m] [DecidableEq n] in
/-- Normalize the coherent output, allowing a nonunitary filter. -/
def normalized (A : Matrix m n ℂ) : Matrix m n ℂ :=
  (‖A.toEuclid‖ : ℂ)⁻¹ • A

omit [DecidableEq m] [DecidableEq n] in
theorem filtered_sum [Fintype I] (W : Matrix (m × n) (m × n) ℂ) (v : I → m × n → ℂ) :
    filtered W (∑ i, v i) = ∑ i, filtered W (v i) := by
  change schmidtCoeffMatrix (W.mulVecLin (∑ i, v i)) = _
  rw [map_sum]
  ext a b
  simp [filtered]

omit [DecidableEq m] in
/-- Sum of sector norms, weighted by the square root of the operator Schmidt
rank of the filter. The coefficient matrices can have different supports. -/
theorem traceNorm_filtered_le [Fintype I] (W : Matrix (m × n) (m × n) ℂ)
    (v : I → m × n → ℂ) (hv : ∀ i, schmidtRank (v i) ≤ 1) :
    (filtered W (∑ i, v i)).traceNorm ≤
      √(operatorSchmidtRank W : ℝ) * ∑ i, ‖(filtered W (v i)).toEuclid‖ := by
  rw [filtered_sum, mul_sum]
  refine (traceNorm_sum_le _ _).trans (sum_le_sum fun i _ ↦
    (traceNorm_le_sqrt_rank _).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr ?_)) (norm_nonneg _)))
  exact (schmidtRank_mulVec_le W (v i)).trans ((Nat.mul_le_mul_left _ (hv i)).trans_eq (mul_one _))

omit [DecidableEq n] in
/-- The normalized entropy estimate, with the denominator kept inside the
sector bound. Here `r` bounds one half of the logarithmic operator Schmidt
rank, and `s` controls the sum over all selected sectors. -/
theorem renyiEntropy_le_of_sectors [Fintype I] (W : Matrix (m × n) (m × n) ℂ)
    (v : I → m × n → ℂ) (hv : ∀ i, schmidtRank (v i) ≤ 1)
    (hψ : filtered W (∑ i, v i) ≠ 0) {r s : ℝ}
    (hr : √(operatorSchmidtRank W : ℝ) ≤ exp r)
    (hs : ∑ i, ‖(filtered W (v i)).toEuclid‖ ≤ exp s * ‖(filtered W (∑ i, v i)).toEuclid‖) :
    let A := normalized (filtered W (∑ i, v i))
    renyiEntropy (A * Aᴴ) (posSemidef_self_mul_conjTranspose A).isHermitian (1 / 2) ≤
      2 * (r + s) := by
  classical
  intro A
  let X := filtered W (∑ i, v i)
  have hx : 0 < ‖X.toEuclid‖ := norm_pos_iff.mpr fun h ↦ hψ (by
    ext a b
    exact congrArg (fun y : EuclideanSpace ℂ (m × n) ↦ y (a, b)) h)
  have hA : A.traceNorm = ‖X.toEuclid‖⁻¹ * X.traceNorm := by
    rw [show A = normalized X from rfl, normalized, traceNorm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rw [renyiEntropy_half, hA]
  refine mul_le_mul_of_nonneg_left ((log_le_iff_le_exp
    (mul_pos (inv_pos.mpr hx) ((traceNorm_pos_iff X).mpr hψ))).mpr ?_) (by norm_num)
  rw [inv_mul_le_iff₀ hx, exp_add]
  refine (traceNorm_filtered_le W v hv).trans ?_
  exact (mul_le_mul hr hs (sum_nonneg fun _ _ ↦ norm_nonneg _) (exp_pos _).le).trans_eq
    (by change exp r * (exp s * ‖X.toEuclid‖) = _; ring)

end TNLean.MPS.AreaLaw.FilteredWires

end
