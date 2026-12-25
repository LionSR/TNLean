/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.BlockSum.OverlappingBlockOverlap
public import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockError
import TNLean.MPS.Preparation.BlockSum.NonNormalFixedPoint

/-!
# Shared steps of the block-sum error estimates

Three steps shared by the final error estimates of the repeated and the overlapping block sums
(`RepeatedSecondOrderBlockError`, `OverlappingBlockStates`), following Malz, Styliaris, Wei and
Cirac, *Preparation of matrix product states with log-depth quantum circuits*,
arXiv:2307.01696, Supplemental Material, proof of Lemma 1'(ii):

* `MPSTensor.norm_lt_one_of_exp_neg_div_correlationLength_lt_one`: a rate `e^{-γ/ξ} < 1` forces
  `|λ₂| < 1`.
* `MPSTensor.sum_add_le_mul_exp`: bounds `a_p ≤ C_p u e^{C_p u}` and `η ≤ K u` add up to one bound
  of the same shape.
* `MPSTensor.exists_abs_norm_div_sqrt_sq_sub_one_le`: the relative norm of a combination of block
  states is exponentially close to one.

The last result belongs beside `exists_abs_sum_norm_sq_sum_mpv_sub_le` in
`OverlappingBlockOverlap`, and moves there once the open revision of that file has merged.
-/

@[expose] public section

open MPTensor
open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
  InnerProductSpace

namespace MPSTensor

variable {d b : ℕ} {Dj : Fin b → ℕ} {Aj : (j : Fin b) → MPSTensor d (Dj j)}

/-- If `|λ₂|` is at least one, so is the rate `e^{-γ/ξ}`. -/
theorem norm_lt_one_of_exp_neg_div_correlationLength_lt_one {lam₂ : ℂ} {γ : ℝ}
    (hγ0 : 0 < γ) (hx1 : Real.exp (-γ / correlationLength lam₂) < 1) : ‖lam₂‖ < 1 :=
  lt_of_not_ge fun hl => hx1.not_ge <| by
    rw [neg_div_correlationLength]; exact Real.one_le_exp (mul_nonneg hγ0.le (Real.log_nonneg hl))

/-- Bounds `a_p ≤ C_p u e^{C_p u}` and `η ≤ K u` add up to
`∑_p a_p + η ≤ C u e^{C u}` with `C = ∑_p C_p + K`. -/
theorem sum_add_le_mul_exp {κ : Type*} [Fintype κ] {C a : κ → ℝ} {K u η : ℝ}
    (hC : ∀ p, 0 ≤ C p) (hK : 0 ≤ K) (hu : 0 ≤ u)
    (ha : ∀ p, a p ≤ C p * u * Real.exp (C p * u)) (hη : η ≤ K * u) :
    ∑ p, a p + η ≤ (∑ p, C p + K) * u * Real.exp ((∑ p, C p + K) * u) := by
  have hS : 0 ≤ ∑ p, C p + K := add_nonneg (Finset.sum_nonneg fun p _ => hC p) hK
  have hle (p) : C p ≤ ∑ p, C p + K :=
    le_add_of_le_of_nonneg (Finset.single_le_sum (fun p _ => hC p) (Finset.mem_univ p)) hK
  calc _ ≤ ∑ p, C p * u * Real.exp ((∑ p, C p + K) * u) +
        K * u * Real.exp ((∑ p, C p + K) * u) :=
        add_le_add (Finset.sum_le_sum fun p _ => (ha p).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hle p) hu)) (mul_nonneg (hC p) hu)))
          (hη.trans (le_mul_of_one_le_right (mul_nonneg hK hu)
            (Real.one_le_exp (mul_nonneg hS hu))))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul]

/-- **The relative norm of a combination of block states.** In the setting of
`exists_abs_sum_norm_sq_sum_mpv_sub_le`, a vector `φ = ∑ⱼ βⱼ |φ_N(A_j)⟩` with `β ≠ 0` satisfies
`|(‖φ‖ / (∑ⱼ |βⱼ|²)^{1/2})² - 1| ≤ K e^{-γ N/ξ}`. -/
theorem exists_abs_norm_div_sqrt_sq_sub_one_le
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    {lam₂ : ℂ} (hl : ‖lam₂‖ < 1)
    (hlam : ∀ j μ', Module.End.HasEigenvalue (Kraus.mapLM (Aj j)) μ' →
      μ' ≠ 1 → ‖μ'‖ ≤ ‖lam₂‖)
    (hmix : ∀ j j', j ≠ j' → ∀ μ', Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' →
      ‖μ'‖ ≤ ‖lam₂‖)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : Fin b → ℂ, β ≠ 0 → ∀ (N : ℕ) (φ : MPVSpace (Fin d) N),
      (∀ s, φ s = ∑ j, β j * mpv (Aj j) s) →
      |(‖φ‖ / Real.sqrt (∑ j, ‖β j‖ ^ 2)) ^ 2 - 1| ≤
        K * Real.exp (-γ / correlationLength lam₂) ^ N := by
  obtain ⟨K, hK, h⟩ := exists_abs_sum_norm_sq_sum_mpv_sub_le hN hA hσ htr hfix hl hlam hmix hγ0 hγ
  refine ⟨K, hK, fun β hβ N φ hφ => ?_⟩
  have hB : 0 < ∑ j, ‖β j‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hβ
  have h := h _ β (norm_le_sqrt_sum_norm_sq β) N
  rw [Real.sq_sqrt hB.le] at h
  rw [div_pow, Real.sq_sqrt hB.le, div_sub_one hB.ne', abs_div, abs_of_pos hB, div_le_iff₀ hB,
    EuclideanSpace.norm_sq_eq]
  simp only [hφ]
  linarith only [h]

end MPSTensor
