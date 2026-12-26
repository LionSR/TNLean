/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Normalizing a scalar-correct physical factorization

Positive scalar factors disappear after normalizing both states. The tensor
product retains its complete pair of physical indices. Source: SCP10,
arXiv:1001.3807, the physical state comparison in Observation 6.6, lines 1896–1909.

## Coherent families under a uniform physical factorization

A single isometry and a single positive scalar transport every coherent sum
with one fixed unit ancillary state. Source: SCP10, arXiv:1001.3807,
Observation 6.6 and the closure span in Theorem 5.9.
-/

@[expose] public section

section

noncomputable section
open scoped BigOperators
namespace TNLean.PEPS
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The coefficient tensor product, retaining both complete physical registers. -/
def physicalStateProduct (ψ : EuclideanSpace ℂ ι) (ω : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ (ι × κ) := WithLp.toLp 2 (fun p => ψ p.1 * ω p.2)

/-- The Hilbert norm of the coefficient tensor product is multiplicative. -/
theorem norm_physicalStateProduct (ψ : EuclideanSpace ℂ ι) (ω : EuclideanSpace ℂ κ) :
    ‖physicalStateProduct ψ ω‖ = ‖ψ‖ * ‖ω‖ := by
  have h : ‖physicalStateProduct ψ ω‖ ^ 2 = (‖ψ‖ * ‖ω‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, physicalStateProduct]
    simp only [norm_mul, mul_pow, Fintype.sum_prod_type,
      ← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

/-- A nonzero physical vector has unit norm after inverse-norm rescaling. -/
theorem norm_normalized_physicalState (ψ : EuclideanSpace ℂ ι) (hψ : ψ ≠ 0) :
    ‖(‖ψ‖ : ℂ)⁻¹ • ψ‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ψ),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ)]

/-- An actual isometry and a positive scalar-correct factorization imply the
normalized tensor-product identity. A unit ancillary factor contributes no
additional normalization. -/
theorem LinearIsometry.normalized_physicalStateProduct
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (I : E →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ)) (x : E)
    (ψ : EuclideanSpace ℂ ι) (ω : EuclideanSpace ℂ κ) {r : ℝ} (hr : 0 < r)
    (hω : ‖ω‖ = 1) (h : I x = (r : ℂ) • physicalStateProduct ψ ω) :
    I ((‖x‖ : ℂ)⁻¹ • x) = physicalStateProduct ((‖ψ‖ : ℂ)⁻¹ • ψ) ω := by
  have hn : ‖x‖ = r * ‖ψ‖ := by
    rw [← I.norm_map x, h, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, norm_physicalStateProduct, hω, mul_one]
  rw [map_smul, h, smul_smul, hn, Complex.ofReal_mul, mul_inv_rev]
  have hscalar : ((r : ℂ) * (‖ψ‖ : ℂ))⁻¹ * (r : ℂ) = (‖ψ‖ : ℂ)⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), mul_one]
  rw [← mul_inv_rev, hscalar]
  apply WithLp.ofLp_injective 2
  funext p
  change (‖ψ‖ : ℂ)⁻¹ * (ψ p.1 * ω p.2) = ((‖ψ‖ : ℂ)⁻¹ * ψ p.1) * ω p.2
  exact (mul_assoc _ _ _).symm

end TNLean.PEPS
end

end

section

noncomputable section
open scoped BigOperators
namespace TNLean.PEPS
variable {ι κ S : Type*} [Fintype ι] [Fintype κ] [Fintype S]

omit [Fintype ι] [Fintype κ] in
/-- A fixed ancillary factor commutes with arbitrary coherent linear sums. -/
theorem physicalStateProduct_sum (c : S → ℂ) (ψ : S → EuclideanSpace ℂ ι)
    (ω : EuclideanSpace ℂ κ) :
    physicalStateProduct (∑ p, c p • ψ p) ω =
      ∑ p, c p • physicalStateProduct (ψ p) ω := by
  apply WithLp.ofLp_injective 2
  funext q
  simp [physicalStateProduct, Finset.sum_mul, mul_assoc]

/-- Uniform scalar-correct factorization preserves every coherent sum,
including its nonvanishing and exact normalized vector. No independent
state-dependent choices of isometry or phase are made. -/
theorem LinearIsometry.coherent_physicalStateProduct
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (I : E →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ))
    (x : S → E) (ψ : S → EuclideanSpace ℂ ι) (ω : EuclideanSpace ℂ κ)
    {r : ℝ} (hr : 0 < r) (hω : ‖ω‖ = 1)
    (h : ∀ p, I (x p) = (r : ℂ) • physicalStateProduct (ψ p) ω)
    (c : S → ℂ) :
    I (∑ p, c p • x p) = (r : ℂ) • physicalStateProduct (∑ p, c p • ψ p) ω ∧
      ((∑ p, c p • x p) ≠ 0 ↔ (∑ p, c p • ψ p) ≠ 0) ∧
      I ((‖∑ p, c p • x p‖ : ℂ)⁻¹ • ∑ p, c p • x p) =
        physicalStateProduct ((‖∑ p, c p • ψ p‖ : ℂ)⁻¹ • ∑ p, c p • ψ p) ω := by
  have hf : I (∑ p, c p • x p) =
      (r : ℂ) • physicalStateProduct (∑ p, c p • ψ p) ω := by
    rw [physicalStateProduct_sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul, h, smul_comm]
  have hn : ‖∑ p, c p • x p‖ = r * ‖∑ p, c p • ψ p‖ := by
    rw [← I.norm_map, hf, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, norm_physicalStateProduct, hω, mul_one]
  refine ⟨hf, ?_, LinearIsometry.normalized_physicalStateProduct I _ _ ω hr hω hf⟩
  have hiff : ‖∑ p, c p • x p‖ ≠ 0 ↔ ‖∑ p, c p • ψ p‖ ≠ 0 := by
    rw [hn, mul_ne_zero_iff]
    exact and_iff_right hr.ne'
  simpa only [norm_ne_zero_iff] using hiff

omit [Fintype ι] [Fintype κ] in
/-- If a unitary sends each `x p` to `r` times `y p` with one `r > 0`, then for every coherent
sum it acts in the same way, its inverse divides by `r`, and it matches the normalized
vectors. -/
theorem LinearIsometryEquiv.coherent_sum_smul
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : E ≃ₗᵢ[ℂ] F) {x : S → E} {y : S → F} {r : ℝ} (hr : 0 < r)
    (h : ∀ p, U (x p) = (r : ℂ) • y p) (c : S → ℂ) :
    U (∑ p, c p • x p) = (r : ℂ) • ∑ p, c p • y p ∧
      U.symm (∑ p, c p • y p) = (r : ℂ)⁻¹ • ∑ p, c p • x p ∧
      U ((‖∑ p, c p • x p‖ : ℂ)⁻¹ • ∑ p, c p • x p) =
        (‖∑ p, c p • y p‖ : ℂ)⁻¹ • ∑ p, c p • y p := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hU : U (∑ p, c p • x p) = (r : ℂ) • ∑ p, c p • y p := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, h p, smul_comm]
  have hn : ‖∑ p, c p • x p‖ = r * ‖∑ p, c p • y p‖ := by
    rw [← U.norm_map, hU, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨hU, U.injective ?_, ?_⟩
  · rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hU, smul_smul, inv_mul_cancel₀ hr',
      one_smul]
  · rw [map_smul, hU, hn, smul_smul, Complex.ofReal_mul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hr', one_mul]

end TNLean.PEPS
end

end
