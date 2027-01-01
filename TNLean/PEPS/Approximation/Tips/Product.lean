/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Information
public import QICLean.Entropy.MutualInformation.CorrelationBound

/-!
# Decoupling in full trace norm

Use Pinsker in region coordinates, retaining the actual site
configurations on the two factors.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips


open scoped Kronecker ComplexOrder

section Regions

variable {V : Type*} [Fintype V] [DecidableEq V] {β : V → Type*}
  [∀ x, Fintype (β x)] [∀ x, DecidableEq (β x)] {U E : Finset V}

/-- Full trace norm of the difference between a joint marginal and
the tensor product of its actual marginals. -/
noncomputable def productError (Ω : EuclideanSpace ℂ (Config β)) (hd : Disjoint U E) :=
  traceNorm ((regionState Ω (U ∪ E)).submatrix (regionUnionEquiv hd).symm
    (regionUnionEquiv hd).symm - regionState Ω U ⊗ₖ regionState Ω E)

theorem productError_sq {Ω : EuclideanSpace ℂ (Config β)} (hu : ‖Ω‖ = 1)
    (hd : Disjoint U E) :
    productError Ω hd ^ 2 ≤ 2 * regionMutualInformation Ω U E := by
  let e := (regionUnionEquiv (β := β) hd).symm
  let ρ := (regionState Ω (U ∪ E)).submatrix e e
  have hp : ρ.PosSemidef := (regionState_posSemidef _ _).submatrix _
  have ht : ρ.trace = 1 := (trace_submatrix_equiv e _).trans (trace_regionState_eq_one hu)
  have hU : partialTraceRight ρ = regionState Ω U :=
    partialTraceRight_regionMatrix_union β _ U E hd
  have hE : partialTraceLeft ρ = regionState Ω E :=
    partialTraceLeft_regionMatrix_union β _ U E hd
  have h := half_mul_traceNorm_sub_sq_le_mutualInformation hp ht
  rw [vonNeumannEntropy_congr hU _ (regionState_isHermitian U Ω),
    vonNeumannEntropy_congr hE _ (regionState_isHermitian E Ω),
    hU, hE] at h
  unfold ρ at h
  rw [vonNeumannEntropy_submatrix_equiv e _ (regionState_isHermitian (U ∪ E) Ω)] at h
  change 1 / 2 * productError Ω hd ^ 2 ≤ regionMutualInformation Ω U E at h
  linarith

end Regions

variable {q : ℕ} {D J Δ : ℝ}

/-- Exponential decoupling for the full joint marginal. -/
theorem near_pair_product (k R : ℕ) (hD : 0 ≤ D) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {m : ℕ} {Ω : EuclideanSpace ℂ (SquareLatticeVertex m m → Fin q)}
      {U E : Finset (SquareLatticeVertex m m)},
      IsRangeSquareGroundState q R J Δ m Ω → NearPairs k D U E → ∀ hd : Disjoint U E,
      ∀ s : ℝ, (∀ x ∈ U, ∀ y ∈ E, s ≤ gap x y) →
      productError Ω hd ≤ C * Real.exp (-(c * s)) := by
  obtain ⟨c, C, hc, hC, hi⟩ := near_pair_information k R hD hq hJ hΔ
  refine ⟨c / 2, √(2 * C), by positivity, by positivity, ?_⟩
  intro m Ω U E hΩ hpair hd s hs
  have h := (productError_sq hΩ.norm_eq_one hd).trans
    (mul_le_mul_of_nonneg_left (hi hΩ hpair hd s hs) zero_le_two)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add,
    show -(c / 2 * s) + -(c / 2 * s) = -(c * s) by ring, mul_assoc]
  exact h

end TNLean.PEPS.Approximation.Tips
