/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.GroundState
public import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# Limits of the ordered-spin argument

An ordered Potts bond with three or more colors fails the required lattice
inequality. Separately, a two-qubit controlled phase entangles a product
state while preserving all computational probabilities. Neither obstruction
rules out area laws proved by other methods.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix ProbabilityTheory Entropy Real

noncomputable section

namespace ManyBody.Ferromagnet

/-- On any three ordered colors, the meet and join of the crossing pair
`(a,c),(b,b)` are both off the diagonal. -/
theorem potts_not_supermodular {X : Type*} [LinearOrder X] {a b c : X}
    (hab : a < b) (hbc : b < c) {J : ℝ} (hJ : 0 < J) :
    let d := fun z : X × X ↦ if z.1 = z.2 then J else 0
    ¬∀ x y, d x + d y ≤ d (x ⊓ y) + d (x ⊔ y) := by
  intro d h
  have H := h (a, c) (b, b)
  simp [d, (hab.trans hbc).ne, inf_eq_left.mpr hab.le, inf_eq_right.mpr hbc.le,
    sup_eq_right.mpr hab.le, sup_eq_left.mpr hbc.le, hab.ne, hbc.ne, hJ.not_ge] at H

/-- A controlled sign on two uniform qubits. -/
def phaseVector : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun z ↦ if z.1 && z.2 then -(2 : ℂ)⁻¹ else (2 : ℂ)⁻¹

/-- Its Born law is uniform. -/
theorem phase_born (z : Bool × Bool) : born phaseVector z = 1 / 4 := by
  rcases z with ⟨i, j⟩
  cases i <;> cases j <;> norm_num [phaseVector, born]

theorem phase_unit : ‖phaseVector‖ = 1 := by
  have he : ‖phaseVector‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ z, born phaseVector z = 1
    norm_num [phase_born, Fintype.sum_prod_type, Fintype.sum_bool]
  nlinarith [norm_nonneg phaseVector]

/-- The probability law satisfies the lattice condition with equality. -/
theorem phase_mtp2 : IsMTP2 (born phaseVector) := by
  constructor
  · intro z
    rw [Pi.zero_apply, phase_born]
    norm_num
  · intro x y
    simp [phase_born]

/-- All computational threshold covariance vanishes. -/
theorem phase_cov_zero : crossCov (born phaseVector) (LatticeHom.id Bool)
    (LatticeHom.id Bool) = 0 := by
  norm_num [crossCov, bitCov, bitMass, Fintype.sum_prod_type, Fintype.sum_bool, phase_born]

/-- The actual reduced state is maximally mixed. -/
theorem phase_reduced :
    partialTraceRight (vecMulVec phaseVector.ofLp (star phaseVector.ofLp)) =
      (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [partialTraceRight_apply, vecMulVec_apply, Fintype.sum_bool, phaseVector,
      one_apply, map_ofNat]

/-- The threshold bound would give zero even though the entropy is one bit. -/
theorem phase_entropy :
    vonNeumannEntropy (partialTraceRight (vecMulVec phaseVector.ofLp (star phaseVector.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian / log 2 = 1 := by
  have h := (posSemidef_vecMulVec_self_star phaseVector.ofLp).partialTraceRight.isHermitian
  rw [phase_reduced] at h
  rw [vonNeumannEntropy_congr phase_reduced _ h]
  have he := vonNeumannEntropy_inv_card_smul_one (n := Bool) 2 (by simp) (by decide)
    (by simp)
  simp only [Nat.cast_ofNat] at he
  rw [he, div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- The lattice condition on the Born law alone is insufficient for a
state with arbitrary phases. Both sides are measured in bits. -/
theorem phase_violates_bound :
    cappedBinaryEntropy
      (2 * crossCov (born phaseVector) (LatticeHom.id Bool) (LatticeHom.id Bool)) / log 2 <
    vonNeumannEntropy (partialTraceRight (vecMulVec phaseVector.ofLp (star phaseVector.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian / log 2 := by
  rw [phase_cov_zero, phase_entropy]
  simp

end ManyBody.Ferromagnet
