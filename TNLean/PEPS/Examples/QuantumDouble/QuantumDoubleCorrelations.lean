/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleLocalOrder
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection

/-!
# Zero correlation length of the quantum double models

In every ground state of the quantum double of a finite group on a torus, an operator on a box and
an operator outside a slightly larger box are uncorrelated.

## References

* arXiv:2011.12127, line 1020: the quantum doubles "have zero correlation length and are the ground
  states of frustration free Hamiltonians with local commuting terms".
-/

public section

open scoped Matrix
open ManyBody (torusBox supportedOperators)

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **The quantum double models have zero correlation length.** Let `ψ` be a normalized ground
state, `O` an operator on the box of radius `r` about `x`, and `Y` an operator on a region that
does not meet the box of radius `r + 2`. Then `⟨ψ, O Y ψ⟩ = ⟨ψ, O ψ⟩ ⟨ψ, Y ψ⟩`.
Source: arXiv:2011.12127, line 1020. -/
theorem quantumDoubleK_correlation_eq_mul {x : TorusVertex width height} {r : ℕ}
    (hw : 2 * r + 6 ≤ width) (hh : 2 * r + 6 ≤ height)
    {ψ : QuantumDoubleKLatticeConfig width height G → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hground : WithLp.toLp 2 ψ ∈
      ManyBody.Interaction.zeroSpace (quantumDoubleKInteraction G width height))
    {O Y : Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ}
    (hO : O ∈ supportedOperators (fun _ : TorusVertex width height => G × G × G × G)
      (torusBox id x r))
    {D : Finset (TorusVertex width height)} (hD : Disjoint D (torusBox id x (r + 2)))
    (hY : Y ∈ supportedOperators (fun _ : TorusVertex width height => G × G × G × G) D) :
    star ψ ⬝ᵥ (O * Y) *ᵥ ψ = (star ψ ⬝ᵥ O *ᵥ ψ) * (star ψ ⬝ᵥ Y *ᵥ ψ) := by
  obtain ⟨z, hz⟩ := exists_compression_quantumDoubleKInteraction hw hh subset_rfl hO
  set Φ := quantumDoubleKInteraction G width height
  set P := Φ.regionGroundProjection (torusBox id x (r + 2)) with hP
  have hΦ := quantumDoubleKInteraction_posSemidef (G := G) (width := width) (height := height)
  -- the state is a ground state on the larger box
  have hPψ : P *ᵥ ψ = ψ := by
    have h : _ *ᵥ ψ = ψ :=
      (ManyBody.Interaction.regionGroundProjection_univ_mulVec_eq_self_iff hΦ).mpr hground
    rw [← h, Matrix.mulVec_mulVec,
      ManyBody.Interaction.regionGroundProjection_mul_of_subset hΦ (Finset.subset_univ _)]
  have hPH : Pᴴ = P :=
    (ManyBody.Interaction.isStarProjection_regionGroundProjection Φ _).isSelfAdjoint.star_eq
  have hψP : star ψ ᵥ* P = star ψ := by
    rw [← hPH, ← Matrix.star_mulVec, hPψ]
  have hPY : Commute Y P := ManyBody.commute_of_mem_supportedOperators_of_disjoint hY
    (ManyBody.Interaction.regionGroundProjection_mem_supportedOperators Φ _) hD
  have key : ∀ Z : Matrix (QuantumDoubleKLatticeConfig width height G)
      (QuantumDoubleKLatticeConfig width height G) ℂ, Commute Z P →
      star ψ ⬝ᵥ (O * Z) *ᵥ ψ = z * (star ψ ⬝ᵥ Z *ᵥ ψ) := by
    intro Z hZ
    calc star ψ ⬝ᵥ (O * Z) *ᵥ ψ = (star ψ ᵥ* P) ⬝ᵥ (O * Z) *ᵥ (P *ᵥ ψ) := by rw [hψP, hPψ]
      _ = star ψ ⬝ᵥ (P * O * P * Z) *ᵥ ψ := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc P, Matrix.mul_assoc O Z, hZ.eq]
        simp only [Matrix.mul_assoc]
      _ = z * (star ψ ⬝ᵥ Z *ᵥ ψ) := by
        rw [hz, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, hψP, smul_eq_mul]
  have h1 := key 1 (Commute.one_left P)
  rw [Matrix.mul_one, Matrix.one_mulVec, hψ, mul_one] at h1
  rw [key Y hPY, h1]

end TNLean.PEPS
