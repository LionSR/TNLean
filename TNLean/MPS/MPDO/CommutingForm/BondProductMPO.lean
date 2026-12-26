/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Simple.CommutingForm
import QICLean.Algebra.Kronecker.PiKroneckerProducts
import TNLean.MPS.MPDO.CommutingForm.EtaCyclicEdgeWeight
import TNLean.MPS.FundamentalTheorem.PhysicalSupport.PhysicalSupportProductTransport
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix
import TNLean.MPS.Operator.PhysicalSector.CommutingBondEtaDecomposition

/-!
# A uniform periodic tensor for a commuting bond product

In sector coordinates, a product of commuting nearest-neighbor bonds
is a cyclic edge weight on the alphabet of pairs of physical letters.
Returning to the physical basis preserves the virtual dimension.

See arXiv:1606.00608, Appendix C.2, equation `sigmaNK2`, and
`docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 5 and 6.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor.CommutingBond

open PhysicalSectorFactorization

/-- One tensor of bond dimension `d * d` realizes every periodic product
of a commuting bond, without any length-dependent scalar or insertion. -/
theorem exists_mpo_product {d : ℕ} (B : CommutingBond d) :
    ∃ T : MPOTensor d (d * d), ∀ N, ∀ hN : 2 ≤ N, mpo T N = B.product hN := by
  obtain ⟨K, dl, dr, e, U, η, hU, _, _, _, hB⟩ :=
    B.exists_positive_eta_pairBond_decomposition
  let T := cyclicEdgeWeightTensor (etaCyclicEdgeWeight dl dr e η)
  refine ⟨changePhysicalBasis U T, ?_⟩
  intro N hN
  have : NeZero N := ⟨by omega⟩
  have hu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hu' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hv : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, hu']
  have hv' : Uᴴ * (Uᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, hu]
  have he : singleKrausMap (Matrix.piKronecker fun _ : Fin N ↦ Uᴴ) (B.product hN) =
      mpo T N := by
    unfold product bondAt
    rw [singleKrausMap_bondProduct_of_unitary Uᴴ hv hv' hN,
      singleKrausMap_sitewise_conjTranspose_two_eq]
    apply (Matrix.reindex (Matrix.etaCyclicEdgeEquiv dl dr e)
      (Matrix.etaCyclicEdgeEquiv dl dr e)).injective
    exact (reindex_product_placeAlong_ringWindow_of_etaPair_decomposition hN dl dr e η
      (star (U ⊗ₖ U) * B.pairBond * (U ⊗ₖ U)) hB).trans
      (reindex_mpo_cyclicEdgeWeightTensor_etaCyclicEdgeWeight dl dr e η).symm
  have hw : (Matrix.piKronecker fun _ : Fin N ↦ U) *
      (Matrix.piKronecker fun _ : Fin N ↦ U)ᴴ = 1 := by
    simpa only [← Matrix.conjTranspose_piKronecker, Matrix.conjTranspose_conjTranspose] using
      Matrix.piKronecker_const_isometry Uᴴ hv N
  rw [← singleKrausMap_piKronecker_mpo, ← he]
  simp only [singleKrausMap_apply, ← Matrix.conjTranspose_piKronecker,
    Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw, Matrix.one_mul,
    Matrix.mul_assoc, hw, Matrix.mul_one]

end MPOTensor.CommutingBond
