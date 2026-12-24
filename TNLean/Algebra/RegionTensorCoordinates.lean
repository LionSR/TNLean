/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.TensorProduct.MatrixTensorCoordinates
public import QICLean.ManyBody.Entropy.Cut.RegionalViability
public import QICLean.ManyBody.Entropy.ViableSubspaceEntropy

/-!
# Operators and states in the tensor coordinates of a region

The configurations of a region `J` and of its complement split the space of all configurations as
`ℋ_J ⊗ ℋ_{Jᶜ}`, through `Entropy.regionTensorCoordinates q J`. An operator whose matrix is a sum
of Kronecker products `M i ⊗ W i`, with `M i` on the complement and `W i` on `J`, becomes in these
coordinates the sum of the operators `W i ⊗ M i`
(`Entropy.regionTensorCoordinates_conj_eq_sum_mapL`). The coefficient matrix `C` of a vector in
these coordinates has `C * Cᴴ` equal to its regional state on `J`
(`Entropy.schmidtCoeffMatrix_regionConfigurationSplit_mul_conjTranspose`), so the entropy of
`C * Cᴴ` is the regional entropy (`Entropy.vonNeumannEntropy_regionTensorCoordinates`).
-/

@[expose] public section

open scoped Kronecker TensorProduct Matrix ComplexOrder

namespace Entropy

/-- In the tensor coordinates of a region `J`, the operator with matrix `∑ i, M i ⊗ W i`, where
`M i` acts on the complement and `W i` on `J`, is `∑ i, W i ⊗ M i`. -/
theorem regionTensorCoordinates_conj_eq_sum_mapL {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {q : ℕ} (J : Finset V)
    (M : ι → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ)
    (W : ι → Matrix (J → Fin q) (J → Fin q) ℂ) {P : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hP : P = (∑ i, M i ⊗ₖ W i).submatrix
      ((ManyBody.cutEquiv (fun _ : V ↦ Fin q) J).trans (Equiv.prodComm _ _))
      ((ManyBody.cutEquiv (fun _ : V ↦ Fin q) J).trans (Equiv.prodComm _ _))) :
    (regionTensorCoordinates q J).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q) P ∘L
        (regionTensorCoordinates q J).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      ∑ i, TensorProduct.mapL (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W i))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := {v // v ∉ J} → Fin q) (M i)) := by
  rw [regionTensorCoordinates_eq_exteriorFirst]
  exact Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum _ M W P hP

/-- The coefficient matrix `C` of a vector, with rows indexed by the configurations of `J` and
columns by those of the complement, satisfies `C * Cᴴ = ρ_J`, the regional state on `J`. -/
theorem schmidtCoeffMatrix_regionConfigurationSplit_mul_conjTranspose {V : Type*} [Fintype V]
    [DecidableEq V] {q : ℕ} (J : Finset V) (ψ : EuclideanSpace ℂ (V → Fin q)) :
    Matrix.schmidtCoeffMatrix (WithLp.ofLp (regionConfigurationSplit q J ψ)) *
        (Matrix.schmidtCoeffMatrix (WithLp.ofLp (regionConfigurationSplit q J ψ)))ᴴ =
      ManyBody.regionState (X := fun _ ↦ Fin q) ψ J := by
  rw [ManyBody.regionState_eq_partialTraceRight_cutVector, Matrix.partialTraceRight_vecMulVec_eq]
  rfl

/-- The entropy of `C * Cᴴ`, for the coefficient matrix `C` of a vector in the tensor coordinates
of a region `J`, is the entropy of its regional state on `J`. -/
theorem vonNeumannEntropy_regionTensorCoordinates {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (J : Finset V) (ψ : EuclideanSpace ℂ (V → Fin q)) :
    let C := Matrix.schmidtCoeffMatrix (WithLp.ofLp ((Submodule.euclideanTensorEquiv (J → Fin q)
      ({v // v ∉ J} → Fin q)).symm (regionTensorCoordinates q J ψ)))
    vonNeumannEntropy (C * Cᴴ) (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian =
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) ψ J :=
  vonNeumannEntropy_congr (by
    simpa only [regionTensorCoordinates, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply] using
        schmidtCoeffMatrix_regionConfigurationSplit_mul_conjTranspose J ψ) _ _

end Entropy
