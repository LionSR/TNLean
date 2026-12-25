/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Cut.RegionalViability
public import QICLean.Spectral.Eigenvalue.RitzCompression
import QICLean.Analysis.TensorProduct.MatrixTensorCoordinates
import QICLean.Spectral.Eigenvalue.CompressionEnergyBounds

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

/-- A subspace `S` of a region `J` that is viable for the image of `G` in the tensor coordinates
of `J` makes the vectors with `J`-part in `S` close to `G`. -/
theorem isCloseTo_comap_regionTensorCoordinates_of_isViable {V : Type*} [Fintype V]
    [DecidableEq V] {q : ℕ} {J : Finset V} {δ : ℝ}
    {S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))}
    {G : Submodule ℂ (EuclideanSpace ℂ (V → Fin q))}
    (hS : Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) δ S
      (G.map (regionTensorCoordinates q J).toLinearEquiv.toLinearMap)) :
    Submodule.IsCloseTo δ
      ((S.tensorProd (⊤ : Submodule ℂ (EuclideanSpace ℂ ({v // v ∉ J} → Fin q)))).comap
        (regionTensorCoordinates q J).toLinearEquiv.toLinearMap) G := by
  apply (Submodule.isCloseTo_map_iff (regionTensorCoordinates q J)).mp
  rw [Submodule.map_comap_eq_of_surjective (regionTensorCoordinates q J).surjective]
  exact hS

/-- **Energy of a placed operator bounds the compressed minimum.** Let `K` act on the region `J`
with `K ≥ lo`. A nonzero vector `v` whose `J`-part lies in `S` and whose energy for `K` placed on
`J` is at most `hi ‖v‖²` puts the least eigenvalue of the compression of `K` to `S` in
`[lo, hi]`. -/
theorem exists_compression_min_between_of_place_energy {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {J : Finset V} {K : Matrix (J → Fin q) (J → Fin q) ℂ} (hK : K.IsHermitian)
    (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))) (lo hi : ℝ)
    (hlow : (K - (lo : ℂ) • 1).PosSemidef) {v : EuclideanSpace ℂ (V → Fin q)}
    (hv : v ∈ (S.tensorProd (⊤ : Submodule ℂ (EuclideanSpace ℂ ({x // x ∉ J} → Fin q)))).comap
      (regionTensorCoordinates q J).toLinearEquiv.toLinearMap) (hv0 : v ≠ 0)
    (henergy : (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q)
      (ManyBody.place (X := fun _ ↦ Fin q) J K) v) v).re ≤ hi * ‖v‖ ^ 2) :
    ∃ (n : ℕ) (hn : Module.finrank ℂ S = n + 1),
      lo ≤ (S.orthogonalCompression_isSymmetric
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hK)).eigenvalues hn (Fin.last n) ∧
      (S.orthogonalCompression_isSymmetric
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hK)).eigenvalues hn (Fin.last n) ≤ hi := by
  set Tm := regionTensorCoordinates q J
  have hTm : Tm (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q)
      (ManyBody.place (X := fun _ ↦ Fin q) J K) v) =
      TensorProduct.mapL (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) K)
        (1 : EuclideanSpace ℂ ({x // x ∉ J} → Fin q) →L[ℂ]
          EuclideanSpace ℂ ({x // x ∉ J} → Fin q)) (Tm v) := by
    have hh := congrArg (fun f ↦ f (Tm v)) (regionTensorCoordinates_conjugation_localLift q J K)
    change Tm (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q)
      (ManyBody.place (X := fun _ ↦ Fin q) J K) (Tm.symm (Tm v))) = _ at hh
    rwa [Tm.symm_apply_apply] at hh
  refine hK.exists_compression_min_between_of_tensor_energy S lo hi hlow (w := Tm v) hv
    (fun h ↦ hv0 (Tm.injective (h.trans Tm.map_zero.symm))) ?_
  rw [← hTm, Tm.inner_map_map, Tm.norm_map]
  exact henergy

end Entropy
