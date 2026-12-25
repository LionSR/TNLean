/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Uncle.UncleTensor
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockedGroundSpaceTransport
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceMapContinuity
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The canonical parent limit for a two-block uncle tensor

This is the perturbative limit in arXiv:1210.6613, Theorem
`thm:unclehamiltonian`. The rescaled blocked tensor is a regular polynomial
family. Injectivity of its value at zero ensures continuity of its actual
range projector. Off-diagonal virtual rescaling preserves the physical
range away from zero, giving the punctured limit of the original parent.

The uncle interaction is a matrix on two sites; the uncle Hamiltonian on the ring of \(N\)
sites is the Hamiltonian of its translates.
-/

@[expose] public section

open scoped Matrix Topology

namespace MPSTensor

private theorem continuous_toEuclideanCLM (n : Type*) [Fintype n] [DecidableEq n] :
    Continuous (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional

private theorem continuous_toEuclideanCLM_symm (n : Type*) [Fintype n] [DecidableEq n] :
    Continuous (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm :=
  LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap

open scoped Matrix.Norms.Frobenius in
/-- Injectivity after blocking \(L\) sites at the base point suffices for
continuity of the actual local MPS ground-space projector. No injectivity
away from that point is assumed. -/
theorem continuousAt_map_groundSpace_starProjection_of_isNBlkInjective
    {X : Type*} [TopologicalSpace X] {α : Type*} [Fintype α] {D : ℕ}
    (A : X → MPTensor α (Fin D)) {x₀ : X} (hA : ContinuousAt A x₀) (L : ℕ)
    (hInj : Kraus.IsNBlkInjective (A x₀) L) :
    ContinuousAt (fun x => ((groundSpace (A x) L).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection) x₀ := by
  classical
  have hT : ContinuousAt (fun x => groundSpaceMapES (A x) L) x₀ :=
    (continuous_groundSpaceMapES_family
      (fun B : MPTensor α (Fin D) => B) continuous_id L).continuousAt.comp hA
  have hproj := ContinuousLinearMap.continuousAt_range_starProjection_of_injective
    (fun x => groundSpaceMapES (A x) L) hT
    (show Function.Injective (groundSpaceMapES (A x₀) L) from
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.injective.comp
        ((groundSpaceMap_injective_of_isNBlkInjective hInj).comp
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm.injective))
  simpa only [range_groundSpaceMapES] using hproj

/-- The matrix of the actual canonical interaction on \(L\) sites is continuous when the tensor
family is continuous and injective after blocking \(L\) sites at the base point. -/
theorem continuousAt_toMatrix'_parentInteraction_of_isNBlkInjective
    {X : Type*} [TopologicalSpace X] {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    (A : X → MPTensor α (Fin D)) {x₀ : X} (hA : ContinuousAt A x₀) (L : ℕ)
    (hInj : Kraus.IsNBlkInjective (A x₀) L) :
    ContinuousAt (fun x => LinearMap.toMatrix' (parentInteraction (A x) L)) x₀ := by
  have h := (continuous_toEuclideanCLM_symm (Fin L → α)).continuousAt.comp
    ((continuousAt_map_groundSpace_starProjection_of_isNBlkInjective A hA L hInj).const_sub 1)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  change (Matrix.toEuclideanCLM (n := Fin L → α) (𝕜 := ℂ)).symm
    (1 - ((groundSpace (A x) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection) =
      LinearMap.toMatrix' (parentInteraction (A x) L)
  rw [← toEuclideanCLM_toMatrix'_parentInteraction, StarAlgEquiv.symm_apply_apply]

/-- The explicit uncle interaction on the original two physical sites: the matrix of the
canonical one-site parent projector of the blocked uncle tensor, read in the coordinates of the
two original sites. -/
noncomputable def uncleInteraction {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) : Matrix (Fin 2 → α) (Fin 2 → α) ℂ :=
  (LinearMap.toMatrix' (parentInteraction (uncleTensor A B R L) 1)).submatrix
    (Kraus.blockConfigEquiv α 1 2).symm (Kraus.blockConfigEquiv α 1 2).symm

private theorem toEuclideanLin_submatrix_blockConfigEquiv_apply {α : Type*} [Fintype α]
    [DecidableEq α] {D : ℕ}
    (T : MPTensor (Fin 2 → α) (Fin D)) (v : EuclideanSpace ℂ (Fin 2 → α)) :
    Matrix.toEuclideanLin ((LinearMap.toMatrix' (parentInteraction T 1)).submatrix
        (Kraus.blockConfigEquiv α 1 2).symm (Kraus.blockConfigEquiv α 1 2).symm) v =
      blockedConfigLinearIsometryEquiv 1 2
        (((groundSpace T 1).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)ᗮ.starProjection
          ((blockedConfigLinearIsometryEquiv 1 2).symm v)) := by
  have hP : ((groundSpace T 1).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)ᗮ.starProjection
      ((blockedConfigLinearIsometryEquiv 1 2).symm v) =
      Matrix.toEuclideanLin (LinearMap.toMatrix' (parentInteraction T 1))
        ((blockedConfigLinearIsometryEquiv 1 2).symm v) := by
    rw [toEuclideanLin_toMatrix'_parentInteraction]
    rfl
  rw [hP]
  ext σ
  simp only [Matrix.toLpLin_apply, blockedConfigLinearIsometryEquiv_apply_apply, Matrix.mulVec,
    dotProduct, Matrix.submatrix_apply]
  refine Fintype.sum_equiv (Kraus.blockConfigEquiv α 1 2).symm _ _ fun ρ => ?_
  rw [blockedConfigLinearIsometryEquiv_symm_apply_apply, Equiv.apply_symm_apply]

/-- The uncle interaction acts as the orthogonal projection onto the complement of the one-site
ground space of the blocked uncle tensor, transported along the physical-blocking isometry. -/
theorem toEuclideanLin_uncleInteraction_apply {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) (v : EuclideanSpace ℂ (Fin 2 → α)) :
    Matrix.toEuclideanLin (uncleInteraction A B R L) v =
      blockedConfigLinearIsometryEquiv 1 2
        (((groundSpace (uncleTensor A B R L) 1).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)ᗮ.starProjection
          ((blockedConfigLinearIsometryEquiv 1 2).symm v)) :=
  toEuclideanLin_submatrix_blockConfigEquiv_apply (uncleTensor A B R L) v

private theorem toMatrix'_parentInteraction_eq_uncleInterpolant_submatrix {α : Type*} [Fintype α]
    [DecidableEq α] {a b : ℕ}
    (A P : MPTensor α (Fin a)) (B Q : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    LinearMap.toMatrix' (parentInteraction (twoBlockPerturbation A P B Q R L ε) 2) =
      (LinearMap.toMatrix' (parentInteraction (uncleTensorInterpolant A P B Q R L ε) 1)).submatrix
        (Kraus.blockConfigEquiv α 1 2).symm (Kraus.blockConfigEquiv α 1 2).symm := by
  have hG : groundSpace (uncleTensorInterpolant A P B Q R L ε) 1 =
      groundSpace (Kraus.block (twoBlockPerturbation A P B Q R L ε) 2) 1 := by
    rw [← twoBlockVirtualScale_blockTensor A P B Q R L hε]
    exact groundSpace_twoBlockVirtualScale_one (inv_ne_zero hε) _
  apply Matrix.toEuclideanLin.injective
  ext v : 1
  rw [toEuclideanLin_submatrix_blockConfigEquiv_apply, toEuclideanLin_toMatrix'_parentInteraction,
    hG]
  change ((groundSpace (twoBlockPerturbation A P B Q R L ε) 2).map (WithLp.linearEquiv 2 ℂ
      _).symm.toLinearMap)ᗮ.starProjection v = _
  simp only [Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, map_sub, LinearIsometryEquiv.apply_symm_apply]
  rw [starProjection_map_groundSpace_blockTensor_map_apply
    (twoBlockPerturbation A P B Q R L ε) 2 1]

/-- The two-block uncle interaction is the punctured operator-norm limit of
the actual canonical two-site parent interactions. Injectivity is assumed
only for the explicit limiting uncle tensor, exactly as in the source. -/
theorem tendsto_toMatrix'_parentInteraction_twoBlockPerturbation {α : Type*} [Fintype α]
    [DecidableEq α] {a b : ℕ}
    (A P : MPTensor α (Fin a)) (B Q : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hU : Kraus.IsInjective (uncleTensor A B R L)) :
    Filter.Tendsto (fun ε : ℂ => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (LinearMap.toMatrix' (parentInteraction (twoBlockPerturbation A P B Q R L ε) 2)))
      (𝓝[≠] 0) (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℂ) (uncleInteraction A B R L))) := by
  have hInj : Kraus.IsNBlkInjective (uncleTensorInterpolant A P B Q R L 0) 1 := by
    rw [uncleTensorInterpolant_zero]
    exact Kraus.isNBlkInjective_one_of_isInjective hU
  have hP := continuousAt_toMatrix'_parentInteraction_of_isNBlkInjective
    (uncleTensorInterpolant A P B Q R L)
    (continuous_uncleTensorInterpolant A P B Q R L).continuousAt 1 hInj
  have hC : ContinuousAt (fun ε : ℂ => Matrix.toEuclideanCLM (n := Fin 2 → α) (𝕜 := ℂ)
      ((LinearMap.toMatrix' (parentInteraction (uncleTensorInterpolant A P B Q R L ε) 1)).submatrix
        (Kraus.blockConfigEquiv α 1 2).symm (Kraus.blockConfigEquiv α 1 2).symm)) 0 :=
    (continuous_toEuclideanCLM (Fin 2 → α)).continuousAt.comp
      ((Continuous.matrix_submatrix continuous_id _ _).continuousAt.comp hP)
  have hlim := hC.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [uncleTensorInterpolant_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [toMatrix'_parentInteraction_eq_uncleInterpolant_submatrix A P B Q R L hε]

/-- At every fixed periodic chain length, the actual canonical parent
Hamiltonian converges in operator norm to the Hamiltonian of the translates of the explicit
uncle interaction. This is the finite-chain uncle-Hamiltonian form theorem. -/
theorem tendsto_hamiltonian_parentRingInteraction_twoBlockPerturbation {α : Type*} [Fintype α]
    [DecidableEq α] {a b : ℕ}
    (A P : MPTensor α (Fin a)) (B Q : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hU : Kraus.IsInjective (uncleTensor A B R L)) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Filter.Tendsto (fun ε : ℂ => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (parentRingInteraction (twoBlockPerturbation A P B Q R L ε) 2 N).hamiltonian)
      (𝓝[≠] 0) (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (ManyBody.Interaction.translationInvariant N (uncleInteraction A B R L)).hamiltonian)) := by
  have : NeZero N := ⟨by omega⟩
  let F : Matrix (Fin 2 → α) (Fin 2 → α) ℂ →ₗ[ℂ] Matrix (Fin N → α) (Fin N → α) ℂ :=
    IsLinearMap.mk' (fun h => (ManyBody.Interaction.translationInvariant N h).hamiltonian)
      ⟨fun h h' => by
        simp only [ManyBody.Interaction.hamiltonian_translationInvariant_of_le _ hN,
          ManyBody.placeAlong_add, Finset.sum_add_distrib],
      fun c h => by
        simp only [ManyBody.Interaction.hamiltonian_translationInvariant_of_le _ hN,
          ManyBody.placeAlong_smul, Finset.smul_sum]⟩
  have hlim := ((continuous_toEuclideanCLM_symm (Fin 2 → α)).tendsto _).comp
    (tendsto_toMatrix'_parentInteraction_twoBlockPerturbation A P B Q R L hU)
  simp only [Function.comp_def, StarAlgEquiv.symm_apply_apply] at hlim
  exact (((continuous_toEuclideanCLM (Fin N → α)).comp F.continuous_of_finiteDimensional).tendsto
    _).comp hlim

/-- The same finite-chain uncle limit holds along real perturbation parameters,
with complex tensor entries and arbitrary diagonal perturbation blocks. -/
theorem tendsto_hamiltonian_parentRingInteraction_twoBlockPerturbation_real {α : Type*} [Fintype α]
    [DecidableEq α] {a b : ℕ}
    (A P : MPTensor α (Fin a)) (B Q : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hU : Kraus.IsInjective (uncleTensor A B R L)) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Filter.Tendsto (fun ε : ℝ => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (parentRingInteraction (twoBlockPerturbation A P B Q R L (ε : ℂ)) 2 N).hamiltonian)
      (𝓝[≠] 0) (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (ManyBody.Interaction.translationInvariant N (uncleInteraction A B R L)).hamiltonian)) := by
  apply (tendsto_hamiltonian_parentRingInteraction_twoBlockPerturbation A P B Q R L hU hN).comp
  exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    fun ε hε => by simpa using hε

end MPSTensor
