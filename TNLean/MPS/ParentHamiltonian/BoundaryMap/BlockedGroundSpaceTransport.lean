/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceGram
public import QICLean.Kraus.BlockedConfiguration
public import QICLean.Kraus.Blocking

/-!
# Transport of ground spaces under physical blocking

Physical blocking groups \(p\) consecutive original sites into one blocked site.  A chain of
\(N\) blocked sites therefore has the same configuration basis as a chain of \(N p\) original
sites, through `Kraus.blockConfigEquiv`.  This file defines the corresponding Euclidean linear
isometry and proves exact transport identities for the boundary map, its range, and its
orthogonal projector.

The blocked chain length \(N\) and the original physical length \(N p\) remain explicit in every
statement.

## Main definitions

* `MPSTensor.blockedConfigLinearIsometryEquiv` — the computational-basis reindexing between
  \(N\) blocked sites and \(N p\) original sites.

## Main results

* `MPSTensor.blockedConfigLinearIsometryEquiv_groundSpaceMapES` — intertwining of the
  Euclidean boundary maps.
* `MPSTensor.map_groundSpace_blockTensor_map` — exact transport of the local ground space.
* `MPSTensor.starProjection_map_groundSpace_blockTensor_map_apply` — pointwise conjugacy of
  the orthogonal ground-space projectors.
* `MPSTensor.starProjection_map_groundSpace_blockTensor_conj` — operator-level projector
  conjugacy for an arbitrary number of blocked sites.
* `MPSTensor.starProjection_map_groundSpace_three_blockTensor_conj` — operator-level projector
  conjugacy for three blocked sites.

## References

* arXiv:2011.12127, lines 1815–1820 (blocking consecutive physical sites).
* arXiv:2011.12127, lines 1985–1992 (local parent ground spaces).

The equivalence `Kraus.blockConfigEquiv` is the project's explicit realization of the
configuration-basis identification implicit in this blocking convention.
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The Euclidean computational-basis reindexing from a chain of \(N\) sites blocked in groups
of \(p\) to the corresponding chain of \(N p\) original sites. -/
noncomputable def blockedConfigLinearIsometryEquiv (N p : ℕ) :
    EuclideanSpace ℂ ((Fin N → Fin p → α)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (N * p) → α) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Kraus.blockConfigEquiv α N p)

omit [DecidableEq α] in
@[simp]
theorem blockedConfigLinearIsometryEquiv_apply_apply (N p : ℕ)
    (v : EuclideanSpace ℂ ((Fin N → Fin p → α))) (σ : (Fin (N * p) → α)) :
    blockedConfigLinearIsometryEquiv N p v σ =
      v ((Kraus.blockConfigEquiv α N p).symm σ) :=
  rfl

omit [DecidableEq α] in
@[simp]
theorem blockedConfigLinearIsometryEquiv_symm_apply_apply (N p : ℕ)
    (v : EuclideanSpace ℂ (Fin (N * p) → α)) (σ : (Fin N → Fin p → α)) :
    (blockedConfigLinearIsometryEquiv N p).symm v σ =
      v (Kraus.blockConfigEquiv α N p σ) := by
  rw [blockedConfigLinearIsometryEquiv, LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

omit [DecidableEq α] [Fintype α] in
/-- The blocked and original algebraic boundary maps have the same coefficient after the
canonical configuration reindexing. -/
@[simp]
theorem groundSpaceMap_blockTensor_blockConfigEquiv
    (A : MPTensor α (Fin D)) (p N : ℕ) (X : Matrix (Fin D) (Fin D) ℂ)
    (σ : (Fin (N * p) → α)) :
    groundSpaceMap (Kraus.block A p) N X ((Kraus.blockConfigEquiv α N p).symm σ) =
      groundSpaceMap A (N * p) X σ := by
  simp only [groundSpaceMap_apply, Kraus.evalWord_block]
  rw [← Kraus.ofFn_blockConfigEquiv N p ((Kraus.blockConfigEquiv α N p).symm σ)]
  simp

omit [DecidableEq α] in
/-- The Euclidean boundary map of the blocked tensor intertwines with the canonical
configuration isometry.  The source has \(N\) blocked sites and the target has \(N p\)
original sites. -/
theorem blockedConfigLinearIsometryEquiv_groundSpaceMapES
    (A : MPTensor α (Fin D)) (p N : ℕ)
    (x : EuclideanSpace ℂ (Fin D × Fin D)) :
    blockedConfigLinearIsometryEquiv N p (groundSpaceMapES (Kraus.block A p) N x) =
      groundSpaceMapES A (N * p) x := by
  classical
  obtain ⟨X, rfl⟩ :=
    (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).toLinearEquiv.surjective x
  change blockedConfigLinearIsometryEquiv N p
      (groundSpaceMapES (Kraus.block A p) N
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) X)) =
    groundSpaceMapES A (N * p) (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) X)
  rw [groundSpaceMapES_frobeniusEquivEuclidean_apply,
    groundSpaceMapES_frobeniusEquivEuclidean_apply]
  ext σ
  exact groundSpaceMap_blockTensor_blockConfigEquiv A p N X σ

omit [DecidableEq α] in
/-- Physical blocking transports the local ground space on \(N\) blocked sites exactly to the
local ground space on \(N p\) original sites. -/
theorem map_groundSpace_blockTensor_map (A : MPTensor α (Fin D)) (p N : ℕ) :
    ((groundSpace (Kraus.block A p) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map
        (blockedConfigLinearIsometryEquiv N p).toLinearEquiv.toLinearMap =
      ((groundSpace A (N * p)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  classical
  rw [← range_groundSpaceMapES, ← range_groundSpaceMapES]
  ext v
  constructor
  · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (blockedConfigLinearIsometryEquiv_groundSpaceMapES A p N x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨groundSpaceMapES (Kraus.block A p) N x, ⟨x, rfl⟩,
      blockedConfigLinearIsometryEquiv_groundSpaceMapES A p N x⟩

omit [DecidableEq α] [Fintype α] in
/-- Two tensors with the same ground space on `N * p` sites have, after blocking `p` sites, the
same ground space on `N` sites. -/
theorem groundSpace_block_congr [Finite α] {E : ℕ} {A : MPTensor α (Fin D)} {B : MPTensor α (Fin E)}
    {p N : ℕ} (h : groundSpace A (N * p) = groundSpace B (N * p)) :
    groundSpace (Kraus.block A p) N = groundSpace (Kraus.block B p) N := by
  have : Fintype α := Fintype.ofFinite α
  apply Submodule.map_injective_of_injective (WithLp.linearEquiv 2 ℂ _).symm.injective
  apply Submodule.map_injective_of_injective (blockedConfigLinearIsometryEquiv N p).injective
  exact (map_groundSpace_blockTensor_map A p N).trans
    ((congrArg (Submodule.map _) h).trans (map_groundSpace_blockTensor_map B p N).symm)

omit [DecidableEq α] in
/-- Pointwise conjugacy of orthogonal ground-space projectors under physical blocking. -/
theorem starProjection_map_groundSpace_blockTensor_map_apply
    (A : MPTensor α (Fin D)) (p N : ℕ)
    (v : EuclideanSpace ℂ (Fin (N * p) → α)) :
    ((groundSpace A (N * p)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection v =
      blockedConfigLinearIsometryEquiv N p
        (((groundSpace (Kraus.block A p) N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection
          ((blockedConfigLinearIsometryEquiv N p).symm v)) := by
  classical
  rw [← map_groundSpace_blockTensor_map A p N]
  exact Submodule.starProjection_map_apply
    (blockedConfigLinearIsometryEquiv (α := α) N p) ((groundSpace (Kraus.block A p) N).map
        (WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin p → α) N)).symm.toLinearMap) v

omit [DecidableEq α] in
/-- Operator conjugacy of orthogonal ground-space projectors under physical blocking. -/
theorem starProjection_map_groundSpace_blockTensor_conj
    (A : MPTensor α (Fin D)) (p N : ℕ) :
    ((groundSpace A (N * p)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection =
      (blockedConfigLinearIsometryEquiv N p).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((groundSpace (Kraus.block A p) N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection.comp
          (ContinuousLinearEquiv.toContinuousLinearMap
            (blockedConfigLinearIsometryEquiv N p).symm.toContinuousLinearEquiv)) := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  exact starProjection_map_groundSpace_blockTensor_map_apply A p N v

omit [DecidableEq α] in
/-- Three blocked sites correspond to \(3p\) original sites, with exact transport of the
orthogonal ground-space projector.  This is the direct three-block specialization used in
blocked overlap estimates; it does not replace a one-site spectator by one original site. -/
theorem starProjection_map_groundSpace_three_blockTensor_conj
    (A : MPTensor α (Fin D)) (p : ℕ) :
    ((groundSpace A (3 * p)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection =
      (blockedConfigLinearIsometryEquiv 3 p).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((groundSpace (Kraus.block A p) 3).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection.comp
          (ContinuousLinearEquiv.toContinuousLinearMap
            (blockedConfigLinearIsometryEquiv 3 p).symm.toContinuousLinearEquiv)) := by
  classical
  exact starProjection_map_groundSpace_blockTensor_conj A p 3

end MPSTensor
