/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BoundaryMap.SpectatorBoundaryGram
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace

/-!
# Interval ground spaces of a block-diagonal tensor

The local ground space of a weighted direct sum with nonzero coefficients
is the sum of the block ground spaces. The same identity holds after adding
free sites on either side. These are the interval spaces in Nachtergaele,
arXiv:cond-mat/9410110, Lemma `commutation` (ii), lines 2444--2463.
-/

@[expose] public section

open MPTensor

private theorem pi_univ_iSup_const {ι ω M : Type*} [Finite ω]
    [AddCommMonoid M] [Module ℂ M] (S : ι → Submodule ℂ M) :
    Submodule.pi (Set.univ : Set ω) (fun _ ↦ ⨆ i, S i) =
      ⨆ i, Submodule.pi (Set.univ : Set ω) (fun _ ↦ S i) := by
  classical
  simp only [← Submodule.iSup_map_single, Submodule.map_iSup]
  exact iSup_comm

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {dim : Fin r → ℕ}

omit [DecidableEq α] [Fintype α] in
/-- The weighted block sum has the sum of the block ground spaces in the
physical Hilbert space. This is the local identity used in PGVWC07,
Theorem 12, with nonzero block coefficients. -/
theorem map_groundSpace_toTensorFromBlocks_eq_iSup [Finite α]
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (L : ℕ) :
    ((groundSpace (toTensorFromBlocks (μ := μ) A) L).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) =
      ⨆ j, ((groundSpace (A j) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simp only [groundSpace_toTensorFromBlocks_eq_iSup μ A hμ,
    Submodule.map_iSup]

omit [DecidableEq α] [Fintype α] in
/-- Each block ground space is contained in the joint ground space of a weighted
block sum with nonzero coefficients. Source: Nachtergaele,
arXiv:cond-mat/9410110, Lemma `commutation` (ii), lines 2444--2463. -/
theorem map_groundSpace_block_le_toTensorFromBlocks [Finite α]
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (ω : Fin r) (L : ℕ) :
    ((groundSpace (A ω) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ ((groundSpace
        (toTensorFromBlocks (μ := μ)
        A) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simpa only [map_groundSpace_toTensorFromBlocks_eq_iSup μ A hμ] using
    (le_iSup (fun β ↦ ((groundSpace (A β) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) ω)

omit [DecidableEq α] [Fintype α] in
private theorem leftBoundaryMap_range_toTensorFromBlocks [Finite α]
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (K L : ℕ) :
    (leftBoundaryMap (toTensorFromBlocks (μ := μ) A) K L).range =
      ⨆ j, (leftBoundaryMap (A j) K L).range := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let T : ((Fin L → α) → NSiteSpace α K) →ₗ[ℂ] NSiteSpace α (K + L) :=
    LinearMap.pi fun σ ↦
      (LinearMap.proj (σ ∘ Fin.castAdd L) : NSiteSpace α K →ₗ[ℂ] ℂ).comp
        (LinearMap.proj (σ ∘ Fin.natAdd K))
  have hfac {D : ℕ} (B : MPTensor α (Fin D)) :
      leftBoundaryMap B K L = T.comp ((groundSpaceMap B K).compLeft (Fin L → α)) := rfl
  simp only [hfac, LinearMap.range_comp, LinearMap.range_compLeft,
    show (groundSpaceMap (toTensorFromBlocks (μ := μ) A) K).range =
      ⨆ j, (groundSpaceMap (A j) K).range from
        groundSpace_toTensorFromBlocks_eq_iSup μ A hμ K,
    pi_univ_iSup_const, Submodule.map_iSup]

omit [DecidableEq α] in
/-- Adding free sites to the right preserves the sum of the block ground
spaces. This identifies the left interval in Nachtergaele,
arXiv:cond-mat/9410110, Lemma `commutation` (ii), for a weighted direct sum. -/
theorem range_leftBoundaryMapES_toTensorFromBlocks_eq_iSup
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (K L : ℕ) :
    (leftBoundaryMapES (toTensorFromBlocks (μ := μ) A) K L).range =
      ⨆ j, (leftBoundaryMapES (A j) K L).range := by
  classical
  simp only [leftBoundaryMapES, LinearMap.coe_toContinuousLinearMap,
    LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    leftBoundaryMap_range_toTensorFromBlocks μ A hμ, Submodule.map_iSup]

omit [DecidableEq α] [Fintype α] in
private theorem tailBoundaryMap_range_toTensorFromBlocks [Finite α]
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (K L : ℕ) :
    (tailBoundaryMap (toTensorFromBlocks (μ := μ) A) K L).range =
      ⨆ j, (tailBoundaryMap (A j) K L).range := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let T : ((Fin K → α) → NSiteSpace α L) →ₗ[ℂ] NSiteSpace α (K + L) :=
    LinearMap.pi fun σ ↦
      (LinearMap.proj (σ ∘ Fin.natAdd K) : NSiteSpace α L →ₗ[ℂ] ℂ).comp
        (LinearMap.proj (σ ∘ Fin.castAdd L))
  have hfac {D : ℕ} (B : MPTensor α (Fin D)) :
      tailBoundaryMap B K L = T.comp ((groundSpaceMap B L).compLeft (Fin K → α)) := rfl
  simp only [hfac, LinearMap.range_comp, LinearMap.range_compLeft,
    show (groundSpaceMap (toTensorFromBlocks (μ := μ) A) L).range =
      ⨆ j, (groundSpaceMap (A j) L).range from
        groundSpace_toTensorFromBlocks_eq_iSup μ A hμ L,
    pi_univ_iSup_const, Submodule.map_iSup]

omit [DecidableEq α] in
/-- Adding free sites to the left preserves the sum of the block ground
spaces. This identifies the right interval in Nachtergaele,
arXiv:cond-mat/9410110, Lemma `commutation` (ii), for a weighted direct sum. -/
theorem range_tailBoundaryMapES_toTensorFromBlocks_eq_iSup
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (K L : ℕ) :
    (tailBoundaryMapES (toTensorFromBlocks (μ := μ) A) K L).range =
      ⨆ j, (tailBoundaryMapES (A j) K L).range := by
  classical
  simp only [tailBoundaryMapES, LinearMap.coe_toContinuousLinearMap,
    LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    tailBoundaryMap_range_toTensorFromBlocks μ A hμ, Submodule.map_iSup]

omit [DecidableEq α] in
/-- Reassociating three consecutive intervals preserves the sum of the
right interval ground spaces of the blocks. This is the right projector
space in Nachtergaele, arXiv:cond-mat/9410110, Lemma `commutation` (ii). -/
theorem range_reassocTailBoundaryMapES_toTensorFromBlocks_eq_iSup
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (K L Q : ℕ) :
    (reassocTailBoundaryMapES (toTensorFromBlocks (μ := μ) A) K L Q).range =
      ⨆ j, (reassocTailBoundaryMapES (A j) K L Q).range := by
  classical
  simp only [reassocTailBoundaryMapES, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, range_tailBoundaryMapES_toTensorFromBlocks_eq_iSup μ A hμ,
    Submodule.map_iSup]

end MPSTensor
