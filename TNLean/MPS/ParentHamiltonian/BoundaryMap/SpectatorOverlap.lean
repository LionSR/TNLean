/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BoundaryMap.SpectatorBoundaryGram
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import QICLean.Algebra.Combinatorics.FiniteCauchySchwarz

/-!
# Overlap bounds with spectator sites

An overlap bound on a common interval is unchanged when the configurations
outside that interval are allowed to vary. This supplies the overlap bounds
used for the extended block spaces in Nachtergaele,
arXiv:cond-mat/9410110, proof of Lemma `commutation` (ii), lines 2533--2577.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

private theorem norm_inner_le_of_fibers (x y : PiLp 2 E) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, ‖⟪x i, y i⟫_ℂ‖ ≤ ε * ‖x i‖ * ‖y i‖) :
    ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖ := by
  rw [PiLp.inner_apply, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, mul_assoc]
  exact Finset.norm_sum_le_mul_sqrt_mul_sqrt _ _ (fun i ↦ ‖x i‖) (fun i ↦ ‖y i‖) hε
    fun i _ ↦ h i

variable {ω β γ : Type*} [Finite ω] [Fintype β] [Fintype γ]

private theorem norm_inner_le_of_reindexed_fibers
    (e : ω × β ≃ γ) (x y : EuclideanSpace ℂ γ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, ‖⟪(WithLp.toLp 2 (fun j ↦ x (e (i, j))) : EuclideanSpace ℂ β),
      (WithLp.toLp 2 (fun j ↦ y (e (i, j))) : EuclideanSpace ℂ β)⟫_ℂ‖ ≤
      ε * ‖(WithLp.toLp 2 (fun j ↦ x (e (i, j))) : EuclideanSpace ℂ β)‖ *
        ‖(WithLp.toLp 2 (fun j ↦ y (e (i, j))) : EuclideanSpace ℂ β)‖) :
    ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖ := by
  let := Fintype.ofFinite ω
  let F := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (e.symm.trans (Equiv.sigmaEquivProd ω β).symm)).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : ω) (_ : β) ↦ ℂ))
  have hF : ∀ i, ‖⟪F x i, F y i⟫_ℂ‖ ≤ ε * ‖F x i‖ * ‖F y i‖ := h
  simpa only [F.inner_map_map, F.norm_map] using norm_inner_le_of_fibers (F x) (F y) hε hF

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}

omit [DecidableEq α] in
/-- An overlap bound on the common middle interval controls vectors whose
restrictions to that interval lie in the two ground spaces, uniformly in
both spectator lengths. This is the finite-sum form of the overlap bound
in Nachtergaele, arXiv:cond-mat/9410110, Lemma `commutation` (ii). -/
theorem norm_inner_le_of_middle_map_groundSpace
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) (K L Q : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hAB : ∀ x ∈ ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap), ∀ y ∈
        ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap),
      ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖)
    (x y : EuclideanSpace ℂ (Fin (K + L + Q) → α))
    (hx : ∀ u : (Fin K → α), ∀ v : (Fin Q → α),
      (WithLp.toLp 2 (fun w ↦ x (Fin.append (Fin.append u w) v)) :
        EuclideanSpace ℂ (Fin L → α)) ∈ ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap))
    (hy : ∀ u : (Fin K → α), ∀ v : (Fin Q → α),
      (WithLp.toLp 2 (fun w ↦ y (Fin.append (Fin.append u w) v)) :
        EuclideanSpace ℂ (Fin L → α)) ∈ ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) :
    ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖ := by
  apply norm_inner_le_of_reindexed_fibers
    ((Equiv.prodComm (Fin Q → α) (Fin (K + L) → α)).trans (Fin.appendEquiv (K + L) Q))
    x y hε
  exact fun v ↦ norm_inner_le_of_reindexed_fibers (Fin.appendEquiv K L) _ _ hε
    (fun u ↦ hAB _ (hx u v) _ (hy u v))

omit [DecidableEq α] in
private theorem leftBoundaryMapES_middle_mem
    (A : MPTensor α (Fin D₁)) (K L Q : ℕ)
    (x : BoundaryFamilySpace (D := D₁) (Fin Q → α))
    (u : (Fin K → α)) (v : (Fin Q → α)) :
    (WithLp.toLp 2 (fun w ↦ leftBoundaryMapES A (K + L) Q x
      (Fin.append (Fin.append u w) v)) : EuclideanSpace ℂ (Fin L → α)) ∈
      ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  classical
  rw [mem_map_groundSpace_iff]
  change (fun w ↦ leftBoundaryMap A (K + L) Q
    (boundaryFamilyEquiv (D := D₁) (Fin Q → α) x) (Fin.append (Fin.append u w) v)) ∈ _
  simpa only [tailRestrictₗ,
    LinearMap.coe_mk, AddHom.coe_mk, leftBoundaryMap_append] using
      (groundSpace_inTailGround A K L
        (show groundSpaceMap A (K + L)
          (boundaryFamilyEquiv (D := D₁) (Fin Q → α) x v) ∈ groundSpace A (K + L) from
            ⟨_, rfl⟩) u)

omit [DecidableEq α] in
private theorem reassocTailBoundaryMapES_middle_mem
    (A : MPTensor α (Fin D₁)) (K L Q : ℕ)
    (x : BoundaryFamilySpace (D := D₁) (Fin K → α))
    (u : (Fin K → α)) (v : (Fin Q → α)) :
    (WithLp.toLp 2 (fun w ↦ reassocTailBoundaryMapES A K L Q x
      (Fin.append (Fin.append u w) v)) : EuclideanSpace ℂ (Fin L → α)) ∈
      ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  classical
  rw [mem_map_groundSpace_iff]
  change (fun w ↦ reassocTailBoundaryMapES A K L Q x
    (Fin.append (Fin.append u w) v)) ∈ groundSpace A L
  simpa only [prefixRestrictₗ, LinearMap.coe_mk, AddHom.coe_mk,
    reassocTailBoundaryMapES_apply_threeBlock] using
      (show prefixRestrictₗ v (groundSpaceMap A (L + Q)
        (boundaryFamilyEquiv (D := D₁) (Fin K → α) x u)) ∈ groundSpace A L from
          (prefixRestrictₗ_groundSpaceMap A v _).symm ▸ ⟨_, rfl⟩)

omit [DecidableEq α] in
/-- The middle-interval overlap bound also bounds two left boundary vectors,
independently of both spectator lengths. This supplies the within-family
bound in Nachtergaele, arXiv:cond-mat/9410110, Lemma `commutation` (ii). -/
theorem norm_inner_leftBoundaryMapES_le
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) (K L Q : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hAB : ∀ x ∈ ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap), ∀ y ∈
        ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap),
      ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖)
    (x : BoundaryFamilySpace (D := D₁) (Fin Q → α))
    (y : BoundaryFamilySpace (D := D₂) (Fin Q → α)) :
    ‖⟪leftBoundaryMapES A (K + L) Q x, leftBoundaryMapES B (K + L) Q y⟫_ℂ‖ ≤
      ε * ‖leftBoundaryMapES A (K + L) Q x‖ * ‖leftBoundaryMapES B (K + L) Q y‖ := by
  classical
  exact norm_inner_le_of_middle_map_groundSpace A B K L Q hε hAB _ _
    (leftBoundaryMapES_middle_mem A K L Q x) (leftBoundaryMapES_middle_mem B K L Q y)

omit [DecidableEq α] in
/-- The middle-interval overlap bound also bounds two right boundary vectors,
independently of both spectator lengths. This is the other within-family
bound in Nachtergaele, arXiv:cond-mat/9410110, Lemma `commutation` (ii). -/
theorem norm_inner_reassocTailBoundaryMapES_le
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) (K L Q : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hAB : ∀ x ∈ ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap), ∀ y ∈
        ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap),
      ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖)
    (x : BoundaryFamilySpace (D := D₁) (Fin K → α))
    (y : BoundaryFamilySpace (D := D₂) (Fin K → α)) :
    ‖⟪reassocTailBoundaryMapES A K L Q x, reassocTailBoundaryMapES B K L Q y⟫_ℂ‖ ≤
      ε * ‖reassocTailBoundaryMapES A K L Q x‖ * ‖reassocTailBoundaryMapES B K L Q y‖ := by
  classical
  exact norm_inner_le_of_middle_map_groundSpace A B K L Q hε hAB _ _
    (reassocTailBoundaryMapES_middle_mem A K L Q x)
    (reassocTailBoundaryMapES_middle_mem B K L Q y)

omit [DecidableEq α] in
/-- The middle-interval overlap bound controls a left boundary vector and a
right boundary vector of another tensor. This is the cross-family bound
in Nachtergaele, arXiv:cond-mat/9410110, Lemma `commutation` (ii). -/
theorem norm_inner_left_reassocTailBoundaryMapES_le
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) (K L Q : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hAB : ∀ x ∈ ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap), ∀ y ∈
        ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap),
      ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖)
    (x : BoundaryFamilySpace (D := D₁) (Fin Q → α))
    (y : BoundaryFamilySpace (D := D₂) (Fin K → α)) :
    ‖⟪leftBoundaryMapES A (K + L) Q x, reassocTailBoundaryMapES B K L Q y⟫_ℂ‖ ≤
      ε * ‖leftBoundaryMapES A (K + L) Q x‖ * ‖reassocTailBoundaryMapES B K L Q y‖ := by
  classical
  exact norm_inner_le_of_middle_map_groundSpace A B K L Q hε hAB _ _
    (leftBoundaryMapES_middle_mem A K L Q x)
    (reassocTailBoundaryMapES_middle_mem B K L Q y)

end MPSTensor
