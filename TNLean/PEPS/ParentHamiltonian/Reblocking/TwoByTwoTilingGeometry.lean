/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.Analysis.Projection.MatrixStarProjection
public import TNLean.PEPS.Graph.Torus.KitaevPeriodicTiling
public import TNLean.PEPS.Graph.Torus.TorusLabelledBondGeometry
public import TNLean.PEPS.Injectivity.Boundary.PhysicalStateNormalization
import QICLean.Algebra.Matrix.MatrixReindex

/-!
# Shared Hilbert-space, depth-1 unitary, and tiling geometry for `2 × 2` PEPS RG

This module contains the representation-independent constructions used by all `2 × 2`
depth-1 ambient unitary renormalization developments (`MultiplicityRegularTwoByTwoUnitary`,
`MultiplicityRegularTwoByTwoGeometries`, `RegularTwoByTwoInhomogeneousUnitary`, and the
excited-spectrum / semi-regular reblocking modules):

1. **Hilbert-space tensor products and projector conjugation:**
   `toEuclideanLin_conjTranspose_of_isometryEquiv`, `physicalStateProductRight`,
   `physicalStateProductRightIsometry`, `starProjection_map_physicalStateProductRight`,
   `toMatrix_starProjection_map_physicalStateProductRight`,
   `unitary_conjugate_starProjectionMatrix`, `unitary_conjugate_kernel_and_projector`,
   `physicalSubspaceProduct`, `finrank_physicalSubspaceProduct`, `submoduleIsometryEquiv`, and
   `physicalStateProduct_factorization_of_step`.
2. **Unified depth-1 blockwise ambient unitaries and open-network combinatorics:**
   `twoByTwoBlockSplitEquiv`, `openLegConfig`, `openNetPhysEquiv`, `openNetBondPackEquiv`,
   `twoByTwoDepthOneSplitEquiv`, `twoByTwoDepthOneAmbientMatrix`, `onSiteUnitary`,
   `twoByTwoDepthOneRenormUnitary`, `twoByTwoDepthOneRenormMatrix`, and the uniform-block
   abbreviations `openNetAmbientMatrix` and `openNetRenormUnitary`.
3. **Pure four-valent `2 × 2` tiling geometries:**
   periodic doubled-coordinate shifts (`doubleCoord_sub1`, `doubleCoord_sub0`), periodic torus
   (`multRegTorusLegEquiv`, `torusClosedTwist`, `torusFineBondEquiv`), open rectangle
   (`OpenRectVertex`, `OpenRectInteriorBond`, `OpenRectBoundary`, `openRectTilingEquiv`,
   `openRectLegEquiv`, `openRectFineBoundaryEquiv`, `openRectFineBondEquiv`), and twisted cylinder
   (`CylVertex`, `CylInteriorBond`, `CylBoundary`, `cylTilingEquiv`, `cylLegEquiv`,
   `cylFineBoundaryEquiv`, `cylFineBondEquiv`, `cylTwist`).

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Observations 6.5–6.6,
Theorems 5.7, 5.9, and 6.9 (`Papers/1001.3807/paper_v3.tex`, lines 1515–1621, 1818–1915, 2027–2076).
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder
namespace TNLean.PEPS

/-! ### Hilbert-space tensor products and orthogonal-projector conjugation -/

section HilbertSpaceProjectors
variable {ι κ : Type*}

/-- For a linear isometry equivalence `U` represented by matrix `M`, the conjugate transpose `Mᴴ`
represents `U.symm`. Source: SCP10, Observation 6.6. -/
theorem toEuclideanLin_conjTranspose_of_isometryEquiv {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) (M : Matrix β α ℂ)
    (hM : Matrix.toEuclideanLin M = U.toLinearMap) :
    Matrix.toEuclideanLin Mᴴ = U.symm.toLinearMap := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM]; ext1 y
  exact ext_inner_left ℂ fun x ↦ by
    rw [LinearMap.adjoint_inner_right]; simpa using U.inner_map_map x (U.symm y)

/-- Right tensor-product linear map `ψ ↦ ψ ⊗ ω`. Source: SCP10, Observation 6.6. -/
def physicalStateProductRight (ω : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ (ι × κ) where
  toFun ψ := physicalStateProduct ψ ω
  map_add' _ _ := WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct, add_mul]
  map_smul' _ _ := WithLp.ofLp_injective 2 <| funext fun _ ↦ by
    simp [physicalStateProduct, mul_assoc]

/-- Right tensoring with a unit vector `ω` is a linear isometry. Source: SCP10, Obs. 6.6. -/
def physicalStateProductRightIsometry [Fintype ι] [Fintype κ]
    (ω : EuclideanSpace ℂ κ) (hω : ‖ω‖ = 1) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ) :=
  { physicalStateProductRight ω with
    norm_map' := fun ψ ↦ by
      change ‖physicalStateProduct ψ ω‖ = ‖ψ‖; rw [norm_physicalStateProduct, hω, mul_one] }

/-- Inner product of two factorized physical states is the product of inner products. SCP10, 6.6. -/
theorem inner_physicalStateProduct [Fintype ι] [Fintype κ]
    (ψ₁ ψ₂ : EuclideanSpace ℂ ι) (ω₁ ω₂ : EuclideanSpace ℂ κ) :
    ⟪physicalStateProduct ψ₁ ω₁, physicalStateProduct ψ₂ ω₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪ω₁, ω₂⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    physicalStateProduct, star_mul', Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Orthogonal projection onto `K ⊗ ℂ ω` acts on products as `Π_K ⊗ |ω⟩⟨ω|`. SCP10, Obs. 6.6. -/
theorem starProjection_map_physicalStateProductRight [Fintype ι] [Fintype κ]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (ω : EuclideanSpace ℂ κ) (hω : ‖ω‖ = 1)
    (φ : EuclideanSpace ℂ ι) (ξ : EuclideanSpace ℂ κ) :
    (K.map (physicalStateProductRight ω)).starProjection (physicalStateProduct φ ξ) =
      ⟪ω, ξ⟫_ℂ • physicalStateProduct (K.starProjection φ) ω := by
  let L := K.map (physicalStateProductRight ω)
  let v := ⟪ω, ξ⟫_ℂ • physicalStateProduct (K.starProjection φ) ω
  have hsub : physicalStateProduct φ ξ - v ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨η, hη, rfl⟩
    change ⟪physicalStateProduct η ω, physicalStateProduct φ ξ - v⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, inner_physicalStateProduct, inner_physicalStateProduct]
    have hK : ⟪η, K.starProjection φ⟫_ℂ = ⟪η, φ⟫_ℂ := (sub_eq_zero.mp <| by
      rw [← inner_sub_right]
      exact (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal φ) η hη).symm
    simp [inner_self_eq_norm_sq_to_K, hω, hK, mul_comm ⟪ω, ξ⟫_ℂ]
  change L.starProjection (physicalStateProduct φ ξ) = v
  conv_lhs => rw [show physicalStateProduct φ ξ = v + (physicalStateProduct φ ξ - v) by abel]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr (show v ∈ L from
      L.smul_mem _ ⟨K.starProjection φ, K.starProjection_apply_mem φ, rfl⟩),
    L.starProjection_apply_eq_zero_iff.mpr hsub, add_zero]

/-- Matrix form of the orthogonal projector onto `K ⊗ ℂ ω`: `Π_K ⊗ |ω⟩⟨ω|`. SCP10, Obs. 6.6. -/
theorem toMatrix_starProjection_map_physicalStateProductRight [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (ω : EuclideanSpace ℂ κ) (hω : ‖ω‖ = 1) :
    (K.map (physicalStateProductRight ω)).starProjectionMatrix =
      Matrix.kroneckerMap (· * ·) (K.starProjectionMatrix)
        (Matrix.vecMulVec ω.ofLp (star ω.ofLp)) := by
  apply Matrix.toEuclideanLin.injective; rw [Submodule.toEuclideanLin_starProjectionMatrix]; ext1 v
  let b := EuclideanSpace.basisFun (ι × κ) ℂ
  let MK := K.starProjectionMatrix
  rw [← b.sum_repr v, map_sum, map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul]; congr 1; apply WithLp.ofLp_injective 2; funext q
  have hK (q₁ : ι) : (K.starProjection (EuclideanSpace.basisFun ι ℂ p.1)).ofLp q₁ = MK q₁ p.1 := by
    have he : (Matrix.toEuclideanLin MK (EuclideanSpace.basisFun ι ℂ p.1)).ofLp q₁ =
        (K.starProjection (EuclideanSpace.basisFun ι ℂ p.1)).ofLp q₁ :=
      congrArg (fun f ↦ (f (EuclideanSpace.basisFun ι ℂ p.1)).ofLp q₁)
        (Matrix.toEuclideanLin.apply_symm_apply K.starProjection.toLinearMap)
    rw [← he]; change (MK *ᵥ (EuclideanSpace.basisFun ι ℂ p.1).ofLp) q₁ = MK q₁ p.1
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  have hbp : b p = physicalStateProduct
      (EuclideanSpace.basisFun ι ℂ p.1) (EuclideanSpace.basisFun κ ℂ p.2) :=
    WithLp.ofLp_injective 2 <| funext fun q' ↦ by
      simp [b, physicalStateProduct, EuclideanSpace.basisFun_apply, Prod.ext_iff]
      split_ifs <;> simp_all
  rw [show (Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) MK
        (Matrix.vecMulVec ω.ofLp (star ω.ofLp))) (b p)).ofLp q =
      MK q.1 p.1 * (ω.ofLp q.2 * star (ω.ofLp p.2)) by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, b, EuclideanSpace.basisFun_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]]
  change ((K.map (physicalStateProductRight ω)).starProjection (b p)).ofLp q = _
  rw [hbp, starProjection_map_physicalStateProductRight K ω hω]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, physicalStateProduct,
    show ⟪ω, EuclideanSpace.basisFun κ ℂ p.2⟫_ℂ = star (ω.ofLp p.2) by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.basisFun_apply],
    hK]; ring

/-- Restriction of a `LinearIsometryEquiv` along an equality of mapped submodules. SCP10. -/
def submoduleIsometryEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (S₁ : Submodule ℂ E₁) (S₂ : Submodule ℂ E₂)
    (hmap : Submodule.map U.toLinearMap S₁ = S₂) : S₁ ≃ₗᵢ[ℂ] S₂ :=
  ({ toLinearEquiv := U.toLinearEquiv.submoduleMap S₁
     norm_map' := fun x ↦ U.norm_map x.val } : S₁ ≃ₗᵢ[ℂ] Submodule.map U.toLinearMap S₁).trans
    (LinearIsometryEquiv.ofEq _ _ hmap)

/-- Tensoring with a unit vector `ω` identifies `K` isometrically with `K ⊗ ℂ ω`. SCP10, 6.6. -/
def physicalStateProductRightEquiv [Fintype ι] [Fintype κ] (ω : EuclideanSpace ℂ κ) (hω : ‖ω‖ = 1)
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) : K ≃ₗᵢ[ℂ] K.map (physicalStateProductRight ω) :=
  let J := (physicalStateProductRightIsometry (ι := ι) ω hω).comp K.subtypeₗᵢ
  J.equivRange.trans <| LinearIsometryEquiv.ofEq _ _ <| Submodule.ext fun _ ↦
    ⟨fun ⟨⟨y, hy⟩, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨⟨y, hy⟩, hz⟩⟩

/-- A unitary carrying a subspace `S` onto `L` conjugates the orthogonal projector onto `S` into
the one onto `L`. Source: SCP10, Observation 6.6. -/
theorem unitary_conjugate_starProjectionMatrix {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (M : Matrix β α ℂ) (hM : Matrix.toEuclideanLin M = U.toLinearMap)
    (S : Submodule ℂ (EuclideanSpace ℂ α)) (L : Submodule ℂ (EuclideanSpace ℂ β))
    (hmap : Submodule.map U.toLinearMap S = L) :
    M * S.starProjectionMatrix * Mᴴ = L.starProjectionMatrix := by
  subst hmap
  apply Matrix.toEuclideanLin.injective; ext1 y
  rw [Submodule.toEuclideanLin_starProjectionMatrix, Matrix.toLpLin_mul_same,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply, hM,
    toEuclideanLin_conjTranspose_of_isometryEquiv U M hM,
    Submodule.toEuclideanLin_starProjectionMatrix]
  exact (U.toLinearIsometry.map_starProjection S (U.symm y)).trans
    (congrArg (S.map U.toLinearMap).starProjection (U.apply_symm_apply y))

/-- A unitary carrying `S` onto `K ⊗ ℂ ω` identifies `S` isometrically with `K`. SCP10, 6.6. -/
theorem exists_isometryEquiv_physicalStateProduct {α : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ))
    (S : Submodule ℂ (EuclideanSpace ℂ α)) (K : Submodule ℂ (EuclideanSpace ℂ ι))
    (ω : EuclideanSpace ℂ κ) (hω : ‖ω‖ = 1)
    (hmap : Submodule.map U.toLinearMap S = Submodule.map (physicalStateProductRight ω) K) :
    ∃ Φ : S ≃ₗᵢ[ℂ] K, ∀ x : S, U x.val = physicalStateProduct (Φ x).val ω :=
  ⟨(submoduleIsometryEquiv U S _ hmap).trans (physicalStateProductRightEquiv ω hω K).symm,
    fun x ↦ (congrArg Subtype.val ((physicalStateProductRightEquiv ω hω K).apply_symm_apply
      (submoduleIsometryEquiv U S _ hmap x))).symm⟩

/-- Unitary conjugation of a PSD operator and its kernel/orthogonal projector onto `K ⊗ ℂ ω`.
Source: SCP10, Observation 6.6. -/
theorem unitary_conjugate_kernel_and_projector
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ (β × γ))
    (M : Matrix (β × γ) α ℂ) (hM : Matrix.toEuclideanLin M = U.toLinearMap)
    (Hf : Matrix α α ℂ) (hHf : Hf.PosSemidef) (Hc : Matrix β β ℂ) (ω : EuclideanSpace ℂ γ)
    (hω : ‖ω‖ = 1) (hmap : Submodule.map U.toLinearMap (Matrix.toEuclideanLin Hf).ker =
      Submodule.map (physicalStateProductRight ω) (Matrix.toEuclideanLin Hc).ker) :
    let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
    (M * Hf * Mᴴ).PosSemidef ∧
      (Matrix.toEuclideanLin (M * Hf * Mᴴ)).ker =
        Submodule.map (physicalStateProductRight ω) Gc ∧
      M * Gf.starProjectionMatrix * Mᴴ =
        Matrix.kroneckerMap (· * ·) (Gc.starProjectionMatrix)
          (Matrix.vecMulVec ω.ofLp (star ω.ofLp)) ∧
      ∃ Φ : Gf ≃ₗᵢ[ℂ] Gc, ∀ x : Gf, U x.val = physicalStateProduct (Φ x).val ω := by
  refine ⟨hHf.mul_mul_conjTranspose_same M, ?_,
    (unitary_conjugate_starProjectionMatrix U M hM _ _ hmap).trans
      (toMatrix_starProjection_map_physicalStateProductRight _ ω hω),
    exists_isometryEquiv_physicalStateProduct U _ _ ω hω hmap⟩
  rw [← hmap]; ext y
  change Matrix.toEuclideanLin (M * Hf * Mᴴ) y = 0 ↔ _
  rw [show Matrix.toEuclideanLin (M * Hf * Mᴴ) y = U (Matrix.toEuclideanLin Hf (U.symm y)) by
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.comp_apply, hM, toEuclideanLin_conjTranspose_of_isometryEquiv U M hM]; rfl,
    map_eq_zero_iff U U.injective]
  exact ⟨fun hy ↦ ⟨U.symm y, hy, U.apply_symm_apply y⟩, fun ⟨x, hx, hxy⟩ ↦ by
    rw [← hxy]; change Matrix.toEuclideanLin Hf (U.symm (U x)) = 0; rwa [U.symm_apply_apply]⟩

/-- Tensor product of two physical subspaces inside `EuclideanSpace ℂ (ι × κ)`. SCP10, 6.5–6.6. -/
def physicalSubspaceProduct (K : Submodule ℂ (EuclideanSpace ℂ ι))
    (L : Submodule ℂ (EuclideanSpace ℂ κ)) : Submodule ℂ (EuclideanSpace ℂ (ι × κ)) :=
  Submodule.span ℂ {z | ∃ ψ ∈ K, ∃ ω ∈ L, z = physicalStateProduct ψ ω}

/-- Tensor product of two spanned subspaces is spanned by products of generators. SCP10, 6.5–6.6. -/
theorem physicalSubspaceProduct_span_range {α β : Type*}
    (f : α → EuclideanSpace ℂ ι) (g : β → EuclideanSpace ℂ κ) :
    physicalSubspaceProduct (Submodule.span ℂ (Set.range f)) (Submodule.span ℂ (Set.range g)) =
      Submodule.span ℂ (Set.range fun p : α × β ↦ physicalStateProduct (f p.1) (g p.2)) := by
  let S := Submodule.span ℂ (Set.range fun p : α × β ↦ physicalStateProduct (f p.1) (g p.2))
  let B : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ (ι × κ) :=
    LinearMap.mk₂ ℂ physicalStateProduct
      (fun _ _ _ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct]; ring)
      (fun _ _ _ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct]; ring)
      (fun _ _ _ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct]; ring)
      (fun _ _ _ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct]; ring)
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨ψ, hψ, ω, hω, h⟩ ↦ h ▸ ?_)
    (Submodule.span_le.mpr fun _ ⟨⟨a, b⟩, h⟩ ↦ h ▸ Submodule.subset_span
      ⟨f a, Submodule.subset_span ⟨a, rfl⟩, g b, Submodule.subset_span ⟨b, rfl⟩, rfl⟩)
  refine Submodule.span_induction (p := fun x _ ↦ B x ω ∈ S) ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [S.add_mem h₁ h₂])
    (fun c _ _ hx ↦ by simp [S.smul_mem c hx]) hψ
  rintro _ ⟨a, rfl⟩
  exact Submodule.span_induction (p := fun y _ ↦ B (f a) y ∈ S)
    (by rintro _ ⟨b, rfl⟩; exact Submodule.subset_span ⟨(a, b), rfl⟩) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [S.add_mem h₁ h₂])
    (fun c _ _ hy ↦ by simp [S.smul_mem c hy]) hω

/-- `finrank (physicalSubspaceProduct K L) = finrank K * finrank L`. Source: SCP10, Obs. 6.5–6.6. -/
theorem finrank_physicalSubspaceProduct [Finite ι] [Finite κ]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (L : Submodule ℂ (EuclideanSpace ℂ κ)) :
    Module.finrank ℂ (physicalSubspaceProduct K L) = Module.finrank ℂ K * Module.finrank ℂ L := by
  classical
  have : Fintype ι := Fintype.ofFinite ι; have : Fintype κ := Fintype.ofFinite κ
  let bK := stdOrthonormalBasis ℂ K; let bL := stdOrthonormalBasis ℂ L
  let v : Fin (Module.finrank ℂ K) × Fin (Module.finrank ℂ L) → EuclideanSpace ℂ (ι × κ) :=
    fun p ↦ physicalStateProduct (bK p.1).val (bL p.2).val
  have hortho : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun p q ↦ by
    rw [inner_physicalStateProduct]
    change ⟪bK p.1, bK q.1⟫_ℂ * ⟪bL p.2, bL q.2⟫_ℂ = _
    rw [orthonormal_iff_ite.mp bK.orthonormal p.1 q.1,
      orthonormal_iff_ite.mp bL.orthonormal p.2 q.2]
    simp [Prod.ext_iff]; split_ifs <;> simp_all
  have hspan : physicalSubspaceProduct K L = Submodule.span ℂ (Set.range v) := by
    conv_lhs =>
      rw [← (by simpa [Submodule.map_span, ← Set.range_comp] using
            congrArg (Submodule.map K.subtype) bK.toBasis.span_eq :
            Submodule.span ℂ (Set.range (Subtype.val ∘ (bK : _ → K))) = K),
          ← (by simpa [Submodule.map_span, ← Set.range_comp] using
            congrArg (Submodule.map L.subtype) bL.toBasis.span_eq :
            Submodule.span ℂ (Set.range (Subtype.val ∘ (bL : _ → L))) = L)]
    exact physicalSubspaceProduct_span_range (Subtype.val ∘ bK) (Subtype.val ∘ bL)
  rw [hspan, finrank_span_eq_card hortho.linearIndependent, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- A linear map sending a spanning family to nonzero multiples of another family maps one span
onto the other. -/
theorem map_span_range_eq_of_smul {S E F : Type*} [AddCommMonoid E] [Module ℂ E]
    [AddCommMonoid F] [Module ℂ F] (f : E →ₗ[ℂ] F) {u : S → E} {v : S → F} {r : ℂ} (hr : r ≠ 0)
    (h : ∀ i, f (u i) = r • v i) :
    Submodule.map f (Submodule.span ℂ (Set.range u)) = Submodule.span ℂ (Set.range v) := by
  rw [Submodule.map_span, ← Set.range_comp]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_) <;> rintro _ ⟨i, rfl⟩
  · rw [Function.comp_apply, h i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [← inv_smul_smul₀ hr (v i), ← h i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Consequences of a factorizing renormalization step.** Let a unitary `U` send every state of
a family `ψf` to a positive multiple of a product of a state of `ψc` and a unit vector of `Ω`, and
let every pair of labels of `ψc` and `Ω` occur. Then the normalized states, all superpositions and
the whole span factorize in the same way. Source: SCP10, Observations 6.5–6.6. -/
theorem physicalStateProduct_factorization_of_step {S F J K γ : Type*} [Fintype S] [Fintype ι]
    [Fintype κ] [Fintype γ] (U : EuclideanSpace ℂ γ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ))
    (ψf : F → EuclideanSpace ℂ γ) (ψc : J → EuclideanSpace ℂ ι) (Ω : K → EuclideanSpace ℂ κ)
    {s : S → F} (hs : Function.Surjective s) {p : S → J × K} (hp : Function.Surjective p)
    {R : ℝ} (hR : 0 < R) (hΩ : ∀ δ, ‖Ω δ‖ = 1)
    (hstep : ∀ i, U (ψf (s i)) = (R : ℂ) • physicalStateProduct (ψc (p i).1) (Ω (p i).2)) :
    let Imf := Submodule.span ℂ (Set.range ψf)
    let Imc := Submodule.span ℂ (Set.range ψc)
    let Lanc := Submodule.span ℂ (Set.range Ω)
    (∀ i,
      U.symm (physicalStateProduct (ψc (p i).1) (Ω (p i).2)) = (R : ℂ)⁻¹ • ψf (s i) ∧
      U ((‖ψf (s i)‖ : ℂ)⁻¹ • ψf (s i)) =
        physicalStateProduct ((‖ψc (p i).1‖ : ℂ)⁻¹ • ψc (p i).1) (Ω (p i).2) ∧
      U.symm (physicalStateProduct ((‖ψc (p i).1‖ : ℂ)⁻¹ • ψc (p i).1) (Ω (p i).2)) =
        (‖ψf (s i)‖ : ℂ)⁻¹ • ψf (s i)) ∧
      (∀ z : S → ℂ, U (∑ i, z i • ψf (s i)) =
        (R : ℂ) • ∑ i, z i • physicalStateProduct (ψc (p i).1) (Ω (p i).2)) ∧
      Submodule.map U.toLinearMap Imf = physicalSubspaceProduct Imc Lanc ∧
      (∃ Φ : Imf ≃ₗᵢ[ℂ] physicalSubspaceProduct Imc Lanc, ∀ x : Imf, (Φ x).val = U x.val) ∧
      Module.finrank ℂ Imf = Module.finrank ℂ Imc * Module.finrank ℂ Lanc := by
  dsimp only
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hmap : Submodule.map U.toLinearMap (Submodule.span ℂ (Set.range ψf)) =
      physicalSubspaceProduct (Submodule.span ℂ (Set.range ψc))
        (Submodule.span ℂ (Set.range Ω)) := by
    rw [physicalSubspaceProduct_span_range, ← hs.range_comp ψf, ← hp.range_comp]
    exact map_span_range_eq_of_smul U.toLinearMap hR' hstep
  let Φ := submoduleIsometryEquiv U _ _ hmap
  refine ⟨fun i ↦ ?_, fun z ↦ ?_, hmap, ⟨Φ, fun _ ↦ rfl⟩,
    by rw [Φ.toLinearEquiv.finrank_eq, finrank_physicalSubspaceProduct]⟩
  · have hnorm := LinearIsometry.normalized_physicalStateProduct U.toLinearIsometry _ _ _ hR
      (hΩ _) (hstep i)
    exact ⟨U.symm_apply_eq.mpr (by rw [map_smul, hstep i, inv_smul_smul₀ hR']), hnorm,
      U.symm_apply_eq.mpr hnorm.symm⟩
  · rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hstep i, smul_comm]

end HilbertSpaceProjectors

/-! ### Unified depth-1 blockwise ambient unitaries and open-network combinatorics -/

section DepthOneBlockUnitary
variable {G P V FV E FE B : Type*}
local notation "M4" => Matrix (Fin 4 → P) (Fin 4 → P) ℂ
local notation "UG4" => Matrix.unitaryGroup (Fin 4 → P) ℂ

/-- Split a `2 × 2` block into site `0` (coarse) and sites `1, 2, 3` (ancilla). SCP10, Obs. 6.6. -/
def twoByTwoBlockSplitEquiv (P : Type*) : (Fin 4 → P) ≃ P × (Fin 3 → P) :=
  (Fin.consEquiv (fun _ : Fin 4 ↦ P)).symm

/-- Evaluate incident leg labels at `v` from interior bonds `η`, twists `tw`, and boundary `β`. -/
def openLegConfig {X : Type*} [SMul G X] (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G)
    (η : E → X) (β : B → X) (v : V) (j : Fin 4) : X :=
  match leg.symm (v, j) with
  | Sum.inl (e, false) => η e
  | Sum.inl (e, true) => tw e • η e
  | Sum.inr b => β b

/-- Physical grouping bijection from fine spins `FV → P` to block spins `V → Fin 4 → P`. SCP10. -/
def openNetPhysEquiv (tile : V × Fin 4 ≃ FV) : (FV → P) ≃ (V → Fin 4 → P) :=
  (tile.arrowCongr (Equiv.refl P)).symm.trans (Equiv.curry V (Fin 4) P)

/-- Pack coarse paired bonds and four internal block bonds into fine interior bonds. SCP10. -/
def openNetBondPackEquiv (bondEq : (E × Fin 2) ⊕ (V × Fin 4) ≃ FE) (X : Type*) :
    ((E → X × X) × (V → Fin 4 → X)) ≃ (FE → X) :=
  ⟨fun p fe ↦ match bondEq.symm fe with
      | Sum.inl (e, k) => if k = 0 then (p.1 e).1 else (p.1 e).2
      | Sum.inr (v, i) => p.2 v i,
   fun f ↦ (fun e ↦ (f (bondEq (Sum.inl (e, 0))), f (bondEq (Sum.inl (e, 1)))),
     fun v i ↦ f (bondEq (Sum.inr (v, i)))),
   fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ funext fun _ ↦ by simp),
   fun f ↦ funext fun fe ↦ by
     obtain ⟨⟨_, k⟩ | ⟨_, _⟩, rfl⟩ := bondEq.surjective fe
     · fin_cases k <;> simp
     · simp⟩

/-- Split fine configurations `FV → P` into coarse `(V → P)` and ancilla `(V → Fin 3 → P)`. -/
def twoByTwoDepthOneSplitEquiv (tile : V × Fin 4 ≃ FV) :
    (FV → P) ≃ (V → P) × (V → Fin 3 → P) :=
  ((openNetPhysEquiv (P := P) tile).trans (Equiv.piCongrRight fun _ ↦ twoByTwoBlockSplitEquiv P)
    ).trans (Equiv.arrowProdEquivProdArrow V (fun _ ↦ P) (fun _ ↦ Fin 3 → P))

/-- Kronecker product of unitary matrices is unitary. Source: SCP10, Obs. 6.6. -/
theorem piKronecker_mem_unitaryGroup {I Q : Type*} [Fintype I] [DecidableEq I]
    [Fintype Q] [DecidableEq Q] (W : I → Matrix.unitaryGroup Q ℂ) :
    Matrix.piKronecker (fun i ↦ (W i : Matrix Q Q ℂ)) ∈ Matrix.unitaryGroup (I → Q) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_piKronecker,
    Matrix.piKronecker_mul]
  have hW (i : I) : (W i : Matrix Q Q ℂ)ᴴ * W i = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (W i).property
  simp [hW]

/-- Site-dependent depth-1 ambient matrix `⨂_{v ∈ V} Uloc v` on `FV → P`. SCP10, Obs. 6.6. -/
def twoByTwoDepthOneAmbientMatrix [Fintype V] (tile : V × Fin 4 ≃ FV) (Uloc : V → M4) :
    Matrix (FV → P) (FV → P) ℂ :=
  Matrix.reindex (openNetPhysEquiv (P := P) tile).symm (openNetPhysEquiv (P := P) tile).symm
    (Matrix.piKronecker Uloc)

/-- Any site-dependent depth-1 ambient matrix built from local unitaries is unitary. SCP10. -/
theorem twoByTwoDepthOneAmbientMatrix_mem_unitaryGroup [Fintype P] [DecidableEq P]
    [Fintype V] [Fintype FV] [DecidableEq FV] (tile : V × Fin 4 ≃ FV) (Uloc : V → UG4) :
    twoByTwoDepthOneAmbientMatrix (P := P) tile (fun v ↦ (Uloc v : M4)) ∈
      Matrix.unitaryGroup (FV → P) ℂ := by
  classical
  have hP := Matrix.mem_unitaryGroup_iff'.mp (piKronecker_mem_unitaryGroup Uloc)
  rw [Matrix.star_eq_conjTranspose] at hP
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, twoByTwoDepthOneAmbientMatrix,
    Matrix.conjTranspose_reindex, ← Matrix.reindex_mul, hP]
  ext σ τ; simp [Matrix.reindex_apply, Matrix.one_apply]

/-- A unitary matrix as an isometric automorphism of the Euclidean space. -/
def unitaryEquivOfMem {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (hU : M ∈ Matrix.unitaryGroup α ℂ) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α := by
  have hmul (A B : Matrix α α ℂ) (h : A * B = 1) (ψ) :
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) = ψ := by
    change (Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B) ψ = ψ
    rw [← Matrix.toLpLin_mul_same, h, Matrix.toLpLin_one, LinearMap.id_apply]
  have hL : Mᴴ * M = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hR : M * Mᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  exact
    { toLinearEquiv :=
        { Matrix.toEuclideanLin M with
          invFun := Matrix.toEuclideanLin Mᴴ, left_inv := hmul Mᴴ M hL, right_inv := hmul M Mᴴ hR }
      norm_map' := fun ψ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        change ‖Matrix.toEuclideanLin M ψ‖ ^ 2 = ‖ψ‖ ^ 2
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul Mᴴ M hL] }

/-- Depth-0 product of site-dependent on-site unitaries `⨂_{i ∈ I} W i` on `EuclideanSpace ℂ`. -/
def onSiteUnitary {I : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    (W : I → Matrix.unitaryGroup P ℂ) : EuclideanSpace ℂ (I → P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I → P) :=
  unitaryEquivOfMem _ (piKronecker_mem_unitaryGroup W)

/-- Site-dependent depth-1 ambient renormalization unitary on `FV → P`. SCP10, Obs. 6.6. -/
def twoByTwoDepthOneRenormUnitary [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]
    [Fintype FV] [DecidableEq FV] (tile : V × Fin 4 ≃ FV) (Uloc : V → UG4) :
    EuclideanSpace ℂ (FV → P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((V → P) × (V → Fin 3 → P)) :=
  (unitaryEquivOfMem _ (twoByTwoDepthOneAmbientMatrix_mem_unitaryGroup (P := P) tile Uloc)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (twoByTwoDepthOneSplitEquiv (P := P) tile))

/-- Unitary matrix representing `twoByTwoDepthOneRenormUnitary tile Uloc`. SCP10, Obs. 6.6. -/
def twoByTwoDepthOneRenormMatrix [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]
    [Fintype FV] [DecidableEq FV] (tile : V × Fin 4 ≃ FV) (Uloc : V → UG4) :
    Matrix ((V → P) × (V → Fin 3 → P)) (FV → P) ℂ :=
  Matrix.toEuclideanLin.symm (twoByTwoDepthOneRenormUnitary tile Uloc).toLinearMap

/-- `twoByTwoDepthOneRenormMatrix` satisfies `Mᴴ * M = 1` and `M * Mᴴ = 1`. SCP10, Obs. 6.6. -/
theorem twoByTwoDepthOneRenormMatrix_isUnitaryBetween [Fintype P] [DecidableEq P]
    [Fintype V] [DecidableEq V] [Fintype FV] [DecidableEq FV]
    (tile : V × Fin 4 ≃ FV) (Uloc : V → UG4) :
    (twoByTwoDepthOneRenormMatrix tile Uloc).IsUnitaryBetween := by
  have hlin : Matrix.toEuclideanLin (twoByTwoDepthOneRenormMatrix tile Uloc) =
      (twoByTwoDepthOneRenormUnitary tile Uloc).toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hadj := toEuclideanLin_conjTranspose_of_isometryEquiv _ _ hlin
  constructor <;> exact Matrix.toEuclideanLin.injective <| by
    rw [Matrix.toLpLin_mul_same, hadj, hlin, Matrix.toLpLin_one]; ext1 x; simp

/-- Matrix-entry formula for `twoByTwoDepthOneRenormMatrix`: product of block entries. -/
theorem twoByTwoDepthOneRenormMatrix_apply [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]
    [Fintype FV] [DecidableEq FV] (tile : V × Fin 4 ≃ FV) (Uloc : V → UG4)
    (p : (V → P) × (V → Fin 3 → P)) (τ : FV → P) :
    twoByTwoDepthOneRenormMatrix tile Uloc p τ =
      ∏ v : V, (Uloc v : M4) (Fin.cons (p.1 v) (p.2 v)) (fun i ↦ τ (tile (v, i))) := by
  have hv := congrArg (fun f ↦ (f (WithLp.toLp 2 (Pi.single τ (1 : ℂ)))).ofLp p)
    (LinearEquiv.apply_symm_apply Matrix.toEuclideanLin
      (twoByTwoDepthOneRenormUnitary tile Uloc).toLinearMap)
  change (twoByTwoDepthOneRenormMatrix tile Uloc *ᵥ Pi.single τ 1) p =
    (twoByTwoDepthOneAmbientMatrix (P := P) tile (fun v ↦ (Uloc v : M4)) *ᵥ Pi.single τ 1) _ at hv
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hv
  change twoByTwoDepthOneRenormMatrix tile Uloc p τ =
    twoByTwoDepthOneAmbientMatrix (P := P) tile (fun v ↦ (Uloc v : M4)) _ τ at hv
  rw [hv, twoByTwoDepthOneAmbientMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.piKronecker_apply]
  exact Finset.prod_congr rfl fun v _ ↦ congrArg₂ (Uloc v : M4)
    (by simp [twoByTwoDepthOneSplitEquiv, twoByTwoBlockSplitEquiv]) rfl

/-- Uniform-block specialization `⨂_v Uloc` of `twoByTwoDepthOneAmbientMatrix`. SCP10, 6.6. -/
abbrev openNetAmbientMatrix [Fintype V] (tile : V × Fin 4 ≃ FV) (Uloc : M4) :
    Matrix (FV → P) (FV → P) ℂ :=
  twoByTwoDepthOneAmbientMatrix (P := P) tile (fun _ ↦ Uloc)

/-- The uniform depth-1 blockwise ambient matrix is unitary. Source: SCP10, Obs. 6.6. -/
theorem openNetAmbientMatrix_mem_unitaryGroup [Fintype P] [DecidableEq P]
    [Fintype V] [Fintype FV] [DecidableEq FV] (tile : V × Fin 4 ≃ FV) (Uloc : UG4) :
    openNetAmbientMatrix (P := P) tile (Uloc : M4) ∈ Matrix.unitaryGroup (FV → P) ℂ :=
  twoByTwoDepthOneAmbientMatrix_mem_unitaryGroup (P := P) tile (fun _ ↦ Uloc)

/-- Uniform-block specialization of `twoByTwoDepthOneRenormUnitary`. Source: SCP10, Obs. 6.6. -/
abbrev openNetRenormUnitary [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]
    [Fintype FV] [DecidableEq FV] (tile : V × Fin 4 ≃ FV) (Uloc : UG4) :
    EuclideanSpace ℂ (FV → P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((V → P) × (V → Fin 3 → P)) :=
  twoByTwoDepthOneRenormUnitary (P := P) tile (fun _ ↦ Uloc)

/-- Coordinate formula for `openNetRenormUnitary tile Uloc`. Source: SCP10, Obs. 6.6. -/
theorem openNetRenormUnitary_apply [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]
    [Fintype FV] [DecidableEq FV] (tile : V × Fin 4 ≃ FV) (Uloc : UG4)
    (ψ : EuclideanSpace ℂ (FV → P)) (p : (V → P) × (V → Fin 3 → P)) :
    openNetRenormUnitary tile Uloc ψ p =
      (Matrix.piKronecker (fun _ : V ↦ (Uloc : M4)) *ᵥ
        (fun τ ↦ ψ ((openNetPhysEquiv (P := P) tile).symm τ)))
        (fun v ↦ Fin.cons (p.1 v) (p.2 v)) := by
  change (openNetAmbientMatrix (P := P) tile (Uloc : M4) *ᵥ ψ.ofLp)
    ((twoByTwoDepthOneSplitEquiv (P := P) tile).symm p) = _
  simp only [openNetAmbientMatrix, twoByTwoDepthOneAmbientMatrix, Matrix.mulVec, dotProduct,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← (openNetPhysEquiv (P := P) tile).symm.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [show openNetPhysEquiv (P := P) tile ((twoByTwoDepthOneSplitEquiv (P := P) tile).symm p) =
        fun v ↦ Fin.cons (p.1 v) (p.2 v) from
      funext fun v ↦ by simp [twoByTwoDepthOneSplitEquiv, twoByTwoBlockSplitEquiv],
      Equiv.apply_symm_apply]

end DepthOneBlockUnitary

/-! ### Four-valent `2 × 2` tiling geometries: torus, open rectangle, and twisted cylinder -/

section TwoByTwoTilingGeometries

/-- Subtracting `1` from the upper half of a doubled periodic coordinate yields its lower half.
Source: SCP10, Observation 6.6. -/
theorem doubleCoord_sub1 (w : ℕ) [NeZero w] (x : ZMod w) :
    kitaevDoubleCoordinateEquiv w (x, 1) - 1 = kitaevDoubleCoordinateEquiv w (x, 0) := by
  have h := congrArg Prod.fst (kitaevPeriodicTilingEquiv_right (width := w) (height := 1)
    ((x, 0), 2))
  exact (eq_sub_of_add_eq (by simpa [kitaevPeriodicTilingEquiv, kitaevCornerEquiv,
    kitaevTiledRight] using h.symm)).symm

/-- Subtracting `1` from the lower half of a doubled periodic coordinate steps to the previous
upper half. Source: SCP10, Observation 6.6. -/
theorem doubleCoord_sub0 (w : ℕ) [NeZero w] (x : ZMod w) :
    kitaevDoubleCoordinateEquiv w (x, 0) - 1 = kitaevDoubleCoordinateEquiv w (x - 1, 1) := by
  have h := congrArg Prod.fst (kitaevPeriodicTilingEquiv_right (width := w) (height := 1)
    ((x - 1, 0), 1))
  exact (eq_sub_of_add_eq (by simpa [kitaevPeriodicTilingEquiv, kitaevCornerEquiv,
    kitaevTiledRight, sub_add_cancel] using h.symm)).symm

/-- Torus incidence bijection `(TorusLabelledBond w h × Bool) ⊕ Empty ≃ TorusVertex w h × Fin 4`
for all `w, h ≥ 1`. Source: SCP10, Observation 6.6. -/
def multRegTorusLegEquiv (w h : ℕ) [NeZero w] [NeZero h] :
    (TorusLabelledBond w h × Bool) ⊕ Empty ≃ TorusVertex w h × Fin 4 where
  toFun
    | Sum.inl ((v, false), false) => (v, 1)
    | Sum.inl ((v, false), true) => ((v.1 + 1, v.2), 3)
    | Sum.inl ((v, true), false) => ((v.1, v.2 + 1), 2)
    | Sum.inl ((v, true), true) => (v, 0)
  invFun p := match p.2 with
    | 0 => Sum.inl ((p.1, true), true)
    | 1 => Sum.inl ((p.1, false), false)
    | 2 => Sum.inl (((p.1.1, p.1.2 - 1), true), false)
    | 3 => Sum.inl (((p.1.1 - 1, p.1.2), false), true)
  left_inv
    | Sum.inl ((_, false), false) => rfl
    | Sum.inl ((_, false), true) => by simp
    | Sum.inl ((_, true), false) => by simp
    | Sum.inl ((_, true), true) => rfl
  right_inv := fun ⟨⟨_, _⟩, j⟩ ↦ by fin_cases j <;> simp

/-- Seam twist assignment `(g, h')` on native labelled torus bonds. Source: SCP10, Def. 5.6. -/
def torusClosedTwist {G : Type*} [One G] (w h : ℕ) [NeZero w] [NeZero h] (g h' : G) :
    TorusLabelledBond w h → G
  | (v, false) => if v.1 + 1 = 0 then h' else 1
  | (v, true) => if v.2 + 1 = 0 then g else 1

/-- Decomposition of fine labelled torus bonds into paired coarse bonds plus the four internal
bonds of each `2 × 2` block. Source: SCP10, Observation 6.6. -/
def torusFineBondEquiv (w h : ℕ) [NeZero w] [NeZero h] :
    (TorusLabelledBond w h × Fin 2) ⊕ (TorusVertex w h × Fin 4) ≃
      TorusLabelledBond (w * 2) (h * 2) where
  toFun
    | Sum.inl ((v, false), k) =>
        (kitaevPeriodicTilingEquiv (v, if k = 0 then 0 else 1), false)
    | Sum.inl ((v, true), k) =>
        (kitaevPeriodicTilingEquiv (v, if k = 0 then 3 else 0), true)
    | Sum.inr (v, 0) => (kitaevPeriodicTilingEquiv (v, 3), false)
    | Sum.inr (v, 1) => (kitaevPeriodicTilingEquiv (v, 1), true)
    | Sum.inr (v, 2) => (kitaevPeriodicTilingEquiv (v, 2), false)
    | Sum.inr (v, 3) => (kitaevPeriodicTilingEquiv (v, 2), true)
  invFun e := let p := kitaevPeriodicTilingEquiv.symm e.1
    match e.2, p.2 with
    | false, 0 => Sum.inl ((p.1, false), 0) | false, 1 => Sum.inl ((p.1, false), 1)
    | false, 2 => Sum.inr (p.1, 2)          | false, 3 => Sum.inr (p.1, 0)
    | true, 0 => Sum.inl ((p.1, true), 1)   | true, 1 => Sum.inr (p.1, 1)
    | true, 2 => Sum.inr (p.1, 3)           | true, 3 => Sum.inl ((p.1, true), 0)
  left_inv
    | Sum.inl ((_, false), k) => by fin_cases k <;> simp
    | Sum.inl ((_, true), k) => by fin_cases k <;> simp
    | Sum.inr (_, i) => by fin_cases i <;> simp
  right_inv := fun ⟨vf, b⟩ ↦ by
    obtain ⟨⟨v, i⟩, rfl⟩ := kitaevPeriodicTilingEquiv.surjective vf
    cases b <;> fin_cases i <;> simp

/-- Coarse vertices of an open `w × h` rectangle. Source: SCP10, Obs. 6.6. -/
abbrev OpenRectVertex (w h : ℕ) := Fin w × Fin h

/-- Interior coarse bonds (`2 w h - w - h`) of an open `w × h` rectangle. Source: SCP10, 6.6. -/
abbrev OpenRectInteriorBond (w h : ℕ) := (Fin (w - 1) × Fin h) ⊕ (Fin w × Fin (h - 1))

/-- Open boundary legs (`2 w + 2 h`: top, right, bottom, left) of an open `w × h` rectangle. -/
abbrev OpenRectBoundary (w h : ℕ) := Fin w ⊕ Fin h ⊕ Fin w ⊕ Fin h

/-- Tiling bijection grouping `(2w) × (2h)` open-rectangle sites into `w × h` `2 × 2` blocks. -/
def openRectTilingEquiv (w h : ℕ) : OpenRectVertex w h × Fin 4 ≃ OpenRectVertex (w * 2) (h * 2) :=
  ((Equiv.refl (OpenRectVertex w h)).prodCongr kitaevCornerEquiv).trans
    ((Equiv.prodProdProdComm (Fin w) (Fin h) (Fin 2) (Fin 2)).trans
      ((finProdFinEquiv (m := w) (n := 2)).prodCongr (finProdFinEquiv (m := h) (n := 2))))

/-- Incidence bijection for the `w × h` open rectangle (`w, h ≥ 1`). Source: SCP10, Obs. 6.6. -/
def openRectLegEquiv (w h : ℕ) [NeZero w] [NeZero h] :
    (OpenRectInteriorBond w h × Bool) ⊕ OpenRectBoundary w h ≃ OpenRectVertex w h × Fin 4 where
  toFun
    | Sum.inl (Sum.inl (x, y), false) => ((⟨x.val, by omega⟩, y), 1)
    | Sum.inl (Sum.inl (x, y), true) => ((⟨x.val + 1, by omega⟩, y), 3)
    | Sum.inl (Sum.inr (x, y), false) => ((x, ⟨y.val, by omega⟩), 0)
    | Sum.inl (Sum.inr (x, y), true) => ((x, ⟨y.val + 1, by omega⟩), 2)
    | Sum.inr (Sum.inl x) => ((x, ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩), 0)
    | Sum.inr (Sum.inr (Sum.inl y)) =>
        ((⟨w - 1, Nat.sub_lt (NeZero.pos w) Nat.zero_lt_one⟩, y), 1)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => ((x, ⟨0, NeZero.pos h⟩), 2)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr y))) => ((⟨0, NeZero.pos w⟩, y), 3)
  invFun p := match p.2 with
    | 0 => if hy : p.1.2.val + 1 < h then Sum.inl (Sum.inr (p.1.1, ⟨p.1.2.val, by omega⟩), false)
        else Sum.inr (Sum.inl p.1.1)
    | 1 => if hx : p.1.1.val + 1 < w then Sum.inl (Sum.inl (⟨p.1.1.val, by omega⟩, p.1.2), false)
        else Sum.inr (Sum.inr (Sum.inl p.1.2))
    | 2 => if hy : 0 < p.1.2.val then Sum.inl (Sum.inr (p.1.1, ⟨p.1.2.val - 1, by omega⟩), true)
        else Sum.inr (Sum.inr (Sum.inr (Sum.inl p.1.1)))
    | 3 => if hx : 0 < p.1.1.val then Sum.inl (Sum.inl (⟨p.1.1.val - 1, by omega⟩, p.1.2), true)
        else Sum.inr (Sum.inr (Sum.inr (Sum.inr p.1.2)))
  left_inv z := by
    have hw := NeZero.pos w; have hh := NeZero.pos h
    rcases z with ⟨⟨x, y⟩ | ⟨x, y⟩, _ | _⟩ | (x | y | x | y) <;>
      (dsimp only; split_ifs <;> first | omega | rfl)
  right_inv := fun ⟨⟨_, _⟩, j⟩ ↦ by
    fin_cases j <;> (dsimp only; split_ifs)
    all_goals dsimp only; first | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega)

/-- Pairing bijection from coarse open-rectangle boundary legs to adjacent fine boundary legs. -/
def openRectFineBoundaryEquiv (w h : ℕ) :
    OpenRectBoundary w h × Fin 2 ≃ OpenRectBoundary (w * 2) (h * 2) where
  toFun
    | (Sum.inl x, k) => Sum.inl ⟨2 * x.val + k.val, by omega⟩
    | (Sum.inr (Sum.inl y), k) => Sum.inr (Sum.inl ⟨2 * y.val + (1 - k.val), by omega⟩)
    | (Sum.inr (Sum.inr (Sum.inl x)), k) =>
        Sum.inr (Sum.inr (Sum.inl ⟨2 * x.val + k.val, by omega⟩))
    | (Sum.inr (Sum.inr (Sum.inr y)), k) =>
        Sum.inr (Sum.inr (Sum.inr ⟨2 * y.val + (1 - k.val), by omega⟩))
  invFun
    | Sum.inl x => (Sum.inl ⟨x.val / 2, by omega⟩, ⟨x.val % 2, by omega⟩)
    | Sum.inr (Sum.inl y) => (Sum.inr (Sum.inl ⟨y.val / 2, by omega⟩), ⟨1 - y.val % 2, by omega⟩)
    | Sum.inr (Sum.inr (Sum.inl x)) =>
        (Sum.inr (Sum.inr (Sum.inl ⟨x.val / 2, by omega⟩)), ⟨x.val % 2, by omega⟩)
    | Sum.inr (Sum.inr (Sum.inr y)) =>
        (Sum.inr (Sum.inr (Sum.inr ⟨y.val / 2, by omega⟩)), ⟨1 - y.val % 2, by omega⟩)
  left_inv := fun ⟨b, k⟩ ↦ by
    rcases b with x | y | x | y <;> fin_cases k <;> simp [Fin.ext_iff] <;> omega
  right_inv b := by rcases b with x | y | x | y <;> simp [Fin.ext_iff] <;> omega

/-- Decomposition of fine interior rectangle bonds into paired coarse interior bonds plus the four
internal bonds of each `2 × 2` block. Source: SCP10, Observation 6.6. -/
def openRectFineBondEquiv (w h : ℕ) :
    (OpenRectInteriorBond w h × Fin 2) ⊕ (OpenRectVertex w h × Fin 4) ≃
      OpenRectInteriorBond (w * 2) (h * 2) where
  toFun
    | Sum.inl (Sum.inl (x, y), k) =>
        Sum.inl (⟨2 * x.val + 1, by omega⟩, ⟨2 * y.val + (1 - k.val), by omega⟩)
    | Sum.inl (Sum.inr (x, y), k) =>
        Sum.inr (⟨2 * x.val + k.val, by omega⟩, ⟨2 * y.val + 1, by omega⟩)
    | Sum.inr ((x, y), 0) => Sum.inl (⟨2 * x.val, by omega⟩, ⟨2 * y.val + 1, by omega⟩)
    | Sum.inr ((x, y), 1) => Sum.inr (⟨2 * x.val + 1, by omega⟩, ⟨2 * y.val, by omega⟩)
    | Sum.inr ((x, y), 2) => Sum.inl (⟨2 * x.val, by omega⟩, ⟨2 * y.val, by omega⟩)
    | Sum.inr ((x, y), 3) => Sum.inr (⟨2 * x.val, by omega⟩, ⟨2 * y.val, by omega⟩)
  invFun
    | Sum.inl (x, y) => if hx : x.val % 2 = 1 then
        Sum.inl (Sum.inl (⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩), ⟨1 - y.val % 2, by omega⟩)
      else Sum.inr ((⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩), if y.val % 2 = 1 then 0 else 2)
    | Sum.inr (x, y) => if hy : y.val % 2 = 1 then
        Sum.inl (Sum.inr (⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩), ⟨x.val % 2, by omega⟩)
      else Sum.inr ((⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩), if x.val % 2 = 1 then 1 else 3)
  left_inv z := by
    rcases z with ⟨⟨x, y⟩ | ⟨x, y⟩, k⟩ | ⟨⟨x, y⟩, i⟩
    · fin_cases k <;> (dsimp only; split_ifs <;> first | omega | (simp [Fin.ext_iff]; omega))
    · fin_cases k <;> (dsimp only; split_ifs <;> first | omega | (simp [Fin.ext_iff]; omega))
    · fin_cases i <;> (dsimp only; split_ifs <;>
        first | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
  right_inv e := by
    rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> (dsimp only; split_ifs <;> simp [Fin.ext_iff] <;> omega)

/-- Coarse vertices of a periodic-horizontal / open-vertical `w × h` cylinder. SCP10, Obs. 6.6. -/
abbrev CylVertex (w h : ℕ) := ZMod w × Fin h

/-- Interior coarse bonds (`2wh - w`: periodic horizontal + open vertical) of `w × h`. SCP10. -/
abbrev CylInteriorBond (w h : ℕ) := (ZMod w × Fin h) ⊕ (ZMod w × Fin (h - 1))

/-- Open boundary legs (`2 w`: top and bottom periodic rings) of a `w × h` cylinder. SCP10, 6.6. -/
abbrev CylBoundary (w : ℕ) := ZMod w ⊕ ZMod w

/-- Tiling bijection grouping `(2w) × (2h)` cylinder sites into `w × h` `2 × 2` blocks. SCP10. -/
def cylTilingEquiv (w h : ℕ) [NeZero w] : CylVertex w h × Fin 4 ≃ CylVertex (w * 2) (h * 2) :=
  ((Equiv.refl (CylVertex w h)).prodCongr kitaevCornerEquiv).trans
    ((Equiv.prodProdProdComm (ZMod w) (Fin h) (Fin 2) (Fin 2)).trans
      ((kitaevDoubleCoordinateEquiv w).prodCongr (finProdFinEquiv (m := h) (n := 2))))

/-- Incidence bijection for the periodic-horizontal / open-vertical `w × h` cylinder. SCP10. -/
def cylLegEquiv (w h : ℕ) [NeZero w] [NeZero h] :
    (CylInteriorBond w h × Bool) ⊕ CylBoundary w ≃ CylVertex w h × Fin 4 where
  toFun
    | Sum.inl (Sum.inl (x, y), false) => ((x, y), 1)
    | Sum.inl (Sum.inl (x, y), true) => ((x + 1, y), 3)
    | Sum.inl (Sum.inr (x, y), false) => ((x, ⟨y.val, by omega⟩), 0)
    | Sum.inl (Sum.inr (x, y), true) => ((x, ⟨y.val + 1, by omega⟩), 2)
    | Sum.inr (Sum.inl x) => ((x, ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩), 0)
    | Sum.inr (Sum.inr x) => ((x, ⟨0, NeZero.pos h⟩), 2)
  invFun p := match p.2 with
    | 0 => if hy : p.1.2.val + 1 < h then Sum.inl (Sum.inr (p.1.1, ⟨p.1.2.val, by omega⟩), false)
        else Sum.inr (Sum.inl p.1.1)
    | 1 => Sum.inl (Sum.inl p.1, false)
    | 2 => if hy : 0 < p.1.2.val then Sum.inl (Sum.inr (p.1.1, ⟨p.1.2.val - 1, by omega⟩), true)
        else Sum.inr (Sum.inr p.1.1)
    | 3 => Sum.inl (Sum.inl (p.1.1 - 1, p.1.2), true)
  left_inv z := by
    have hh := NeZero.pos h
    rcases z with ⟨⟨x, y⟩ | ⟨x, y⟩, b⟩ | b
    · cases b <;> simp
    · cases b <;> (dsimp only; split_ifs <;> first | omega | rfl)
    · rcases b with x | x <;> (dsimp only; split_ifs <;> first | omega | rfl)
  right_inv := fun ⟨⟨_, _⟩, j⟩ ↦ by
    fin_cases j
    · dsimp only; split_ifs <;> (dsimp only; first | (simp [Fin.ext_iff]; done) |
        (simp [Fin.ext_iff]; omega))
    · rfl
    · dsimp only; split_ifs <;> (dsimp only; first | (simp [Fin.ext_iff]; done) |
        (simp [Fin.ext_iff]; omega))
    · simp

/-- Pairing bijection from coarse cylinder open boundary legs to adjacent fine boundary legs. -/
def cylFineBoundaryEquiv (w : ℕ) [NeZero w] : CylBoundary w × Fin 2 ≃ CylBoundary (w * 2) where
  toFun
    | (Sum.inl x, k) => Sum.inl (kitaevDoubleCoordinateEquiv w (x, k))
    | (Sum.inr x, k) => Sum.inr (kitaevDoubleCoordinateEquiv w (x, k))
  invFun
    | Sum.inl x => let p := (kitaevDoubleCoordinateEquiv w).symm x; (Sum.inl p.1, p.2)
    | Sum.inr x => let p := (kitaevDoubleCoordinateEquiv w).symm x; (Sum.inr p.1, p.2)
  left_inv := fun ⟨b, k⟩ ↦ by rcases b with x | x <;> simp
  right_inv b := by rcases b with x | x <;> simp

/-- Decomposition of fine interior cylinder bonds into paired coarse interior bonds plus the four
internal bonds of each `2 × 2` block. Source: SCP10, Observation 6.6. -/
def cylFineBondEquiv (w h : ℕ) [NeZero w] :
    (CylInteriorBond w h × Fin 2) ⊕ (CylVertex w h × Fin 4) ≃ CylInteriorBond (w * 2) (h * 2) where
  toFun
    | Sum.inl (Sum.inl (x, y), k) =>
        Sum.inl (kitaevDoubleCoordinateEquiv w (x, 1), ⟨2 * y.val + (1 - k.val), by omega⟩)
    | Sum.inl (Sum.inr (x, y), k) =>
        Sum.inr (kitaevDoubleCoordinateEquiv w (x, k), ⟨2 * y.val + 1, by omega⟩)
    | Sum.inr ((x, y), 0) =>
        Sum.inl (kitaevDoubleCoordinateEquiv w (x, 0), ⟨2 * y.val + 1, by omega⟩)
    | Sum.inr ((x, y), 1) => Sum.inr (kitaevDoubleCoordinateEquiv w (x, 1), ⟨2 * y.val, by omega⟩)
    | Sum.inr ((x, y), 2) => Sum.inl (kitaevDoubleCoordinateEquiv w (x, 0), ⟨2 * y.val, by omega⟩)
    | Sum.inr ((x, y), 3) => Sum.inr (kitaevDoubleCoordinateEquiv w (x, 0), ⟨2 * y.val, by omega⟩)
  invFun
    | Sum.inl (xf, y) =>
        let p := (kitaevDoubleCoordinateEquiv w).symm xf
        if p.2 = 1 then Sum.inl (Sum.inl (p.1, ⟨y.val / 2, by omega⟩), ⟨1 - y.val % 2, by omega⟩)
        else Sum.inr ((p.1, ⟨y.val / 2, by omega⟩), if y.val % 2 = 1 then 0 else 2)
    | Sum.inr (xf, y) =>
        let p := (kitaevDoubleCoordinateEquiv w).symm xf
        if hy : y.val % 2 = 1 then Sum.inl (Sum.inr (p.1, ⟨y.val / 2, by omega⟩), p.2)
        else Sum.inr ((p.1, ⟨y.val / 2, by omega⟩), if p.2 = 1 then 1 else 3)
  left_inv z := by
    rcases z with ⟨⟨x, y⟩ | ⟨x, y⟩, k⟩ | ⟨⟨x, y⟩, i⟩
    · fin_cases k <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
        first | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
    · fin_cases k <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
        first | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
    · fin_cases i <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
        first | contradiction | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
  right_inv e := by
    rcases e with ⟨xf, y⟩ | ⟨xf, y⟩
    · obtain ⟨⟨x, b⟩, rfl⟩ := (kitaevDoubleCoordinateEquiv w).surjective xf
      fin_cases b <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
        first | contradiction | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
    · obtain ⟨⟨x, b⟩, rfl⟩ := (kitaevDoubleCoordinateEquiv w).surjective xf
      fin_cases b <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
        first | contradiction | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))

/-- Horizontal seam twist assignment `g` on interior cylinder bonds. Source: SCP10, Obs. 6.6. -/
def cylTwist {G : Type*} [One G] (w h : ℕ) [NeZero w] (g : G) : CylInteriorBond w h → G
  | Sum.inl (x, _) => if x + 1 = 0 then g else 1
  | Sum.inr _ => 1

end TwoByTwoTilingGeometries
end TNLean.PEPS
