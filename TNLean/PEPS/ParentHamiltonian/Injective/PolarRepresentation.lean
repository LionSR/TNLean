/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Injective.VertexBondState
public import QICLean.Analysis.FunctionalCalculus.MatrixPolar
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Injective PEPS as filtered Bell pairs

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570),
p. 2, the paragraph following Eq. (3). Right polar decomposition places the positive
factor on the incident virtual registers. The physical map is an isometry onto its
image, which can be a proper subspace.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.Polar

variable {V : Type*} [Fintype V] [LinearOrder V]
  {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ} (A : Tensor Γ d)

/-- The rectangular coefficient matrix of the site tensor. -/
def site (v : V) : Matrix (Fin d) (LocalVirtualConfig A v) ℂ :=
  LinearMap.toMatrix' (localTensorMap A v)

/-- The positive factor on the virtual registers at a vertex. -/
def weight (v : V) := polarPos (site A v)

/-- The physical embedding of the virtual register space. -/
def embedding (v : V) := polarIso (site A v)

theorem factor (v : V) : embedding A v * weight A v = site A v :=
  polarIso_mul_polarPos _

variable (hA : IsVertexInjective A)

include hA

private theorem injective (v : V) : Function.Injective (site A v).mulVec := by
  intro x y h
  apply hA.localTensorMap_injective v
  simpa only [site, LinearMap.toMatrix'_mulVec] using h

theorem weight_posDef (v : V) : (weight A v).PosDef :=
  posDef_polarPos_of_injective _ (injective A hA v)

theorem weight_unit (v : V) : IsUnit (weight A v) :=
  (weight_posDef A hA v).isUnit

theorem embedding_isometry (v : V) : (embedding A v).IsIsometry :=
  isIsometry_polarIso_of_injective _ (injective A hA v)

theorem virtual_dimension_le (v : V) : Fintype.card (LocalVirtualConfig A v) ≤ d := by
  simpa using (embedding_isometry A hA v).card_le _

/-- Surjectivity onto the whole physical space requires equality of dimensions. -/
theorem unitary_iff (v : V) :
    (embedding A v).IsUnitaryBetween ↔ Fintype.card (LocalVirtualConfig A v) = d := by
  have hi := embedding_isometry A hA v
  constructor
  · intro hu
    exact le_antisymm (virtual_dimension_le A hA v) (by simpa using hu.2.card_le _)
  · intro he
    exact hi.isUnitaryBetween_of_card_eq _ ((Fintype.card_fin d).trans he.symm)

/-- The physical output projector fixes precisely the local tensor image. -/
theorem output_support (v : V) (y : Fin d → ℂ) :
    (embedding A v * (embedding A v)ᴴ) *ᵥ y = y ↔
      y ∈ LinearMap.range (localTensorMap A v) := by
  have hi : (embedding A v)ᴴ * embedding A v = 1 := embedding_isometry A hA v
  have rep (x : LocalVirtualConfig A v → ℂ) :
      localTensorMap A v x = embedding A v *ᵥ (weight A v *ᵥ x) := by
    rw [mulVec_mulVec, factor, site, LinearMap.toMatrix'_mulVec]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.mpr (weight_unit A hA v)
      ((embedding A v)ᴴ *ᵥ y)
    exact ⟨x, by rw [rep, hx, mulVec_mulVec, hy]⟩
  · rintro ⟨x, rfl⟩
    rw [rep, mulVec_mulVec (weight A v *ᵥ x), Matrix.mul_assoc, hi, Matrix.mul_one]

/-- The product of the site isometries is an isometry on every region. -/
theorem region_isometry (R : Finset V) :
    (regionPhysicalProductMatrix R (embedding A)).IsIsometry :=
  regionPhysicalProductMatrix_isIsometry (In := LocalVirtualConfig A) (Out := fun _ ↦ Fin d)
    R (embedding A) (embedding_isometry A hA)

omit hA in
/-- The Bell product regrouped by vertex, before the site filters act. -/
def bell : RegionVertexVirtualConfig A Finset.univ → ℂ :=
  (fullRegionVertexVectorEquivEdgePair A).symm (virtualBondProduct A.bondDim)

omit hA in
/-- The polar factors reconstruct the actual closed PEPS coefficient vector. -/
theorem reconstruct :
    regionPhysicalMap Finset.univ (embedding A)
      (regionPhysicalMap Finset.univ (weight A) (bell A)) =
      fullRegionPhysicalEquiv d (stateCoeff A) := by
  rw [← LinearMap.comp_apply, regionPhysicalMap_comp]
  simp only [factor]
  exact fullRegionVertexTensorMapEdgePairs_virtualBondProduct A

/-- On the physical state the product adjoint recovers the filtered Bell vector. -/
theorem recover :
    (regionPhysicalProductMatrix Finset.univ (embedding A))ᴴ *ᵥ
      fullRegionPhysicalEquiv d (stateCoeff A) =
      regionPhysicalMap Finset.univ (weight A) (bell A) := by
  let U := regionPhysicalProductMatrix Finset.univ (embedding A)
  have hi : Uᴴ * U = 1 := region_isometry A hA _
  rw [← reconstruct A]
  change Uᴴ *ᵥ (U *ᵥ _) = _
  rw [mulVec_mulVec, hi, one_mulVec]

/-- A positive rescaling puts each virtual weight below the identity, as required
in Eq. (3). The scalar stays defined even on an empty virtual alphabet. -/
def scale (v : V) : ℝ := (1 + ‖weight A v‖)⁻¹

omit hA in
theorem scale_pos (v : V) : 0 < scale A v := by
  unfold scale
  positivity

/-- Normalized local filters are positive definite contractions. -/
theorem contraction (v : V) :
    (scale A v • weight A v).PosDef ∧ scale A v • weight A v ≤ 1 := by
  have hp := weight_posDef A hA v
  refine ⟨hp.smul (scale_pos A v), ?_⟩
  have hle := hp.isHermitian.isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hle
  have hb : weight A v ≤ (1 + ‖weight A v‖) • (1 : Matrix _ _ ℂ) := by
    rw [add_smul, one_smul]
    exact hle.trans (le_add_of_nonneg_left zero_le_one)
  refine (smul_le_smul_of_nonneg_left hb (scale_pos A v).le).trans ?_
  rw [scale, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

omit hA in
/-- The contractions of Eq. (3) change the closed vector by a positive scalar. -/
theorem scaled_reconstruct :
    ∃ r : ℝ, 0 < r ∧
      regionPhysicalMap Finset.univ (embedding A)
        (regionPhysicalMap Finset.univ (fun v ↦ scale A v • weight A v) (bell A)) =
      (r : ℂ) • fullRegionPhysicalEquiv d (stateCoeff A) := by
  let R := (Finset.univ : Finset V)
  let r := ∏ v : ↥R, scale A v.val
  refine ⟨r, Finset.prod_pos fun v _ ↦ scale_pos A v.val, ?_⟩
  have he : regionPhysicalProductMatrix R (fun v ↦ scale A v • weight A v) =
      (r : ℂ) • regionPhysicalProductMatrix R (weight A) := by
    ext x y
    rw [Complex.coe_smul]
    simp only [regionPhysicalProductMatrix, Matrix.smul_apply, Finset.prod_smul, r]
  rw [← reconstruct A, ← map_smul]
  apply congrArg (regionPhysicalMap Finset.univ (embedding A))
  change regionPhysicalProductMatrix R (fun v ↦ scale A v • weight A v) *ᵥ bell A =
    (r : ℂ) • (regionPhysicalProductMatrix R (weight A) *ᵥ bell A)
  rw [he, smul_mulVec]

/-- Positive bond dimensions are exactly what excludes the zero PEPS here. -/
theorem filtered_ne_zero_iff :
    regionPhysicalMap Finset.univ (weight A) (bell A) ≠ 0 ↔ ∀ e, 0 < A.bondDim e := by
  rw [← stateCoeff_ne_zero_iff_bondDim_pos_of_isVertexInjective A hA]
  constructor
  · intro h hz
    apply h
    rw [← recover A hA, hz, map_zero, mulVec_zero]
  · intro h hz
    apply h
    apply (fullRegionPhysicalEquiv (V := V) d).injective
    rw [← reconstruct A, hz, map_zero, map_zero]

end TNLean.PEPS.Polar
