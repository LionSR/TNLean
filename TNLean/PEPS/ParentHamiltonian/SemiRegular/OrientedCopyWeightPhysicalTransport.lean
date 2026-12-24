/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.SemiRegular.GraphOrientedAveragingBondState
public import TNLean.PEPS.ParentHamiltonian.SemiRegular.OrientedCopyParentTransport

/-!
# Physical copy weights with arbitrary edge orientation

Block-scalar copy weights can move to the physical index independently of
which endpoint is the native tail. Positive multiplicities give an invertible
physical filter and exact transport of every actual regional parent range.
Source: SCP10, Section 4.1 and Section 7.

## Positive multiplicity changes with arbitrary native edge orientation

Every map acts on genuine regional contraction ranges and the full parent
space. Source: SCP10, Definition 5.1 and Section 7.
-/

@[expose] public section

section

open ManyBody (Edge)

noncomputable section
open scoped Matrix BigOperators
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

/-- The diagonal physical coefficient supplied by the copy weights at one site. -/
def graphCopyWeight (d m : I → ℕ) (v : V)
    (σ : IncidentEdge Γ v → Σ i, Fin (d i)) : ℂ :=
  ∏ f, (Real.sqrt (Real.sqrt (m (σ f).1 : ℝ)) : ℂ)

omit [Group G] [Fintype G] [Fintype I] [DecidableEq I] in
/-- Positive multiplicities make every physical copy-weight coefficient nonzero. -/
theorem graphCopyWeight_ne_zero (d m : I → ℕ) (hm : ∀ i, 0 < m i) (v : V)
    (σ : IncidentEdge Γ v → Σ i, Fin (d i)) : graphCopyWeight d m v σ ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro f _
  exact_mod_cast (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr (hm (σ f).1)))).ne'

/-- Positive copy weights give an invertible physical diagonal map at each vertex. -/
def graphCopyWeightPhysicalEquiv (d m : I → ℕ) (hm : ∀ i, 0 < m i) {p : ℕ}
    (e : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p) (v : V) :
    (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
  LinearEquiv.piCongrRight fun s => LinearEquiv.smulOfNeZero ℂ ℂ
    (graphCopyWeight d m v ((e v).symm s)) (graphCopyWeight_ne_zero d m hm v _)

omit [Fintype I] [DecidableEq I] in
/-- The matrix of the physical copy filter is the literal diagonal weight matrix. -/
theorem toMatrix_graphCopyWeightPhysicalEquiv (d m : I → ℕ) (hm : ∀ i, 0 < m i) {p : ℕ}
    (e : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p) (v : V) :
    LinearMap.toMatrix' (graphCopyWeightPhysicalEquiv d m hm e v).toLinearMap =
      Matrix.diagonal (fun s => graphCopyWeight d m v ((e v).symm s)) := by
  ext s t
  simp [LinearMap.toMatrix'_apply, graphCopyWeightPhysicalEquiv, Matrix.diagonal_apply,
    Pi.single_apply, mul_ite]

/-- Virtual copy weights move exactly to physical endpoints, for every virtual column. -/
theorem graphOrientedAveragingSite_copy_weight (d m : I → ℕ) (o : Edge Γ → Bool)
    (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ) (v : V)
    (η σ : IncidentEdge Γ v → Σ i, Fin (d i)) :
    graphOrientedAveragingSite (blockMatrixRepresentation d D)
      (blockMultiplicityRootWeight d m) o v η σ =
      graphCopyWeight d m v σ *
        graphOrientedAveragingSite (blockMatrixRepresentation d D) 1 o v η σ := by
  unfold graphOrientedAveragingSite
  have hf (g : G) (f : IncidentEdge Γ v) :
      (if graphNativeTail o v f then
        (blockMultiplicityRootWeight d m * blockMatrixRepresentation d D g⁻¹) (η f) (σ f)
      else (blockMatrixRepresentation d D g * blockMultiplicityRootWeight d m) (σ f) (η f)) =
      (Real.sqrt (Real.sqrt (m (σ f).1 : ℝ)) : ℂ) *
        (if graphNativeTail o v f then blockMatrixRepresentation d D g⁻¹ (η f) (σ f)
        else blockMatrixRepresentation d D g (σ f) (η f)) := by
    split_ifs
    · rw [blockMultiplicityRootWeight_mul, blockDiagonal_weight_column]
      rfl
    · rw [mul_blockMultiplicityRootWeight, blockDiagonal_weight_row]
      rfl
  simp only [hf, Finset.prod_mul_distrib, graphCopyWeight, Matrix.one_mul, Matrix.mul_one,
    ← Finset.mul_sum]
  ring

/-- The actual tensor with copy weights is an invertible physical deformation
of the unweighted tensor, with the original virtual indices unchanged. -/
theorem numberedGraphOrientedAveragingTensor_copy_weight (d m : I → ℕ) (o : Edge Γ → Bool)
    (hm : ∀ i, 0 < m i) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ) {p : ℕ}
    (e : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p) :
    physicalDeform (numberedGraphOrientedAveragingTensor (blockMatrixRepresentation d D) 1 o e)
      (fun v => LinearMap.toMatrix' (graphCopyWeightPhysicalEquiv d m hm e v).toLinearMap) =
      numberedGraphOrientedAveragingTensor (blockMatrixRepresentation d D)
        (blockMultiplicityRootWeight d m) o e := by
  unfold numberedGraphOrientedAveragingTensor physicalDeform groupBondTensor
  congr 1
  funext v η s
  simp only [toMatrix_graphCopyWeightPhysicalEquiv, Matrix.diagonal_apply]
  simp only [ite_mul, zero_mul]
  rw [graphOrientedAveragingSite_copy_weight]
  simp

/-- Every canonical parent constraint is transported by the physical copy filter. -/
theorem map_regionParentGroundSpace_orientedCopy_weight (d m : I → ℕ) (o : Edge Γ → Bool)
    (hm : ∀ i, 0 < m i) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ) {p : ℕ}
    (e : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    {ι : Type*} (R : ι → Finset V) :
    (regionParentGroundSpace
      (numberedGraphOrientedAveragingTensor (blockMatrixRepresentation d D) 1 o e) R).map
        (globalPhysicalEquiv (graphCopyWeightPhysicalEquiv d m hm e)).toLinearMap =
    regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (blockMatrixRepresentation d D) (blockMultiplicityRootWeight d m) o e) R := by
  rw [map_regionParentGroundSpace_physicalDeform,
    numberedGraphOrientedAveragingTensor_copy_weight]

/-- Positive multiplicities do not alter the canonical parent space after
an invertible sitewise physical change of coordinates. -/
def canonicalOrientedCopyWeightParentEquiv (d m : I → ℕ) (o : Edge Γ → Bool)
    (hm : ∀ i, 0 < m i) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ) {p : ℕ}
    (e : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    {ι : Type*} (R : ι → Finset V) :
    regionParentGroundSpace
      (numberedGraphOrientedAveragingTensor (blockMatrixRepresentation d D) 1 o e) R ≃ₗ[ℂ]
    regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (blockMatrixRepresentation d D) (blockMultiplicityRootWeight d m) o e) R :=
  (globalPhysicalEquiv (graphCopyWeightPhysicalEquiv d m hm e)).ofSubmodules _ _
    (map_regionParentGroundSpace_orientedCopy_weight d m o hm D e R)

end TNLean.PEPS
end

end

section

open ManyBody (Edge)

noncomputable section
open scoped Matrix
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

/-- The explicit global physical filter followed by the supported copy bond map. -/
def positiveMultiplicityParentMap
    (d m : I → ℕ) (hm : ∀ i, 0 < m i) {p q : ℕ}
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (m i)) ≃ Fin q) :
    ((V → Fin p) → ℂ) →ₗ[ℂ] ((V → Fin q) → ℂ) :=
  Matrix.mulVecLin (graphNumberedBondMatrix eX eY
    (fullMultiplicityBondMap (fun i => Fin (d i)) (fun i => Fin (m i)))) ∘ₗ
      (globalPhysicalEquiv (graphCopyWeightPhysicalEquiv d m hm eX)).toLinearMap

/-- The explicit positive-multiplicity operation maps the entire genuine parent space
onto the repeated-representation parent space for arbitrary edge orientations. -/
theorem map_regionParentGroundSpace_oriented_positiveMultiplicity_eq
    (d m : I → ℕ) (o : Edge Γ → Bool) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hm : ∀ i, 0 < m i) {p q : ℕ}
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (m i)) ≃ Fin q)
    {ι : Type*} (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i) :
    (regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (blockMatrixRepresentation d D) 1 o eX) R).map
        (positiveMultiplicityParentMap d m hm eX eY) =
    regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (blockMultiplicityRepresentation d m D) 1 o eY) R := by
  rw [positiveMultiplicityParentMap, Submodule.map_comp,
    map_regionParentGroundSpace_orientedCopy_weight]
  exact map_regionParentGroundSpace_oriented_copy_eq o d m D hm eX eY R hcover

/-- The canonical parent space is independent of any positive copy multiplicity,
after the explicitly constructed physical filtering and supported bond map. -/
def canonicalOrientedPositiveMultiplicityParentEquiv
    (d m : I → ℕ) (o : Edge Γ → Bool) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hm : ∀ i, 0 < m i) {p q : ℕ}
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (m i)) ≃ Fin q)
    {ι : Type*} (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i) :
    regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (blockMatrixRepresentation d D) 1 o eX) R ≃ₗ[ℂ]
      regionParentGroundSpace (numberedGraphOrientedAveragingTensor
        (blockMultiplicityRepresentation d m D) 1 o eY) R :=
  (canonicalOrientedCopyWeightParentEquiv d m o hm D eX R).trans
    (canonicalOrientedCopyParentEquiv o d m D hm eX eY R hcover)

/-- Two arbitrary positive multiplicity families have equivalent full canonical
parent spaces. No prescribed relation between multiplicities and dimensions is assumed. -/
def canonicalOrientedMultiplicityChangeParentEquiv
    (d m n : I → ℕ) (o : Edge Γ → Bool) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) {p q r : ℕ}
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eM : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (m i)) ≃ Fin q)
    (eN : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (n i)) ≃ Fin r)
    {ι : Type*} (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i) :
    regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (blockMultiplicityRepresentation d m D) 1 o eM) R ≃ₗ[ℂ]
      regionParentGroundSpace (numberedGraphOrientedAveragingTensor
        (blockMultiplicityRepresentation d n D) 1 o eN) R :=
  (canonicalOrientedPositiveMultiplicityParentEquiv d m o D hm eX eM R hcover).symm.trans
    (canonicalOrientedPositiveMultiplicityParentEquiv d n o D hn eX eN R hcover)

/-- Exact dimension independence for arbitrary positive copy multiplicities and orientations. -/
theorem finrank_regionParentGroundSpace_oriented_positiveMultiplicity_eq
    (d m : I → ℕ) (o : Edge Γ → Bool) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hm : ∀ i, 0 < m i) {p q : ℕ}
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (m i)) ≃ Fin q)
    {ι : Type*} (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i) :
    Module.finrank ℂ (regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (blockMultiplicityRepresentation d m D) 1 o eY) R) =
    Module.finrank ℂ (regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (blockMatrixRepresentation d D) 1 o eX) R) :=
  (canonicalOrientedPositiveMultiplicityParentEquiv d m o D hm eX eY R hcover).symm.finrank_eq

/-- Arbitrary positive local interactions with the genuine contraction kernels
have their full Hamiltonian kernels transported by the explicit multiplicity map. -/
theorem map_ker_hamiltonian_ofPlace_oriented_positiveMultiplicity_eq
    (d m : I → ℕ) (o : Edge Γ → Bool) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hm : ∀ i, 0 < m i) {p q : ℕ}
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eY : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (m i)) ≃ Fin q)
    {ι : Type*} [Fintype ι] (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i)
    (H : (i : ι) → Matrix (RegionPhysicalConfig (d := p) (R i))
      (RegionPhysicalConfig (d := p) (R i)) ℂ)
    (K : (i : ι) → Matrix (RegionPhysicalConfig (d := q) (R i))
      (RegionPhysicalConfig (d := q) (R i)) ℂ)
    (hH : ∀ i, IsRegionParentInteraction (numberedGraphOrientedAveragingTensor
      (blockMatrixRepresentation d D) 1 o eX) (R i) (H i))
    (hK : ∀ i, IsRegionParentInteraction (numberedGraphOrientedAveragingTensor
      (blockMultiplicityRepresentation d m D) 1 o eY) (R i) (K i)) :
    (Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin p) R H).hamiltonian).ker.map
      (positiveMultiplicityParentMap d m hm eX eY) =
      (Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin q) R K).hamiltonian).ker := by
  rw [ker_hamiltonian_ofPlace _ R H hH, ker_hamiltonian_ofPlace _ R K hK]
  exact map_regionParentGroundSpace_oriented_positiveMultiplicity_eq d m o D hm eX eY R hcover

end TNLean.PEPS
end

end
