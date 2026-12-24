/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalBasisAction
public import TNLean.MPS.Operator.Boundary.BoundaryClosedness
public import TNLean.MPS.Operator.Product.PhysicalAdjoint
public import TNLean.MPS.Symmetry.MPOSymmetry.Action.MetricAdjointAction

/-!
# Physical similarities of operator tensors, and exact actions slice by slice

An invertible matrix `R` on the physical alphabet replaces every physical slice `T_{βα}` of an
operator tensor by `R T_{βα} R⁻¹`. When the state tensors are multiplied by `R` at the same time,
exact action and fusion decompositions keep their maps
(`MPSTensor.IsBiorthogonalDecomposition.actTensor_similarPhysical`,
`MPSTensor.IsBiorthogonalDecomposition.mulTensor_similarPhysical`).

The second part rewrites a family of exact action decompositions as a `SliceAction`, in which the
operator-bond index of the action maps is separated from their state-bond index.

Source context: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, equations `fusiontensors2`
and `eq:orthoV`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators ComplexOrder

namespace MPOTensor

variable {d χ χ' : ℕ}

/-- The operator tensor whose physical slices are `R T_{βα} R⁻¹`. -/
noncomputable def similarPhysical (R : Matrix (Fin d) (Fin d) ℂ) (T : MPOTensor d χ) :
    MPOTensor d χ :=
  fun (i, j) β α ↦ (R * physicalSlice T β α * R⁻¹) i j

@[simp] theorem physicalSlice_similarPhysical (R : Matrix (Fin d) (Fin d) ℂ) (T : MPOTensor d χ)
    (β α : Fin χ) :
    physicalSlice (similarPhysical R T) β α = R * physicalSlice T β α * R⁻¹ := rfl

theorem ext_physicalSlice {T T' : MPOTensor d χ}
    (h : ∀ β α, physicalSlice T β α = physicalSlice T' β α) : T = T' := by
  funext ⟨i, j⟩
  ext β α
  exact congrFun (congrFun (h β α) i) j

theorem similarPhysical_eq_sum (R : Matrix (Fin d) (Fin d) ℂ) (T : MPOTensor d χ)
    (p : Fin d × Fin d) :
    similarPhysical R T p = ∑ q : Fin d × Fin d, (R p.1 q.1 * R⁻¹ q.2 p.2) • T q := by
  ext β α
  simp only [similarPhysical, Matrix.mul_apply, physicalSlice, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Acting with `R T R⁻¹` on `R A` is acting with `T` on `A`, followed by `R`. -/
theorem actTensor_similarPhysical {R : Matrix (Fin d) (Fin d) ℂ} (hR : R⁻¹ * R = 1)
    {D : ℕ} (T : MPOTensor d χ) (A : MPSTensor d D) :
    actTensor (similarPhysical R T) (MPSTensor.rotatePhysical R A) =
      MPSTensor.rotatePhysical R (actTensor T A) := by
  funext i
  ext a b
  obtain ⟨⟨β, x⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨α, y⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [actTensor_apply_finProdFinEquiv, MPSTensor.rotatePhysical_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  change ((R * physicalSlice T β α * R⁻¹) *ᵥ (R *ᵥ fun j ↦ A j x y)) i = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hR, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rfl

theorem mulTensor_similarPhysical {R : Matrix (Fin d) (Fin d) ℂ} (hR : R⁻¹ * R = 1)
    (T : MPOTensor d χ) (T' : MPOTensor d χ') :
    mulTensor (similarPhysical R T) (similarPhysical R T') =
      similarPhysical R (mulTensor T T') := by
  have hslice (U : MPOTensor d χ) (U' : MPOTensor d χ') (β α : Fin χ) (β' α' : Fin χ') :
      physicalSlice (mulTensor U U') (finProdFinEquiv (β, β')) (finProdFinEquiv (α, α')) =
        physicalSlice U β α * physicalSlice U' β' α' := by
    ext i j
    simp [physicalSlice, Matrix.mul_apply, Matrix.sum_apply]
  refine ext_physicalSlice fun b a ↦ ?_
  obtain ⟨⟨β, β'⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨α, α'⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [physicalSlice_similarPhysical, hslice, hslice, physicalSlice_similarPhysical,
    physicalSlice_similarPhysical]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R⁻¹ R, hR, Matrix.one_mul]

/-- If the physical adjoints of the slices of `T` are intertwined by `R²` with the slices of `T'`,
then `R T R⁻¹` and `R T' R⁻¹` are physical adjoints of each other. -/
theorem physicalAdjointTensor_similarPhysical {R : Matrix (Fin d) (Fin d) ℂ}
    (hRH : R.IsHermitian) (hR : R⁻¹ * R = 1) {T T' : MPOTensor d χ}
    (h : ∀ β α, (R * R) * physicalSlice T' β α = (physicalSlice T β α)ᴴ * (R * R)) :
    physicalAdjointTensor (similarPhysical R T) = similarPhysical R T' := by
  have hR' : R * R⁻¹ = 1 := mul_eq_one_comm.mp hR
  refine ext_physicalSlice fun β α ↦ ?_
  rw [physicalSlice_physicalAdjointTensor, physicalSlice_similarPhysical,
    physicalSlice_similarPhysical, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv, hRH.eq]
  calc R⁻¹ * ((physicalSlice T β α)ᴴ * R) =
        R⁻¹ * ((physicalSlice T β α)ᴴ * (R * R)) * R⁻¹ := by
          simp only [Matrix.mul_assoc, hR', Matrix.mul_one]
    _ = _ := by
          rw [← h]
          simp only [← Matrix.mul_assoc, hR, Matrix.one_mul]

end MPOTensor

namespace MPSTensor

namespace IsBiorthogonalDecomposition

variable {ι : Type*} [Fintype ι] {d χ χ' : ℕ} {δ : ι → ℕ} {R : Matrix (Fin d) (Fin d) ℂ}

/-- A common physical similarity preserves an exact action, with the same action maps. -/
theorem actTensor_similarPhysical (hR : R⁻¹ * R = 1) {D : ℕ} {T : MPOTensor d χ}
    {B : MPSTensor d D} {A : ∀ c : ι, MPSTensor d (δ c)}
    {V : ∀ c, Matrix (Fin (δ c)) (Fin (χ * D)) ℂ} {W : ∀ c, Matrix (Fin (χ * D)) (Fin (δ c)) ℂ}
    (h : IsBiorthogonalDecomposition (MPOTensor.actTensor T B) A V W) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (MPOTensor.similarPhysical R T) (rotatePhysical R B))
      (fun c ↦ rotatePhysical R (A c)) V W := by
  rw [MPOTensor.actTensor_similarPhysical hR]
  exact h.rotatePhysical R

/-- A common physical similarity preserves an exact fusion, with the same fusion maps. -/
theorem mulTensor_similarPhysical (hR : R⁻¹ * R = 1) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {O : ∀ c : ι, MPOTensor d (δ c)}
    {V : ∀ c, Matrix (Fin (δ c)) (Fin (χ * χ')) ℂ} {W : ∀ c, Matrix (Fin (χ * χ')) (Fin (δ c)) ℂ}
    (h : IsBiorthogonalDecomposition (MPOTensor.mulTensor T T') O V W) :
    IsBiorthogonalDecomposition
      (MPOTensor.mulTensor (MPOTensor.similarPhysical R T) (MPOTensor.similarPhysical R T'))
      (fun c ↦ MPOTensor.similarPhysical R (O c)) V W where
  retract := h.retract
  orthogonal := h.orthogonal
  letter p := by
    rw [MPOTensor.mulTensor_similarPhysical hR, MPOTensor.similarPhysical_eq_sum]
    simp only [h.letter, MPOTensor.similarPhysical_eq_sum, Finset.smul_sum, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_comm

end IsBiorthogonalDecomposition

namespace MPOSymmetry

section Slices

variable {d s χ : ℕ} {D : Fin s → ℕ} {M : Fin s → Fin s → ℕ}

/-- The slice of a synthesis map at a value of the operator bond. -/
def synthesisSlice (W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ)
    (x y : Fin s) (μ : Fin (M x y)) (β : Fin χ) : Matrix (Fin (D x)) (Fin (D y)) ℂ :=
  (W x y μ).submatrix (fun k ↦ finProdFinEquiv (β, k)) id

/-- The slice of an analysis map at a value of the operator bond. -/
def analysisSlice (V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ)
    (x y : Fin s) (μ : Fin (M x y)) (α : Fin χ) : Matrix (Fin (D y)) (Fin (D x)) ℂ :=
  (V x y μ).submatrix id fun l ↦ finProdFinEquiv (α, l)

/-- The synthesis map with given slices. -/
def ofSynthesisSlice (W : ∀ x y, Fin (M x y) → Fin χ → Matrix (Fin (D x)) (Fin (D y)) ℂ)
    (x y : Fin s) (μ : Fin (M x y)) : Matrix (Fin (χ * D x)) (Fin (D y)) ℂ :=
  fun a r ↦ W x y μ (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 r

/-- The analysis map with given slices. -/
def ofAnalysisSlice (V : ∀ x y, Fin (M x y) → Fin χ → Matrix (Fin (D y)) (Fin (D x)) ℂ)
    (x y : Fin s) (μ : Fin (M x y)) : Matrix (Fin (D y)) (Fin (χ * D x)) ℂ :=
  fun r a ↦ V x y μ (finProdFinEquiv.symm a).1 r (finProdFinEquiv.symm a).2

@[simp] theorem synthesisSlice_ofSynthesisSlice
    (W : ∀ x y, Fin (M x y) → Fin χ → Matrix (Fin (D x)) (Fin (D y)) ℂ) :
    synthesisSlice (ofSynthesisSlice W) = W := by
  funext x y μ β
  ext k r
  simp [synthesisSlice, ofSynthesisSlice]

@[simp] theorem analysisSlice_ofAnalysisSlice
    (V : ∀ x y, Fin (M x y) → Fin χ → Matrix (Fin (D y)) (Fin (D x)) ℂ) :
    analysisSlice (ofAnalysisSlice V) = V := by
  funext x y μ β
  ext k r
  simp [analysisSlice, ofAnalysisSlice]

/-- A family of exact action decompositions is an exact action slice by slice.
Source: arXiv:2203.12563, `fusiontensors2` and `eq:orthoV`. -/
theorem forall_isBiorthogonalDecomposition_actTensor_iff
    (T : MPOTensor d χ) (A : ∀ x : Fin s, MPSTensor d (D x))
    (V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ)
    (W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ) :
    (∀ x, IsBiorthogonalDecomposition (MPOTensor.actTensor T (A x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ A q.1)
      (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2)) ↔
    SliceAction (m := fun x y ↦ Fin (M x y)) (MPOTensor.physicalSlice T) A
      (synthesisSlice W) (analysisSlice V) := by
  have hVW (x y z : Fin s) (μ : Fin (M x y)) (ν : Fin (M x z)) :
      V x y μ * W x z ν = ∑ β, analysisSlice V x y μ β * synthesisSlice W x z ν β := by
    ext i j
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.sum_apply]
    rfl
  have hact (x : Fin s) (i : Fin d) (β α : Fin χ) (k l : Fin (D x)) :
      MPOTensor.actTensor T (A x) i (finProdFinEquiv (β, k)) (finProdFinEquiv (α, l)) =
        (∑ j, MPOTensor.physicalSlice T β α i j • A x j) k l := by
    simp [MPOTensor.actTensor_apply_finProdFinEquiv, Matrix.sum_apply, MPOTensor.physicalSlice]
  have hsum (x : Fin s) (i : Fin d) (β α : Fin χ) (k l : Fin (D x)) :
      (∑ q : (y : Fin s) × Fin (M x y), W x q.1 q.2 * A q.1 i * V x q.1 q.2)
          (finProdFinEquiv (β, k)) (finProdFinEquiv (α, l)) =
        (∑ y, ∑ μ, synthesisSlice W x y μ β * A y i * analysisSlice V x y μ α) k l := by
    rw [Fintype.sum_sigma]
    simp only [Matrix.sum_apply]
    rfl
  constructor
  · refine fun h ↦ ⟨fun x β α i ↦ ?_, fun x y μ ν ↦ ?_, fun x y z hyz μ ν ↦ ?_⟩
    · ext k l
      rw [← hact, ← hsum, (h x).letter]
    · rw [← hVW]
      split_ifs with hμν
      · subst hμν; exact (h x).retract ⟨y, μ⟩
      · exact (h x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ fun hq ↦ hμν (by simpa using hq)
    · rw [← hVW]
      exact (h x).orthogonal ⟨y, μ⟩ ⟨z, ν⟩ fun hq ↦ hyz (congrArg Sigma.fst hq)
  · refine fun h x ↦ ⟨fun ⟨y, μ⟩ ↦ ?_, fun ⟨y, μ⟩ ⟨z, ν⟩ hne ↦ ?_, fun i ↦ ?_⟩
    · change V x y μ * W x y μ = 1
      rw [hVW, h.same, ite_eq_left rfl]
    · change V x y μ * W x z ν = 0
      rw [hVW]
      by_cases hyz : y = z
      · subst hyz
        rw [h.same, ite_eq_right fun hμν ↦ hne (by rw [hμν])]
      · exact h.ne x y z hyz μ ν
    · ext a b
      obtain ⟨⟨β, k⟩, rfl⟩ := finProdFinEquiv.surjective a
      obtain ⟨⟨α, l⟩, rfl⟩ := finProdFinEquiv.surjective b
      rw [hact, hsum, h.act]

end Slices

end MPOSymmetry

end MPSTensor
