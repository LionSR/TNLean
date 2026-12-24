/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.NormalAdjointBoundary
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedMPO
import QICLean.Algebra.Matrix.MatrixCongruence

/-!
# The physical adjoint of the mixed operator for on-site endpoint symmetries

Let the endpoint operators of the arbitrary-alphabet mixed path be on-site, with one-dimensional
operator bonds and action multiplicity one. The synthesis map of the action, read as a square
matrix, is the action gauge `Y` in `∑ⱼ u_{ij} Aʲ = Y Aⁱ Y⁻¹`. When conjugation takes the action maps
of one label to scalar multiples of those of another, the physical adjoint of the mixed operator
of the first label is a diagonal bond similarity of that of the second, so both have the same
boundary operators.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
`REsubmission.tex`, lines 1600–1631 (the crossed blocks) and
lines 1687–1692 (the canonical parent).
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

namespace MPOTensor

variable {d D : ℕ}

/-- Tensors whose entries differ by the factors `g β / g α` of a nowhere-zero
bond weight have the same boundary operators, after the boundary is
conjugated by the diagonal matrix of the weight. -/
theorem mpoWithBoundary_eq_of_apply_eq_div_mul {M N : MPOTensor d D}
    (g : Fin D → ℂ) (hg : ∀ p, g p ≠ 0)
    (h : ∀ i j β α, N (i, j) β α = g β / g α * M (i, j) β α)
    (X : Matrix (Fin D) (Fin D) ℂ) (L : ℕ) :
    mpoWithBoundary N X L =
      mpoWithBoundary M (Matrix.diagonal g⁻¹ * X * Matrix.diagonal g) L := by
  refine mpoWithBoundary_eq_of_conj (Matrix.diagonal_inv_mul_diagonal hg)
    (Matrix.diagonal_mul_diagonal_inv hg) (fun i j ↦ ?_) X L
  ext β α
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, h]
  simp only [Pi.inv_apply]
  field_simp [hg β, hg α]

/-- The physical adjoint commutes with a change of physical coordinates. -/
theorem physicalAdjointTensor_changePhysicalBasis {e : ℕ}
    (V : Matrix (Fin e) (Fin d) ℂ) (M : MPOTensor d D) :
    physicalAdjointTensor (changePhysicalBasis V M) =
      changePhysicalBasis V (physicalAdjointTensor M) := by
  ext ⟨i, j⟩ β α
  simp only [physicalAdjointTensor_apply, changePhysicalBasis,
    physicalSlice_physicalAdjointTensor]
  rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- A change of physical coordinates preserves an entrywise rescaling of the
virtual indices. -/
theorem changePhysicalBasis_apply_of_apply_eq_mul {e : ℕ} {M N : MPOTensor d D}
    (c : Fin D → Fin D → ℂ) (h : ∀ i j β α, N (i, j) β α = c β α * M (i, j) β α)
    (V : Matrix (Fin e) (Fin d) ℂ) (i j : Fin e) (β α : Fin D) :
    changePhysicalBasis V N (i, j) β α = c β α * changePhysicalBasis V M (i, j) β α := by
  have hs : physicalSlice N β α = c β α • physicalSlice M β α := by
    ext k l
    simp [physicalSlice, h]
  simp only [changePhysicalBasis, hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]

end MPOTensor

namespace MPSTensor.MPOSymmetry

open MPOTensor

variable {d₀ d₁ D₀ D₁ χ₀ χ₁ m : ℕ}

/-- The bond weight equal to `1` on the first endpoint bond and to `c` on the
second. -/
def mixedEndpointBondWeight (χ₀ χ₁ : ℕ) (c : ℂ) (α : Fin (χ₀ + χ₁)) : ℂ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ c) (finSumFinEquiv.symm α)

theorem mixedEndpointBondWeight_ne_zero {c : ℂ} (hc : c ≠ 0) (α : Fin (χ₀ + χ₁)) :
    mixedEndpointBondWeight χ₀ χ₁ c α ≠ 0 := by
  obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
  rcases α with α | α <;> simp [mixedEndpointBondWeight, hc]

/-- The physical adjoint of the mixed endpoint operator tensor. If the
physical adjoints of the endpoint tensors are endpoint tensors `T₀'`, `T₁'`,
and the entries of the action maps are conjugated, under transposition of
the state indices, into multiples `ω_p`, `ν_p` of the action maps of `T_p'`,
then the physical adjoint is the mixed operator of the primed data with the
crossed blocks rescaled by `ω₀ ν₁` and `ω₁ ν₀`. When these factors are
inverse to each other, this is a diagonal bond similarity. The primed data
are the unprimed ones for a Hermitian symmetry, and those of the inverse
label for a unitary group representation. Source: arXiv:2203.12563,
lines 1600–1631, and
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`. -/
theorem physicalAdjointTensor_mixedEndpointMPO_apply
    {T₀ T₀' : MPOTensor (D₀ * D₀) χ₀} {T₁ T₁' : MPOTensor (D₁ * D₁) χ₁}
    {V₀ V₀' : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {V₁ V₁' : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {W₀ W₀' : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {W₁ W₁' : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    (hT₀ : physicalAdjointTensor T₀ = T₀') (hT₁ : physicalAdjointTensor T₁ = T₁')
    {ω₀ ω₁ ν₀ ν₁ c : ℂ}
    (hW₀ : ∀ μ α r k, star (W₀ μ (finProdFinEquiv (α, r)) k) =
      ω₀ * W₀' μ (finProdFinEquiv (α, k)) r)
    (hW₁ : ∀ μ α r k, star (W₁ μ (finProdFinEquiv (α, r)) k) =
      ω₁ * W₁' μ (finProdFinEquiv (α, k)) r)
    (hV₀ : ∀ μ β l s, star (V₀ μ l (finProdFinEquiv (β, s))) =
      ν₀ * V₀' μ s (finProdFinEquiv (β, l)))
    (hV₁ : ∀ μ β l s, star (V₁ μ l (finProdFinEquiv (β, s))) =
      ν₁ * V₁' μ s (finProdFinEquiv (β, l)))
    (h₀₁ : c * (ω₀ * ν₁) = 1) (h₁₀ : ω₁ * ν₀ = c)
    (i j : Fin ((D₀ + D₁) * (D₀ + D₁))) (β α : Fin (χ₀ + χ₁)) :
    physicalAdjointTensor (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) (i, j) β α =
      mixedEndpointBondWeight χ₀ χ₁ c β / mixedEndpointBondWeight χ₀ χ₁ c α *
        mixedEndpointMPO T₀' T₁' V₀' V₁' W₀' W₁' (i, j) β α := by
  have hc : c ≠ 0 := left_ne_zero_of_mul_eq_one h₀₁
  have h₀₁' : ω₀ * ν₁ = c⁻¹ := eq_inv_of_mul_eq_one_right h₀₁
  have hT₀' : ∀ x y β α, star (T₀ (y, x) β α) = T₀' (x, y) β α := fun x y β α ↦
    congrFun (congrFun (congrFun hT₀ (x, y)) β) α
  have hT₁' : ∀ x y β α, star (T₁ (y, x) β α) = T₁' (x, y) β α := fun x y β α ↦
    congrFun (congrFun (congrFun hT₁ (x, y)) β) α
  obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
  obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective j
  obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
  obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
  simp only [physicalAdjointTensor_apply, mixedEndpointMPO, Equiv.symm_apply_apply,
    Matrix.submatrix_apply, mixedEndpointBondWeight]
  rcases r with r | r <;> rcases s with s | s <;> rcases k with k | k <;>
    rcases l with l | l <;> rcases β with β | β <;> rcases α with α | α <;>
    simp only [mixedEndpointMPOLetter, Sum.elim_inl, Sum.elim_inr, star_zero, mul_zero,
      div_one, one_mul, div_self one_ne_zero]
  · exact hT₀' _ _ _ _
  · rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [star_mul', hW₀, hV₁, one_div, ← h₀₁']
    ring
  · rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [star_mul', hW₁, hV₀, ← h₁₀]
    ring
  · rw [div_self hc, one_mul]
    exact hT₁' _ _ _ _

/-- The action gauge of an on-site symmetry: the synthesis map of an action
with one-dimensional operator bond, read as a square matrix. Source:
arXiv:2203.12563, the action maps of `fusiontensors2`, and
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`. -/
def bondOneActionGauge {D : ℕ} (W : Matrix (Fin (1 * D)) (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  fun k r ↦ W (finProdFinEquiv (0, k)) r

/-- The analysis map of an action with one-dimensional operator bond, read as
a square matrix; it inverts the action gauge. -/
def bondOneActionAnalysis {D : ℕ} (V : Matrix (Fin D) (Fin (1 * D)) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  fun l s ↦ V l (finProdFinEquiv (0, s))

/-- The square analysis map is a left inverse of the square action gauge. -/
theorem bondOneActionAnalysis_mul_bondOneActionGauge {D : ℕ}
    {V : Matrix (Fin D) (Fin (1 * D)) ℂ} {W : Matrix (Fin (1 * D)) (Fin D) ℂ}
    (hVW : V * W = 1) : bondOneActionAnalysis V * bondOneActionGauge W = 1 := by
  rw [← hVW]
  ext l r
  simp only [Matrix.mul_apply, bondOneActionAnalysis, bondOneActionGauge]
  rw [← finProdFinEquiv.sum_comp (fun x ↦ V l x * W x r), Fintype.sum_prod_type,
    Fin.sum_univ_one]

section Gauge

variable {d D : ℕ}

/-- An on-site action decomposition is the gauge relation
`∑ⱼ u_{ij} Aʲ = Y Aⁱ Y⁻¹` of the on-site matrix `u`, with the square action
gauge `Y` and its inverse, the square analysis map. Source: arXiv:2203.12563,
`fusiontensors2`, specialized to a one-dimensional operator bond. -/
theorem sum_smul_eq_bondOneActionGauge_mul_mul {A : MPSTensor d D} {T : MPOTensor d 1}
    {V : Fin 1 → Matrix (Fin D) (Fin (1 * D)) ℂ} {W : Fin 1 → Matrix (Fin (1 * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin 1 => A) V W)
    (i : Fin d) :
    ∑ j, physicalSlice T 0 0 i j • A j =
      bondOneActionGauge (W 0) * A i * bondOneActionAnalysis (V 0) := by
  ext a b
  have hab := congrFun (congrFun (h.letter i) (finProdFinEquiv (0, a)))
    (finProdFinEquiv (0, b))
  simp only [MPOTensor.actTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_one] at hab
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, physicalSlice]
  rw [hab]
  simp only [Matrix.mul_apply, bondOneActionGauge, bondOneActionAnalysis]

end Gauge

end MPSTensor.MPOSymmetry
