/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointBlockActionGram

/-!
# Weighted multi-block slice-adjoint reciprocity matrices

Constructs the weighted reciprocity intertwiner
`weightedSliceAdjointM U W V' y x = √(D x / D y) • blockSliceAdjointM Uᴴ W V' y x` under
`IsBlockScalarPhysicalGram`, without assuming equal block bond dimensions (`D x = D y`), by
instantiating the per-block Gram-sum and scaled-bilinear slice-adjoint core in
`MixedEndpointSliceAdjointDerivation`:

* `weightedSliceAdjointM_frob`: proves the exact weighted Frobenius reciprocity identity with block
  weights `w x = (D x : ℝ)`.
* `weightedSliceAdjointM_conjTranspose_mul` and `weightedSliceAdjointM_mul_conjTranspose`: proves
  two-sided unitarity (`Mᴴ * M = 1`, `M * Mᴴ = 1`) from the scaled right- and left-invertibility
  identities together with
  `(blockSliceAdjointM Uᴴ W V' y x)ᴴ = (blockSliceAdjointN U V W' y x)ᵀ`.
* `card_action_dual_eq_of_blockScalarGram`: deduces `M y x = M' x y` automatically from two-sided
  unitarity.

## References
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 (`REsubmission.tex`,
  lines 1600--1631 and 1708--1724).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

open scoped Matrix BigOperators Kronecker ComplexOrder
open MPTensor
open MPOTensor (physicalAdjointTensor actTensor)

noncomputable section

namespace MPSTensor.MPOSymmetry

section WeightedSliceAdjoint

variable {d s χ χ' : ℕ} {D : Fin s → ℕ} {M M' : Fin s → Fin s → ℕ}

/-- Weighted multi-block slice-adjoint reciprocity matrix
`√(D x / D y) • blockSliceAdjointM Uᴴ W V' y x`. Source: GLM23, Section 5. -/
def weightedSliceAdjointM (U : Matrix (Fin χ) (Fin χ') ℂ)
    (W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ)
    (V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ) (y x : Fin s) :
    Matrix (Fin (M y x)) (Fin (M' x y)) ℂ :=
  ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) • blockSliceAdjointM Uᴴ W V' y x

private theorem blockSliceAdjoint_sum_eq_of_blockScalarGram
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    (hT_col : ∀ i j, ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0)
    (hT'_col : ∀ i j, ∑ k, (T' (k, i))ᴴ * T' (k, j) = if i = j then 1 else 0)
    {U : Matrix (Fin χ) (Fin χ') ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = U * T' (i, j) * Uᴴ)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (y x : Fin s) (α β : Fin χ) (k l : Fin (D y)) (u v : Fin (D x)) :
    ∑ μ : Fin (M y x),
        star (W y x μ (finProdFinEquiv (α, k)) u) * star (V y x μ v (finProdFinEquiv (β, l))) =
      (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) * ∑ ν : Fin (M' x y),
        (∑ α' : Fin χ', U α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
          (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * Uᴴ β' β) := by
  have hEq := blockSliceAdjoint_mul_sum_eq_of_blockGramSum (lam := fun z ↦ (γ z : ℂ))
    (fun {x y} a b u v ↦ hGram.2 x y a b u v) hT h h' y x α β k l u v
  by_cases hM : 0 < M y x ∨ 0 < M' x y
  · have hγD : γ x * (D x : ℝ) = γ y * (D y : ℝ) := by
      rcases hM with hm | hm'
      · exact (actionGram_and_complete_of_blockScalarGram hD hGram hT_col h).1 y x hm
      · exact ((actionGram_and_complete_of_blockScalarGram hD hGram hT'_col h').1 x y hm').symm
    have hratio : (γ y : ℂ) = (γ x : ℂ) * (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) := by
      have h1 : γ y = γ x * ((D x : ℝ) / (D y : ℝ)) := by
        have hDy : (D y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD y).ne'
        field_simp [hDy]; linarith
      exact_mod_cast h1
    rw [hratio, mul_assoc] at hEq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hGram.1 x).ne') hEq
  · push Not at hM
    rw [← (finCongr (Nat.eq_zero_of_le_zero hM.1)).symm.sum_comp,
      ← (finCongr (Nat.eq_zero_of_le_zero hM.2)).symm.sum_comp]; simp

private theorem blockSliceAdjointM_conjTranspose_eq_blockSliceAdjointN_transpose
    {U : Matrix (Fin χ) (Fin χ') ℂ}
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (hIso : ∀ y x μ, V y x μ = (W y x μ)ᴴ) (hIso' : ∀ x y ν, V' x y ν = (W' x y ν)ᴴ)
    (y x : Fin s) :
    (blockSliceAdjointM Uᴴ W V' y x)ᴴ = (blockSliceAdjointN U V W' y x)ᵀ := by
  ext σ μ
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, blockSliceAdjointM,
    blockSliceAdjointN, star_mul', star_inv₀, star_natCast, star_sum, star_star]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [hIso y x μ, hIso' x y σ]
  simp only [Matrix.conjTranspose_apply, star_star]; ring

private theorem sqrt_div_mul_self_cast (y x : Fin s) :
    ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) =
      (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

/-- **Weighted Frobenius reciprocity identity for `weightedSliceAdjointM`:** holds with block
weights `w x = (D x : ℝ)` without assuming equal bond dimensions `D x = D y`.
Source: GLM23, Section 5. -/
theorem weightedSliceAdjointM_frob (hD : ∀ x, 0 < D x)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    (hT_col : ∀ i j, ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0)
    (hT'_col : ∀ i j, ∑ k, (T' (k, i))ᴴ * T' (k, j) = if i = j then 1 else 0)
    {U : Matrix (Fin χ) (Fin χ') ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = U * T' (i, j) * Uᴴ)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (y x : Fin s) (μ₀ : Fin (M y x)) (α : Fin χ) (r' : Fin (D y)) (k : Fin (D x)) :
    star (W y x μ₀ (finProdFinEquiv (α, r')) k) =
      ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) *
        ∑ ν : Fin (M' x y), weightedSliceAdjointM U W V' y x μ₀ ν *
          ∑ α' : Fin χ', U α α' * W' x y ν (finProdFinEquiv (α', k)) r' := by
  rw [star_blockActionSynthesis_eq_blockSliceAdjointM_of_sum_eq hD h y x
    (blockSliceAdjoint_sum_eq_of_blockScalarGram hD hGram hT_col hT'_col hT h h' y x) μ₀ α r' k]
  simp only [weightedSliceAdjointM, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, ← mul_assoc, sqrt_div_mul_self_cast]

/-- **Column isometry
`(weightedSliceAdjointM U W V' y x)ᴴ * weightedSliceAdjointM U W V' y x = 1`.**
Source: GLM23, Section 5. -/
theorem weightedSliceAdjointM_conjTranspose_mul (hD : ∀ x, 0 < D x)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    (hT_col : ∀ i j, ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0)
    (hT'_col : ∀ i j, ∑ k, (T' (k, i))ᴴ * T' (k, j) = if i = j then 1 else 0)
    {U : Matrix (Fin χ) (Fin χ') ℂ} (hU_hmul : Uᴴ * U = 1)
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = U * T' (i, j) * Uᴴ)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (hIso : ∀ y x μ, V y x μ = (W y x μ)ᴴ) (hIso' : ∀ x y ν, V' x y ν = (W' x y ν)ᴴ)
    (y x : Fin s) :
    (weightedSliceAdjointM U W V' y x)ᴴ * weightedSliceAdjointM U W V' y x = 1 := by
  have hDx : (D x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hD x).ne'
  have hDy : (D y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hD y).ne'
  have hMN := blockSliceAdjointM_transpose_mul_blockSliceAdjointN_of_sum_eq hU_hmul h' y x
    (blockSliceAdjoint_sum_eq_of_blockScalarGram hD hGram hT_col hT'_col hT h h' y x)
  have hNT : (blockSliceAdjointN U V W' y x)ᵀ * blockSliceAdjointM Uᴴ W V' y x =
      ((D x : ℂ)⁻¹ * (D x : ℂ)⁻¹ * (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) *
        ((D y : ℂ) * (D y : ℂ))) • 1 := by
    simpa only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one] using congrArg Matrix.transpose hMN
  rw [weightedSliceAdjointM, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, Complex.conj_ofReal, sqrt_div_mul_self_cast,
    blockSliceAdjointM_conjTranspose_eq_blockSliceAdjointN_transpose hIso hIso', hNT, smul_smul]
  have hcoef : (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) *
      ((D x : ℂ)⁻¹ * (D x : ℂ)⁻¹ * (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) *
        ((D y : ℂ) * (D y : ℂ))) = 1 := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp [hDx, hDy]
  rw [hcoef, one_smul]

/-- **Row isometry `weightedSliceAdjointM U W V' y x * (weightedSliceAdjointM U W V' y x)ᴴ = 1`**,
from scaled left invertibility and
`(blockSliceAdjointM Uᴴ W V' y x)ᴴ = (blockSliceAdjointN U V W' y x)ᵀ`.
Source: GLM23, Section 5. -/
theorem weightedSliceAdjointM_mul_conjTranspose (hD : ∀ x, 0 < D x)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    (hT_col : ∀ i j, ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0)
    (hT'_col : ∀ i j, ∑ k, (T' (k, i))ᴴ * T' (k, j) = if i = j then 1 else 0)
    {U : Matrix (Fin χ) (Fin χ') ℂ} (_hU_mul : U * Uᴴ = 1) (_hU_hmul : Uᴴ * U = 1)
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = U * T' (i, j) * Uᴴ)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (hIso : ∀ y x μ, V y x μ = (W y x μ)ᴴ) (hIso' : ∀ x y ν, V' x y ν = (W' x y ν)ᴴ)
    (y x : Fin s) :
    weightedSliceAdjointM U W V' y x * (weightedSliceAdjointM U W V' y x)ᴴ = 1 := by
  have hNM := blockSliceAdjointN_mul_blockSliceAdjointM_transpose_of_sum_eq hD h y x
    (blockSliceAdjoint_sum_eq_of_blockScalarGram hD hGram hT_col hT'_col hT h h' y x)
  have hMT : (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) •
      (blockSliceAdjointM Uᴴ W V' y x * (blockSliceAdjointN U V W' y x)ᵀ) = 1 := by
    simpa only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one] using congrArg Matrix.transpose hNM
  rw [weightedSliceAdjointM, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, Complex.conj_ofReal, sqrt_div_mul_self_cast,
    blockSliceAdjointM_conjTranspose_eq_blockSliceAdjointN_transpose hIso hIso', hMT]

/-- Automatic multiplicity duality `M y x = M' x y` from two-sided unitarity of
`weightedSliceAdjointM`. Source: GLM23, Section 5. -/
theorem card_action_dual_eq_of_blockScalarGram (hD : ∀ x, 0 < D x)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    (hT_col : ∀ i j, ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0)
    (hT'_col : ∀ i j, ∑ k, (T' (k, i))ᴴ * T' (k, j) = if i = j then 1 else 0)
    {U : Matrix (Fin χ) (Fin χ') ℂ} (hU_mul : U * Uᴴ = 1) (hU_hmul : Uᴴ * U = 1)
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = U * T' (i, j) * Uᴴ)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (hIso : ∀ y x μ, V y x μ = (W y x μ)ᴴ) (hIso' : ∀ x y ν, V' x y ν = (W' x y ν)ᴴ)
    (y x : Fin s) : M y x = M' x y :=
  Nat.cast_injective (R := ℂ) <| by
    have htr := Matrix.trace_mul_comm (weightedSliceAdjointM U W V' y x)
      (weightedSliceAdjointM U W V' y x)ᴴ
    rw [weightedSliceAdjointM_mul_conjTranspose hD hGram hT_col hT'_col hU_mul hU_hmul hT h h' hIso
        hIso' y x,
      weightedSliceAdjointM_conjTranspose_mul hD hGram hT_col hT'_col hU_hmul hT h h' hIso hIso'
        y x] at htr
    simpa [Matrix.trace] using htr

end WeightedSliceAdjoint

end MPSTensor.MPOSymmetry
