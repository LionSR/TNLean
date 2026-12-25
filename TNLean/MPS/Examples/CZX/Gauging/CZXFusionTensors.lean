/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Reduction.ReductionBlocking
public import TNLean.MPS.Examples.CZX.Gauging.CZXDaggerGauge
public import TNLean.MPS.Operator.Unitary.Identity
import TNLean.Algebra.ComplexOfInt
import TNLean.MPS.FundamentalTheorem.Compression.SparseEvaluation

/-!
# The concrete CZX `g,g` fusion tensors

This file records only the concrete fusion slice of arXiv:2502.20257,
`eq:Fgg` for the CZX tensor: the product of the displayed CZX MPU tensor with
itself reduces to the bond-one identity tensor. The two rectangular matrices
are the displayed `Y`-decorated caps, with the `1/2` weight on the right cap
as printed in lines 4671--4689.

No general fusion, anomaly, action, defect, or gauging statement is made here.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace MPOTensor.CZX

/-- The left `Y`-decorated cap in arXiv:2502.20257, `eq:Fgg`, lines 2000--2037
and 4671--4689. The product bond is ordered by `finProdFinEquiv`. -/
def fusionV : Matrix (Fin 1) (Fin 4) ℂ :=
  fun _ ab ↦ if ab = 1 then -Complex.I else if ab = 2 then Complex.I else 0

/-- The right `Y`-decorated cap in arXiv:2502.20257, `eq:Fgg`, lines 2000--2037
and 4671--4689. The printed CZX specialization carries the factor `1/2` on
this cap. -/
def fusionW : Matrix (Fin 4) (Fin 1) ℂ :=
  fun ab _ ↦ if ab = 1 then Complex.I / 2 else if ab = 2 then -Complex.I / 2 else 0

/-- Coordinate form of the printed CZX `g,g` fusion caps: under the product-bond
order `finProdFinEquiv`, the left cap is `Y_ab` and the right cap is
`(1/2) Y_ba`.

Source: arXiv:2502.20257, `eq:Fgg`, lines 4671--4689. -/
theorem fusion_caps_apply (a b : Fin 2) :
    fusionV 0 (finProdFinEquiv (a, b)) = daggerGauge a b ∧
      fusionW (finProdFinEquiv (a, b)) 0 = (1 / 2 : ℂ) * daggerGauge b a := by
  fin_cases a <;> fin_cases b <;>
    norm_num +decide [fusionV, fusionW, daggerGauge, SpinCover.pauli_one, finProdFinEquiv,
      Fin.divNat, Fin.modNat, Fin.reduceEq] <;>
    ring_nf

/-- Sparse diagonal letters of the `CZX.tensor * CZX.tensor` product, in the
product-bond order `00, 01, 10, 11`. -/
private def fusionProductDiagonalLetter (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun x y ↦
    if i = 0 then
      if x = 1 then if y = 0 then -1 else if y = 1 then 1 else if y = 2 then -1 else 1
      else 0
    else if i = 1 then
      if x = 1 then if y = 0 then 1 else if y = 1 then 1 else if y = 2 then -1 else -1
      else 0
    else if i = 2 then
      if x = 2 then if y = 0 then 1 else if y = 1 then -1 else if y = 2 then 1 else -1
      else 0
    else
      if x = 2 then if y = 0 then -1 else if y = 1 then -1 else if y = 2 then 1 else 1
      else 0

/-- Sparse form of the letter `(i, j)` of the product tensor over the pair alphabet. -/
private def fusionProductLetter (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  if i = j then fusionProductDiagonalLetter i else 0

/-- The diagonal letters `fusionProductDiagonalLetter` over the integers. -/
private def fusionDiagonalLetterInt : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![0, 0, 0, 0; -1, 1, -1, 1; 0, 0, 0, 0; 0, 0, 0, 0]
  | 1 => !![0, 0, 0, 0; 1, 1, -1, -1; 0, 0, 0, 0; 0, 0, 0, 0]
  | 2 => !![0, 0, 0, 0; 0, 0, 0, 0; 1, -1, 1, -1; 0, 0, 0, 0]
  | 3 => !![0, 0, 0, 0; 0, 0, 0, 0; -1, -1, 1, 1; 0, 0, 0, 0]

private theorem fusionProductLetter_self (i : Fin 4) :
    fusionProductLetter i i = MPSTensor.complexOfInt (fusionDiagonalLetterInt i) := by
  have h : ∀ i : Fin 4, fusionDiagonalLetterInt i = Matrix.of fun x y =>
      if i = 0 then
        if x = 1 then if y = 0 then -1 else if y = 1 then 1 else if y = 2 then -1 else 1
        else 0
      else if i = 1 then
        if x = 1 then if y = 0 then 1 else if y = 1 then 1 else if y = 2 then -1 else -1
        else 0
      else if i = 2 then
        if x = 2 then if y = 0 then 1 else if y = 1 then -1 else if y = 2 then 1 else -1
        else 0
      else
        if x = 2 then if y = 0 then -1 else if y = 1 then -1 else if y = 2 then 1 else 1
        else 0 := by decide +kernel
  ext x y
  rw [fusionProductLetter, ite_eq_left rfl, MPSTensor.complexOfInt_apply, h, Matrix.of_apply]
  simp only [fusionProductDiagonalLetter, apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg,
    Int.cast_one, Int.cast_zero]

private theorem fusion_product_letter_eq (i j : Fin 4) :
    MPOTensor.mulTensor tensor tensor (i, j) = fusionProductLetter i j := by
  let T (i j : Fin 4) (l r : Fin 2) : ℤ :=
    if i = complementSite j ∧ l = (show Fin 2 from (siteBits i).1) then
      (-1) ^ edgeExponent i r else 0
  have hT (i j : Fin 4) (l r : Fin 2) : tensor (i, j) l r = T i j l r := by
    simp only [tensor_apply, T, Int.cast_ite, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_zero]
  have h : ∀ (i j : Fin 4) (x₁ x₂ y₁ y₂ : Fin 2), ∑ k, T i k x₁ y₁ * T k j x₂ y₂ =
      if i = j then fusionDiagonalLetterInt i (finProdFinEquiv (x₁, x₂))
        (finProdFinEquiv (y₁, y₂)) else 0 := by
    decide +kernel
  rw [MPOTensor.mulTensor_apply]
  ext x y
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    finProdFinEquiv.symm_apply_apply, hT]
  have hc := congrArg (Int.cast : ℤ → ℂ) (h i j x₁ x₂ y₁ y₂)
  push_cast at hc
  rw [hc]
  split_ifs with hij
  · subst hij
    rw [fusionProductLetter_self, MPSTensor.complexOfInt_apply]
  · rw [fusionProductLetter, ite_eq_right hij, Matrix.zero_apply]

/-- Coordinates of the two supported diagonal letters of the product tensor
`CZX.tensor * CZX.tensor`: the physical letter `(3x, 3x)` carried by the GHZ
block `x`, in the product-bond order `finProdFinEquiv`.

Source: arXiv:2502.20257, `eq:MPU_CZX`, lines 4505--4547. -/
theorem mulTensor_diagonal_letter_coordinates (x : Fin 2) :
    MPOTensor.mulTensor tensor tensor (finProdFinEquiv (x, x), finProdFinEquiv (x, x)) =
      if x = 0 then !![0, 0, 0, 0; -1, 1, -1, 1; 0, 0, 0, 0; 0, 0, 0, 0]
      else !![0, 0, 0, 0; 0, 0, 0, 0; -1, -1, 1, 1; 0, 0, 0, 0] := by
  rw [fusion_product_letter_eq, fusionProductLetter_self]
  fin_cases x
  · change MPSTensor.complexOfInt (fusionDiagonalLetterInt 0) = _
    ext a b
    fin_cases a <;> fin_cases b <;> simp [fusionDiagonalLetterInt]
  · change MPSTensor.complexOfInt (fusionDiagonalLetterInt 3) = _
    ext a b
    fin_cases a <;> fin_cases b <;> simp [fusionDiagonalLetterInt]

private theorem fusionV_mul_fusionW :
    fusionV * fusionW = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [fusionV, fusionW, Matrix.mul_apply, Fin.sum_univ_four]
  ring_nf
  simp [Complex.I_sq]

/-- Twice the product of the two caps, over the integers. -/
private def fusionCapInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 0; 0, 1, -1, 0; 0, -1, 1, 0; 0, 0, 0, 0]

private theorem fusionW_mul_fusionV :
    fusionW * fusionV = (2 : ℂ)⁻¹ • MPSTensor.complexOfInt fusionCapInt := by
  have h : fusionCapInt = Matrix.of fun a b =>
      (if a = 1 then 1 else if a = 2 then -1 else 0) *
        (if b = 1 then 1 else if b = 2 then -1 else 0) := by decide +kernel
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply,
    MPSTensor.complexOfInt_apply, h, Matrix.of_apply]
  simp only [fusionW, fusionV]
  split_ifs <;> norm_num [mul_div_assoc', div_mul_eq_mul_div]

private theorem fusion_letter_compression (ij : Fin 4 × Fin 4) :
    fusionV * MPOTensor.mulTensor tensor tensor ij * fusionW = identityMPUTensor 4 ij := by
  obtain ⟨i, j⟩ := ij
  rw [fusion_product_letter_eq]
  by_cases hij : i = j
  · subst j
    have hV : fusionV = Complex.I • MPSTensor.complexOfInt !![0, -1, 1, 0] := by
      ext a b
      fin_cases b <;> simp [fusionV]
    have hW : fusionW = (Complex.I / 2) • MPSTensor.complexOfInt !![0; 1; -1; 0] := by
      ext a b
      fin_cases a <;> simp [fusionW, neg_div]
    have h : ∀ i : Fin 4, !![0, -1, 1, 0] * fusionDiagonalLetterInt i * !![0; 1; -1; 0] =
        (-2 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by decide +kernel
    rw [hV, hW, fusionProductLetter_self, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      ← MPSTensor.complexOfInt_mul, ← MPSTensor.complexOfInt_mul, h,
      MPSTensor.complexOfInt_zsmul, smul_smul, smul_smul, mul_div_assoc', Complex.I_mul_I]
    norm_num [identityMPUTensor, idTensor, MPSTensor.complexOfInt_one]
  · simp [fusionProductLetter, identityMPUTensor, idTensor, hij]

private theorem fusion_projection_insertion (ij kl : Fin 4 × Fin 4) :
    MPOTensor.mulTensor tensor tensor ij * fusionW * fusionV *
        MPOTensor.mulTensor tensor tensor kl =
      MPOTensor.mulTensor tensor tensor ij * MPOTensor.mulTensor tensor tensor kl := by
  obtain ⟨i, j⟩ := ij
  obtain ⟨k, l⟩ := kl
  rw [fusion_product_letter_eq, fusion_product_letter_eq]
  by_cases hij : i = j
  · subst j
    by_cases hkl : k = l
    · subst l
      have h : fusionDiagonalLetterInt i * fusionCapInt * fusionDiagonalLetterInt k =
          (2 : ℤ) • (fusionDiagonalLetterInt i * fusionDiagonalLetterInt k) := by
        revert i k
        decide_sparse
      rw [Matrix.mul_assoc (fusionProductLetter i i), fusionW_mul_fusionV,
        fusionProductLetter_self, fusionProductLetter_self, Matrix.mul_smul, Matrix.smul_mul,
        ← MPSTensor.complexOfInt_mul, ← MPSTensor.complexOfInt_mul, h,
        MPSTensor.complexOfInt_zsmul, smul_smul, ← MPSTensor.complexOfInt_mul]
      norm_num
    · simp [fusionProductLetter, hkl]
  · simp [fusionProductLetter, hij]

private theorem evalWord_fusion_projection_insertion (p q : List (Fin 4 × Fin 4))
    (hp : p ≠ []) (hq : q ≠ []) :
    Kraus.evalWord (MPOTensor.mulTensor tensor tensor) p * fusionW * fusionV *
        Kraus.evalWord (MPOTensor.mulTensor tensor tensor) q =
      Kraus.evalWord (MPOTensor.mulTensor tensor tensor) (p ++ q) := by
  induction p with
  | nil => contradiction
  | cons i p ih =>
      cases p with
      | nil =>
          cases q with
          | nil => contradiction
          | cons j q =>
              calc
                Kraus.evalWord (MPOTensor.mulTensor tensor tensor) [i] *
                      fusionW * fusionV *
                    Kraus.evalWord (MPOTensor.mulTensor tensor tensor)
                      (j :: q) =
                    (MPOTensor.mulTensor tensor tensor i *
                        fusionW * fusionV *
                      MPOTensor.mulTensor tensor tensor j) *
                        Kraus.evalWord (MPOTensor.mulTensor tensor tensor) q := by
                  simp [Matrix.mul_assoc]
                _ = (MPOTensor.mulTensor tensor tensor i *
                        MPOTensor.mulTensor tensor tensor j) *
                      Kraus.evalWord (MPOTensor.mulTensor tensor tensor) q := by
                  rw [fusion_projection_insertion]
                _ = Kraus.evalWord (MPOTensor.mulTensor tensor tensor)
                    ([i] ++ j :: q) := by
                  simp [Matrix.mul_assoc]
      | cons j p =>
          have hp_tail : j :: p ≠ [] := by simp
          calc
            Kraus.evalWord (MPOTensor.mulTensor tensor tensor) (i :: j :: p) *
                  fusionW * fusionV *
                Kraus.evalWord (MPOTensor.mulTensor tensor tensor) q =
                MPOTensor.mulTensor tensor tensor i *
                  (Kraus.evalWord (MPOTensor.mulTensor tensor tensor)
                    (j :: p) * fusionW * fusionV *
                    Kraus.evalWord (MPOTensor.mulTensor tensor tensor) q) := by
              simp [Matrix.mul_assoc]
            _ = MPOTensor.mulTensor tensor tensor i *
                Kraus.evalWord (MPOTensor.mulTensor tensor tensor)
                  ((j :: p) ++ q) := by rw [ih hp_tail]
            _ = Kraus.evalWord (MPOTensor.mulTensor tensor tensor)
                ((i :: j :: p) ++ q) := by simp

/-- The printed CZX `F^<_{g,g}` and `F^>_{g,g}` caps form an all-word
rectangular reduction from the actual product tensor to the bond-one identity.

Source: arXiv:2502.20257, `eq:fusion_2`, `main.tex` lines 1458--1498
(all-word identity); `eq:Fgg`, lines 2000--2037, specialized by the CZX
display in lines 4671--4689 (caps). -/
theorem fusion_isReduction :
    MPTensor.IsReduction (MPOTensor.mulTensor tensor tensor) (identityMPUTensor 4)
      fusionV fusionW :=
  MPTensor.IsReduction.of_local_compression fusionV_mul_fusionW
    fusion_letter_compression fusion_projection_insertion

/-- The concrete CZX fusion reduction satisfies the exterior identity with
one physical letter on each side. This is only the reduction-buffer statement
for the concrete `g,g` product slice. It is stated on the doubled index `Fin (4 * 4)` of the
pair alphabet, the alphabet of the buffer-length predicate.

Source: arXiv:2502.20257, `eq:fusion_1`, `main.tex` lines 1405--1457,
with the length conditions in line 1498 (exterior identity); `eq:Fgg`,
lines 2000--2037 and the CZX display in lines 4671--4689 (caps). -/
theorem fusion_isReductionExteriorBufferLength_one :
    MPSTensor.IsReductionExteriorBufferLength
      (MPOTensor.mulTensor tensor tensor) (identityMPUTensor 4) fusionV fusionW 1 := by
  intro p c q hc hp hq
  rw [← fusion_isReduction.evalWord, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    evalWord_fusion_projection_insertion _ _ (List.ne_nil_of_length_pos hp) hc,
    evalWord_fusion_projection_insertion _ _ (by simp [hc]) (List.ne_nil_of_length_pos hq)]

end MPOTensor.CZX
