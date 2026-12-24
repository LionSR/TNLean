/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import QICLean.Kraus.Injectivity
public import QICLean.Algebra.Matrix.MatrixSingleSpan
public import TNLean.MPS.FundamentalTheorem.Compression.ProjectorWeightedSum

/-!
# The adapted inner-bond basis shared by stacked pair products

**Source.** None: this is auxiliary material of this development for two worked examples of the
multi-block asymmetric compression theorem, and no paper states it.

**Formalized here.** Two length-dependent renormalization fixed points of this development are
stacked products of two matrix product operator tensors whose bond space is a tensor square
`ℂ² ⊗ ℂ²`. The stacked bond space `ℂ² ⊗ [ℂ² ⊗ ℂ²] ⊗ ℂ²` then carries a four-dimensional inner
bond, the two half-bonds joined by the letter sum, and the two examples share one adapted basis
of that inner bond: the two Bell vectors `(1, 0, 0, ±1)` followed by the two coordinate vectors
orthogonal to them.

This file records that shared geometry once: the reordering of the stacked bond coordinates
into inner and outer factors, the adapted basis and its inverse, the two rank-one idempotents it
produces, and the arithmetic that turns an identity between integer matrices into the
projector-weighted decomposition required by
`MPSTensor.MultiBlockCompression.ofProjectorSum`.

## Main definitions

* `P6Compression.pairReorder`: the reordering of the stacked bond space into the inner bond
  times the outer block space.
* `P6Compression.pairU`, `P6Compression.pairUinv`: the adapted basis of the inner bond.
* `P6Compression.pairProjInt`: the two rank-one idempotents, over the integers.
* `P6Compression.pairBlockInt`: a weighted block placed in the stacked bond coordinates.

## Main results

* `P6Compression.stackedPair_letter_identity`: an integer letter identity, together with the
  matching scalar identity, gives the projector-weighted decomposition of the stacked tensor.
* `P6Compression.isNormal_of_single_eq_smul`: a tensor whose letters realise every matrix unit
  up to a nonzero factor is normal at blocking length one.

## Provenance

The two examples are examples 1 (lines 94–203) and 4 (lines 463–532) of
`Notes/OpenProblemsTN/checks/p6_examples_compression_data.md`, and the shared adapted basis is
its §1.3, lines 146–176; these are verification records, not a source.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace P6Compression

open MPSTensor

/-! ### The reordering of the stacked bond space -/

/-- The reordering of the stacked bond space. A stacked bond coordinate is a quadruple
`(L₁, R₁, L₂, R₂)` of bits, encoded as `8 L₁ + 4 R₁ + 2 L₂ + R₂`; the inner bond is
`(R₁, L₂)`, encoded as `2 R₁ + L₂`, and the outer block space is `(L₁, R₂)`, encoded as
`2 L₁ + R₂` (`p6_examples_compression_data.md`, §1.2). -/
def pairReorder : Fin 4 × Fin 4 ≃ Fin 16 where
  toFun x := ![![0, 1, 8, 9], ![2, 3, 10, 11], ![4, 5, 12, 13], ![6, 7, 14, 15]] x.1 x.2
  invFun m :=
    (![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3] m,
      ![0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3] m)
  left_inv := by decide
  right_inv := by decide

/-! ### The adapted basis of the inner bond -/

/-- The adapted basis of the inner bond, in the ordered basis `|00⟩, |01⟩, |10⟩, |11⟩`: the two
Bell vectors followed by the two coordinate vectors orthogonal to them
(`p6_examples_compression_data.md`, §1.3). -/
def pairUInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 1; 1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, 0]

/-- Twice the inverse of the adapted basis of the inner bond; the factor two is what clears the
denominators of the Bell projectors. -/
def pairUinvInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2; 1, -1, 0, 0]

/-- The adapted basis of the inner bond. -/
def pairU : Matrix (Fin 4) (Fin 4) ℂ := complexOfInt pairUInt

/-- The inverse of the adapted basis of the inner bond. -/
noncomputable def pairUinv : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℂ)⁻¹ • complexOfInt pairUinvInt

private theorem pairUInt_mul_pairUinvInt :
    pairUInt * pairUinvInt = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide

private theorem pairUinvInt_mul_pairUInt :
    pairUinvInt * pairUInt = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide

theorem pairU_mul_pairUinv : pairU * pairUinv = 1 := by
  rw [pairU, pairUinv, Matrix.mul_smul, ← complexOfInt_mul, pairUInt_mul_pairUinvInt,
    complexOfInt_zsmul, complexOfInt_one, smul_smul]
  norm_num

theorem pairUinv_mul_pairU : pairUinv * pairU = 1 := by
  rw [pairU, pairUinv, Matrix.smul_mul, ← complexOfInt_mul, pairUinvInt_mul_pairUInt,
    complexOfInt_zsmul, complexOfInt_one, smul_smul]
  norm_num

/-! ### The two weighted slots -/

/-- The two weighted slots of a stacked pair fixed point. -/
abbrev pairSlots : Finset (Fin 2) := Finset.univ

/-- The inner-bond basis vector carrying each weighted slot: the two Bell vectors. -/
def pairJ : Fin 2 → Fin 4 := ![0, 1]

/-- The labelling of the adapted basis of the inner bond by the two weighted slots and the two
remaining basis vectors. -/
def pairRho : {s // s ∈ pairSlots} ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim (fun s => pairJ s.val) ![2, 3]
  invFun
    | 0 => Sum.inl ⟨0, Finset.mem_univ 0⟩
    | 1 => Sum.inl ⟨1, Finset.mem_univ 1⟩
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
  left_inv := by decide
  right_inv := by decide

theorem pairRho_inl (s : {s // s ∈ pairSlots}) : pairRho (Sum.inl s) = pairJ s.val := rfl

/-- The two rank-one idempotents of the inner bond, over the integers: twice the Bell
projectors. -/
def pairProjInt (s : Fin 2) : Matrix (Fin 4) (Fin 4) ℤ :=
  basisProj pairUInt pairUinvInt (pairJ s)

theorem basisProj_pairJ (s : Fin 2) :
    basisProj pairU pairUinv (pairJ s) = (2 : ℂ)⁻¹ • complexOfInt (pairProjInt s) := by
  rw [pairU, pairUinv, basisProj_smul, pairProjInt, complexOfInt_basisProj]

/-! ### From an integer letter identity to a projector-weighted decomposition -/

variable {α : Type*}

/-- A weighted block of a stacked pair fixed point, placed in the stacked bond coordinates, over
the integers. -/
def pairBlockInt (CInt : Fin 2 → α → Matrix (Fin 4) (Fin 4) ℤ) (s : Fin 2) (a : α) :
    Matrix (Fin 16) (Fin 16) ℤ :=
  (pairProjInt s ⊗ₖ CInt s a).submatrix pairReorder.symm pairReorder.symm

/-- **The projector-weighted decomposition of a stacked pair fixed point.** If the stacked
tensor and the two target blocks are rescaled integer tensors, if the weights satisfy the scalar
identity `n μ_s / (2 c_C) = k_s c_B`, and if the rescaled letters satisfy the integer identity
`n B^a = ∑_s k_s (Π_s ⊗ C_s^a)`, then the stacked tensor is the projector-weighted sum required
by `MPSTensor.MultiBlockCompression.ofProjectorSum`. -/
theorem stackedPair_letter_identity {B : MPTensor α (Fin 16)} {C : Fin 2 → MPTensor α (Fin 4)}
    {μ : Fin 2 → ℂ} {cB cC : ℂ} {BInt : α → Matrix (Fin 16) (Fin 16) ℤ}
    {CInt : Fin 2 → α → Matrix (Fin 4) (Fin 4) ℤ} {n : ℤ} {k : Fin 2 → ℤ}
    (hn : (n : ℂ) ≠ 0) (hB : ∀ a, B a = cB • complexOfInt (BInt a))
    (hC : ∀ s a, C s a = cC • complexOfInt (CInt s a))
    (hscal : ∀ s, (n : ℂ) * (μ s * ((2 : ℂ)⁻¹ * cC)) = (k s : ℂ) * cB)
    (hint : ∀ a, n • BInt a = ∑ s, k s • pairBlockInt CInt s a) (a : α) :
    B a = (∑ s ∈ pairSlots, μ s •
      (basisProj pairU pairUinv (pairJ s) ⊗ₖ C s a)).submatrix
        pairReorder.symm pairReorder.symm := by
  have hrhs : (∑ s ∈ pairSlots, μ s •
        (basisProj pairU pairUinv (pairJ s) ⊗ₖ C s a)).submatrix
          pairReorder.symm pairReorder.symm =
      ∑ s : Fin 2, (μ s * ((2 : ℂ)⁻¹ * cC)) • complexOfInt (pairBlockInt CInt s a) := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, basisProj_pairJ, hC, complexOfInt_apply, pairBlockInt]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  have hi : (n : ℂ) • complexOfInt (BInt a) =
      ∑ s : Fin 2, (k s : ℂ) • complexOfInt (pairBlockInt CInt s a) := by
    rw [← complexOfInt_zsmul, hint a, complexOfInt_sum]
    exact Finset.sum_congr rfl fun s _ => complexOfInt_zsmul _ _
  rw [hrhs, hB a]
  refine smul_right_injective (Matrix (Fin 16) (Fin 16) ℂ) hn ?_
  calc (n : ℂ) • (cB • complexOfInt (BInt a))
      = cB • ((n : ℂ) • complexOfInt (BInt a)) := smul_comm _ _ _
    _ = cB • ∑ s : Fin 2, (k s : ℂ) • complexOfInt (pairBlockInt CInt s a) := by rw [hi]
    _ = ∑ s : Fin 2, (cB * (k s : ℂ)) • complexOfInt (pairBlockInt CInt s a) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ => smul_smul _ _ _
    _ = (n : ℂ) • ∑ s : Fin 2,
          (μ s * ((2 : ℂ)⁻¹ * cC)) • complexOfInt (pairBlockInt CInt s a) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [smul_smul, hscal s, mul_comm]

/-! ### Letter identities of products of tensor pairs -/

/-- The Kronecker product of two one-bond matrices, in the coordinates `Fin 4` of a pair. -/
def pairKron (P Q : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  (P ⊗ₖ Q).submatrix (finProdFinEquiv (m := 2) (n := 2)).symm
    (finProdFinEquiv (m := 2) (n := 2)).symm

private theorem pairReorder_symm_pair (L₁ R₁ L₂ R₂ : Fin 2) :
    pairReorder.symm (finProdFinEquiv (m := 4) (n := 4)
        (finProdFinEquiv (m := 2) (n := 2) (L₁, R₁),
          finProdFinEquiv (m := 2) (n := 2) (L₂, R₂))) =
      (finProdFinEquiv (m := 2) (n := 2) (R₁, L₂), finProdFinEquiv (m := 2) (n := 2) (L₁, R₂)) := by
  revert L₁ R₁ L₂ R₂
  decide

/-- **The integer letter identity from its inner bond.** If the letters of the two stacked
tensors are products `P ⊗ U_j` and `V_j ⊗ Q`, the outer factors `P` and `Q` pass through the
stacked product, and its letter identity reduces to the identity
`2 ∑_j U_j ⊗ V_j = ∑_s k_s t_s Π_s` between four-by-four matrices on the inner bond. -/
theorem stackedPair_int_identity {ι : Type*} [Fintype ι] (P Q : Matrix (Fin 2) (Fin 2) ℤ)
    (U V : ι → Matrix (Fin 2) (Fin 2) ℤ) (k t : Fin 2 → ℤ)
    (h : (2 : ℤ) • ∑ j, pairKron (U j) (V j) = ∑ s, (k s * t s) • pairProjInt s) :
    (2 : ℤ) • (∑ j, pairKron P (U j) ⊗ₖ pairKron (V j) Q).submatrix
        (finProdFinEquiv (m := 4) (n := 4)).symm (finProdFinEquiv (m := 4) (n := 4)).symm =
      ∑ s, k s • (pairProjInt s ⊗ₖ (t s • pairKron P Q)).submatrix
        pairReorder.symm pairReorder.symm := by
  ext x y
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 4)).surjective x
  obtain ⟨⟨L₁, R₁⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective x₁
  obtain ⟨⟨L₂, R₂⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective x₂
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 4)).surjective y
  obtain ⟨⟨L₁', R₁'⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective y₁
  obtain ⟨⟨L₂', R₂'⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective y₂
  have hin := congrFun (congrFun h (finProdFinEquiv (m := 2) (n := 2) (R₁, L₂)))
    (finProdFinEquiv (m := 2) (n := 2) (R₁', L₂'))
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, pairKron,
    Matrix.kroneckerMap_apply, Equiv.symm_apply_apply, pairReorder_symm_pair, smul_eq_mul]
    at hin ⊢
  calc 2 * ∑ j, P L₁ L₁' * U j R₁ R₁' * (V j L₂ L₂' * Q R₂ R₂')
      = P L₁ L₁' * Q R₂ R₂' * (2 * ∑ j, U j R₁ R₁' * V j L₂ L₂') := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [hin, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring

/-! ### Normality at blocking length one -/

/-- **Normality from a table of scaled matrix units.** A tensor whose letters are rescaled
integer matrices and which realises every matrix unit as a nonzero integer multiple of one of
its letters spans the full matrix algebra, hence is normal at blocking length one. -/
theorem isNormal_of_single_eq_smul {α : Type*} {D : ℕ} {A : α → Matrix (Fin D) (Fin D) ℂ}
    (AInt : α → Matrix (Fin D) (Fin D) ℤ) {c : ℂ} (hc : c ≠ 0)
    (hA : ∀ a, A a = c • complexOfInt (AInt a)) (ℓ : Fin D → Fin D → α)
    (w : Fin D → Fin D → ℤ) (hw : ∀ x y, w x y ≠ 0)
    (h : ∀ x y, AInt (ℓ x y) = w x y • Matrix.single x y 1) :
    Kraus.IsNormal A :=
  isNormal_of_complexOfRing_letter_eq_smul_single (Int.castRingHom ℂ) AInt hc hA ℓ w
    (fun x y => Int.cast_ne_zero.mpr (hw x y)) h

end P6Compression
