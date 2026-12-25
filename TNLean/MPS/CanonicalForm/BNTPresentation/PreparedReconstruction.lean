/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
import TNLean.MPS.CanonicalForm.BNTPresentation.PreparedBlocks
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Tensor.DirectSum.MatchedBlocks
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import TNLean.MPS.Tensor.DirectSum.BlockGauge

/-!
# Exact reconstruction from a basis of normal tensors

A weighted direct sum of left-canonical normal tensors is related to the assembled
tensor of its grouping into phase classes by one similarity, letter by letter
(`exists_isLeftCanonicalBNTPresentation_exact_of_normalTensor_blocks`). This strengthens the
equality of matrix product vectors of `PreparedBlocks`.

Hence every nonzero tensor in canonical form is `A^i = U† X P^i X⁻¹ U`, with `P` assembled from a
left-canonical basis of normal tensors, `X` invertible and `U` a coisometry
(`MPTensor.CanonicalFormData.exists_isLeftCanonicalBNTPresentation_exact`).
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-- Left-canonical normal tensors admit an exact reconstruction from a basis of
normal tensors: with the phase-class scalars absorbed into the copy weights, one similarity relates
the direct sum of the blocks to the assembled tensor.

Source: arXiv:1606.00608, lines 237--301, 1080--1117, and 1135--1148;
arXiv:2011.12127, lines 1831--1885. -/
theorem exists_isLeftCanonicalBNTPresentation_exact_of_normalTensor_blocks
    {r : ℕ} {dim : Fin r → ℕ} (μ : Fin r → ℂ) (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hNormal : ∀ k, IsNormalTensor (blocks k)) (hLeft : ∀ k, IsLeftCanonical (blocks k))
    (hμne : ∀ k, μ k ≠ 0) (hr : 0 < r) :
    ∃ P : SectorDecomposition α, IsLeftCanonicalBNTPresentation P ∧
      ∃ (hTotal : P.totalDim = ∑ k, dim k) (Y : GL (Fin (∑ k, dim k)) ℂ),
        ∀ i, toTensorFromBlocks μ blocks i =
          (Y : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ) *
            cast (by rw [hTotal] :
                Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
                Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ) (P.toTensor i) *
            ((Y⁻¹ : GL (Fin (∑ k, dim k)) ℂ) :
              Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ) := by
  have : ∀ k, NeZero (dim k) := fun k => ⟨(hNormal k).bondDim_ne_zero⟩
  let classes := mpvPhaseClassData blocks
  let P := collapsedBntSectorDecomp μ blocks hμne
  choose hEq G hG using fun y : (j : Fin classes.g) × Fin (classes.copies j) =>
    exists_gauge_of_eventually_mpv_eq_pow_mul (hNormal _).isNormal (hNormal _).isNormal
      ((Filter.eventually_gt_atTop 0).mono (classes.enum_phase y.1 y.2).choose_spec.2)
  choose X X' hXX' hX'X _ hX using fun y => exists_rectangular_conj_of_cast (hEq y) (G y) (hG y)
  obtain ⟨Y, Y', hYY', hY'Y, -, hY⟩ :=
    SectorDecomposition.exists_conj_toTensorFromBlocks_of_matched (P := P) classes.enumEquiv μ
      blocks X X' hXX' hX'X fun y i => by
        change μ (classes.enum y.1 y.2) • blocks (classes.enum y.1 y.2) i =
          ((classes.enum_phase y.1 y.2).choose * μ (classes.enum y.1 y.2)) • _
        rw [hX y i, smul_smul, mul_comm]
        rfl
  obtain ⟨hTotal, Z, -, hZ⟩ := exists_cast_conj_of_rectangular hYY' hY'Y fun i => by
    simpa only [one_mul] using hY (fun _ _ => 1) i
  exact ⟨P, isLeftCanonicalBNTPresentation_collapsedBntSectorDecomp μ blocks hNormal hLeft hμne hr,
    hTotal, Z, hZ⟩

variable {D : ℕ} {A : MPTensor α (Fin D)}

open MPTensor.CanonicalFormData

/-- A nonzero tensor in CPSV canonical form has at least one retained block: with no block,
the reconstruction `A^i = C† (⊕_k μ_k A_k^i) C` is the zero matrix.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--244. -/
theorem _root_.MPTensor.CanonicalFormData.r_pos_of_ne_zero
    (data : CanonicalFormData A) (hA : A ≠ 0) : 0 < data.r := by
  refine Nat.pos_of_ne_zero fun hr0 => hA ?_
  have : IsEmpty (Fin data.r) := Fin.isEmpty_iff.mpr hr0
  have : IsEmpty (Fin (∑ k : Fin data.r, data.dim k)) :=
    Fin.isEmpty_iff.mpr (Fintype.sum_empty _)
  funext i
  rw [data.reconstruct i]
  ext x y
  simp [Matrix.mul_apply]

omit [Fintype α] in
/-- A coisometric reconstruction along a similarity across an identification of bond
dimensions. -/
private lemma exists_coisometry_of_conj_cast {n m : ℕ} (h : n = m)
    (e : Matrix (Fin n) (Fin n) ℂ = Matrix (Fin m) (Fin m) ℂ)
    {T : MPTensor α (Fin n)} {S S' : MPTensor α (Fin m)} {Y : GL (Fin m) ℂ}
    (hS' : ∀ i, S' i = (Y : Matrix (Fin m) (Fin m) ℂ) * cast e (T i) *
      ((Y⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ))
    (hS : GaugeEquiv S S') {C : Matrix (Fin m) (Fin D) ℂ} (hC : C * Cᴴ = 1)
    (hA : ∀ i, A i = Cᴴ * S i * C) :
    ∃ U : Matrix (Fin n) (Fin D) ℂ, U * Uᴴ = 1 ∧ ∃ X : GL (Fin n) ℂ, ∀ i,
      A i = Uᴴ * ((X : Matrix (Fin n) (Fin n) ℂ) * T i *
        ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) * U := by
  subst h
  simp only [cast_eq] at hS'
  obtain ⟨X, hX⟩ := GaugeEquiv.trans ⟨Y, hS'⟩ hS.symm
  exact ⟨C, hC, X, fun i => by rw [hA, hX]⟩

/-- **Exact reconstruction of a canonical form.** A nonzero tensor in CPSV canonical form is
$$
A^i=U^\dagger X P^i X^{-1}U,
$$
letter by letter, where `P` is assembled from a left-canonical basis of normal tensors, `X` is
invertible and `U U^\dagger = 1`. The bond dimension of `P` is the sum of the block dimensions;
unused ambient coordinates do not contribute.

Source: arXiv:1606.00608, lines 214--301 and 1080--1148; arXiv:2011.12127,
lines 1831--1885. -/
theorem _root_.MPTensor.CanonicalFormData.exists_isLeftCanonicalBNTPresentation_exact
    (data : CanonicalFormData A) (hA : A ≠ 0) :
    ∃ P : SectorDecomposition α, IsLeftCanonicalBNTPresentation P ∧
      P.totalDim = ∑ k, data.dim k ∧
      ∃ U : Matrix (Fin P.totalDim) (Fin D) ℂ, U * Uᴴ = 1 ∧
        ∃ X : GL (Fin P.totalDim) ℂ,
          ∀ i, A i = Uᴴ *
            ((X : Matrix _ _ ℂ) * P.toTensor i *
              (↑(X⁻¹) : Matrix _ _ ℂ)) * U := by
  have : ∀ k, NeZero (data.dim k) := fun k => ⟨(data.dim_pos k).ne'⟩
  choose σ _ _ hTP hGauge _ _ using fun k => (data.blocks_normal k).exists_tpGauge
  obtain ⟨P, hBNT, hTotal, Y, hY⟩ :=
    exists_isLeftCanonicalBNTPresentation_exact_of_normalTensor_blocks data.weights
      (fun k => Kraus.tpGauge (data.blocks k) (σ k))
      (fun k => IsNormalTensor.of_gaugeEquiv (data.blocks_normal k) (hGauge k).symm) hTP
      data.weights_ne_zero (data.r_pos_of_ne_zero hA)
  exact ⟨P, hBNT, hTotal, exists_coisometry_of_conj_cast hTotal _ hY
    (gaugeEquiv_toTensorFromBlocks_of_blockGauge _ _ _ hGauge) data.coisometric data.reconstruct⟩

/-- A nonzero CPSV canonical form generates the vectors of a left-canonical basis of normal
tensors whose total bond dimension is the sum of the block dimensions.

Source: arXiv:2011.12127, lines 1831--1885; arXiv:1606.00608, lines 237--301 and
1135--1146. -/
theorem _root_.MPTensor.CanonicalFormData.exists_isLeftCanonicalBNTPresentation
    (data : CanonicalFormData A) (hA : A ≠ 0) :
    ∃ P : SectorDecomposition α, IsLeftCanonicalBNTPresentation P ∧
      SameMPV₂Pos A P.toTensor ∧ P.totalDim = ∑ k, data.dim k := by
  obtain ⟨P, hBNT, hTotal, U, hU, X, hX⟩ :=
    data.exists_isLeftCanonicalBNTPresentation_exact hA
  exact ⟨P, hBNT, fun N hN σ =>
    (sameMPV₂Pos_of_coisometry_reconstruction A _ U hU hX N hN σ).trans
      (GaugeEquiv.sameMPV ⟨X, fun _ => rfl⟩ N σ).symm, hTotal⟩

end MPSTensor
