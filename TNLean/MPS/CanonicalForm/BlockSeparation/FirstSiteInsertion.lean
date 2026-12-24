/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Tensor.DirectSum.SectorDecomposition
import QICLean.Algebra.Polynomial.ScalarPowerSumIdentity
import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge

/-!
# Operators on the first site of a tensor in canonical form

Lemma L of arXiv:1606.00608, Appendix C.3: if two operators on the first site act in the same way
on all matrix product vectors of a tensor in canonical form, then they agree on the tensor itself.

By linearity the statement concerns one linear combination of the letters. If
`∑_z c_z tr(A^z A^{w_1} ⋯ A^{w_L}) = 0` for all words of positive length, then `∑_z c_z A^z = 0`.
Group the blocks of `A` into the classes of a basis of normal tensors `B_1, …, B_g`. For a word of
length `L` the hypothesis reads `∑_j s_j(L+1) tr((∑_z c_z B_j^z) B_j^w) = 0`, where `s_j(N)` is the
sum of the `N`-th powers of the weights of the copies of `B_j`. For large `L` the tuples
`(B_1^w, …, B_g^w)` span the product of the matrix algebras, so `s_j(L+1) ∑_z c_z B_j^z = 0`, and
for each `j` there are arbitrarily large `L` with `s_j(L+1) ≠ 0`. Every block of `A` is the image
of its representative under a gauge and a scalar, hence `∑_z c_z A^z = 0`.

## Main statements

* `MPSTensor.SectorDecomposition.sum_smul_basis_eq_zero`: the statement for the representatives.
* `MPTensor.IsCanonicalForm.sum_smul_eq_zero`: the statement for a tensor in canonical form.
* `MPTensor.IsCanonicalForm.insertedTensor_eq_of_firstSiteActionAgree`: Lemma L.

## References

* Cirac, Pérez-García, Schuch, Verstraete, arXiv:1606.00608, Appendix C.3, lines 1835--1858.
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-- The operator `Y` on the physical space of one site, contracted with the tensor `A`.

Source: arXiv:1606.00608, Appendix C.3, lines 1835--1858. -/
noncomputable def insertedTensor {β : Type*} (Y : Matrix α α ℂ) (A : MPTensor α β) :
    MPTensor α β :=
  fun i ↦ ∑ j, Y i j • A j

/-- The operators `Y` and `Z` on the first site act in the same way on every matrix product vector
of `A`: the hypothesis of Lemma L.

Source: arXiv:1606.00608, Appendix C.3, lines 1835--1858. -/
def FirstSiteActionAgree {β : Type*} [Fintype β] [DecidableEq β] (A : MPTensor α β)
    (Y Z : Matrix α α ℂ) : Prop :=
  ∀ (N : ℕ) (σ : Fin (N + 1) → α),
    ∑ i, Y (σ 0) i * mpv A (Fin.cons i (σ ∘ Fin.succ)) =
      ∑ i, Z (σ 0) i * mpv A (Fin.cons i (σ ∘ Fin.succ))

/-- Let `B_1, …, B_g` be the representatives of a sector decomposition, normal and with no two of
them related by a gauge and a scalar. A linear combination of the letters which annihilates all
matrix product vectors on at least two sites vanishes on every representative.

Source: arXiv:1606.00608, Appendix C.3, Lemma L, lines 1835--1858. -/
theorem SectorDecomposition.sum_smul_basis_eq_zero (P : SectorDecomposition α)
    (hNormal : ∀ j, Kraus.IsNormal (P.basis j)) (hdim : ∀ j, 0 < P.basisDim j)
    (hDistinct : BlocksNotGaugePhaseEquiv P.basis) {c : α → ℂ}
    (h : ∀ L, 0 < L → ∀ w : Fin L → α, ∑ z, c z * mpv P.toTensor (Fin.cons z w) = 0)
    (j : Fin P.basisCount) : ∑ z, c z • P.basis j z = 0 := by
  obtain ⟨L₀, hSpan⟩ := exists_forall_ge_wordTupleSpanTop_of_isNormal hNormal hdim hDistinct
  obtain ⟨r, hr, -, hsum⟩ := Matrix.exists_sum_pow_ne_zero_of_pos_card (P.copies j)
    (fun q ↦ P.weight j q ^ (L₀ + 2)) (P.copies_pos j) fun q ↦ pow_ne_zero _ (P.weight_ne_zero j q)
  obtain ⟨L, hL⟩ : ∃ L, L + 1 = (L₀ + 2) * r :=
    ⟨(L₀ + 2) * r - 1, Nat.sub_add_cancel (Nat.mul_pos (by omega) hr)⟩
  have hL₀ : L₀ + 2 ≤ L + 1 := hL ▸ Nat.le_mul_of_pos_right _ hr
  have hcoeff : P.coeff (L + 1) j ≠ 0 := by
    simpa only [SectorDecomposition.coeff, SectorWeightData.coeff, hL, pow_mul] using hsum
  refine (smul_eq_zero.1 (block_matrices_eq_zero_of_wordTupleSpanTop_trace P.basis
    (hSpan L (by omega)) (fun j ↦ P.coeff (L + 1) j • ∑ z, c z • P.basis j z) (fun w ↦ ?_)
    j)).resolve_left hcoeff
  rw [← h L (by omega) w]
  simp only [P.mpv_toTensor_eq_sum_coeff, Finset.mul_sum, Finset.sum_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mpv, MPTensor.coeff, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    Kraus.evalWord_cons]
  ring

/-- Lemma L on the representatives: if two operators on the first site act in the same way on all
matrix product vectors, then they agree on every representative.

Source: arXiv:1606.00608, Appendix C.3, Lemma L, lines 1835--1858. -/
theorem SectorDecomposition.insertedTensor_basis_eq_of_firstSiteActionAgree
    (P : SectorDecomposition α) (hNormal : ∀ j, Kraus.IsNormal (P.basis j))
    (hdim : ∀ j, 0 < P.basisDim j) (hDistinct : BlocksNotGaugePhaseEquiv P.basis)
    {Y Z : Matrix α α ℂ} (hAct : FirstSiteActionAgree P.toTensor Y Z) (j : Fin P.basisCount) :
    insertedTensor Y (P.basis j) = insertedTensor Z (P.basis j) := by
  funext s
  rw [← sub_eq_zero, insertedTensor, insertedTensor, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  refine P.sum_smul_basis_eq_zero hNormal hdim hDistinct (fun L _ w ↦ ?_) j
  simpa [sub_mul, Finset.sum_sub_distrib, sub_eq_zero, Function.comp_def] using
    hAct L (Fin.cons s w)

/-- A vanishing linear combination of the letters stays zero under a gauge and a scalar. -/
private theorem sum_smul_eq_zero_of_gaugePhase {D₁ D₂ : ℕ} (hdim : D₁ = D₂)
    {B : MPTensor α (Fin D₁)} {C : MPTensor α (Fin D₂)} (X : GL (Fin D₂) ℂ) (ζ : ℂ)
    (h : ∀ i, C i = ζ • ((X : Matrix _ _ ℂ) *
      (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) B) i * (↑X⁻¹ : Matrix _ _ ℂ)))
    {c : α → ℂ} (hB : ∑ z, c z • B z = 0) : ∑ z, c z • C z = 0 := by
  subst hdim
  have hC : ∑ z, c z • C z =
      ζ • ((X : Matrix _ _ ℂ) * (∑ z, c z • B z) * (↑X⁻¹ : Matrix _ _ ℂ)) := by
    simp [h, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, smul_comm ζ]
  simp [hC, hB]

/-- **Lemma L, linear form.** For a tensor `A` in canonical form, a linear combination of the
letters which annihilates all matrix product vectors on at least two sites is zero: if
`∑_z c_z tr(A^z A^w) = 0` for all words `w` of positive length, then `∑_z c_z A^z = 0`.

The linear combination cannot be replaced by an arbitrary matrix on the bond space: the traces do
not see the entries between two copies of the same normal tensor.

Source: arXiv:1606.00608, Appendix C.3, Lemma L, lines 1835--1858. -/
theorem _root_.MPTensor.IsCanonicalForm.sum_smul_eq_zero {D : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsCanonicalForm A) {c : α → ℂ}
    (h : ∀ L, 0 < L → ∀ w : Fin L → α, ∑ z, c z * mpv A (Fin.cons z w) = 0) :
    ∑ z, c z • A z = 0 := by
  let data := hA.data
  let ref := data.bntRefinement
  let P := ref.representativeSectorDecomposition
  have hAP : SameMPV₂Pos A P.toTensor := ref.sameMPV₂Pos_representativeSectorDecomposition
  have hP : ∀ j, ∑ z, c z • P.basis j z = 0 :=
    P.sum_smul_basis_eq_zero (fun j ↦ (data.blocks_normal (data.representativeIndex j)).isNormal)
      (fun _ ↦ data.dim_pos _) data.phaseClasses.blocks_not_equiv
      fun L hL w ↦ by simpa only [← hAP _ (Nat.succ_pos L)] using h L hL w
  have hBlock : ∀ k, ∑ z, c z • data.blocks k z = 0 := fun k ↦
    sum_smul_eq_zero_of_gaugePhase (ref.copyDimEq k) (ref.copyGauge k) (ref.copyPhase k)
      (ref.blocks_eq k) (hP (data.classCopy k).1)
  have hEntry : ∀ k x y, ∑ z, c z * data.blocks k z x y = 0 := fun k x y ↦ by
    simpa [Matrix.sum_apply] using congrFun₂ (hBlock k) x y
  have hSum : ∑ z, c z • toTensorFromBlocks data.weights data.blocks z = 0 := by
    ext a b
    simp only [toTensorFromBlocks, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal'_apply, Matrix.zero_apply]
    split_ifs
    · simp only [smul_eq_mul, mul_left_comm (c _), ← Finset.mul_sum, hEntry, mul_zero]
    · simp
  have hRec : ∑ z, c z • A z = data.ambient_coisometryᴴ *
      (∑ z, c z • toTensorFromBlocks data.weights data.blocks z) * data.ambient_coisometry := by
    simp [data.reconstruct, Matrix.mul_sum, Matrix.sum_mul]
  rw [hRec, hSum, Matrix.mul_zero, Matrix.zero_mul]

/-- **Lemma L.** If two operators on the first site act in the same way on all matrix product
vectors of a tensor in canonical form, then they agree on the tensor.

Source: arXiv:1606.00608, Appendix C.3, Lemma L, lines 1835--1858. -/
theorem _root_.MPTensor.IsCanonicalForm.insertedTensor_eq_of_firstSiteActionAgree {D : ℕ}
    (A : MPTensor α (Fin D)) (hA : IsCanonicalForm A) {Y Z : Matrix α α ℂ}
    (hAct : FirstSiteActionAgree A Y Z) : insertedTensor Y A = insertedTensor Z A := by
  funext s
  rw [← sub_eq_zero, insertedTensor, insertedTensor, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  refine hA.sum_smul_eq_zero fun L _ w ↦ ?_
  simpa [sub_mul, Finset.sum_sub_distrib, sub_eq_zero, Function.comp_def] using
    hAct L (Fin.cons s w)

end MPSTensor
