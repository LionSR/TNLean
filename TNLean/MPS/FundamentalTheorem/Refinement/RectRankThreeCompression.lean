/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankTwoCompression
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.FiniteLength
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.LinearCombination

/-!
# Rectangular rank-at-most-three compression

Establishes rectangular compression for kernel-free complex matrix subspaces of rank at most `3`
and its square specialization (`d ≥ 5`), advancing de las Cuevas--Cirac--Schuch--Pérez-García,
arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.submatrix_four_det_eq_zero_of_rank_le_three_rect`: every `4 × 4` minor of a rectangular
   matrix of rank at most `3` vanishes.
2. `Matrix.finrank_range_le_one_of_two_minor`: a rectangular complex matrix whose `2 × 2` minors
   all vanish has rank at most `1`.
3. `Matrix.compressed_transpose_rect`: rectangular transpose duality sending an `(a, b)`-compressed
   subspace of `M_{m × n}(ℂ)` to an `(m - b, n - a)`-compressed subspace of `M_{n × m}(ℂ)`.
4. `Matrix.rank_le_three_compressed_rect`: for `m ≥ 5` and `n ≥ 5`, every kernel-free subspace
   `S ≤ M_{m × n}(ℂ)` whose elements all have rank at most `3` is either `(n - 2, 1)`-compressed
   or `(n - 1, 2)`-compressed.
5. `Matrix.allSingular_rank_le_three_compressed_codim_two_or_transpose`: for `d ≥ 5`, every
   kernel-free subspace `S ≤ M_d(ℂ)` whose elements all have rank at most `3` is either
   `(d - 2, 1)`-compressed or its transpose is `(d - 2, 1)`-compressed.

Also exposes the general-`(m, n)` `3 + (d - 3)` block-diagonal conjugation, `Fin 3` unit
normalizations, and invertible left-right equivalence helpers shared with
`RectRankThreeFourByGeFive`.

**Scope restriction (`m, n ≥ 5` rank-`≤ 3` compression):** Applies to
`rank_le_three_compressed_rect` and `allSingular_rank_le_three_compressed_codim_two_or_transpose`
(minors and transpose duality hold for all `m, n`); see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem mem_sup_left mem_sup_right)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace Matrix

/-! ## Section 1: `4 × 4` minors, and transpose compression duality -/

/-- Rectangular `(a, b)`-compression of a subspace `S ≤ M_{m × n}(ℂ)`: there exist subspaces
`V ≤ ℂⁿ` of dimension `a` and `W ≤ ℂᵐ` of dimension `b` such that `M *ᵥ v ∈ W` for all
`M ∈ S` and `v ∈ V`. Source context: arXiv:1708.00029, Theorem 4.1. -/
abbrev IsRectCompressed {m n : ℕ} (S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) (a b : ℕ) : Prop :=
  ∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin m → ℂ)),
    finrank ℂ V = a ∧ finrank ℂ W = b ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W

/-- The `m × n` rectangular matrix `diag(1, 1, 1, 0, …)` with ones on the first three diagonal
entries and zeros elsewhere. Source context: arXiv:1708.00029, Theorem 4.1. -/
abbrev diag3Mat (m n : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0

/-- Left-right matrix multiplication linear map `M ↦ P * M * Q` on `M_{m × n}(ℂ)`.
Source context: arXiv:1708.00029, Theorem 4.1. -/
abbrev lrMap {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ :=
  ⟨⟨fun M => P * M * Q, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩

/-- Every `4 × 4` minor of a rank-`≤ 3` rectangular complex matrix vanishes.
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem submatrix_four_det_eq_zero_of_rank_le_three_rect {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℂ} (hRank : finrank ℂ (range M.mulVecLin) ≤ 3)
    (r : Fin 4 → Fin m) (c : Fin 4 → Fin n) : (M.submatrix r c).det = 0 := by
  by_contra hne
  have hli := Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have hliR : LinearIndependent ℂ (fun k : Fin 4 =>
      (⟨M *ᵥ Pi.single (c k) 1, ⟨Pi.single (c k) 1, rfl⟩⟩ : range M.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    refine Fintype.linearIndependent_iff.mp hli a (funext fun i => ?_)
    have hri := congrFun (congrArg Subtype.val ha) (r i)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_single_one, ZeroMemClass.coe_zero, Pi.zero_apply] at hri
    simpa [Finset.sum_apply, Matrix.submatrix_apply] using hri
  have h4 := hliR.fintype_card_le_finrank; simp only [Fintype.card_fin] at h4; omega

private def dotAnn {k : ℕ} (U : Submodule ℂ (Fin k → ℂ)) : Submodule ℂ (Fin k → ℂ) :=
  ⟨⟨⟨{x | ∀ y ∈ U, y ⬝ᵥ x = 0}, fun a b y hy => by rw [dotProduct_add, a y hy, b y hy, add_zero]⟩,
    fun _ _ => dotProduct_zero _⟩, fun _ _ hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero]⟩

/-- Rectangular transpose duality for compression: if `S ≤ M_{m × n}(ℂ)` is `(a, b)`-compressed,
then its transpose `Sᵀ ≤ M_{n × m}(ℂ)` is `(m - b, n - a)`-compressed. Source context:
arXiv:1708.00029, Theorem 4.1. -/
theorem compressed_transpose_rect {m n a b : ℕ} {S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    {V : Submodule ℂ (Fin n → ℂ)} {W : Submodule ℂ (Fin m → ℂ)}
    (hV : finrank ℂ V = a) (hW : finrank ℂ W = b) (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) :
    ∃ (V' : Submodule ℂ (Fin m → ℂ)) (W' : Submodule ℂ (Fin n → ℂ)),
      finrank ℂ V' = m - b ∧ finrank ℂ W' = n - a ∧ ∀ M ∈ S, ∀ y ∈ V', Mᵀ *ᵥ y ∈ W' := by
  have hV' : finrank ℂ (dotAnn W) + finrank ℂ W = m := finrank_dotProduct_annihilator_add W
  have hW' : finrank ℂ (dotAnn V) + finrank ℂ V = n := finrank_dotProduct_annihilator_add V
  refine ⟨dotAnn W, dotAnn V, by omega, by omega, fun M hM y hy v hv => ?_⟩
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  exact hy (M *ᵥ v) (hComp M hM v hv)

private def split3Equiv {d : ℕ} (hd : 3 ≤ d) : Fin 3 ⊕ Fin (d - 3) ≃ Fin d :=
  finSumFinEquiv.trans (finCongr (by omega))

private lemma split3Equiv_inl {d : ℕ} (hd : 3 ≤ d) (r : Fin 3) :
    split3Equiv hd (Sum.inl r) = ⟨r.val, by omega⟩ := rfl

private lemma split3Equiv_inr {d : ℕ} (hd : 3 ≤ d) (k : Fin (d - 3)) :
    split3Equiv hd (Sum.inr k) = ⟨3 + k.val, by omega⟩ := rfl

private theorem sum_ge_three_eq_sum_sub {d : ℕ} (hd : 3 ≤ d) (f : Fin d → ℂ)
    (h0 : ∀ i : Fin d, (i : ℕ) < 3 → f i = 0) :
    ∑ i : Fin d, f i = ∑ k : Fin (d - 3), f ⟨3 + k.val, by omega⟩ := by
  rw [← (split3Equiv hd).sum_comp, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun r _ => h0 _ r.isLt, zero_add]; rfl

/-! ## Section 2: `3 + (d - 3)` block-diagonal conjugation and basis normalizations -/

/-- The `3 + (d - 3)` block-diagonal embedding `diag(T, I_{d - 3}) ∈ M_d(ℂ)` for `3 ≤ d`.
Source context: arXiv:1708.00029, Theorem 4.1. -/
def blockDiag3Id {d : ℕ} (hd : 3 ≤ d) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (Matrix.fromBlocks T 0 0 (1 : Matrix (Fin (d - 3)) (Fin (d - 3)) ℂ)).submatrix
    (finSumFinEquiv.trans (finCongr (by omega))).symm
    (finSumFinEquiv.trans (finCongr (by omega))).symm

/-- `blockDiag3Id` preserves inverse pairs: if `A * B = 1`, then
`blockDiag3Id hd A * blockDiag3Id hd B = 1`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem blockDiag3Id_mul_inv {d : ℕ} (hd : 3 ≤ d) {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hAB : A * B = 1) : blockDiag3Id hd A * blockDiag3Id hd B = 1 := by
  rw [blockDiag3Id, blockDiag3Id,
    show finSumFinEquiv.trans (finCongr (by omega)) = split3Equiv hd from rfl]
  simp [Matrix.fromBlocks_multiply, hAB, Matrix.fromBlocks_one]

/-- Block-diagonal `3 + (d - 3)` conjugation preserves `diag3Mat m n`. Source context:
arXiv:1708.00029, Theorem 4.1. -/
theorem blockDiag3Id_conj_diag3 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {T Tinv : Matrix (Fin 3) (Fin 3) ℂ} (hTiT : Tinv * T = 1) :
    blockDiag3Id hm Tinv * diag3Mat m n * blockDiag3Id hn T = diag3Mat m n := by
  have hE : diag3Mat m n =
      (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ) (0 : Matrix (Fin 3) (Fin (n - 3)) ℂ)
        (0 : Matrix (Fin (m - 3)) (Fin 3) ℂ) 0).submatrix
        (split3Equiv hm).symm (split3Equiv hn).symm := by
    refine Matrix.submatrix_injective (split3Equiv hm).surjective (split3Equiv hn).surjective ?_
    ext i j; simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [diag3Mat, split3Equiv_inl, split3Equiv_inr, Matrix.one_apply, Fin.ext_iff]
    omega
  rw [hE, blockDiag3Id, blockDiag3Id,
    show finSumFinEquiv.trans (finCongr (by omega)) = split3Equiv hm from rfl,
    show finSumFinEquiv.trans (finCongr (by omega)) = split3Equiv hn from rfl,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_multiply, hTiT]

private lemma blockDiag3Id_conj_blocks {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (T1 T2 : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    let B' := B.submatrix (split3Equiv hm) (split3Equiv hn)
    blockDiag3Id hm T1 * B * blockDiag3Id hn T2 =
      (Matrix.fromBlocks (T1 * B'.toBlocks₁₁ * T2) (T1 * B'.toBlocks₁₂)
        (B'.toBlocks₂₁ * T2) B'.toBlocks₂₂).submatrix
        (split3Equiv hm).symm (split3Equiv hn).symm := by
  intro B'
  conv_lhs => rw [show B = B'.submatrix (split3Equiv hm).symm (split3Equiv hn).symm by simp [B']]
  rw [blockDiag3Id, blockDiag3Id, show finSumFinEquiv.trans (finCongr (by omega)) = split3Equiv hm
    from rfl, show finSumFinEquiv.trans (finCongr (by omega)) = split3Equiv hn from rfl,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.fromBlocks_toBlocks B', Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- Action of `blockDiag3Id` conjugation on the upper-right block (`i < 3`, `3 ≤ j`).
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem blockDiag3Id_conj_lt_ge {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (T1 T2 : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
    {i : Fin m} {j : Fin n} (hi : (i : ℕ) < 3) (hj : 3 ≤ (j : ℕ)) :
    (blockDiag3Id hm T1 * B * blockDiag3Id hn T2) i j =
      (T1 *ᵥ fun r : Fin 3 => B ⟨r.val, by omega⟩ j) ⟨i.val, hi⟩ := by
  rw [blockDiag3Id_conj_blocks hm hn]
  simp only [Matrix.submatrix_apply,
    show (split3Equiv hm).symm i = Sum.inl ⟨i.val, hi⟩ from
      (split3Equiv hm).symm_apply_eq.mpr (Fin.ext rfl),
    show (split3Equiv hn).symm j = Sum.inr ⟨j.val - 3, by omega⟩ from
      (split3Equiv hn).symm_apply_eq.mpr (Fin.ext (by simp [split3Equiv_inr]; omega)),
    Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₂,
    Matrix.of_apply, split3Equiv_inl, split3Equiv_inr,
    show (⟨3 + (j.val - 3), by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)]

/-- Action of `blockDiag3Id` conjugation on the lower-left block (`3 ≤ i`, `j < 3`).
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem blockDiag3Id_conj_ge_lt {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (T1 T2 : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
    {i : Fin m} {j : Fin n} (hi : 3 ≤ (i : ℕ)) (hj : (j : ℕ) < 3) :
    (blockDiag3Id hm T1 * B * blockDiag3Id hn T2) i j =
      (T2ᵀ *ᵥ fun c : Fin 3 => B i ⟨c.val, by omega⟩) ⟨j.val, hj⟩ := by
  rw [blockDiag3Id_conj_blocks hm hn]
  simp only [Matrix.submatrix_apply,
    show (split3Equiv hm).symm i = Sum.inr ⟨i.val - 3, by omega⟩ from
      (split3Equiv hm).symm_apply_eq.mpr (Fin.ext (by simp [split3Equiv_inr]; omega)),
    show (split3Equiv hn).symm j = Sum.inl ⟨j.val, hj⟩ from
      (split3Equiv hn).symm_apply_eq.mpr (Fin.ext rfl),
    Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.toBlocks₂₁, Matrix.of_apply, split3Equiv_inl, split3Equiv_inr,
    show (⟨3 + (i.val - 3), by omega⟩ : Fin m) = i from Fin.ext (by dsimp; omega), mul_comm]

private lemma lower_col_zero_mul_inv {x y z : ℂ} (hx : x ≠ 0) :
    (!![x, 0, 0; y, 1, 0; z, 0, 1] * !![x⁻¹, 0, 0; -y * x⁻¹, 1, 0; -z * x⁻¹, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  rw [Matrix.mul_fin_three, Matrix.one_fin_three]
  simp [hx]

private lemma swap_col_zero_mul_inv {y z : ℂ} (hy : y ≠ 0) :
    (!![0, 1, 0; y, 0, 0; z, 0, 1] * !![0, y⁻¹, 0; 1, 0, 0; 0, -z * y⁻¹, 1] :
      Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  rw [Matrix.mul_fin_three, Matrix.one_fin_three]
  simp [hy]

private lemma antidiag_mul_inv {z : ℂ} (hz : z ≠ 0) :
    (!![0, 0, 1; 0, 1, 0; z, 0, 0] * !![0, 0, z⁻¹; 0, 1, 0; 1, 0, 0] :
      Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  rw [Matrix.mul_fin_three, Matrix.one_fin_three]
  simp [hz]

private lemma lower_col_one_mul_inv {x y : ℂ} (hx : x ≠ 0) :
    (!![1, 0, 0; 0, x, 0; 0, y, 1] * !![1, 0, 0; 0, x⁻¹, 0; 0, -y * x⁻¹, 1] :
      Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  rw [Matrix.mul_fin_three, Matrix.one_fin_three]
  simp [hx]

private lemma swap_col_one_mul_inv {y : ℂ} (hy : y ≠ 0) :
    (!![1, 0, 0; 0, 0, 1; 0, y, 0] * !![1, 0, 0; 0, 0, y⁻¹; 0, 1, 0] :
      Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  rw [Matrix.mul_fin_three, Matrix.one_fin_three]
  simp [hy]

/-- Every nonzero vector `a : Fin 3 → ℂ` can be sent to `e₀` by an invertible `3 × 3` matrix.
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem exists_unit_fin_three_map_zero {a : Fin 3 → ℂ} (ha : a ≠ 0) :
    ∃ T Tinv : Matrix (Fin 3) (Fin 3) ℂ,
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ Tinv *ᵥ a = Pi.single 0 1 := by
  have mk (T Tinv : Matrix (Fin 3) (Fin 3) ℂ) (h1 : T * Tinv = 1) (h3 : T *ᵥ Pi.single 0 1 = a) :
      ∃ T Tinv : Matrix (Fin 3) (Fin 3) ℂ,
        T * Tinv = 1 ∧ Tinv * T = 1 ∧ Tinv *ᵥ a = Pi.single 0 1 :=
    have h2 := mul_eq_one_comm.mp h1
    ⟨T, Tinv, h1, h2, by rw [← h3, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩
  by_cases h0 : a 0 ≠ 0
  · exact mk _ _ (lower_col_zero_mul_inv (y := a 1) (z := a 2) h0)
      ((Matrix.mulVec_single_one _ _).trans (funext fun | 0 => rfl | 1 => rfl | 2 => rfl))
  · push Not at h0; by_cases h1 : a 1 ≠ 0
    · exact mk _ _ (swap_col_zero_mul_inv (z := a 2) h1)
        ((Matrix.mulVec_single_one _ _).trans (funext fun | 0 => h0.symm | 1 => rfl | 2 => rfl))
    · push Not at h1
      have h2 : a 2 ≠ 0 := fun h2 => ha (funext fun | 0 => h0 | 1 => h1 | 2 => h2)
      exact mk _ _ (antidiag_mul_inv h2)
        ((Matrix.mulVec_single_one _ _).trans
          (funext fun | 0 => h0.symm | 1 => h1.symm | 2 => rfl))

/-- For any nonzero `u : Fin 2 → ℂ`, there is a block-diagonal `1 ⊕ GL₂(ℂ)` matrix `T` fixing
`e₀` (in both row `0` and column `0`) whose second column is `![0, u 0, u 1]`, so
`Tinv *ᵥ ![0, u 0, u 1] = e₁`. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem exists_unit_fin_three_fix_zero_col1 {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    ∃ T Tinv : Matrix (Fin 3) (Fin 3) ℂ,
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ T 0 1 = 0 ∧ T 0 2 = 0 ∧ Tinv 0 0 = 1 ∧
      (∀ i : Fin 3, T i 0 = if i = 0 then 1 else 0) ∧
      (∀ i : Fin 3, Tinv i 0 = if i = 0 then 1 else 0) ∧
      T 1 1 = u 0 ∧ T 2 1 = u 1 ∧ Tinv *ᵥ ![0, u 0, u 1] = Pi.single 1 1 := by
  have hvec (T Tinv : Matrix (Fin 3) (Fin 3) ℂ) (hTiT : Tinv * T = 1)
      (h01 : T 0 1 = 0) (h11 : T 1 1 = u 0) (h21 : T 2 1 = u 1) :
      Tinv *ᵥ ![0, u 0, u 1] = Pi.single 1 1 := by
    have hcol : T *ᵥ Pi.single 1 1 = ![0, u 0, u 1] :=
      (Matrix.mulVec_single_one _ _).trans (funext fun | 0 => h01 | 1 => h11 | 2 => h21)
    rw [← hcol, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
  by_cases h0 : u 0 ≠ 0
  · have h1 := lower_col_one_mul_inv (y := u 1) h0
    have h2 := mul_eq_one_comm.mp h1
    exact ⟨_, _, h1, h2, rfl, rfl, rfl, fun | 0 => rfl | 1 => rfl | 2 => rfl,
      fun | 0 => rfl | 1 => rfl | 2 => rfl, rfl, rfl, hvec _ _ h2 rfl rfl rfl⟩
  · push Not at h0
    have h1u : u 1 ≠ 0 := fun h1 => hu (funext fun | 0 => h0 | 1 => h1)
    have h1 := swap_col_one_mul_inv h1u
    have h2 := mul_eq_one_comm.mp h1
    exact ⟨_, _, h1, h2, rfl, rfl, rfl, fun | 0 => rfl | 1 => rfl | 2 => rfl,
      fun | 0 => rfl | 1 => rfl | 2 => rfl, h0.symm, rfl, hvec _ _ h2 rfl h0.symm rfl⟩

/-! ## Section 3: Rectangular rank-`≤ 3` compression (`m ≥ 5`, `n ≥ 5`) -/

/-- Pulling back `(a, b)`-compression along an invertible left-right equivalence `M ↦ P * M * Q`.
Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem isRectCompressed_of_map_lrMap {m n a b : ℕ}
    {S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    {P Pinv : Matrix (Fin m) (Fin m) ℂ} {Q Qinv : Matrix (Fin n) (Fin n) ℂ}
    (hPPi : P * Pinv = 1) (hPiP : Pinv * P = 1) (hQiQ : Qinv * Q = 1)
    (hC : IsRectCompressed (S.map (lrMap P Q)) a b) : IsRectCompressed S a b := by
  obtain ⟨V', W', hV', hW', hM⟩ := hC
  refine ⟨V'.map Q.mulVecLin, W'.map Pinv.mulVecLin,
    (Submodule.equivMapOfInjective _ (fun _ _ h => by
      simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) h) V').symm.finrank_eq.trans
      hV',
    (Submodule.equivMapOfInjective _ (fun _ _ h => by
      simpa [Matrix.mulVec_mulVec, hPPi] using congrArg (P *ᵥ ·) h) W').symm.finrank_eq.trans
      hW',
    fun M hMS _ ⟨v, hv, hEq⟩ => hEq ▸ mem_map.mpr ⟨(P * M * Q) *ᵥ v, hM _ ⟨M, hMS, rfl⟩ v hv, by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP,
        Matrix.one_mul]⟩⟩

/-- An invertible left-right equivalence `M ↦ P * M * Q` preserves trivial right and left common
kernels, rank bounds, and subspace dimension. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem map_lrMap_kernel_rank_finrank {m n k : ℕ}
    {S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    {P Pinv : Matrix (Fin m) (Fin m) ℂ} {Q Qinv : Matrix (Fin n) (Fin n) ℂ}
    (hPPi : P * Pinv = 1) (hPiP : Pinv * P = 1) (hQQi : Q * Qinv = 1) (hQiQ : Qinv * Q = 1)
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin m → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ k) :
    (∀ x : Fin n → ℂ, (∀ M ∈ S.map (lrMap P Q), M *ᵥ x = 0) → x = 0) ∧
    (∀ y : Fin m → ℂ, (∀ M ∈ S.map (lrMap P Q), Mᵀ *ᵥ y = 0) → y = 0) ∧
    (∀ M ∈ S.map (lrMap P Q), finrank ℂ (range M.mulVecLin) ≤ k) ∧
    finrank ℂ (S.map (lrMap P Q)) = finrank ℂ S := by
  have hInj : Function.Injective (lrMap P Q) := fun A B h => by
    simpa [lrMap, Matrix.mul_assoc, ← Matrix.mul_assoc Pinv P, hPiP, hQQi] using
      congrArg (fun M => Pinv * M * Qinv) h
  refine ⟨fun x hx => by
      have hQx : Q *ᵥ x = 0 := hNoR (Q *ᵥ x) fun M hM => by
        simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP] using
          congrArg (Pinv *ᵥ ·) (hx (P * M * Q) ⟨M, hM, rfl⟩)
      simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) hQx,
    fun y hy => by
      have hPy : Pᵀ *ᵥ y = 0 := hNoL (Pᵀ *ᵥ y) fun M hM => by
        have h1 := congrArg (Qinvᵀ *ᵥ ·) (hy (P * M * Q) ⟨M, hM, rfl⟩)
        rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hQQi,
          Matrix.transpose_one, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
      simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPPi] using
        congrArg (Pinvᵀ *ᵥ ·) hPy,
    by rintro _ ⟨B, hBS, rfl⟩
       exact (finrank_mono (show range (P * B * Q).mulVecLin ≤ (range B.mulVecLin).map P.mulVecLin
         by rintro _ ⟨v, rfl⟩; exact ⟨B *ᵥ (Q *ᵥ v), ⟨Q *ᵥ v, rfl⟩, by
           simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩)).trans
         ((Submodule.finrank_map_le _ _).trans (hRank B hBS)),
    (Submodule.equivMapOfInjective (lrMap P Q) hInj S).symm.finrank_eq⟩

/-- **Rectangular rank-`≤ 3` compression (`m ≥ 5`, `n ≥ 5`).** Every kernel-free complex subspace
`S ≤ M_{m × n}(ℂ)` whose elements all have rank at most `3` is either `(n - 2, 1)`-compressed or
`(n - 1, 2)`-compressed. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem rank_le_three_compressed_rect {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin m → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 3) :
    (∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin m → ℂ)),
      finrank ℂ V = n - 2 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin m → ℂ)),
      finrank ℂ V = n - 1 ∧ finrank ℂ W = 2 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) := by
  by_cases hLe2 : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 2
  · left
    obtain ⟨V, W, hV, hW, hComp⟩ :=
      rank_le_two_compressed_pred_one_rect (by omega) (by omega) S hNoR hNoL hLe2
    let bV := Module.finBasisOfFinrankEq ℂ V hV; let φ : V →ₗ[ℂ] ℂ := bV.coord ⟨0, by omega⟩
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr fun c => ⟨c • bV ⟨0, by omega⟩, by
      rw [φ.map_smul, bV.coord_apply, bV.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]⟩,
      finrank_top, Module.finrank_self, hV] at hr
    exact ⟨(ker φ).map V.subtype, W,
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype V) _).symm.finrank_eq.trans
        (by omega), hW, fun M hM _ ⟨v, _, hv⟩ => hv ▸ hComp M hM v.val v.property⟩
  · push Not at hLe2; obtain ⟨A, hAS, hAgt2⟩ := hLe2
    let e : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :=
      (Matrix.toLin' (R := ℂ)).toLinearMap
    have hrk : ∀ X ∈ S.map e, finrank ℂ (range X) ≤ 3 := by rintro _ ⟨M, hM, rfl⟩; exact hRank M hM
    have hNoR' (x : Fin n → ℂ) (hx : ∀ M ∈ S.map e, M x = 0) : x = 0 :=
      hNoR x fun M hM ↦ hx _ (mem_map_of_mem hM)
    have hback (h : ∃ (V : Submodule ℂ (Fin n → ℂ)) (L : Submodule ℂ (Fin m → ℂ)),
        finrank ℂ V + 3 = finrank ℂ (Fin n → ℂ) + 1 ∧ finrank ℂ L = 1 ∧
          ∀ M ∈ S.map e, ∀ v ∈ V, M v ∈ L) : IsRectCompressed S (n - 2) 1 := by
      obtain ⟨V, L, hV, hL, h⟩ := h
      rw [Module.finrank_fin_fun] at hV
      exact ⟨V, L, by omega, hL, fun M hM ↦ h _ (mem_map_of_mem hM)⟩
    by_cases hU : ∀ X ∈ S, finrank ℂ (range X.mulVecLin) = 3 → ∀ M ∈ S,
        finrank ℂ ((ker X.mulVecLin).map M.mulVecLin) ≤ 1
    · -- Every element has rank at most one on the kernels.
      refine .inl (hback (exists_line_of_finrank_map_ker_le_one hrk (by simpa using hn) hNoR'
        (mem_map_of_mem hAS) (le_antisymm (hRank A hAS) hAgt2) ?_))
      rintro _ ⟨X, hX, rfl⟩ h3 _ ⟨M, hM, rfl⟩
      exact hU X hX h3 M hM
    · -- Otherwise the transposed space has two elements whose ranges span a space of dimension 5.
      push Not at hU; obtain ⟨X, hX, hX3, M, hM, hXM⟩ := hU
      let eT : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] ((Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :=
        (Matrix.toLin' (R := ℂ)).toLinearMap ∘ₗ
          (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℂ ℂ).toLinearMap
      have hT (B : Matrix (Fin m) (Fin n) ℂ) :
          finrank ℂ (range Bᵀ.mulVecLin) = finrank ℂ (range B.mulVecLin) := by
        rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, Matrix.finrank_range_mulVecLin]
      have hsup : 5 ≤ finrank ℂ (range Xᵀ.mulVecLin ⊔ range Mᵀ.mulVecLin :
          Submodule ℂ (Fin n → ℂ)) := by
        have h1 := Submodule.finrank_map_add_finrank_inf_ker M.mulVecLin (ker X.mulVecLin)
        have h2 := X.mulVecLin.finrank_range_add_finrank_ker
        have h3 := finrank_dotProduct_annihilator_add
          (range Xᵀ.mulVecLin ⊔ range Mᵀ.mulVecLin : Submodule ℂ (Fin n → ℂ))
        have hkill {B : Matrix (Fin m) (Fin n) ℂ} {x : Fin n → ℂ}
            (h : ∀ y ∈ range Bᵀ.mulVecLin, y ⬝ᵥ x = 0) : B *ᵥ x = 0 :=
          dotProduct_eq_zero _ fun y ↦ by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            exact h _ ⟨y, rfl⟩
        have h4 := Submodule.finrank_mono (R := ℂ) (M := Fin n → ℂ)
          (t := ker X.mulVecLin ⊓ ker M.mulVecLin) (s := dotAnn _) fun x hx ↦
            ⟨hkill fun y hy ↦ hx y (mem_sup_left hy), hkill fun y hy ↦ hx y (mem_sup_right hy)⟩
        rw [Module.finrank_fin_fun] at h2
        change finrank ℂ (dotAnn (range Xᵀ.mulVecLin ⊔ range Mᵀ.mulVecLin)) + _ = n at h3
        omega
      obtain ⟨V, L, hV, hL, h⟩ := exists_line_of_le_finrank_range_sup (r := 3) (S := S.map eT)
        (by rintro _ ⟨B, hB, rfl⟩; exact (hT B).trans_le (hRank B hB)) (by simpa using hm)
        (fun y hy ↦ hNoL y fun B hB ↦ hy _ (mem_map_of_mem hB))
        (mem_map_of_mem hX) ((hT X).trans hX3) (mem_map_of_mem hM) (by
          change 2 * 3 ≤ finrank ℂ (range Xᵀ.mulVecLin ⊔ range Mᵀ.mulVecLin : Submodule ℂ _) + 1
          omega)
      rw [Module.finrank_fin_fun] at hV
      obtain ⟨V', L', hV', hL', h'⟩ := compressed_transpose_rect
        (S := S.map (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℂ ℂ).toLinearMap) rfl hL
        (by rintro _ ⟨B, hB, rfl⟩; exact h _ (mem_map_of_mem hB))
      exact .inr ⟨V', L', hV', by omega, fun B hB v hv ↦ by
        simpa using h' _ (mem_map_of_mem hB) v hv⟩

/-- **Square rank-`≤ 3` compression (`d ≥ 5`).** Every kernel-free complex subspace `S ≤ M_d(ℂ)`
whose elements all have rank at most `3` is either `(d - 2, 1)`-compressed or its transpose is
`(d - 2, 1)`-compressed. Source context: arXiv:1708.00029, Theorem 4.1. -/
theorem allSingular_rank_le_three_compressed_codim_two_or_transpose {d : ℕ} (hd : 5 ≤ d)
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hNoR : ∀ x : Fin d → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin d → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 3) :
    (∃ V W : Submodule ℂ (Fin d → ℂ),
      finrank ℂ V = d - 2 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ V W : Submodule ℂ (Fin d → ℂ),
      finrank ℂ V = d - 2 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W) :=
  (rank_le_three_compressed_rect hd hd S hNoR hNoL hRank).imp id fun ⟨V, W, hV, hW, hC⟩ =>
    let ⟨V', W', hV', hW', hC'⟩ := compressed_transpose_rect hV hW hC
    ⟨V', W', hV', by omega, hC'⟩

end Matrix
