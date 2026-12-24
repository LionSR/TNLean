/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedNormForm
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.PiTensorProduct
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Determinant perturbation lemmas and left row gauge for `(m, 1)`-compressed subspaces

Develops reusable determinant-perturbation criteria and the unitriangular left row gauge
`c2LeftRowOp` used across the `dim â(S) ∈ {m, m + 1}` and `dim â(S) = 1` codimension-2
invertibility proofs for de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029,
Theorem 4.1, lines 715--818:

1. `Matrix.polyDetLinear` and `Matrix.exists_isUnit_smul_add_of_isUnit`: polynomial determinant of
   linear pencils `t • A + B`.
2. `Matrix.exists_isUnit_smul_add_of_block_upper_equiv` and
   `Matrix.exists_isUnit_smul_add_of_block_upper`: block-upper-triangular linear-pencil
   invertibility on `Fin n` (via `Fin k ⊕ Fin r ≃ Fin n`) and `Fin (k + r)`.
3. `Matrix.exists_isUnit_smul_add_of_topLeft_unit_botRow_zero`: corank-1 block perturbation on
   `M_{n+1}(ℂ)`.
4. `Matrix.det_poly_ne_zero_of_diag_deg_two`: degree-dominance criterion on `M_{m+1}(ℂ[X])`.
5. `Matrix.det_ne_zero_of_single_row`, `Matrix.det_ne_zero_of_single_col`, and
   `Matrix.det_bordered_smul_one`: single-entry Laplace and bordered-matrix determinant formulas.
6. `Matrix.c2LeftRowOp` and `Matrix.c2LeftRowOp_mul_prod`: unitriangular left row gauge and its
   exact block action on products `M * N` in `CodimTwoStd`.

**Scope restriction (codimension-2 row gauge and `m ≥ 3` kernel witness):**
`Matrix.exists_v_ne_zero_in_ker_two` (`m ≥ 3`) and the `CodimTwoStd`-specialized row-gauge
declarations (`Matrix.c2LeftRowOp`, `Matrix.c2LeftRowOp_mul_prod`) serve the codimension-2
compressed branches (while the determinant-perturbation lemmas apply in arbitrary dimension); see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono)
open LinearMap (ker mem_ker)
open scoped Matrix BigOperators Polynomial

namespace Matrix

/-! ## Section 1: Linear-pencil, block-upper, and corank-1 perturbation lemmas -/

/-- The polynomial `t ↦ det (t • A + B)` for square matrices `A, B : Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def polyDetLinear {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : ℂ[X] :=
  (A.map Polynomial.C * Matrix.scalar _ Polynomial.X + B.map Polynomial.C).det

lemma polyDetLinear_eval {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    (polyDetLinear A B).eval t = (t • A + B).det := by
  rw [polyDetLinear, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  simp [Matrix.scalar_apply, Matrix.mul_diagonal, RingHom.mapMatrix_apply]
  ring

lemma polyDetLinear_ne_zero_of_isUnit_left {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) (B : Matrix (Fin n) (Fin n) ℂ) : polyDetLinear A B ≠ 0 := by
  obtain ⟨⟨A', Ainv, h1, _⟩, rfl⟩ := hA
  have hDetA : A'.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A').mp
    ⟨⟨A', Ainv, h1, mul_eq_one_comm.mp h1⟩, rfl⟩)
  let M : Matrix (Fin n) (Fin n) ℂ := -(Ainv * B)
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero Finset.univ ![M.charpoly]
    (fun i _ => by fin_cases i; exact M.charpoly_monic.ne_zero)
  have hEv : (t • A' + B).det ≠ 0 := by
    have hEq : t • A' + B = A' * (Matrix.scalar _ t - M) := by
      have hSc : A' * Matrix.scalar (Fin n) t = t • A' := Matrix.ext fun i j => by
        simp [Matrix.scalar_apply, Matrix.mul_diagonal]; ring
      rw [Matrix.mul_sub, hSc, show M = -(Ainv * B) from rfl, Matrix.mul_neg, ← Matrix.mul_assoc,
        h1, Matrix.one_mul, sub_neg_eq_add]
    rw [hEq, Matrix.det_mul]
    exact mul_ne_zero hDetA (by simpa [Matrix.eval_charpoly] using ht 0 (Finset.mem_univ 0))
  intro h0; exact hEv (by simpa [polyDetLinear_eval] using congrArg (Polynomial.eval t) h0)

lemma polyDetLinear_ne_zero_of_isUnit_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : IsUnit B) : polyDetLinear A B ≠ 0 := fun h0 => by
  have h := congrArg (Polynomial.eval 0) h0
  simp only [polyDetLinear_eval, zero_smul, zero_add, Polynomial.eval_zero] at h
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp hB)) h

/-- If `IsUnit A`, then `t • A + B` is invertible for some `t : ℂ`. -/
theorem exists_isUnit_smul_add_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) (B : Matrix (Fin n) (Fin n) ℂ) : ∃ t : ℂ, IsUnit (t • A + B) := by
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero Finset.univ ![polyDetLinear A B]
    (fun i _ => by fin_cases i; exact polyDetLinear_ne_zero_of_isUnit_left hA B)
  exact ⟨t, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (by simpa [polyDetLinear_eval] using ht 0 (Finset.mem_univ 0)))⟩

/-- Linear polynomial `a + b X`. -/
noncomputable def linPolyC (a b : ℂ) : ℂ[X] := Polynomial.C a + Polynomial.C b * Polynomial.X

@[simp] lemma linPolyC_eval (a b t : ℂ) : (linPolyC a b).eval t = a + b * t := by
  simp [linPolyC]

lemma linPolyC_ne_zero_left {a : ℂ} (ha : a ≠ 0) (b : ℂ) : linPolyC a b ≠ 0 := fun h =>
  ha (by simpa using congrArg (Polynomial.eval 0) h)

lemma linPolyC_ne_zero_right (a : ℂ) {b : ℂ} (hb : b ≠ 0) : linPolyC a b ≠ 0 := fun h =>
  hb (by simpa [linPolyC] using congrArg (fun p : ℂ[X] => p.coeff 1) h)

/-- Equiv-parameterized block-upper linear-pencil invertibility on `Fin n`: if `L * Z₀` and
`L * Z₁` have vanishing bottom-left block in the `(Fin k ⊕ Fin r ≃ Fin n)` basis, `(L * Z₀)₁₁`
is a unit, and `(L * Z₁)₂₂` is a unit, then `t • Z₀ + Z₁` is a unit for some `t : ℂ`. -/
theorem exists_isUnit_smul_add_of_block_upper_equiv {k r n : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin n) {L Z₀ Z₁ : Matrix (Fin n) (Fin n) ℂ}
    (hBot0 : ((L * Z₀).submatrix e e).toBlocks₂₁ = 0)
    (hBot1 : ((L * Z₁).submatrix e e).toBlocks₂₁ = 0)
    (hTL0 : IsUnit ((L * Z₀).submatrix e e).toBlocks₁₁)
    (hBR1 : IsUnit ((L * Z₁).submatrix e e).toBlocks₂₂) :
    ∃ t : ℂ, IsUnit (t • Z₀ + Z₁) := by
  let B₀ := (L * Z₀).submatrix e e
  let B₁ := (L * Z₁).submatrix e e
  let p₁ := polyDetLinear B₀.toBlocks₁₁ B₁.toBlocks₁₁
  let p₂ := polyDetLinear B₀.toBlocks₂₂ B₁.toBlocks₂₂
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero Finset.univ ![p₁, p₂] (fun i _ => by
    fin_cases i
    · exact polyDetLinear_ne_zero_of_isUnit_left hTL0 _
    · exact polyDetLinear_ne_zero_of_isUnit_right _ hBR1)
  have hDet : (L * (t • Z₀ + Z₁)).det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self e]
    have hEq : (L * (t • Z₀ + Z₁)).submatrix e e =
        Matrix.fromBlocks (t • B₀.toBlocks₁₁ + B₁.toBlocks₁₁)
          (t • B₀.toBlocks₁₂ + B₁.toBlocks₁₂) 0 (t • B₀.toBlocks₂₂ + B₁.toBlocks₂₂) := by
      have hSub : (L * (t • Z₀ + Z₁)).submatrix e e = t • B₀ + B₁ := by
        ext i j; simp [B₀, B₁, Matrix.mul_add]
      conv_lhs => rw [hSub, ← Matrix.fromBlocks_toBlocks B₀, ← Matrix.fromBlocks_toBlocks B₁]
      rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, hBot0, hBot1, smul_zero, add_zero]
    rw [hEq, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero (by simpa [p₁, polyDetLinear_eval] using ht 0 (Finset.mem_univ 0))
      (by simpa [p₂, polyDetLinear_eval] using ht 1 (Finset.mem_univ 1))
  refine ⟨t, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 => hDet ?_)⟩
  rw [Matrix.det_mul, h0, mul_zero]

/-- Block-upper-triangular linear-pencil invertibility on `Fin (k + r)`: if `L * Z₀` and `L * Z₁`
have vanishing bottom-left `r × k` block, `(L * Z₀)₁₁` is a unit, and `(L * Z₁)₂₂` is a unit, then
`t • Z₀ + Z₁` is a unit for some `t : ℂ`. -/
theorem exists_isUnit_smul_add_of_block_upper {k r : ℕ}
    {L Z₀ Z₁ : Matrix (Fin (k + r)) (Fin (k + r)) ℂ}
    (hBot0 : ((L * Z₀).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0)
    (hBot1 : ((L * Z₁).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0)
    (hTL0 : IsUnit ((L * Z₀).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁)
    (hBR1 : IsUnit ((L * Z₁).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂) :
    ∃ t : ℂ, IsUnit (t • Z₀ + Z₁) :=
  exists_isUnit_smul_add_of_block_upper_equiv finSumFinEquiv hBot0 hBot1 hTL0 hBR1

/-- Corank-1 block perturbation lemma on `M_{n+1}(ℂ)`: if row `Fin.last n` of `M₀` vanishes, its
top-left `n × n` submatrix is invertible, `x₀` is the unique right-kernel vector with last entry
`1`, and `(M₁ *ᵥ x₀) (Fin.last n) ≠ 0`, then `t • M₀ + M₁` is invertible for some `t : ℂ`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_smul_add_of_topLeft_unit_botRow_zero {n : ℕ}
    {M₀ M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hBot : ∀ j : Fin (n + 1), M₀ (Fin.last n) j = 0)
    (hTL : IsUnit (M₀.submatrix Fin.castSucc Fin.castSucc))
    {x₀ : Fin (n + 1) → ℂ} (hx0 : M₀ *ᵥ x₀ = 0) (hxLast : x₀ (Fin.last n) = 1)
    (hne : (M₁ *ᵥ x₀) (Fin.last n) ≠ 0) : ∃ t : ℂ, IsUnit (t • M₀ + M₁) := by
  let e := finSumFinEquiv (m := n) (n := 1)
  have hInl (i : Fin n) : e (Sum.inl i) = Fin.castSucc i := Fin.ext rfl
  have hInr : e (Sum.inr (0 : Fin 1)) = Fin.last n := Fin.ext (by simp [e])
  let B₀ := M₀.submatrix e e; let B₁ := M₁.submatrix e e
  let u : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ => x₀ (Fin.castSucc i)
  let R : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ := Matrix.fromBlocks 1 u 0 1
  have hRdet : R.det = 1 := by simp [R]
  have hB0R : B₀ * R = Matrix.fromBlocks B₀.toBlocks₁₁ 0 0 0 := by
    rw [← Matrix.fromBlocks_toBlocks B₀, Matrix.fromBlocks_multiply]
    have h21 : B₀.toBlocks₂₁ = 0 := Matrix.ext fun i j => by
      fin_cases i; simpa [B₀, Matrix.toBlocks₂₁, hInr] using hBot (e (Sum.inl j))
    have h22 : B₀.toBlocks₂₂ = 0 := Matrix.ext fun i j => by
      fin_cases i; fin_cases j; simpa [B₀, Matrix.toBlocks₂₂, hInr] using hBot (Fin.last n)
    have h12 : B₀.toBlocks₁₁ * u + B₀.toBlocks₁₂ = 0 := Matrix.ext fun i j => by
      fin_cases j
      have hx := congrFun hx0 (Fin.castSucc i)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hxLast, mul_one,
        Pi.zero_apply] at hx
      simpa [Matrix.add_apply, Matrix.mul_apply, B₀, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, u,
        hInl, hInr] using hx
    simp [h21, h22, h12]
  let P₁ := B₁ * R
  have hP122 : P₁.toBlocks₂₂ = Matrix.of fun _ _ => (M₁ *ᵥ x₀) (Fin.last n) :=
    Matrix.ext fun i j => by
      fin_cases i; fin_cases j
      have hMul : (B₁ * R) (Sum.inr 0) (Sum.inr 0) = (M₁ *ᵥ x₀) (Fin.last n) := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
        simp only [B₁, Matrix.submatrix_apply, hInr, hInl, R, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₂, u, Matrix.of_apply, Matrix.one_apply_eq, mul_one,
          Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hxLast]
      exact hMul
  have hDet22 : P₁.toBlocks₂₂.det = (M₁ *ᵥ x₀) (Fin.last n) := by
    rw [hP122, Matrix.det_fin_one]; rfl
  have hInv22 : IsUnit P₁.toBlocks₂₂ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hDet22 ▸ hne))
  let : Invertible P₁.toBlocks₂₂ := hInv22.invertible
  have hTL' : IsUnit B₀.toBlocks₁₁ := by
    convert hTL using 1; ext i j; simp [B₀, Matrix.toBlocks₁₁, hInl]
  obtain ⟨t, ht⟩ := exists_isUnit_smul_add_of_isUnit hTL'
    (P₁.toBlocks₁₁ - P₁.toBlocks₁₂ * ⅟P₁.toBlocks₂₂ * P₁.toBlocks₂₁)
  refine ⟨t, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 => ?_)⟩
  have hProd : ((t • B₀ + B₁) * R).det = 0 := by
    rw [Matrix.det_mul, hRdet, mul_one]
    have hSub : t • B₀ + B₁ = (t • M₀ + M₁).submatrix e e := by ext i j; simp [B₀, B₁]
    rw [hSub, Matrix.det_submatrix_equiv_self, h0]
  have hBlock : (t • B₀ + B₁) * R = Matrix.fromBlocks
      (t • B₀.toBlocks₁₁ + P₁.toBlocks₁₁) P₁.toBlocks₁₂ P₁.toBlocks₂₁ P₁.toBlocks₂₂ := by
    rw [Matrix.add_mul, Matrix.smul_mul, hB0R]
    change t • Matrix.fromBlocks B₀.toBlocks₁₁ 0 0 0 + P₁ = _
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks P₁]
    rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp
  rw [hBlock, Matrix.det_fromBlocks₂₂, hDet22] at hProd
  have hA : (t • B₀.toBlocks₁₁ +
      (P₁.toBlocks₁₁ - P₁.toBlocks₁₂ * ⅟P₁.toBlocks₂₂ * P₁.toBlocks₂₁)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ht)
  rw [show t • B₀.toBlocks₁₁ + P₁.toBlocks₁₁ - P₁.toBlocks₁₂ * ⅟P₁.toBlocks₂₂ * P₁.toBlocks₂₁ =
    t • B₀.toBlocks₁₁ + (P₁.toBlocks₁₁ - P₁.toBlocks₁₂ * ⅟P₁.toBlocks₂₂ * P₁.toBlocks₂₁) by
    abel] at hProd
  exact mul_ne_zero hne hA hProd

/-- Degree-dominance determinant criterion on `M_{m+1}(ℂ[X])`: if the top-left diagonal entries are
monic of degree `2`, top-left off-diagonal entries have degree `≤ 1`, top-right column entries have
degree `≤ 2`, bottom-left row entries have degree `0`, and the bottom-right entry is nonzero of
degree `≥ 1`, then `M.det ≠ 0`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem det_poly_ne_zero_of_diag_deg_two {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ[X])
    (hDiag : ∀ i : Fin m, (M i.castSucc i.castSucc).Monic ∧
      (M i.castSucc i.castSucc).natDegree = 2)
    (hOff : ∀ i j : Fin m, i ≠ j → (M i.castSucc j.castSucc).natDegree ≤ 1)
    (hCol : ∀ i : Fin m, (M i.castSucc (Fin.last m)).natDegree ≤ 2)
    (hRow : ∀ j : Fin m, (M (Fin.last m) j.castSucc).natDegree = 0)
    (hLast : M (Fin.last m) (Fin.last m) ≠ 0 ∧ 1 ≤ (M (Fin.last m) (Fin.last m)).natDegree) :
    M.det ≠ 0 := by
  let term : Equiv.Perm (Fin (m + 1)) → ℂ[X] :=
    fun σ => Equiv.Perm.sign σ • ∏ i : Fin (m + 1), M (σ i) i
  have hIdDeg : (term 1).natDegree = 2 * m + (M (Fin.last m) (Fin.last m)).natDegree := by
    simp only [term, map_one, one_smul, Equiv.Perm.coe_one, id_eq, Fin.prod_univ_castSucc]
    rw [Polynomial.natDegree_mul
      (Finset.prod_ne_zero_iff.mpr fun i _ => (hDiag i).1.ne_zero) hLast.1,
      Polynomial.natDegree_prod _ _ (fun i _ => (hDiag i).1.ne_zero)]
    simp only [fun i : Fin m => (hDiag i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have hLt (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ ≠ 1) :
      (term σ).natDegree < (term 1).natDegree := by
    rw [hIdDeg]
    have hSign : (term σ).natDegree ≤ (∏ i : Fin (m + 1), M (σ i) i).natDegree := by
      dsimp only [term]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    refine lt_of_le_of_lt (hSign.trans (Polynomial.natDegree_prod_le _ _)) ?_
    rw [Fin.sum_univ_castSucc]
    by_cases hFix : σ (Fin.last m) = Fin.last m
    · rw [hFix]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, σ i₀.castSucc ≠ i₀.castSucc := by
        by_contra h; push Not at h
        exact hσ (Equiv.ext (Fin.lastCases hFix fun i => h i))
      have hLe (i : Fin m) : (M (σ i.castSucc) i.castSucc).natDegree ≤
          if i = i₀ then 1 else 2 := by
        have hNeLast : σ i.castSucc ≠ Fin.last m := fun h =>
          Fin.castSucc_ne_last i (σ.injective (h.trans hFix.symm))
        have hlt : (σ i.castSucc : ℕ) < m := lt_of_le_of_ne
          (Nat.lt_succ_iff.mp (σ i.castSucc).isLt) (fun h => hNeLast (Fin.ext h))
        have hEq : σ i.castSucc = Fin.castSucc ⟨(σ i.castSucc).val, hlt⟩ := Fin.ext rfl
        by_cases hEq0 : i = i₀
        · subst hEq0; simp only [↓reduceIte]; rw [hEq]
          exact hOff _ _ fun h => hi₀ (by rw [hEq, h])
        · simp only [hEq0, ↓reduceIte]; rw [hEq]
          by_cases hEq' : (⟨(σ i.castSucc).val, hlt⟩ : Fin m) = i
          · rw [hEq']; exact (hDiag i).2.le
          · exact (hOff _ _ hEq').trans (by omega)
      have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hLe i
      have hmPos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by subst hm0; exact Fin.elim0 i₀
      have hEval : ∑ i : Fin m, (if i = i₀ then (1 : ℕ) else 2) = 2 * m - 1 := by
        simp only [Finset.sum_ite, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_singleton, Finset.filter_ne',
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; omega
      rw [hEval] at hSum; omega
    · have hLastLt : (σ (Fin.last m) : ℕ) < m := lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (σ (Fin.last m)).isLt) (fun h => hFix (Fin.ext h))
      have hColB : (M (σ (Fin.last m)) (Fin.last m)).natDegree ≤ 2 := by
        rw [show σ (Fin.last m) = Fin.castSucc ⟨(σ (Fin.last m)).val, hLastLt⟩ from Fin.ext rfl]
        exact hCol _
      have hPreNe : σ.symm (Fin.last m) ≠ Fin.last m := fun h =>
        hFix (by simpa using (congrArg σ h).symm)
      have hPreLt : (σ.symm (Fin.last m) : ℕ) < m := lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (σ.symm (Fin.last m)).isLt) (fun h => hPreNe (Fin.ext h))
      let j₀ : Fin m := ⟨(σ.symm (Fin.last m)).val, hPreLt⟩
      have hj₀ : σ j₀.castSucc = Fin.last m := by
        rw [show j₀.castSucc = σ.symm (Fin.last m) from Fin.ext rfl]; simp
      have hLe (i : Fin m) : (M (σ i.castSucc) i.castSucc).natDegree ≤
          if i = j₀ then 0 else 2 := by
        by_cases hij : i = j₀
        · subst hij; simp only [↓reduceIte, hj₀, hRow, le_refl]
        · simp only [hij, ↓reduceIte]
          have hNeL : σ i.castSucc ≠ Fin.last m := fun h =>
            hij (Fin.castSucc_injective m (σ.injective (h.trans hj₀.symm)))
          have hlt : (σ i.castSucc : ℕ) < m := lt_of_le_of_ne
            (Nat.lt_succ_iff.mp (σ i.castSucc).isLt) (fun h => hNeL (Fin.ext h))
          have hEq : σ i.castSucc = Fin.castSucc ⟨(σ i.castSucc).val, hlt⟩ := Fin.ext rfl
          rw [hEq]
          by_cases hEq' : (⟨(σ i.castSucc).val, hlt⟩ : Fin m) = i
          · rw [hEq']; exact (hDiag i).2.le
          · exact (hOff _ _ hEq').trans (by omega)
      have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hLe i
      have hmPos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by subst hm0; exact Fin.elim0 j₀
      have hEval : ∑ i : Fin m, (if i = j₀ then (0 : ℕ) else 2) = 2 * (m - 1) := by
        simp only [Finset.sum_ite, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_singleton, Finset.filter_ne',
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; omega
      rw [hEval] at hSum; omega
  have hRestLt : (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin (m + 1))), term σ).natDegree <
      (term 1).natDegree := by
    have hPos : 1 ≤ (term 1).natDegree := by rw [hIdDeg]; omega
    have hLe := Polynomial.natDegree_sum_le_of_forall_le
      (Finset.univ.erase (1 : Equiv.Perm (Fin (m + 1)))) term (n := (term 1).natDegree - 1)
      (fun σ hσ => by have := hLt σ (Finset.mem_erase.mp hσ).1; omega)
    omega
  have hDetEq : M.det = term 1 +
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin (m + 1))), term σ := by
    rw [Matrix.det_apply, Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  rw [hDetEq]; intro h0
  have hDegEq := congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left h0)
  rw [Polynomial.natDegree_neg] at hDegEq; omega

/-- The matrix polynomial `X² A₂ + X A₁ + A₀` has nonzero determinant when `A₂` has the identity as
its top-left block, the last rows of `A₂` and `A₁` vanish before the last entry, and the last
diagonal entry of `A₁` is nonzero. -/
theorem det_quadratic_pencil_ne_zero {m : ℕ} {A₂ A₁ A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (h2 : ∀ i j : Fin m, A₂ i.castSucc j.castSucc = if i = j then 1 else 0)
    (h2' : ∀ j : Fin m, A₂ (Fin.last m) j.castSucc = 0)
    (h1 : ∀ j : Fin m, A₁ (Fin.last m) j.castSucc = 0) (h1' : A₁ (Fin.last m) (Fin.last m) ≠ 0) :
    (Matrix.of fun i j => Polynomial.C (A₂ i j) * Polynomial.X ^ 2 +
      Polynomial.C (A₁ i j) * Polynomial.X + Polynomial.C (A₀ i j)).det ≠ 0 := by
  have hDeg1 (a b : ℂ) : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_mul_le).trans
      (by simp)) (by simp))
  refine det_poly_ne_zero_of_diag_deg_two _ (fun i => ?_) (fun i j hij => ?_) (fun i => ?_)
    (fun j => ?_) ?_
  · have hlt : (Polynomial.C (A₁ i.castSucc i.castSucc) * Polynomial.X +
        Polynomial.C (A₀ i.castSucc i.castSucc)).natDegree <
        (Polynomial.X ^ 2 : ℂ[X]).natDegree := lt_of_le_of_lt (hDeg1 _ _) (by simp)
    simp only [Matrix.of_apply, h2, ↓reduceIte, map_one, one_mul, add_assoc]
    exact ⟨(Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hlt), by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]⟩
  · simp only [Matrix.of_apply, h2, hij, ↓reduceIte, map_zero, zero_mul, zero_add]
    exact hDeg1 _ _
  · simp only [Matrix.of_apply, add_assoc]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_mul_le).trans (by simp)) ((hDeg1 _ _).trans one_le_two))
  · simp only [Matrix.of_apply, h2', h1, map_zero, zero_mul, zero_add, Polynomial.natDegree_C]
  · have hC1 : (Polynomial.C (A₂ (Fin.last m) (Fin.last m)) * Polynomial.X ^ 2 +
        Polynomial.C (A₁ (Fin.last m) (Fin.last m)) * Polynomial.X +
        Polynomial.C (A₀ (Fin.last m) (Fin.last m))).coeff 1 = A₁ (Fin.last m) (Fin.last m) := by
      simp [Polynomial.coeff_X_pow]
    simp only [Matrix.of_apply]
    exact ⟨fun h0 => h1' (by rw [← hC1, h0, Polynomial.coeff_zero]),
      Polynomial.le_natDegree_of_ne_zero fun h0 => h1' (hC1.symm.trans h0)⟩

/-- Single-entry row Laplace expansion: if row `r` of `M` vanishes away from column `c`,
`M r c ≠ 0`, and the complementary `n × n` submatrix has nonzero determinant, then `M.det ≠ 0`. -/
theorem det_ne_zero_of_single_row {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (r c : Fin (n + 1)) (hRow : ∀ j : Fin (n + 1), j ≠ c → M r j = 0) (hEntry : M r c ≠ 0)
    (hSub : (M.submatrix r.succAbove c.succAbove).det ≠ 0) : M.det ≠ 0 := by
  rw [Matrix.det_succ_row M r, Finset.sum_eq_single c
    (fun j _ hj => by simp [hRow j hj]) (fun h => absurd (Finset.mem_univ _) h)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hEntry) hSub

/-- Single-entry column Laplace expansion: if column `c` of `M` vanishes away from row `r`,
`M r c ≠ 0`, and the complementary `n × n` submatrix has nonzero determinant, then `M.det ≠ 0`. -/
theorem det_ne_zero_of_single_col {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (r c : Fin (n + 1)) (hCol : ∀ i : Fin (n + 1), i ≠ r → M i c = 0) (hEntry : M r c ≠ 0)
    (hSub : (M.submatrix r.succAbove c.succAbove).det ≠ 0) : M.det ≠ 0 := by
  rw [← Matrix.det_transpose]
  refine det_ne_zero_of_single_row c r (fun j hj => hCol j hj) hEntry ?_
  rw [← Matrix.det_transpose]; exact hSub

/-- Determinant of a bordered `(m + 1) × (m + 1)` matrix `fromBlocks (t • I) q rᵀ c` (`t ≠ 0`). -/
lemma det_bordered_smul_one {m : ℕ} (t : ℂ) (ht : t ≠ 0) (q r : Fin m → ℂ) (c : ℂ) :
    (Matrix.fromBlocks (t • (1 : Matrix (Fin m) (Fin m) ℂ))
      (Matrix.of fun i (_ : Fin 1) => q i) (Matrix.of fun (_ : Fin 1) j => r j)
      (Matrix.of fun (_ _ : Fin 1) => c)).det = t ^ m * (c - t⁻¹ * (r ⬝ᵥ q)) := by
  let A : Matrix (Fin m) (Fin m) ℂ := t • 1
  have hInv : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (by
    simp [A, pow_ne_zero m ht]))
  let : Invertible A := hInv.invertible
  have hInvEq : ⅟A = t⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    apply invOf_eq_right_inv; simp [A, smul_smul, inv_mul_cancel₀ ht]
  rw [Matrix.det_fromBlocks₁₁, hInvEq]
  have hDetA : A.det = t ^ m := by simp [A]
  rw [hDetA, Matrix.det_fin_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp [Matrix.mul_apply, dotProduct]

/-! ## Section 2: Shared codimension-2 unitriangular left row gauge `c2LeftRowOp` -/

/-- The nilpotent matrix with a single nonzero row, given by `-r` and `-rf`. -/
def c2LeftNilp {m : ℕ} (r : Fin m → ℂ) (rf : ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  Matrix.of fun i j =>
    if i = idxW m then (if hj : (j : ℕ) < m then -r ⟨j.val, hj⟩ else if j = idxE m then -rf else 0)
    else 0

/-- Unitriangular row operation `L` subtracting `r_k` times row `k` (`k < m`) and `rf` times row
`m + 1` from row `m`. -/
def c2LeftRowOp {m : ℕ} (r : Fin m → ℂ) (rf : ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  1 + c2LeftNilp r rf

private lemma c2LeftNilp_mul_nilp {m : ℕ} (r₁ r₂ : Fin m → ℂ) (rf₁ rf₂ : ℂ) :
    c2LeftNilp r₁ rf₁ * c2LeftNilp r₂ rf₂ = 0 := Matrix.ext fun i j => by
  rw [Matrix.mul_apply, Finset.sum_eq_single (idxW m)
    (fun k _ hk => by simp [c2LeftNilp, hk]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [c2LeftNilp, Fin.ext_iff]

lemma c2LeftRowOp_isUnit {m : ℕ} (r : Fin m → ℂ) (rf : ℂ) : IsUnit (c2LeftRowOp r rf) := by
  have hneg : c2LeftNilp (-r) (-rf) = -c2LeftNilp r rf := Matrix.ext fun i j => by
    dsimp only [c2LeftNilp, Matrix.neg_apply, Matrix.of_apply]; split_ifs <;> simp
  have h1 : c2LeftRowOp r rf * c2LeftRowOp (-r) (-rf) = 1 := by
    rw [c2LeftRowOp, c2LeftRowOp, hneg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp [c2LeftNilp_mul_nilp]
  exact ⟨⟨c2LeftRowOp r rf, c2LeftRowOp (-r) (-rf), h1, mul_eq_one_comm.mp h1⟩, rfl⟩

lemma c2LeftRowOp_mul_apply {m : ℕ} (r : Fin m → ℂ) (rf : ℂ)
    (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (i j : Fin (m + 2)) :
    (c2LeftRowOp r rf * Z) i j =
      if i = idxW m then
        Z (idxW m) j - (∑ k : Fin m, r k * Z (castM k) j) - rf * Z (idxE m) j
      else Z i j := by
  rw [c2LeftRowOp, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
    sum_fin_add_two]
  by_cases hi : i = idxW m
  · subst hi
    simp only [↓reduceIte, c2LeftNilp, Matrix.of_apply, show ¬((idxW m : ℕ) < m) by dsimp; omega,
      show idxW m ≠ idxE m by simp [Fin.ext_iff], show ¬((idxE m : ℕ) < m) by dsimp; omega,
      Fin.is_lt, ↓reduceDIte, zero_mul, add_zero, neg_mul, Finset.sum_neg_distrib]
    ring
  · simp only [hi, ↓reduceIte, c2LeftNilp, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
      add_zero]

lemma succAbove_idxE_castSucc {m : ℕ} (i : Fin m) : (idxE m).succAbove i.castSucc = castM i := by
  rw [show idxE m = Fin.last (m + 1) from Fin.ext rfl, Fin.succAbove_last]; rfl

lemma succAbove_idxE_last {m : ℕ} : (idxE m).succAbove (Fin.last m) = idxW m := by
  rw [show idxE m = Fin.last (m + 1) from Fin.ext rfl, Fin.succAbove_last]; rfl

lemma succAbove_idxW_castSucc {m : ℕ} (j : Fin m) : (idxW m).succAbove j.castSucc = castM j := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (by exact j.isLt)]; rfl

lemma succAbove_idxW_last {m : ℕ} : (idxW m).succAbove (Fin.last m) = idxE m := by
  rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]; exact Fin.ext (by simp)

/-- Exact block entries of `c2LeftRowOp r rf * (M * N)` for `M, N ∈ S` with `CodimTwoStd S`. -/
lemma c2LeftRowOp_mul_prod {m : ℕ} {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (r : Fin m → ℂ) (rf : ℂ)
    {M N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hM : M ∈ S) (hN : N ∈ S) :
    let X := c2LeftRowOp r rf * (M * N)
    let ct := c2cLM m M - r ⬝ᵥ c2aLM m M - rf * c2fLM m M
    let dt := c2dLM m M - r ⬝ᵥ c2bLM m M - rf * c2gLM m M
    (∀ i j : Fin m, X (castM i) (castM j) = c2aLM m M i * c2vLM m N j) ∧
    (∀ i : Fin m, X (castM i) (idxW m) = c2aLM m M i * c2cLM m N + c2bLM m M i * c2fLM m N) ∧
    (∀ i : Fin m, X (castM i) (idxE m) = c2aLM m M i * c2dLM m N + c2bLM m M i * c2gLM m N) ∧
    (∀ j : Fin m, X (idxW m) (castM j) = ct * c2vLM m N j) ∧
    (X (idxW m) (idxW m) = c2vLM m M ⬝ᵥ c2aLM m N + ct * c2cLM m N + dt * c2fLM m N) ∧
    (X (idxW m) (idxE m) = c2vLM m M ⬝ᵥ c2bLM m N + ct * c2dLM m N + dt * c2gLM m N) ∧
    (∀ j : Fin m, X (idxE m) (castM j) = c2fLM m M * c2vLM m N j) ∧
    (X (idxE m) (idxW m) = c2fLM m M * c2cLM m N + c2gLM m M * c2fLM m N) ∧
    (X (idxE m) (idxE m) = c2fLM m M * c2dLM m N + c2gLM m M * c2gLM m N) := by
  intro X ct dt
  have hMN_tl (i j : Fin m) : (M * N) (castM i) (castM j) = c2aLM m M i * c2vLM m N j := by
    simp only [Matrix.mul_apply, sum_fin_add_two, hStd.zero_topLeft N hN _ j,
      hStd.zero_botLeft N hN j, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      c2aLM_apply, c2vLM_apply]
  have hMN_tw (i : Fin m) : (M * N) (castM i) (idxW m) =
      c2aLM m M i * c2cLM m N + c2bLM m M i * c2fLM m N := by
    simp only [Matrix.mul_apply, sum_fin_add_two, hStd.zero_topLeft M hM i, zero_mul,
      Finset.sum_const_zero, zero_add, c2aLM_apply, c2bLM_apply, c2cLM_apply, c2fLM_apply]
  have hMN_te (i : Fin m) : (M * N) (castM i) (idxE m) =
      c2aLM m M i * c2dLM m N + c2bLM m M i * c2gLM m N := by
    simp only [Matrix.mul_apply, sum_fin_add_two, hStd.zero_topLeft M hM i, zero_mul,
      Finset.sum_const_zero, zero_add, c2aLM_apply, c2bLM_apply, c2dLM_apply, c2gLM_apply]
  have hMN_el (j : Fin m) : (M * N) (idxE m) (castM j) = c2fLM m M * c2vLM m N j := by
    simp only [Matrix.mul_apply, sum_fin_add_two, hStd.zero_topLeft N hN _ j,
      hStd.zero_botLeft N hN j, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      c2fLM_apply, c2vLM_apply]
  have hMN_ew : (M * N) (idxE m) (idxW m) = c2fLM m M * c2cLM m N + c2gLM m M * c2fLM m N := by
    simp only [Matrix.mul_apply, sum_fin_add_two, hStd.zero_botLeft M hM, zero_mul,
      Finset.sum_const_zero, zero_add, c2fLM_apply, c2gLM_apply, c2cLM_apply]
  have hMN_ee : (M * N) (idxE m) (idxE m) = c2fLM m M * c2dLM m N + c2gLM m M * c2gLM m N := by
    simp only [Matrix.mul_apply, sum_fin_add_two, hStd.zero_botLeft M hM, zero_mul,
      Finset.sum_const_zero, zero_add, c2fLM_apply, c2gLM_apply, c2dLM_apply]
  have hMN_wl (j : Fin m) : (M * N) (idxW m) (castM j) = c2cLM m M * c2vLM m N j := by
    simp only [Matrix.mul_apply, sum_fin_add_two, hStd.zero_topLeft N hN _ j,
      hStd.zero_botLeft N hN j, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      c2cLM_apply, c2vLM_apply]
  have hMN_ww : (M * N) (idxW m) (idxW m) =
      c2vLM m M ⬝ᵥ c2aLM m N + c2cLM m M * c2cLM m N + c2dLM m M * c2fLM m N := by
    simp [Matrix.mul_apply, sum_fin_add_two, dotProduct]
  have hMN_we : (M * N) (idxW m) (idxE m) =
      c2vLM m M ⬝ᵥ c2bLM m N + c2cLM m M * c2dLM m N + c2dLM m M * c2gLM m N := by
    simp [Matrix.mul_apply, sum_fin_add_two, dotProduct]
  have hNeW (i : Fin m) : castM i ≠ idxW m := by simp [Fin.ext_iff]; omega
  have hENeW : idxE m ≠ idxW m := by simp [Fin.ext_iff]
  refine ⟨fun i j => by simp [X, c2LeftRowOp_mul_apply, hNeW i, hMN_tl],
    fun i => by simp [X, c2LeftRowOp_mul_apply, hNeW i, hMN_tw],
    fun i => by simp [X, c2LeftRowOp_mul_apply, hNeW i, hMN_te],
    fun j => ?_, ?_, ?_,
    fun j => by simp [X, c2LeftRowOp_mul_apply, hENeW, hMN_el],
    by simp [X, c2LeftRowOp_mul_apply, hENeW, hMN_ew],
    by simp [X, c2LeftRowOp_mul_apply, hENeW, hMN_ee]⟩
  · simp only [X, c2LeftRowOp_mul_apply, ↓reduceIte, hMN_wl, hMN_tl, hMN_el, ct, dotProduct]
    have hS : ∑ k : Fin m, r k * (c2aLM m M k * c2vLM m N j) =
        (∑ k : Fin m, r k * c2aLM m M k) * c2vLM m N j := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hS]; ring
  · simp only [X, c2LeftRowOp_mul_apply, ↓reduceIte, hMN_ww, hMN_tw, hMN_ew, ct, dt, dotProduct,
      mul_add, Finset.sum_add_distrib]
    have hS1 : ∑ k : Fin m, r k * (c2aLM m M k * c2cLM m N) =
        (∑ k : Fin m, r k * c2aLM m M k) * c2cLM m N := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hS2 : ∑ k : Fin m, r k * (c2bLM m M k * c2fLM m N) =
        (∑ k : Fin m, r k * c2bLM m M k) * c2fLM m N := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hS1, hS2]; ring
  · simp only [X, c2LeftRowOp_mul_apply, ↓reduceIte, hMN_we, hMN_te, hMN_ee, ct, dt, dotProduct,
      mul_add, Finset.sum_add_distrib]
    have hS1 : ∑ k : Fin m, r k * (c2aLM m M k * c2dLM m N) =
        (∑ k : Fin m, r k * c2aLM m M k) * c2dLM m N := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hS2 : ∑ k : Fin m, r k * (c2bLM m M k * c2gLM m N) =
        (∑ k : Fin m, r k * c2bLM m M k) * c2gLM m N := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hS1, hS2]; ring

/-- When `m ≥ 3` and `v(S) = ℂᵐ`, any two linear functionals on `S` have a common kernel element
with nonzero `v`. -/
lemma exists_v_ne_zero_in_ker_two {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hv : ∀ w : Fin m → ℂ, ∃ M ∈ S, c2vLM m M = w)
    (φ₁ φ₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ) :
    ∃ M ∈ S, φ₁ M = 0 ∧ φ₂ M = 0 ∧ ∃ k : Fin m, c2vLM m M k ≠ 0 := by
  let S₀ := (S ⊓ ker φ₁) ⊓ ker φ₂
  have hDim1 : finrank ℂ S ≤ finrank ℂ (S ⊓ ker φ₁ : Submodule ℂ _) + 1 := by
    have h := Submodule.finrank_map_add_finrank_inf_ker φ₁ S
    have h1 : finrank ℂ (S.map φ₁) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (S.map φ₁)
    omega
  have hDim2 : finrank ℂ (S ⊓ ker φ₁ : Submodule ℂ _) ≤ finrank ℂ S₀ + 1 := by
    have h := Submodule.finrank_map_add_finrank_inf_ker φ₂ (S ⊓ ker φ₁)
    have h1 : finrank ℂ ((S ⊓ ker φ₁ : Submodule ℂ _).map φ₂) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le ((S ⊓ ker φ₁ : Submodule ℂ _).map φ₂)
    dsimp only [S₀]; omega
  have hVtop : finrank ℂ (S.map (c2vLM m)) = m := by
    have htop : S.map (c2vLM m) = ⊤ := eq_top_iff.mpr fun w _ => by
      obtain ⟨M, hM, hEq⟩ := hv w; exact ⟨M, hM, hEq⟩
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hS0le : S₀ ≤ S := inf_le_left.trans inf_le_left
  have hKerLe : finrank ℂ (S₀ ⊓ ker (c2vLM m) : Submodule ℂ _) ≤
      finrank ℂ (S ⊓ ker (c2vLM m) : Submodule ℂ _) :=
    finrank_mono (inf_le_inf_right _ hS0le)
  have hSrn := Submodule.finrank_map_add_finrank_inf_ker (c2vLM m) S
  have hS0rn := Submodule.finrank_map_add_finrank_inf_ker (c2vLM m) S₀
  have hPos : 1 ≤ finrank ℂ (S₀.map (c2vLM m)) := by omega
  obtain ⟨_, ⟨M, hM0, rfl⟩, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := S₀.map (c2vLM m)) fun hb => by rw [hb, finrank_bot] at hPos; omega
  obtain ⟨k, hk⟩ : ∃ k : Fin m, c2vLM m M k ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  exact ⟨M, hS0le hM0, mem_ker.mp hM0.1.2, mem_ker.mp hM0.2, k, hk⟩

/-- Linear pencil of two `2 × 2` upper-triangular matrices with nonzero `(0, 0)` and `(1, 1)`
entries respectively has a unit. -/
lemma exists_isUnit_two_by_two_upper {W₁ W₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h10_1 : W₁ 1 0 = 0) (h10_2 : W₂ 1 0 = 0) (h00 : W₁ 0 0 ≠ 0) (h11 : W₂ 1 1 ≠ 0) :
    ∃ s : ℂ, IsUnit (s • W₁ + W₂) := by
  let p₁ := linPolyC (W₂ 0 0) (W₁ 0 0); let p₂ := linPolyC (W₂ 1 1) (W₁ 1 1)
  obtain ⟨s, hs⟩ := exists_forall_eval_ne_zero Finset.univ ![p₁, p₂] (fun i _ => by
    fin_cases i
    · exact linPolyC_ne_zero_right _ h00
    · exact linPolyC_ne_zero_left h11 _)
  refine ⟨s, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h10_1, h10_2, mul_zero, add_zero,
    sub_zero]
  exact mul_ne_zero (by simpa [p₁, add_comm, mul_comm] using hs 0 (Finset.mem_univ 0))
    (by simpa [p₂, add_comm, mul_comm] using hs 1 (Finset.mem_univ 1))

/-- The first row of `L * (M * N)` when `a(M) 0 = 0`: it vanishes away from the last column if also
`b(M) 0 * f(N) = 0`, and its last entry is `b(M) 0 * g(N)`. -/
lemma c2LeftRowOp_mul_prod_firstRow {k : ℕ}
    {S : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)} (hStd : CodimTwoStd S)
    (ha0 : ∀ M ∈ S, c2aLM (k + 1) M 0 = 0) (r : Fin (k + 1) → ℂ) (rf : ℂ)
    {M N : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ} (hM : M ∈ S) (hN : N ∈ S) :
    (∀ j ≠ idxE (k + 1), c2bLM (k + 1) M 0 * c2fLM (k + 1) N = 0 →
      (c2LeftRowOp r rf * (M * N)) (castM 0) j = 0) ∧
    (c2LeftRowOp r rf * (M * N)) (castM 0) (idxE (k + 1)) =
      c2bLM (k + 1) M 0 * c2gLM (k + 1) N := by
  have h := c2LeftRowOp_mul_prod hStd r rf hM hN
  refine ⟨fun j hj hb => ?_, by rw [h.2.2.1, ha0 M hM, zero_mul, zero_add]⟩
  rcases (by omega : (j : ℕ) < k + 1 ∨ (j : ℕ) = k + 1 ∨ (j : ℕ) = k + 1 + 1) with h1 | h2 | h3
  · rw [show j = castM ⟨j.val, h1⟩ from Fin.ext rfl, h.1, ha0 M hM, zero_mul]
  · rw [show j = idxW (k + 1) from Fin.ext h2, h.2.1, ha0 M hM, hb, zero_mul, zero_add]
  · exact absurd (Fin.ext h3) hj

/-- If `a(M) 0 = 0` and `b(M) 0 = 0`, then the first row of `L * (M * N)` vanishes. -/
lemma c2LeftRowOp_mul_prod_firstRow_eq_zero {k : ℕ}
    {S : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)} (hStd : CodimTwoStd S)
    (ha0 : ∀ M ∈ S, c2aLM (k + 1) M 0 = 0) (r : Fin (k + 1) → ℂ) (rf : ℂ)
    {M N : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ} (hM : M ∈ S) (hN : N ∈ S)
    (hb : c2bLM (k + 1) M 0 = 0) (j : Fin (k + 1 + 2)) :
    (c2LeftRowOp r rf * (M * N)) (castM 0) j = 0 := by
  have h := c2LeftRowOp_mul_prod_firstRow hStd ha0 r rf hM hN
  by_cases hj : j = idxE (k + 1)
  · rw [hj, h.2, hb, zero_mul]
  · exact h.1 j hj (by rw [hb, zero_mul])

/-- When the first coordinate of `a` vanishes on `S`, some element of `S` has first `b`-coordinate
equal to one. -/
lemma CodimTwoStd.exists_b_zero_eq_one {k : ℕ}
    {S : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)} (hStd : CodimTwoStd S)
    (ha0 : ∀ M ∈ S, c2aLM (k + 1) M 0 = 0) : ∃ M ∈ S, c2bLM (k + 1) M 0 = 1 := by
  have hEx : ∃ M ∈ S, c2bLM (k + 1) M 0 ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hStd.ab_no_ann (Pi.single 0 (1 : ℂ)) fun M hMS =>
      ⟨by simp only [single_dotProduct, one_mul]; exact ha0 M hMS,
       by simp only [single_dotProduct, one_mul]; exact h M hMS⟩
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 0)
  obtain ⟨M, hMS, hb⟩ := hEx
  exact ⟨(c2bLM (k + 1) M 0)⁻¹ • M, S.smul_mem _ hMS,
    by rw [map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hb]⟩

end Matrix
