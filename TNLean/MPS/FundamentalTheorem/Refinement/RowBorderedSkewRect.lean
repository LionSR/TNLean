/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankThreeSkewBranch
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularSmallU
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankThreeCompression

/-!
# Row-bordered `Skew_3(ℂ)` rectangular subspaces and `dim v = 2` classification

Defines row-bordered `3 × 3` skew-symmetric rectangular subspaces
`Matrix.IsRowBorderedSkewThreeRect` and proves the normal-form, column-span, and `dim v = 2`
classification lemmas feeding the power lower bound `dim S ≥ 5 ⇒ dim (S ^ p) ≥ 5` and
unconditional ququart (`d ≤ 4`) Theorem 4.1 for de las Cuevas--Cirac--Schuch--Pérez-García,
arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.IsRowBorderedSkewThreeRect` and `Matrix.IsRowBorderedSkewThreeRect.of_mul_left_right`:
   left-right equivalence of a `4 × n` subspace (`n ≥ 3`) to row-bordered `3 × 3` skew-symmetric
   matrices with zero trailing columns in rows `1..3` and surjective `Skew_3(ℂ)` coordinates.
2. `Matrix.skew_three_colSpan_eq_top_of_finrank_ge_two`: the column spaces of any
   `≥ 2`-dimensional subspace of `[[b, c, 0], [-a, 0, c], [0, a, b]]` span all of `ℂ³`.
3. `Matrix.rank_le_three_four_by_ge_five_dim_v_two`: the `dim v(L) = 2` branch of the `4 × n`
   (`n ≥ 5`) kernel-free rank-`≤ 3` classification.

**Scope restriction (`4 × n` row-bordered `Skew_3(ℂ)` classification):** Supplies the normal
form, column-span, and `dim v = 2` classification lemmas feeding `dim S ≥ 5 ⇒ dim (S ^ p) ≥ 5`
for arXiv:1708.00029, Theorem 4.1; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

namespace Matrix

/-! ## Section 1: `IsRowBorderedSkewThreeRect` and `2`-plane column-span surjectivity -/

/-- A rectangular matrix subspace `L ≤ M_{4 × n}(ℂ)` is row-bordered `Skew_3(ℂ)` if `n ≥ 3`
and there exist invertible `P ∈ M_4(ℂ)` and `Q ∈ M_n(ℂ)` such that every `M ∈ L` transforms to
`N = P * M * Q` with `N i j = 0` for `i ≥ 1, j ≥ 3`, `N 1 0 = N 3 2`, `N 2 0 = -N 3 1`,
`N 1 1 = N 2 2`, `N 1 2 = N 2 1 = N 3 0 = 0`, and `(N 3 1, N 3 2, N 1 1) : L → ℂ³` surjective.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
def IsRowBorderedSkewThreeRect {n : ℕ}
    (L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)) : Prop :=
  ∃ (hn : 3 ≤ n) (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ),
    IsUnit P ∧ IsUnit Q ∧
    (∀ M ∈ L,
      let N := P * M * Q
      let c0 : Fin n := ⟨0, by omega⟩
      let c1 : Fin n := ⟨1, by omega⟩
      let c2 : Fin n := ⟨2, by omega⟩
      (∀ (i : Fin 4) (j : Fin n), 1 ≤ (i : ℕ) → 3 ≤ (j : ℕ) → N i j = 0) ∧
      N 1 c0 = N 3 c2 ∧ N 2 c0 = -N 3 c1 ∧ N 1 c1 = N 2 c2 ∧
      N 1 c2 = 0 ∧ N 2 c1 = 0 ∧ N 3 c0 = 0) ∧
    (∀ a b c : ℂ, ∃ M ∈ L,
      (P * M * Q) 3 ⟨1, by omega⟩ = a ∧
      (P * M * Q) 3 ⟨2, by omega⟩ = b ∧
      (P * M * Q) 1 ⟨1, by omega⟩ = c)

/-- Pullback of `IsRowBorderedSkewThreeRect` along an invertible left-right transformation
`M ↦ P₀ * M * Q₀`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem IsRowBorderedSkewThreeRect.of_mul_left_right {n : ℕ}
    {L L' : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)}
    {P₀ : Matrix (Fin 4) (Fin 4) ℂ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    (hP₀ : IsUnit P₀) (hQ₀ : IsUnit Q₀)
    (hMap : ∀ M, M ∈ L' ↔ ∃ A ∈ L, P₀ * A * Q₀ = M)
    (h : IsRowBorderedSkewThreeRect L') : IsRowBorderedSkewThreeRect L := by
  obtain ⟨hn, P, Q, hP, hQ, hForm, hSurj⟩ := h
  refine ⟨hn, P * P₀, Q₀ * Q, hP.mul hP₀, hQ₀.mul hQ, fun A hAL => ?_, fun a b c => ?_⟩
  · have hEq : P * P₀ * A * (Q₀ * Q) = P * (P₀ * A * Q₀) * Q := by simp [Matrix.mul_assoc]
    simpa only [hEq] using hForm (P₀ * A * Q₀) ((hMap _).mpr ⟨A, hAL, rfl⟩)
  · obtain ⟨M, hML', h1, h2, h3⟩ := hSurj a b c
    obtain ⟨A, hAL, rfl⟩ := (hMap M).mp hML'
    have hEq : P * P₀ * A * (Q₀ * Q) = P * (P₀ * A * Q₀) * Q := by simp [Matrix.mul_assoc]
    exact ⟨A, hAL, hEq.symm ▸ h1, hEq.symm ▸ h2, hEq.symm ▸ h3⟩

/-- For any subspace `H ≤ Fin 3 → ℂ` of dimension at least `2`, the vectors `![x 1, -x 0, 0]`,
`![x 2, 0, x 0]`, and `![0, x 2, x 1]` for `x ∈ H` span all of `Fin 3 → ℂ`. Source context:
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem skew_three_colSpan_eq_top_of_finrank_ge_two
    (H : Submodule ℂ (Fin 3 → ℂ)) (hH : 2 ≤ finrank ℂ H) :
    Submodule.span ℂ {w : Fin 3 → ℂ | ∃ x ∈ H,
      w = ![x 1, -x 0, 0] ∨ w = ![x 2, 0, x 0] ∨ w = ![0, x 2, x 1]} = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφne, hφker⟩ :=
    (Submodule.span ℂ _).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  let α : Fin 3 → ℂ := fun i => φ (Pi.single i 1)
  have hφeq (w : Fin 3 → ℂ) : φ w = α 0 * w 0 + α 1 * w 1 + α 2 * w 2 := by
    conv_lhs => rw [show w = ∑ i : Fin 3, w i • Pi.single i (1 : ℂ) from funext fun j => by
      simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, Fin.sum_univ_three]; simp only [map_smul, smul_eq_mul, α]; ring
  have hαne : α ≠ 0 := fun h0 => hφne <| LinearMap.ext fun w => by rw [hφeq, h0]; simp
  have hRel (x : Fin 3 → ℂ) (hx : x ∈ H) :
      α 0 * x 1 - α 1 * x 0 = 0 ∧ α 0 * x 2 + α 2 * x 0 = 0 ∧
      α 1 * x 2 + α 2 * x 1 = 0 := by
    have h1 := mem_ker.mp (hφker (Submodule.subset_span ⟨x, hx, Or.inl rfl⟩))
    have h2 := mem_ker.mp (hφker (Submodule.subset_span ⟨x, hx, Or.inr (Or.inl rfl)⟩))
    have h3 := mem_ker.mp (hφker (Submodule.subset_span ⟨x, hx, Or.inr (Or.inr rfl)⟩))
    rw [hφeq] at h1 h2 h3; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  let g : Fin 3 → ℂ := ![α 0, α 1, -α 2]
  have hLe : H ≤ ℂ ∙ g := fun x hx => Submodule.mem_span_singleton.mpr <| by
    obtain ⟨r1, r2, r3⟩ := hRel x hx
    by_cases h0 : α 0 ≠ 0
    · refine ⟨x 0 / α 0, funext fun i => ?_⟩
      fin_cases i <;> simp only [g, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      · exact div_mul_cancel₀ _ h0
      · field_simp [h0]; linear_combination -r1
      · field_simp [h0]; linear_combination -r2
    · push Not at h0; by_cases h1 : α 1 ≠ 0
      · refine ⟨x 1 / α 1, funext fun i => ?_⟩
        fin_cases i <;> simp only [g, h0, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        · rw [mul_zero]; rw [h0, zero_mul, zero_sub, neg_eq_zero] at r1
          exact ((mul_eq_zero.mp r1).resolve_left h1).symm
        · exact div_mul_cancel₀ _ h1
        · field_simp [h1]; linear_combination -r3
      · push Not at h1
        have h2 : α 2 ≠ 0 := fun h2 => hαne (funext fun i => by fin_cases i <;> assumption)
        refine ⟨-x 2 / α 2, funext fun i => ?_⟩
        fin_cases i <;> simp only [g, h0, h1, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        · rw [mul_zero]; rw [h0, zero_mul, zero_add] at r2
          exact ((mul_eq_zero.mp r2).resolve_left h2).symm
        · rw [mul_zero]; rw [h1, zero_mul, zero_add] at r3
          exact ((mul_eq_zero.mp r3).resolve_left h2).symm
        · field_simp [h2]
  have hle1 : finrank ℂ H ≤ 1 :=
    (finrank_mono hLe).trans ((finrank_span_le_card ({g} : Set _)).trans (by simp))
  omega

/-! ## Section 2: Elementary column operations and the `dim v(L) = 2` classification branch -/

private def diag3Mat4 (n : ℕ) : Matrix (Fin 4) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0

private def rowShearMat {n : ℕ} (r₀ : Fin n) (α : ℂ) (f : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = r₀ then (if j = r₀ then α else f j) else (if i = j then 1 else 0)

private theorem rowShearMat_mul_inv {n : ℕ} (r₀ : Fin n) {α : ℂ} (hα : α ≠ 0)
    (f : Fin n → ℂ) (hf0 : f r₀ = 0) :
    rowShearMat r₀ α f * rowShearMat r₀ α⁻¹ (fun j => -α⁻¹ * f j) = 1 := by
  ext i j; simp only [Matrix.mul_apply, rowShearMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i = r₀
  · rw [hi]; simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    have hrest : ∑ k ∈ Finset.univ.erase r₀, (if k = r₀ then α else f k) *
        (if k = r₀ then (if j = r₀ then α⁻¹ else -α⁻¹ * f j)
          else if k = j then 1 else 0) = f j := by
      rw [Finset.sum_congr rfl fun k hk => show (if k = r₀ then α else f k) *
          (if k = r₀ then (if j = r₀ then α⁻¹ else -α⁻¹ * f j)
            else if k = j then 1 else 0) =
          if k = j then f k else 0 by simp [(Finset.mem_erase.mp hk).1]]
      by_cases hj : j = r₀
      · rw [hj, hf0]; exact Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      · rw [Finset.sum_eq_single j (fun k _ hkj => by simp [hkj])
          (fun h => absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h)]; simp
    rw [hrest]; by_cases hj : j = r₀
    · rw [hj]; simp [hf0, mul_inv_cancel₀ hα]
    · simp [hj, Ne.symm hj, mul_neg, ← mul_assoc, mul_inv_cancel₀ hα]
  · simp only [hi, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]

private theorem mul_rowShearMat_apply {n : ℕ} (M : Matrix (Fin 4) (Fin n) ℂ) (r₀ : Fin n)
    (α : ℂ) (f : Fin n → ℂ) (i : Fin 4) (j : Fin n) :
    (M * rowShearMat r₀ α f) i j =
      if j = r₀ then α * M i r₀ else M i j + f j * M i r₀ := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  have hrest : ∑ k ∈ Finset.univ.erase r₀, M i k * rowShearMat r₀ α f k j =
      if j = r₀ then 0 else M i j := by
    by_cases hj : j = r₀
    · subst hj; simp only [↓reduceIte]; exact Finset.sum_eq_zero fun k hk => by
        simp [rowShearMat, (Finset.mem_erase.mp hk).1]
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j (fun k hk hkj => by
          simp [rowShearMat, (Finset.mem_erase.mp hk).1, hkj])
        (fun h => absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h)]
      simp [rowShearMat, hj]
  rw [hrest]; by_cases hj : j = r₀
  · subst hj; simp [rowShearMat, mul_comm]
  · simp [rowShearMat, hj]; ring

private def colSwapMat {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = Equiv.swap a b j then 1 else 0

private theorem colSwapMat_sq {n : ℕ} (a b : Fin n) : colSwapMat a b * colSwapMat a b = 1 := by
  ext i j; simp only [Matrix.mul_apply, colSwapMat, Matrix.of_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.swap_apply_self]

private theorem mul_colSwapMat_apply {n : ℕ} (M : Matrix (Fin 4) (Fin n) ℂ) (a b : Fin n)
    (i : Fin 4) (j : Fin n) : (M * colSwapMat a b) i j = M i (Equiv.swap a b j) := by
  simp [Matrix.mul_apply, colSwapMat]

private theorem two_var_syzygy {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v1 v2 p q : V →ₗ[ℂ] ℂ) {M1 M2 : V}
    (hM1 : v1 M1 = 1 ∧ v2 M1 = 0) (hM2 : v1 M2 = 0 ∧ v2 M2 = 1)
    (hZ : ∀ x : V, v1 x * p x + v2 x * q x = 0) :
    ∃ lam : ℂ, ∀ x : V, p x = lam * v2 x ∧ q x = -lam * v1 x := by
  have hp1 : p M1 = 0 := by have h := hZ M1; simp only [hM1.1, hM1.2] at h; linear_combination h
  have hq2 : q M2 = 0 := by have h := hZ M2; simp only [hM2.1, hM2.2] at h; linear_combination h
  let lam := p M2
  have hq1 : q M1 = -lam := by
    have h := hZ (M1 + M2)
    simp only [map_add, hM1.1, hM1.2, hM2.1, hM2.2, hp1, hq2] at h; linear_combination h
  refine ⟨lam, fun x => ⟨?_, ?_⟩⟩
  · have h := hZ (x + M1); have hx := hZ x
    simp only [map_add, hM1.1, hM1.2, hp1, hq1] at h; linear_combination h - hx
  · have h := hZ (x + M2); have hx := hZ x
    simp only [map_add, hM2.1, hM2.2, hq2] at h; linear_combination h - hx

private theorem mk_skew_rect_of_mu_ne_zero {n : ℕ} (hn : 5 ≤ n)
    {L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)} {μ lam3 p2 q1 : ℂ} (hμ : μ ≠ 0)
    (hV0 : ∀ M ∈ L, M 3 ⟨0, by omega⟩ = 0)
    (hY : ∀ M ∈ L, ∀ b : Fin n, 3 ≤ (b : ℕ) → M 3 b = 0)
    (hC0 : ∀ M ∈ L, M 1 ⟨0, by omega⟩ = μ * M 3 ⟨2, by omega⟩ ∧
      M 2 ⟨0, by omega⟩ = -μ * M 3 ⟨1, by omega⟩)
    (hC3 : ∀ M ∈ L, M 1 ⟨3, by omega⟩ = lam3 * M 3 ⟨2, by omega⟩ ∧
      M 2 ⟨3, by omega⟩ = -lam3 * M 3 ⟨1, by omega⟩)
    (hC4 : ∀ M ∈ L, ∀ b : Fin n, 4 ≤ (b : ℕ) → M 1 b = 0 ∧ M 2 b = 0)
    (h12 : ∀ M ∈ L, M 1 ⟨2, by omega⟩ = p2 * M 3 ⟨2, by omega⟩)
    (h21 : ∀ M ∈ L, M 2 ⟨1, by omega⟩ = q1 * M 3 ⟨1, by omega⟩)
    (hDiag : ∀ M ∈ L, M 1 ⟨1, by omega⟩ + q1 * M 3 ⟨2, by omega⟩ =
      M 2 ⟨2, by omega⟩ + p2 * M 3 ⟨1, by omega⟩)
    (hSurj : ∀ a b s : ℂ, ∃ M ∈ L,
      M 3 ⟨1, by omega⟩ = a ∧ M 3 ⟨2, by omega⟩ = b ∧
      M 1 ⟨1, by omega⟩ + q1 * M 3 ⟨2, by omega⟩ = s) :
    IsRowBorderedSkewThreeRect L := by
  let c0 : Fin n := ⟨0, by omega⟩; let c1 : Fin n := ⟨1, by omega⟩
  let c2 : Fin n := ⟨2, by omega⟩; let c3 : Fin n := ⟨3, by omega⟩
  let f : Fin n → ℂ := fun j =>
    if j = c1 then q1 / μ else if j = c2 then -p2 / μ else if j = c3 then -lam3 / μ else 0
  have hf0 : f c0 = 0 := by simp [f, Fin.ext_iff, c0, c1, c2, c3]
  let Q := rowShearMat c0 μ⁻¹ f
  have hQQi := rowShearMat_mul_inv c0 (inv_ne_zero hμ) f hf0
  have hQapp (M : Matrix (Fin 4) (Fin n) ℂ) (i : Fin 4) (j : Fin n) :
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) i j =
        if j = c0 then μ⁻¹ * M i c0 else M i j + f j * M i c0 := by
    rw [Matrix.one_mul]; exact mul_rowShearMat_apply M c0 μ⁻¹ f i j
  have hne10 : c1 ≠ c0 := by simp [Fin.ext_iff, c1, c0]
  have hne20 : c2 ≠ c0 := by simp [Fin.ext_iff, c2, c0]
  refine ⟨by omega, 1, Q, isUnit_one, ⟨⟨Q, _, hQQi, mul_eq_one_comm.mp hQQi⟩, rfl⟩,
    fun M hM => ?_, fun a b s => ?_⟩
  · refine ⟨fun i j hi hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hj0 : j ≠ c0 := fun h => by subst h; simp [c0] at hj
      rw [hQapp]; simp only [hj0, ↓reduceIte]
      by_cases hj3 : j = c3
      · subst hj3; rw [show f c3 = -lam3 / μ by simp [f, Fin.ext_iff, c1, c2, c3]]
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · simp at hi
        · rw [(hC3 M hM).1, (hC0 M hM).1]; field_simp [hμ]; ring
        · rw [(hC3 M hM).2, (hC0 M hM).2]; field_simp [hμ]; ring
        · rw [hY M hM c3 (le_refl 3), hV0 M hM]; ring
      · have hj4 : 4 ≤ (j : ℕ) := by have : (j : ℕ) ≠ 3 := fun h => hj3 (Fin.ext h); omega
        have hfj : f j = 0 := by
          simp [f, Fin.ext_iff, c1, c2, c3, show (j : ℕ) ≠ 1 by omega,
            show (j : ℕ) ≠ 2 by omega, show (j : ℕ) ≠ 3 by omega]
        rw [hfj, zero_mul, add_zero]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk]
        · simp at hi
        · exact (hC4 M hM j hj4).1
        · exact (hC4 M hM j hj4).2
        · exact hY M hM j (by omega)
    · change ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 1 c0 =
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 3 c2
      rw [hQapp, hQapp]; simp only [↓reduceIte, hne20]
      rw [(hC0 M hM).1, hV0 M hM, mul_zero, add_zero]; field_simp [hμ]; rfl
    · change ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 2 c0 =
        -((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 3 c1
      rw [hQapp, hQapp]; simp only [↓reduceIte, hne10]
      rw [(hC0 M hM).2, hV0 M hM, mul_zero, add_zero]; field_simp [hμ]; rfl
    · change ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 1 c1 =
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 2 c2
      rw [hQapp, hQapp]; simp only [hne10, hne20, ↓reduceIte,
        show f c1 = q1 / μ by simp [f], show f c2 = -p2 / μ by simp [f, Fin.ext_iff, c1, c2]]
      rw [(hC0 M hM).1, (hC0 M hM).2,
        show q1 / μ * (μ * M 3 c2) = q1 * M 3 c2 by field_simp [hμ],
        show -p2 / μ * (-μ * M 3 c1) = p2 * M 3 c1 by field_simp [hμ]]
      exact hDiag M hM
    · change ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 1 c2 = 0
      rw [hQapp]; simp only [hne20, ↓reduceIte,
        show f c2 = -p2 / μ by simp [f, Fin.ext_iff, c1, c2]]
      rw [h12 M hM, (hC0 M hM).1]; field_simp [hμ]; ring
    · change ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 2 c1 = 0
      rw [hQapp]; simp only [hne10, ↓reduceIte, show f c1 = q1 / μ by simp [f]]
      rw [h21 M hM, (hC0 M hM).2]; field_simp [hμ]; ring
    · change ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 3 c0 = 0
      rw [hQapp]; simp only [↓reduceIte]; rw [hV0 M hM, mul_zero]
  · obtain ⟨M, hM, h1, h2, h3⟩ := hSurj a b s
    refine ⟨M, hM, ?_, ?_, ?_⟩
    · change ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 3 c1 = a
      rw [hQapp]; simp only [hne10, ↓reduceIte]; rw [hV0 M hM, mul_zero, add_zero]; exact h1
    · change ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 3 c2 = b
      rw [hQapp]; simp only [hne20, ↓reduceIte]; rw [hV0 M hM, mul_zero, add_zero]; exact h2
    · change ((1 : Matrix (Fin 4) (Fin 4) ℂ) * M * Q) 1 c1 = s
      rw [hQapp]; simp only [hne10, ↓reduceIte, show f c1 = q1 / μ by simp [f]]
      rw [(hC0 M hM).1, show q1 / μ * (μ * M 3 c2) = q1 * M 3 c2 by field_simp [hμ]]; exact h3

/-- Column operation for the `dim v(L) = 2` branch: a column swap and shear make
`(M Q) 1 3 = λ₃ M 3 2`, `(M Q) 2 3 = -λ₃ M 3 1`, and clear rows `1, 2` beyond column `3`. -/
private lemma exists_colOp_four_by_ge_five {n : ℕ} (hn : 5 ≤ n)
    (L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ))
    (lam : {j : Fin n // 3 ≤ (j : ℕ)} → ℂ)
    (hlam : ∀ b : {j : Fin n // 3 ≤ (j : ℕ)}, ∀ M ∈ L,
      M 1 b.val = lam b * M 3 ⟨2, by omega⟩ ∧ M 2 b.val = -lam b * M 3 ⟨1, by omega⟩) :
    ∃ (Q Qinv : Matrix (Fin n) (Fin n) ℂ) (lam3 : ℂ),
      Q * Qinv = 1 ∧ Qinv * Q = 1 ∧ diag3Mat4 n * Q = diag3Mat4 n ∧
      (∀ M : Matrix (Fin 4) (Fin n) ℂ, ∀ j : Fin n, (j : ℕ) < 3 →
        ∀ i, (M * Q) i j = M i j) ∧
      (∀ M ∈ L, (M * Q) 1 ⟨3, by omega⟩ = lam3 * M 3 ⟨2, by omega⟩ ∧
        (M * Q) 2 ⟨3, by omega⟩ = -lam3 * M 3 ⟨1, by omega⟩) ∧
      (∀ M ∈ L, ∀ b : Fin n, 4 ≤ (b : ℕ) → (M * Q) 1 b = 0 ∧ (M * Q) 2 b = 0) := by
  let c3 : Fin n := ⟨3, by omega⟩
  by_cases hall : ∀ b : {j : Fin n // 3 ≤ (j : ℕ)}, lam b = 0
  · exact ⟨1, 1, 0, Matrix.mul_one 1, Matrix.mul_one 1, Matrix.mul_one _,
      fun _ _ _ _ => by simp,
      fun M hM => by
        have h := hlam ⟨c3, le_refl 3⟩ M hM
        rw [hall ⟨c3, le_refl 3⟩] at h; simpa using h,
      fun M hM b hb => by
        have h := hlam ⟨b, by omega⟩ M hM; rw [hall ⟨b, by omega⟩] at h; simpa using h⟩
  · push Not at hall; obtain ⟨⟨b0, hb0⟩, hlb0⟩ := hall
    let σ : Equiv.Perm (Fin n) := Equiv.swap c3 b0
    let Psw := colSwapMat c3 b0
    have hPsw2 : Psw * Psw = 1 := colSwapMat_sq c3 b0
    have hσlt {j : Fin n} (hj : (j : ℕ) < 3) : σ j = j :=
      Equiv.swap_apply_of_ne_of_ne (fun e => by subst e; simp [c3] at hj)
        (fun e => by subst e; omega)
    have hσge {j : Fin n} (hj : 3 ≤ (j : ℕ)) : 3 ≤ (σ j : ℕ) := by
      by_cases h1 : j = c3; · rw [h1, Equiv.swap_apply_left]; exact hb0
      by_cases h2 : j = b0; · rw [h2, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hj
    have hc3ge : 3 ≤ (σ c3 : ℕ) := hσge (j := c3) (le_refl 3)
    have hl'3 : lam ⟨σ c3, hc3ge⟩ ≠ 0 := by
      have h : (⟨σ c3, hc3ge⟩ : {j : Fin n // 3 ≤ (j : ℕ)}) = ⟨b0, hb0⟩ :=
        Subtype.ext (Equiv.swap_apply_left c3 b0)
      rwa [h]
    let cf (j : Fin n) : ℂ :=
      if hj : 4 ≤ (j : ℕ) then -lam ⟨σ j, hσge (by omega)⟩ / lam ⟨σ c3, hc3ge⟩
      else 0
    have hcf3 : cf c3 = 0 := by simp [cf, c3]
    let Qsh := rowShearMat c3 1 cf
    have hsh1 := rowShearMat_mul_inv c3 one_ne_zero cf hcf3
    have hE3ge (i : Fin 4) {j : Fin n} (hj : 3 ≤ (j : ℕ)) : diag3Mat4 n i j = 0 := by
      simp only [diag3Mat4, Matrix.of_apply,
        show ¬((i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3) by omega, ↓reduceIte]
    refine ⟨Psw * Qsh, rowShearMat c3 1⁻¹ (fun j => -1⁻¹ * cf j) * Psw,
      lam ⟨σ c3, hc3ge⟩,
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qsh, hsh1, Matrix.one_mul, hPsw2],
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Psw, hPsw2, Matrix.one_mul,
        mul_eq_one_comm.mp hsh1],
      Matrix.ext fun i j => by
        rw [← Matrix.mul_assoc, mul_rowShearMat_apply]; split_ifs with hj3
        · subst hj3; rw [one_mul, mul_colSwapMat_apply, hE3ge i hc3ge, hE3ge i (le_refl 3)]
        · rw [mul_colSwapMat_apply, mul_colSwapMat_apply, hE3ge i hc3ge, mul_zero, add_zero]
          by_cases hj : (j : ℕ) < 3
          · rw [hσlt hj]
          · rw [hE3ge i (hσge (j := j) (by omega)), hE3ge i (by omega)],
      fun M j hj i => by
        have hj3 : j ≠ c3 := fun e => by subst e; simp [c3] at hj
        rw [← Matrix.mul_assoc, mul_rowShearMat_apply]
        simp only [hj3, ↓reduceIte, show cf j = 0 by simp [cf]; omega, zero_mul, add_zero]
        rw [mul_colSwapMat_apply, hσlt hj],
      fun M hM => by
        rw [← Matrix.mul_assoc, mul_rowShearMat_apply, mul_rowShearMat_apply]
        simp only [one_mul]
        rw [mul_colSwapMat_apply, mul_colSwapMat_apply]
        exact hlam ⟨σ c3, hc3ge⟩ M hM,
      fun M hM b hb => by
        have hb3 : b ≠ c3 := fun e => by subst e; simp [c3] at hb
        rw [← Matrix.mul_assoc, mul_rowShearMat_apply, mul_rowShearMat_apply]
        simp only [hb3, ↓reduceIte]
        rw [mul_colSwapMat_apply, mul_colSwapMat_apply, mul_colSwapMat_apply,
          mul_colSwapMat_apply]
        have h1 := hlam ⟨σ b, hσge (j := b) (by omega)⟩ M hM
        have h2 := hlam ⟨σ c3, hc3ge⟩ M hM
        change M 1 (σ b) + cf b * M 1 (σ c3) = 0 ∧ M 2 (σ b) + cf b * M 2 (σ c3) = 0
        rw [h1.1, h1.2, h2.1, h2.2]; simp only [cf, hb, ↓reduceDIte]
        exact ⟨by field_simp [hl'3]; ring, by field_simp [hl'3]; ring⟩⟩

/-- The degenerate case `μ = λ₃ = 0` of the `dim v(L) = 2` branch: `L` is
`(n - 2, 1)`-compressed. -/
private lemma compressed_four_by_ge_five_of_mu_lam3_zero {n : ℕ} (hn : 5 ≤ n)
    (L L₁ : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)) {Qcol Qcoli : Matrix (Fin n) (Fin n) ℂ}
    (hQiQ : Qcoli * Qcol = 1) (hMQ : ∀ M ∈ L, M * Qcol ∈ L₁) {μ lam3 : ℂ}
    (hBoth0 : μ = 0 ∧ lam3 = 0)
    (hμ : ∀ M ∈ L₁, M 1 ⟨0, by omega⟩ = μ * M 3 ⟨2, by omega⟩ ∧
      M 2 ⟨0, by omega⟩ = -μ * M 3 ⟨1, by omega⟩)
    (hC3₁ : ∀ M ∈ L₁, M 1 ⟨3, by omega⟩ = lam3 * M 3 ⟨2, by omega⟩ ∧
      M 2 ⟨3, by omega⟩ = -lam3 * M 3 ⟨1, by omega⟩)
    (hC4₁ : ∀ M ∈ L₁, ∀ {b : Fin n}, 4 ≤ (b : ℕ) → M 1 b = 0 ∧ M 2 b = 0)
    (hV0₁ : ∀ M ∈ L₁, M 3 ⟨0, by omega⟩ = 0)
    (hY₁ : ∀ M ∈ L₁, ∀ {b : Fin n}, 3 ≤ (b : ℕ) → M 3 b = 0) :
    ∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin 4 → ℂ)),
      finrank ℂ V = n - 2 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ L, ∀ v ∈ V, M *ᵥ v ∈ W := by
  let c0 : Fin n := ⟨0, by omega⟩; let c1 : Fin n := ⟨1, by omega⟩
  let c2 : Fin n := ⟨2, by omega⟩; let c3 : Fin n := ⟨3, by omega⟩
  let c4 : Fin n := ⟨4, by omega⟩
  let f12 : (Fin n → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    ⟨⟨fun v => ![v c1, v c2], fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp⟩
  have hV1 : finrank ℂ (ker f12) = n - 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker f12
    have hne12 : c1 ≠ c2 := by simp [Fin.ext_iff, c1, c2]
    rw [LinearMap.range_eq_top.mpr fun w => ⟨w 0 • Pi.single c1 1 + w 1 • Pi.single c2 1,
      funext fun i => by fin_cases i <;> simp [f12, Pi.single_eq_of_ne hne12,
        Pi.single_eq_of_ne hne12.symm]⟩,
      finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hr; omega
  refine ⟨(ker f12).map Qcol.mulVecLin, ℂ ∙ (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ),
    (Submodule.equivMapOfInjective _ (fun _ _ h => by
      simpa [Matrix.mulVec_mulVec, hQiQ] using
        congrArg (Qcoli *ᵥ ·) h) _).symm.finrank_eq.trans hV1,
    finrank_span_singleton fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0),
    fun M hM _ ⟨v, hv, hEq⟩ => Submodule.mem_span_singleton.mpr
      ⟨(M *ᵥ (Qcol *ᵥ v)) 0, funext fun i => ?_⟩⟩
  rw [← hEq]; have hv' := congrFun (mem_ker.mp hv)
  have hv1 : v c1 = 0 := hv' 0; have hv2 : v c2 = 0 := hv' 1
  by_cases hi0 : i = 0; · subst hi0; simp
  simp only [Pi.smul_apply, Pi.single_eq_of_ne hi0, smul_zero, Matrix.mulVecLin_apply]
  rw [Matrix.mulVec_mulVec]; simp only [Matrix.mulVec, dotProduct]; symm
  have hMQ : M * Qcol ∈ L₁ := hMQ M hM
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj1 : j = c1; · rw [hj1, hv1, mul_zero]
  by_cases hj2 : j = c2; · rw [hj2, hv2, mul_zero]
  have hj' : (j : ℕ) = 0 ∨ (j : ℕ) = 3 ∨ 4 ≤ (j : ℕ) := by
    have : (j : ℕ) ≠ 1 := fun h => hj1 (Fin.ext h)
    have : (j : ℕ) ≠ 2 := fun h => hj2 (Fin.ext h); omega
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact absurd rfl hi0
  · rcases hj' with h0 | h3 | h4
    · rw [show j = c0 from Fin.ext h0, (hμ _ hMQ).1, hBoth0.1, zero_mul, zero_mul]
    · rw [show j = c3 from Fin.ext h3, (hC3₁ _ hMQ).1, hBoth0.2, zero_mul, zero_mul]
    · rw [(hC4₁ _ hMQ (b := j) h4).1, zero_mul]
  · rcases hj' with h0 | h3 | h4
    · rw [show j = c0 from Fin.ext h0, (hμ _ hMQ).2, hBoth0.1, neg_zero, zero_mul, zero_mul]
    · rw [show j = c3 from Fin.ext h3, (hC3₁ _ hMQ).2, hBoth0.2, neg_zero, zero_mul, zero_mul]
    · rw [(hC4₁ _ hMQ (b := j) h4).2, zero_mul]
  · rcases hj' with h0 | h3 | h4
    · rw [show j = c0 from Fin.ext h0, hV0₁ _ hMQ, zero_mul]
    · rw [show j = c3 from Fin.ext h3, hY₁ _ hMQ (b := c3) (le_refl 3), zero_mul]
    · rw [hY₁ _ hMQ (b := j) (by omega), zero_mul]

/-- The cubic identity of the `dim v(L) = 2` branch when `(μ, λ₃) ≠ 0`. -/
private lemma cubic_eq_zero_four_by_ge_five {n : ℕ} (hn : 5 ≤ n)
    (L₁ : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ))
    (hRank₁ : ∀ M ∈ L₁, finrank ℂ (range M.mulVecLin) ≤ 3) {μ lam3 : ℂ}
    (hBoth0 : ¬(μ = 0 ∧ lam3 = 0))
    (hμ : ∀ M ∈ L₁, M 1 ⟨0, by omega⟩ = μ * M 3 ⟨2, by omega⟩ ∧
      M 2 ⟨0, by omega⟩ = -μ * M 3 ⟨1, by omega⟩)
    (hC3₁ : ∀ M ∈ L₁, M 1 ⟨3, by omega⟩ = lam3 * M 3 ⟨2, by omega⟩ ∧
      M 2 ⟨3, by omega⟩ = -lam3 * M 3 ⟨1, by omega⟩)
    (hC4₁ : ∀ M ∈ L₁, ∀ {b : Fin n}, 4 ≤ (b : ℕ) → M 1 b = 0 ∧ M 2 b = 0)
    (hV0₁ : ∀ M ∈ L₁, M 3 ⟨0, by omega⟩ = 0)
    (hY₁ : ∀ M ∈ L₁, ∀ {b : Fin n}, 3 ≤ (b : ℕ) → M 3 b = 0)
    {Mu : Matrix (Fin 4) (Fin n) ℂ} (hMu : Mu ∈ L₁) (hMu0 : Mu 0 ⟨4, by omega⟩ ≠ 0) :
    ∀ Z : L₁, Z.val 2 ⟨1, by omega⟩ * (Z.val 3 ⟨2, by omega⟩) ^ 2 +
      (Z.val 1 ⟨1, by omega⟩ - Z.val 2 ⟨2, by omega⟩) * Z.val 3 ⟨2, by omega⟩ *
        Z.val 3 ⟨1, by omega⟩ - Z.val 1 ⟨2, by omega⟩ * (Z.val 3 ⟨1, by omega⟩) ^ 2 = 0 := by
  let c0 : Fin n := ⟨0, by omega⟩; let c1 : Fin n := ⟨1, by omega⟩
  let c2 : Fin n := ⟨2, by omega⟩; let c3 : Fin n := ⟨3, by omega⟩
  let c4 : Fin n := ⟨4, by omega⟩
  let ev₁ (r : Fin 4) (c : Fin n) : L₁ →ₗ[ℂ] ℂ :=
    ⟨⟨fun Z => Z.val r c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let ck : Fin n := if μ ≠ 0 then c0 else c3
  let γ : ℂ := if μ ≠ 0 then μ else lam3
  have hγ : γ ≠ 0 := by
    dsimp only [γ]; split_ifs with h
    · exact h
    · exact fun h2 => hBoth0 ⟨not_not.mp h, h2⟩
  have hck (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) :
      M 1 ck = γ * M 3 c2 ∧ M 2 ck = -γ * M 3 c1 ∧ M 3 ck = 0 := by
    dsimp only [ck, γ]; split_ifs
    · exact ⟨(hμ M hM).1, (hμ M hM).2, hV0₁ M hM⟩
    · exact ⟨(hC3₁ M hM).1, (hC3₁ M hM).2, hY₁ M hM (b := c3) (le_refl 3)⟩
  have hProd := eq_zero_of_lin_mul_cubic_eq_zero (ev₁ 0 c4) ⟨⟨Mu, hMu⟩, hMu0⟩
    (fun Z : L₁ => γ * (Z.val 2 c1 * (Z.val 3 c2) ^ 2 +
      (Z.val 1 c1 - Z.val 2 c2) * Z.val 3 c2 * Z.val 3 c1 - Z.val 1 c2 * (Z.val 3 c1) ^ 2))
    (fun X Y =>
      ⟨γ * (X.val 2 c1 * (X.val 3 c2) ^ 2 + (X.val 1 c1 - X.val 2 c2) * X.val 3 c2 * X.val 3 c1 -
          X.val 1 c2 * (X.val 3 c1) ^ 2),
       γ * (Y.val 2 c1 * (X.val 3 c2) ^ 2 + 2 * X.val 2 c1 * X.val 3 c2 * Y.val 3 c2 +
          (Y.val 1 c1 - Y.val 2 c2) * X.val 3 c2 * X.val 3 c1 +
          (X.val 1 c1 - X.val 2 c2) * (X.val 3 c2 * Y.val 3 c1 + Y.val 3 c2 * X.val 3 c1) -
          Y.val 1 c2 * (X.val 3 c1) ^ 2 - 2 * X.val 1 c2 * X.val 3 c1 * Y.val 3 c1),
       γ * (X.val 2 c1 * (Y.val 3 c2) ^ 2 + 2 * Y.val 2 c1 * X.val 3 c2 * Y.val 3 c2 +
          (X.val 1 c1 - X.val 2 c2) * Y.val 3 c2 * Y.val 3 c1 +
          (Y.val 1 c1 - Y.val 2 c2) * (X.val 3 c2 * Y.val 3 c1 + Y.val 3 c2 * X.val 3 c1) -
          X.val 1 c2 * (Y.val 3 c1) ^ 2 - 2 * Y.val 1 c2 * X.val 3 c1 * Y.val 3 c1),
       γ * (Y.val 2 c1 * (Y.val 3 c2) ^ 2 + (Y.val 1 c1 - Y.val 2 c2) * Y.val 3 c2 * Y.val 3 c1 -
          Y.val 1 c2 * (Y.val 3 c1) ^ 2), fun t => by simp; ring⟩) fun Z => by
      have hdet := submatrix_four_det_eq_zero_of_rank_le_three_rect (hRank₁ Z.val Z.property)
        id ![ck, c1, c2, c4]
      rw [det_fin_four_row3] at hdet
      obtain ⟨hk1, hk2, hk3⟩ := hck Z.val Z.property
      simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hk1, hk2, hk3, (hC4₁ Z.val Z.property (b := c4) (le_refl 4)).1,
        (hC4₁ Z.val Z.property (b := c4) (le_refl 4)).2,
        hY₁ Z.val Z.property (b := c4) (by simp [c4])] at hdet
      change Z.val 0 c4 * (γ * (Z.val 2 c1 * (Z.val 3 c2) ^ 2 +
        (Z.val 1 c1 - Z.val 2 c2) * Z.val 3 c2 * Z.val 3 c1 - Z.val 1 c2 * (Z.val 3 c1) ^ 2)) = 0
      linear_combination -hdet
  exact fun Z => (mul_eq_zero.mp (hProd Z)).resolve_left hγ

/-- The `dim v(L) = 2` branch of the `4 × n` (`n ≥ 5`) kernel-free rank-`≤ 3` classification:
if `diag(1, 1, 1, 0) ∈ L`, `M 3 0 = 0` on `L`, and `(M 3 1, M 3 2) : L → ℂ²` is surjective,
then `L` is either `(n - 2, 1)`-compressed or satisfies `IsRowBorderedSkewThreeRect L`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem rank_le_three_four_by_ge_five_dim_v_two {n : ℕ} (hn : 5 ≤ n)
    (L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ))
    (hE₃ : (Matrix.of fun (i : Fin 4) (j : Fin n) =>
      if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0) ∈ L)
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ L, M *ᵥ x = 0) → x = 0)
    (hRank : ∀ M ∈ L, finrank ℂ (range M.mulVecLin) ≤ 3)
    (hV0 : ∀ M ∈ L, M 3 ⟨0, by omega⟩ = 0)
    {M1 M2 : Matrix (Fin 4) (Fin n) ℂ} (hM1 : M1 ∈ L) (hM2 : M2 ∈ L)
    (hM1v : M1 3 ⟨1, by omega⟩ = 1 ∧ M1 3 ⟨2, by omega⟩ = 0)
    (hM2v : M2 3 ⟨1, by omega⟩ = 0 ∧ M2 3 ⟨2, by omega⟩ = 1) :
    (∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin 4 → ℂ)),
      finrank ℂ V = n - 2 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ L, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    IsRowBorderedSkewThreeRect L := by
  let c0 : Fin n := ⟨0, by omega⟩; let c1 : Fin n := ⟨1, by omega⟩
  let c2 : Fin n := ⟨2, by omega⟩; let c3 : Fin n := ⟨3, by omega⟩
  let c4 : Fin n := ⟨4, by omega⟩
  let ev (r : Fin 4) (c : Fin n) : L →ₗ[ℂ] ℂ :=
    ⟨⟨fun Z => Z.val r c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hLam : ∀ b : Fin n, 3 ≤ (b : ℕ) → ∃ lam : ℂ,
      ∀ M ∈ L, M 1 b = lam * M 3 c2 ∧ M 2 b = -lam * M 3 c1 := fun b hb => by
    obtain ⟨lam, hlam⟩ := two_var_syzygy (ev 3 c1) (ev 3 c2) (ev 1 b) (ev 2 b)
      (M1 := ⟨M1, hM1⟩) (M2 := ⟨M2, hM2⟩) hM1v hM2v fun Z => by
        have hvu := (diag3_block_identities_four_rect (by omega) hE₃ hRank Z.property hb).2.1
        rw [hV0 Z.val Z.property, zero_mul, zero_add] at hvu; exact hvu
    exact ⟨lam, fun M hM => hlam ⟨M, hM⟩⟩
  choose lam hlam using fun b : {j : Fin n // 3 ≤ (j : ℕ)} => hLam b.val b.property
  obtain ⟨Qcol, Qcoli, lam3, hQQi, hQiQ, hE3Q, hQlt, hQc3, hQc4⟩ :=
    exists_colOp_four_by_ge_five hn L lam hlam
  let rMap : Matrix (Fin 4) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin n) ℂ :=
    ⟨⟨fun M => M * Qcol, fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩
  let L₁ := L.map rMap
  have hNoR₁ : ∀ x : Fin n → ℂ, (∀ M ∈ L₁, M *ᵥ x = 0) → x = 0 := fun x hx => by
    have hQx : Qcol *ᵥ x = 0 := hNoR (Qcol *ᵥ x) fun M hM => by
      simpa [Matrix.mulVec_mulVec] using hx (M * Qcol) ⟨M, hM, rfl⟩
    simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qcoli *ᵥ ·) hQx
  have hRank₁ : ∀ M ∈ L₁, finrank ℂ (range M.mulVecLin) ≤ 3 := by
    rintro _ ⟨B, hB, rfl⟩
    exact (finrank_mono (show range (B * Qcol).mulVecLin ≤ range B.mulVecLin by
      rintro _ ⟨v, rfl⟩
      exact ⟨Qcol *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩)).trans (hRank B hB)
  have hE₃₁ : diag3Mat4 n ∈ L₁ := ⟨diag3Mat4 n, hE₃, hE3Q⟩
  have hY₁ (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) {b : Fin n} (hb : 3 ≤ (b : ℕ)) :
      M 3 b = 0 := (diag3_block_identities_four_rect (by omega) hE₃₁ hRank₁ hM hb).1
  have hV0₁ (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) : M 3 c0 = 0 := by
    obtain ⟨B, hB, rfl⟩ := hM; rw [show rMap B 3 c0 = B 3 c0 from hQlt B c0 (by simp [c0]) 3]
    exact hV0 B hB
  have hC3₁ (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) :
      M 1 c3 = lam3 * M 3 c2 ∧ M 2 c3 = -lam3 * M 3 c1 := by
    obtain ⟨B, hB, rfl⟩ := hM
    simpa [rMap, hQlt B c1 (by simp [c1]) 3, hQlt B c2 (by simp [c2]) 3] using hQc3 B hB
  have hC4₁ (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) {b : Fin n}
      (hb : 4 ≤ (b : ℕ)) : M 1 b = 0 ∧ M 2 b = 0 := by
    obtain ⟨B, hB, rfl⟩ := hM; exact hQc4 B hB b hb
  let M1' := M1 * Qcol; let M2' := M2 * Qcol
  have hM1' : M1' ∈ L₁ := ⟨M1, hM1, rfl⟩; have hM2' : M2' ∈ L₁ := ⟨M2, hM2, rfl⟩
  have hM1'v : M1' 3 c1 = 1 ∧ M1' 3 c2 = 0 := by
    simpa [M1', hQlt M1 c1 (by simp [c1]), hQlt M1 c2 (by simp [c2])] using hM1v
  have hM2'v : M2' 3 c1 = 0 ∧ M2' 3 c2 = 1 := by
    simpa [M2', hQlt M2 c1 (by simp [c1]), hQlt M2 c2 (by simp [c2])] using hM2v
  obtain ⟨Mu, hMu, hMu0⟩ : ∃ M ∈ L₁, M 0 c4 ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hNoR₁ (Pi.single c4 1) fun M hM => funext fun i => by
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact h M hM
      · exact (hC4₁ M hM (b := c4) (le_refl 4)).1
      · exact (hC4₁ M hM (b := c4) (le_refl 4)).2
      · exact hY₁ M hM (b := c4) (by simp [c4])
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 c4)
  let ev₁ (r : Fin 4) (c : Fin n) : L₁ →ₗ[ℂ] ℂ :=
    ⟨⟨fun Z => Z.val r c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, ∀ M ∈ L₁,
      M 1 c0 = μ * M 3 c2 ∧ M 2 c0 = -μ * M 3 c1 := by
    have hQuad : ∀ Z : L₁, Z.val 3 c1 * Z.val 1 c0 + Z.val 3 c2 * Z.val 2 c0 = 0 :=
      eq_zero_of_lin_mul_cubic_eq_zero (ev₁ 0 c4) ⟨⟨Mu, hMu⟩, hMu0⟩ _ (fun X Y =>
        ⟨X.val 3 c1 * X.val 1 c0 + X.val 3 c2 * X.val 2 c0,
         X.val 3 c1 * Y.val 1 c0 + Y.val 3 c1 * X.val 1 c0 + X.val 3 c2 * Y.val 2 c0 +
           Y.val 3 c2 * X.val 2 c0,
         Y.val 3 c1 * Y.val 1 c0 + Y.val 3 c2 * Y.val 2 c0, 0, fun t => by simp; ring⟩) fun Z => by
        have hvxu :=
          (diag3_block_identities_four_rect (by omega) hE₃₁ hRank₁ Z.property (b := c4)
            (by simp [c4])).2.2
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero,
          Fin.castSucc_one, Fin.reduceCastSucc] at hvxu
        rw [hV0₁ Z.val Z.property, (hC4₁ Z.val Z.property (b := c4) (le_refl 4)).1,
          (hC4₁ Z.val Z.property (b := c4) (le_refl 4)).2] at hvxu
        change Z.val 0 c4 * (Z.val 3 c1 * Z.val 1 c0 + Z.val 3 c2 * Z.val 2 c0) = 0
        linear_combination hvxu
    obtain ⟨μ, hμ'⟩ := two_var_syzygy (ev₁ 3 c1) (ev₁ 3 c2) (ev₁ 1 c0) (ev₁ 2 c0)
      (M1 := ⟨M1', hM1'⟩) (M2 := ⟨M2', hM2'⟩) hM1'v hM2'v hQuad
    exact ⟨μ, fun M hM => hμ' ⟨M, hM⟩⟩
  by_cases hBoth0 : μ = 0 ∧ lam3 = 0
  · left
    exact compressed_four_by_ge_five_of_mu_lam3_zero hn L L₁ hQiQ
      (fun M hM => show M * Qcol ∈ L₁ from ⟨M, hM, rfl⟩) hBoth0 hμ hC3₁
      (fun M hM _ hb => hC4₁ M hM hb) hV0₁ (fun M hM _ hb => hY₁ M hM hb)
  · right
    refine IsRowBorderedSkewThreeRect.of_mul_left_right isUnit_one
      ⟨⟨Qcol, Qcoli, hQQi, hQiQ⟩, rfl⟩ (L' := L₁) (fun M => by
        simp only [L₁, Submodule.mem_map, rMap, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.one_mul]) ?_
    have hCub := cubic_eq_zero_four_by_ge_five hn L₁ hRank₁ hBoth0 hμ hC3₁
      (fun M hM _ hb => hC4₁ M hM hb) hV0₁ (fun M hM _ hb => hY₁ M hM hb) hMu hMu0
    let N0 : L₁ :=
      ⟨M2' - M2' 2 c2 • diag3Mat4 n, L₁.sub_mem hM2' (L₁.smul_mem _ hE₃₁)⟩
    let N1 : L₁ :=
      ⟨M1' - M1' 1 c1 • diag3Mat4 n, L₁.sub_mem hM1' (L₁.smul_mem _ hE₃₁)⟩
    have hN0 : ev₁ 3 c2 N0 = 1 ∧ ev₁ 3 c1 N0 = 0 ∧ ev₁ 2 c2 N0 = 0 :=
      ⟨by change M2' 3 c2 - M2' 2 c2 * diag3Mat4 n 3 c2 = 1; rw [hM2'v.2]; simp [diag3Mat4],
       by change M2' 3 c1 - M2' 2 c2 * diag3Mat4 n 3 c1 = 0; rw [hM2'v.1]; simp [diag3Mat4],
       by change M2' 2 c2 - M2' 2 c2 * diag3Mat4 n 2 c2 = 0; simp [diag3Mat4, c2]⟩
    have hN1 : ev₁ 3 c2 N1 = 0 ∧ ev₁ 3 c1 N1 = 1 ∧ ev₁ 1 c1 N1 = 0 :=
      ⟨by change M1' 3 c2 - M1' 1 c1 * diag3Mat4 n 3 c2 = 0; rw [hM1'v.2]; simp [diag3Mat4],
       by change M1' 3 c1 - M1' 1 c1 * diag3Mat4 n 3 c1 = 1; rw [hM1'v.1]; simp [diag3Mat4],
       by change M1' 1 c1 - M1' 1 c1 * diag3Mat4 n 1 c1 = 0; simp [diag3Mat4, c1]⟩
    obtain ⟨⟨h21_0, h12_1, hq1_eq, hp2_eq⟩, hKer⟩ :=
      cubic_skew_two_var (ev₁ 2 c2) (ev₁ 1 c2) (ev₁ 2 c1) (ev₁ 1 c1)
        (ev₁ 3 c2) (ev₁ 3 c1) hN0 hN1 hCub
    let q1 : ℂ := N1.val 2 c1; let p2 : ℂ := N0.val 1 c2
    have hN0_11 : N0.val 1 c1 = -q1 := by
      change ev₁ 2 c1 N1 + ev₁ 1 c1 N0 = 0 at hq1_eq; linear_combination hq1_eq
    have hN1_22 : N1.val 2 c2 = -p2 := by
      change ev₁ 2 c2 N1 + ev₁ 1 c2 N0 = 0 at hp2_eq; linear_combination hp2_eq
    have hCoord (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) :
        M 1 c2 = p2 * M 3 c2 ∧ M 2 c1 = q1 * M 3 c1 ∧
        M 1 c1 + q1 * M 3 c2 = M 2 c2 + p2 * M 3 c1 := by
      let K : L₁ := ⟨M, hM⟩ - M 3 c2 • N0 - M 3 c1 • N1
      obtain ⟨hK21, hK12, hKeq⟩ := hKer K
        (by rw [map_sub, map_sub, map_smul, map_smul, hN0.1, hN1.1]
            change M 3 c2 - M 3 c2 • 1 - M 3 c1 • 0 = 0; simp)
        (by rw [map_sub, map_sub, map_smul, map_smul, hN0.2.1, hN1.2.1]
            change M 3 c1 - M 3 c2 • 0 - M 3 c1 • 1 = 0; simp)
      change K.val 2 c1 = 0 at hK21; change K.val 1 c2 = 0 at hK12
      change K.val 1 c1 = K.val 2 c2 at hKeq
      simp only [K, AddSubgroupClass.coe_sub, SetLike.val_smul, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, show N1.val 1 c2 = 0 from h12_1, show N0.val 2 c1 = 0 from h21_0,
        show N1.val 1 c1 = 0 from hN1.2.2, show N0.val 2 c2 = 0 from hN0.2.2, hN0_11, hN1_22]
        at hK21 hK12 hKeq
      exact ⟨by linear_combination hK12, by linear_combination hK21, by linear_combination hKeq⟩
    have hSurj (a b s : ℂ) :
        ∃ M ∈ L₁, M 3 c1 = a ∧ M 3 c2 = b ∧ M 1 c1 + q1 * M 3 c2 = s := by
      let M := a • N1.val + b • N0.val + s • diag3Mat4 n
      refine ⟨M, L₁.add_mem (L₁.add_mem (L₁.smul_mem a N1.property) (L₁.smul_mem b N0.property))
        (L₁.smul_mem s hE₃₁), ?_, ?_, ?_⟩
      · simp [M, diag3Mat4, c1, show N1.val 3 c1 = 1 from hN1.2.1,
          show N0.val 3 c1 = 0 from hN0.2.1]
      · simp [M, diag3Mat4, c2, show N1.val 3 c2 = 0 from hN1.1, show N0.val 3 c2 = 1 from hN0.1]
      · simp [M, diag3Mat4, c1, c2, show N1.val 1 c1 = 0 from hN1.2.2, hN0_11,
          show N1.val 3 c2 = 0 from hN1.1, show N0.val 3 c2 = 1 from hN0.1]; ring
    by_cases hμ0 : μ ≠ 0
    · exact mk_skew_rect_of_mu_ne_zero hn hμ0 hV0₁ (fun M hM b hb => hY₁ M hM hb) hμ hC3₁
        (fun M hM b hb => hC4₁ M hM hb) (fun M hM => (hCoord M hM).1)
        (fun M hM => (hCoord M hM).2.1) (fun M hM => (hCoord M hM).2.2) hSurj
    · push Not at hμ0
      have hlam3 : lam3 ≠ 0 := fun h => hBoth0 ⟨hμ0, h⟩
      let σ : Equiv.Perm (Fin n) := Equiv.swap c0 c3
      let Psw := colSwapMat c0 c3
      have hPsw2 : Psw * Psw = 1 := colSwapMat_sq c0 c3
      have hσ1 : σ c1 = c1 := Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, c1, c0])
        (by simp [Fin.ext_iff, c1, c3])
      have hσ2 : σ c2 = c2 := Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, c2, c0])
        (by simp [Fin.ext_iff, c2, c3])
      have hσge4 {b : Fin n} (hb : 4 ≤ (b : ℕ)) : σ b = b :=
        Equiv.swap_apply_of_ne_of_ne (fun e => by subst e; simp [c0] at hb)
          (fun e => by subst e; simp [c3] at hb)
      let swMap : Matrix (Fin 4) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin n) ℂ :=
        ⟨⟨fun M => M * Psw, fun _ _ => Matrix.add_mul _ _ _⟩,
          fun _ _ => Matrix.smul_mul _ _ _⟩
      have hSw (M : Matrix (Fin 4) (Fin n) ℂ) (i : Fin 4) (j : Fin n) :
          swMap M i j = M i (σ j) := mul_colSwapMat_apply M c0 c3 i j
      refine IsRowBorderedSkewThreeRect.of_mul_left_right isUnit_one
        ⟨⟨Psw, Psw, hPsw2, hPsw2⟩, rfl⟩ (L' := L₁.map swMap) (fun M => by
          simp only [Submodule.mem_map, swMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mul]) ?_
      refine mk_skew_rect_of_mu_ne_zero (lam3 := 0) (p2 := p2) (q1 := q1) hn hlam3
        (by rintro _ ⟨M, hM, rfl⟩; rw [hSw, show σ c0 = c3 from Equiv.swap_apply_left c0 c3]
            exact hY₁ M hM (b := c3) (le_refl 3))
        (by rintro _ ⟨M, hM, rfl⟩ b hb; rw [hSw]
            by_cases hb3 : b = c3
            · subst hb3; rw [show σ c3 = c0 from Equiv.swap_apply_right c0 c3]; exact hV0₁ M hM
            · rw [hσge4 (by have : (b : ℕ) ≠ 3 := fun h => hb3 (Fin.ext h); omega)]
              exact hY₁ M hM hb)
        (by rintro _ ⟨M, hM, rfl⟩; rw [hSw, hSw, hSw, hSw, hσ1, hσ2,
              show σ c0 = c3 from Equiv.swap_apply_left c0 c3]; exact hC3₁ M hM)
        (by rintro _ ⟨M, hM, rfl⟩; rw [hSw, hSw, hSw, hSw,
              show σ c3 = c0 from Equiv.swap_apply_right c0 c3, (hμ M hM).1, (hμ M hM).2, hμ0]
            simp)
        (by rintro _ ⟨M, hM, rfl⟩ b hb; rw [hSw, hSw, hσge4 hb]; exact hC4₁ M hM hb)
        (by rintro _ ⟨M, hM, rfl⟩; rw [hSw, hSw, hσ2]; exact (hCoord M hM).1)
        (by rintro _ ⟨M, hM, rfl⟩; rw [hSw, hSw, hσ1]; exact (hCoord M hM).2.1)
        (by rintro _ ⟨M, hM, rfl⟩; rw [hSw, hSw, hSw, hSw, hσ1, hσ2]; exact (hCoord M hM).2.2)
        (fun a b s => by
          obtain ⟨M, hM, h1, h2, h3⟩ := hSurj a b s
          exact ⟨swMap M, ⟨M, hM, rfl⟩, by rw [hSw, hσ1]; exact h1,
            by rw [hSw, hσ2]; exact h2, by rw [hSw, hSw, hσ1, hσ2]; exact h3⟩)

end Matrix
