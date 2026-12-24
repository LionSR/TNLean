/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedStepTwo
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank

/-!
# The `s_q = 1` normal form for `D = 4` `(2, 1)`-compressed subspaces

Establishes period-3 word expansion (`HasWordExpansion` with `q = 3`) for the `s_q = 1` normal
form of `(2, 1)`-compressed subspaces of `M_4(ℂ)` (`a ≡ 0`, `c ≡ 0`, `b(S) = v(S) = ℂ²`,
`f(S) = ℂ`, trivial common right kernel), feeding the unconditional `D = 4` and multi-4-block
Theorem 4.1 proofs for de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029,
Theorem 4.1, lines 715--818:

1. `Matrix.exists_isUnit_mem_cube_of_compressed_sq_one_std`: existence of an invertible matrix in
   `S ^ 3` via a left triangular gauge making `L * (M₁ * M₂ * M₃)` block upper triangular.
2. `Matrix.finrank_le_wordExpand_three_of_compressed_sq_one_std`: step-3 word expansion
   `dim K ≤ dim (wordExpand S K 3)`.
3. `Matrix.hasWordExpansion_of_compressed_sq_one_std`: full `q = 3` `HasWordExpansion` for the
   `s_q = 1` normal form.

**Scope restriction (`(2, 1)`-compressed `s_q = 1` normal form):** Supplies the `q = 3` branch
for `(2, 1)`-compressed subspaces in `M_4(ℂ)`; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem mul_mem_mul mem_sup_left mem_sup_right)
open LinearMap (ker range mem_ker)
open scoped Matrix

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Vec2 := Fin 2 → ℂ
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private theorem det_block_upper_two_two (Z : Mat4)
    (hbl : Z 2 0 = 0 ∧ Z 2 1 = 0 ∧ Z 3 0 = 0 ∧ Z 3 1 = 0) :
    Z.det = (Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0) * (Z 2 2 * Z 3 3 - Z 2 3 * Z 3 2) := by
  rw [det_fin_four_row3]
  simp only [hbl.1, hbl.2.1, hbl.2.2.1, hbl.2.2.2]; ring

private def leftGauge (c0_23 c1_23 c0_33 c1_33 : ℂ) : Mat4 :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0],
    ![-c0_23, -c1_23, 1, 0], ![-c0_33, -c1_33, 0, 1]]

private theorem triple_prod_sq_one (c0_23 c1_23 c0_33 c1_33 : ℂ) (M1 M2 M3 : Mat4)
    (h1 : M1 0 0 = 0 ∧ M1 0 1 = 0 ∧ M1 0 2 = 0 ∧ M1 1 0 = 0 ∧ M1 1 1 = 0 ∧
      M1 1 2 = 0 ∧ M1 2 2 = 0 ∧ M1 3 0 = 0 ∧ M1 3 1 = 0)
    (h2 : M2 0 0 = 0 ∧ M2 0 1 = 0 ∧ M2 0 2 = 0 ∧ M2 1 0 = 0 ∧ M2 1 1 = 0 ∧
      M2 1 2 = 0 ∧ M2 2 2 = 0 ∧ M2 3 0 = 0 ∧ M2 3 1 = 0)
    (h3 : M3 0 0 = 0 ∧ M3 0 1 = 0 ∧ M3 0 2 = 0 ∧ M3 1 0 = 0 ∧ M3 1 1 = 0 ∧
      M3 1 2 = 0 ∧ M3 2 2 = 0 ∧ M3 3 0 = 0 ∧ M3 3 1 = 0)
    (hCancel2 : c0_23 * M1 0 3 + c1_23 * M1 1 3 = M1 2 3)
    (hCancel3 : c0_33 * M1 0 3 + c1_33 * M1 1 3 = M1 3 3) :
    let Z := leftGauge c0_23 c1_23 c0_33 c1_33 * (M1 * M2 * M3)
    Z 2 0 = 0 ∧ Z 2 1 = 0 ∧ Z 3 0 = 0 ∧ Z 3 1 = 0 ∧
    Z 0 0 = M1 0 3 * M2 3 2 * M3 2 0 ∧ Z 0 1 = M1 0 3 * M2 3 2 * M3 2 1 ∧
    Z 1 0 = M1 1 3 * M2 3 2 * M3 2 0 ∧ Z 1 1 = M1 1 3 * M2 3 2 * M3 2 1 ∧
    Z 2 2 = (M1 2 0 * M2 0 3 + M1 2 1 * M2 1 3) * M3 3 2 ∧
    Z 2 3 = (M1 2 0 * M2 0 3 + M1 2 1 * M2 1 3) * M3 3 3 ∧
    Z 3 2 = M1 3 2 * M2 2 3 * M3 3 2 ∧
    Z 3 3 = M1 3 2 * (M2 2 0 * M3 0 3 + M2 2 1 * M3 1 3 + M2 2 3 * M3 3 3) := by
  intro Z
  have h12 (i j : Fin 4) : (M1 * M2) i j =
      match i with
      | 0 => if j = 2 then M1 0 3 * M2 3 2 else if j = 3 then M1 0 3 * M2 3 3 else 0
      | 1 => if j = 2 then M1 1 3 * M2 3 2 else if j = 3 then M1 1 3 * M2 3 3 else 0
      | 2 => if j = 2 then M1 2 3 * M2 3 2 else if j = 3 then
          M1 2 0 * M2 0 3 + M1 2 1 * M2 1 3 + M1 2 3 * M2 3 3 else 0
      | 3 => if j = 0 then M1 3 2 * M2 2 0 else if j = 1 then M1 3 2 * M2 2 1 else
          if j = 2 then M1 3 3 * M2 3 2 else M1 3 2 * M2 2 3 + M1 3 3 * M2 3 3 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
        h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2]
  have hL12 (i j : Fin 4) : (leftGauge c0_23 c1_23 c0_33 c1_33 * (M1 * M2)) i j =
      match i with
      | 0 => if j = 2 then M1 0 3 * M2 3 2 else if j = 3 then M1 0 3 * M2 3 3 else 0
      | 1 => if j = 2 then M1 1 3 * M2 3 2 else if j = 3 then M1 1 3 * M2 3 3 else 0
      | 2 => if j = 3 then M1 2 0 * M2 0 3 + M1 2 1 * M2 1 3 else 0
      | 3 => if j = 0 then M1 3 2 * M2 2 0 else if j = 1 then M1 3 2 * M2 2 1 else
          if j = 2 then 0 else M1 3 2 * M2 2 3 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, h12]
    fin_cases i <;> fin_cases j <;>
      (simp only [leftGauge, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq];
       first | linear_combination | linear_combination -hCancel2 * M2 3 2
             | linear_combination -hCancel2 * M2 3 3
             | linear_combination -hCancel3 * M2 3 2
             | linear_combination -hCancel3 * M2 3 3)
  have hZ (i j : Fin 4) : Z i j = ((leftGauge c0_23 c1_23 c0_33 c1_33 * (M1 * M2)) * M3) i j := by
    simp only [Z, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hZ]; simp only [Matrix.mul_apply, Fin.sum_univ_four, hL12, Fin.reduceEq, ↓reduceIte,
      h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1,
      h3.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2]; ring)

private lemma exists_basis_pair_of_sq_one (S : Submodule ℂ Mat4)
    (hb : ∀ w : Vec2, ∃ M ∈ S, M 0 3 = w 0 ∧ M 1 3 = w 1)
    (hv : ∀ w : Vec2, ∃ M ∈ S, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hf : ∃ M ∈ S, M 3 2 = 1) :
    ∃ A0 ∈ S, ∃ A1 ∈ S, A0 3 2 = 1 ∧ A1 3 2 = 0 ∧
      A0 0 3 * A1 1 3 - A0 1 3 * A1 0 3 ≠ 0 ∧ (A1 2 0 ≠ 0 ∨ A1 2 1 ≠ 0) := by
  obtain ⟨A0', hA0'S, hA0'f⟩ := hf
  obtain ⟨A0, hA0S, hA0f, hA0b⟩ : ∃ A0 ∈ S, A0 3 2 = 1 ∧ (A0 0 3 ≠ 0 ∨ A0 1 3 ≠ 0) := by
    by_cases h : A0' 0 3 ≠ 0 ∨ A0' 1 3 ≠ 0
    · exact ⟨A0', hA0'S, hA0'f, h⟩
    · push Not at h
      obtain ⟨C1, hC1S, hC10, _⟩ := hb ![1, 0]
      refine ⟨A0' + (C1 - C1 3 2 • A0'),
        S.add_mem hA0'S (S.sub_mem hC1S (S.smul_mem _ hA0'S)),
        by simp [hA0'f], Or.inl (by simp [h.1, hC10])⟩
  obtain ⟨A1', hA1'S, hA1'f, hDet01'⟩ : ∃ A1' ∈ S, A1' 3 2 = 0 ∧
      A0 0 3 * A1' 1 3 - A0 1 3 * A1' 0 3 ≠ 0 := by
    rcases hA0b with h0 | h1
    · obtain ⟨C, hCS, hC0, hC1⟩ := hb ![0, 1]
      exact ⟨C - C 3 2 • A0, S.sub_mem hCS (S.smul_mem _ hA0S), by simp [hA0f], by
        have hEq : A0 0 3 * (C - C 3 2 • A0) 1 3 - A0 1 3 * (C - C 3 2 • A0) 0 3 = A0 0 3 := by
          simp [hC0, hC1]; ring
        rwa [hEq]⟩
    · obtain ⟨C, hCS, hC0, hC1⟩ := hb ![1, 0]
      exact ⟨C - C 3 2 • A0, S.sub_mem hCS (S.smul_mem _ hA0S), by simp [hA0f], by
        have hEq : A0 0 3 * (C - C 3 2 • A0) 1 3 - A0 1 3 * (C - C 3 2 • A0) 0 3 = -A0 1 3 := by
          simp [hC0, hC1]; ring
        rw [hEq]; exact neg_ne_zero.mpr h1⟩
  obtain ⟨A1, hA1S, hA1f, hDet01, hA1v⟩ : ∃ A1 ∈ S, A1 3 2 = 0 ∧
      A0 0 3 * A1 1 3 - A0 1 3 * A1 0 3 ≠ 0 ∧ (A1 2 0 ≠ 0 ∨ A1 2 1 ≠ 0) := by
    by_cases hv1 : A1' 2 0 ≠ 0 ∨ A1' 2 1 ≠ 0
    · exact ⟨A1', hA1'S, hA1'f, hDet01', hv1⟩
    · push Not at hv1
      obtain ⟨B, hBS, hBv⟩ : ∃ B ∈ S, (B - B 3 2 • A0) 2 0 ≠ 0 ∨ (B - B 3 2 • A0) 2 1 ≠ 0 := by
        by_cases h0 : A0 2 0 = 0
        · obtain ⟨B, hBS, hB0, _⟩ := hv ![1, 0]
          exact ⟨B, hBS, Or.inl (by simp [hB0, h0])⟩
        · obtain ⟨B, hBS, hB0, hB1⟩ := hv ![0, 1]
          by_cases h1 : B 3 2 = 0
          · exact ⟨B, hBS, Or.inr (by simp [hB1, h1])⟩
          · exact ⟨B, hBS, Or.inl (by simp [hB0, h1, h0])⟩
      let B0 : Mat4 := B - B 3 2 • A0
      have hB0S : B0 ∈ S := S.sub_mem hBS (S.smul_mem _ hA0S)
      have hB0f : B0 3 2 = 0 := by simp [B0, hA0f]
      by_cases hdetB : A0 0 3 * B0 1 3 - A0 1 3 * B0 0 3 ≠ 0
      · exact ⟨B0, hB0S, hB0f, hdetB, hBv⟩
      · push Not at hdetB
        refine ⟨A1' + B0, S.add_mem hA1'S hB0S, by simp [hA1'f, hB0f], ?_, ?_⟩
        · have hEq : A0 0 3 * (A1' + B0) 1 3 - A0 1 3 * (A1' + B0) 0 3 =
              (A0 0 3 * A1' 1 3 - A0 1 3 * A1' 0 3) +
              (A0 0 3 * B0 1 3 - A0 1 3 * B0 0 3) := by
            simp; ring
          rw [hEq, hdetB, add_zero]; exact hDet01'
        · rcases hBv with h | h
          · exact Or.inl (by simpa [B0, hv1.1] using h)
          · exact Or.inr (by simpa [B0, hv1.2] using h)
  exact ⟨A0, hA0S, A1, hA1S, hA0f, hA1f, hDet01, hA1v⟩

private lemma exists_isUnit_mem_cube_of_sq_one_basis (S' : Submodule ℂ Mat4)
    (hForm' : ∀ M ∈ S', M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hb' : ∀ w : Vec2, ∃ M ∈ S', M 0 3 = w 0 ∧ M 1 3 = w 1)
    (hv' : ∀ w : Vec2, ∃ M ∈ S', M 2 0 = w 0 ∧ M 2 1 = w 1)
    {C0 C1 : Mat4} (hC0S : C0 ∈ S') (hC1S : C1 ∈ S')
    (hC0b : C0 0 3 = 1 ∧ C0 1 3 = 0) (hC1b : C1 0 3 = 0 ∧ C1 1 3 = 1)
    (hC0f : C0 3 2 = 1) (hC1f : C1 3 2 = 0) (hC1v : C1 2 0 ≠ 0 ∨ C1 2 1 ≠ 0) :
    ∃ G ∈ S' ^ 3, IsUnit G := by
  let L : Mat4 := leftGauge (C0 2 3) (C1 2 3) (C0 3 3) (C1 3 3)
  have hLdet : L.det = 1 := by rw [det_fin_four_row3]; simp [L, leftGauge]
  have hTriple (M1 M2 M3 : Mat4) (hM1 : M1 ∈ S') (hM2 : M2 ∈ S') (hM3 : M3 ∈ S')
      (hM10 : M1 = C0 ∨ M1 = C1) :
      let Z := L * (M1 * M2 * M3)
      Z 2 0 = 0 ∧ Z 2 1 = 0 ∧ Z 3 0 = 0 ∧ Z 3 1 = 0 ∧
      Z 0 0 = M1 0 3 * M2 3 2 * M3 2 0 ∧ Z 0 1 = M1 0 3 * M2 3 2 * M3 2 1 ∧
      Z 1 0 = M1 1 3 * M2 3 2 * M3 2 0 ∧ Z 1 1 = M1 1 3 * M2 3 2 * M3 2 1 ∧
      Z 2 2 = (M1 2 0 * M2 0 3 + M1 2 1 * M2 1 3) * M3 3 2 ∧
      Z 2 3 = (M1 2 0 * M2 0 3 + M1 2 1 * M2 1 3) * M3 3 3 ∧
      Z 3 2 = M1 3 2 * M2 2 3 * M3 3 2 ∧
      Z 3 3 = M1 3 2 * (M2 2 0 * M3 0 3 + M2 2 1 * M3 1 3 + M2 2 3 * M3 3 3) :=
    triple_prod_sq_one (C0 2 3) (C1 2 3) (C0 3 3) (C1 3 3) M1 M2 M3
      (hForm' M1 hM1) (hForm' M2 hM2) (hForm' M3 hM3)
      (by rcases hM10 with rfl | rfl <;> simp [hC0b.1, hC0b.2, hC1b.1, hC1b.2])
      (by rcases hM10 with rfl | rfl <;> simp [hC0b.1, hC0b.2, hC1b.1, hC1b.2])
  have hTriMem {X Y Z : Mat4} (hX : X ∈ S') (hY : Y ∈ S') (hZ : Z ∈ S') :
      X * Y * Z ∈ S' ^ 3 := by
    rw [pow_three, ← mul_assoc]; exact mul_mem_mul (mul_mem_mul hX hY) hZ
  obtain ⟨B0, hB0S, hB00, hB01⟩ := hv' ![1, 0]
  obtain ⟨B1, hB1S, hB10, hB11⟩ := hv' ![0, 1]
  let Y1 : Mat4 := C0 * C0 * B0 + C1 * C0 * B1
  have hY1S : Y1 ∈ S' ^ 3 :=
    (S' ^ 3).add_mem (hTriMem hC0S hC0S hB0S) (hTriMem hC1S hC0S hB1S)
  have hLY1_bl : (L * Y1) 2 0 = 0 ∧ (L * Y1) 2 1 = 0 ∧ (L * Y1) 3 0 = 0 ∧ (L * Y1) 3 1 = 0 := by
    have t0 := hTriple C0 C0 B0 hC0S hC0S hB0S (Or.inl rfl)
    have t1 := hTriple C1 C0 B1 hC1S hC0S hB1S (Or.inr rfl)
    simp [Y1, Matrix.mul_add, t0.1, t0.2.1, t0.2.2.1, t0.2.2.2.1,
      t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1]
  have hLY1_tl : (L * Y1) 0 0 * (L * Y1) 1 1 - (L * Y1) 0 1 * (L * Y1) 1 0 = 1 := by
    have t0 := hTriple C0 C0 B0 hC0S hC0S hB0S (Or.inl rfl)
    have t1 := hTriple C1 C0 B1 hC1S hC0S hB1S (Or.inr rfl)
    simp only [Y1, Matrix.mul_add, Matrix.add_apply, t0.2.2.2.2.1, t0.2.2.2.2.2.1,
      t0.2.2.2.2.2.2.1, t0.2.2.2.2.2.2.2.1, t1.2.2.2.2.1, t1.2.2.2.2.2.1,
      t1.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.1, hC0b.1, hC0b.2, hC1b.1, hC1b.2, hC0f,
      hB00, hB01, hB10, hB11, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨M21, hM21S, hM21dot⟩ : ∃ M ∈ S', C1 2 0 * M 0 3 + C1 2 1 * M 1 3 = 1 := by
    rcases hC1v with h0 | h1
    · obtain ⟨M, hMS, hM0, hM1⟩ := hb' ![(C1 2 0)⁻¹, 0]
      exact ⟨M, hMS, by simp [hM0, hM1, mul_inv_cancel₀ h0]⟩
    · obtain ⟨M, hMS, hM0, hM1⟩ := hb' ![0, (C1 2 1)⁻¹]
      exact ⟨M, hMS, by simp [hM0, hM1, mul_inv_cancel₀ h1]⟩
  obtain ⟨M20, hM20S, hM20dot, hM20v⟩ : ∃ M ∈ S',
      C0 2 0 * M 0 3 + C0 2 1 * M 1 3 = 0 ∧ (M 2 0 ≠ 0 ∨ M 2 1 ≠ 0) := by
    let ell : S' →ₗ[ℂ] ℂ :=
      ⟨⟨fun M => C0 2 0 * M.val 0 3 + C0 2 1 * M.val 1 3, fun _ _ => by simp; ring⟩,
       fun _ _ => by simp; ring⟩
    have hSurjV : ((c2vLM 2).comp S'.subtype).range = ⊤ := eq_top_iff.mpr fun w _ => by
      obtain ⟨M, hMS, hM0, hM1⟩ := hv' w
      exact ⟨⟨M, hMS⟩, funext fun i => by fin_cases i <;> [exact hM0; exact hM1]⟩
    by_contra hAll; push Not at hAll
    have hKerLe : ker ell ≤ ker ((c2vLM 2).comp S'.subtype) := fun M hM =>
      mem_ker.mpr <| funext fun i => by
        have h := hAll M.val M.property (mem_ker.mp hM)
        fin_cases i <;> [exact h.1; exact h.2]
    have hrEll := LinearMap.finrank_range_add_finrank_ker ell
    have hrV := LinearMap.finrank_range_add_finrank_ker ((c2vLM 2).comp S'.subtype)
    have hEllR : finrank ℂ (range ell) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (range ell)
    rw [hSurjV, finrank_top, Module.finrank_fin_fun] at hrV
    have := finrank_mono hKerLe; omega
  obtain ⟨M3b, hM3bS, hM3bdot⟩ : ∃ M ∈ S', M20 2 0 * M 0 3 + M20 2 1 * M 1 3 = 1 := by
    rcases hM20v with h0 | h1
    · obtain ⟨M, hMS, hM0, hM1⟩ := hb' ![(M20 2 0)⁻¹, 0]
      exact ⟨M, hMS, by simp [hM0, hM1, mul_inv_cancel₀ h0]⟩
    · obtain ⟨M, hMS, hM0, hM1⟩ := hb' ![0, (M20 2 1)⁻¹]
      exact ⟨M, hMS, by simp [hM0, hM1, mul_inv_cancel₀ h1]⟩
  obtain ⟨Y2, hY2S, hLY2_bl, hLY2_br⟩ : ∃ Y2 ∈ S' ^ 3,
      ((L * Y2) 2 0 = 0 ∧ (L * Y2) 2 1 = 0 ∧ (L * Y2) 3 0 = 0 ∧ (L * Y2) 3 1 = 0) ∧
      (L * Y2) 2 2 * (L * Y2) 3 3 - (L * Y2) 2 3 * (L * Y2) 3 2 ≠ 0 := by
    by_cases hExG : ∃ M3' ∈ S', M3' 3 2 = 0 ∧ M3' 3 3 ≠ 0
    · obtain ⟨M3', hM3'S, hM3'f, hM3'g⟩ := hExG
      by_cases hd0 : M20 2 3 = 0
      · let Y2 := C1 * M21 * C0 + C0 * M20 * M3b
        have t1 := hTriple C1 M21 C0 hC1S hM21S hC0S (Or.inr rfl)
        have t2 := hTriple C0 M20 M3b hC0S hM20S hM3bS (Or.inl rfl)
        refine ⟨Y2, (S' ^ 3).add_mem (hTriMem hC1S hM21S hC0S) (hTriMem hC0S hM20S hM3bS),
          by simp [Y2, Matrix.mul_add, t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1,
            t2.1, t2.2.1, t2.2.2.1, t2.2.2.2.1], ?_⟩
        have hEq : (L * Y2) 2 2 * (L * Y2) 3 3 - (L * Y2) 2 3 * (L * Y2) 3 2 = 1 := by
          simp only [Y2, Matrix.mul_add, Matrix.add_apply, t1.2.2.2.2.2.2.2.2.1,
            t1.2.2.2.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.2.2.2.2,
            t2.2.2.2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2.2.2.2.1,
            t2.2.2.2.2.2.2.2.2.2.2.2, hM21dot, hM20dot, hC0f, hC1f, hd0, hM3bdot]
          ring
        rw [hEq]; exact one_ne_zero
      · let Y2 := C1 * M21 * M3' + C0 * M20 * C0
        have t1 := hTriple C1 M21 M3' hC1S hM21S hM3'S (Or.inr rfl)
        have t2 := hTriple C0 M20 C0 hC0S hM20S hC0S (Or.inl rfl)
        refine ⟨Y2, (S' ^ 3).add_mem (hTriMem hC1S hM21S hM3'S) (hTriMem hC0S hM20S hC0S),
          by simp [Y2, Matrix.mul_add, t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1,
            t2.1, t2.2.1, t2.2.2.1, t2.2.2.2.1], ?_⟩
        have hEq : (L * Y2) 2 2 * (L * Y2) 3 3 - (L * Y2) 2 3 * (L * Y2) 3 2 =
            -(M3' 3 3 * M20 2 3) := by
          simp only [Y2, Matrix.mul_add, Matrix.add_apply, t1.2.2.2.2.2.2.2.2.1,
            t1.2.2.2.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.2.2.2.2,
            t2.2.2.2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2.2.2.2.1,
            t2.2.2.2.2.2.2.2.2.2.2.2, hM21dot, hM20dot, hC0f, hC1f, hM3'f]
          ring
        rw [hEq]; exact neg_ne_zero.mpr (mul_ne_zero hM3'g hd0)
    · push Not at hExG
      have hgProp : M3b 3 3 = C0 3 3 * M3b 3 2 := by
        have h := hExG (M3b - M3b 3 2 • C0) (S'.sub_mem hM3bS (S'.smul_mem _ hC0S))
          (by simp [hC0f])
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
        linear_combination h
      let Y2 := C1 * M21 * C0 + C0 * M20 * M3b
      have t1 := hTriple C1 M21 C0 hC1S hM21S hC0S (Or.inr rfl)
      have t2 := hTriple C0 M20 M3b hC0S hM20S hM3bS (Or.inl rfl)
      refine ⟨Y2, (S' ^ 3).add_mem (hTriMem hC1S hM21S hC0S) (hTriMem hC0S hM20S hM3bS),
        by simp [Y2, Matrix.mul_add, t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1,
          t2.1, t2.2.1, t2.2.2.1, t2.2.2.2.1], ?_⟩
      have hEq : (L * Y2) 2 2 * (L * Y2) 3 3 - (L * Y2) 2 3 * (L * Y2) 3 2 = 1 := by
        simp only [Y2, Matrix.mul_add, Matrix.add_apply, t1.2.2.2.2.2.2.2.2.1,
          t1.2.2.2.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.2.2.2.1, t1.2.2.2.2.2.2.2.2.2.2.2,
          t2.2.2.2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2.2.2.2.1,
          t2.2.2.2.2.2.2.2.2.2.2.2, hM21dot, hM20dot, hC0f, hC1f, hM3bdot, hgProp]
        ring
      rw [hEq]; exact one_ne_zero
  let A := L * Y1; let B := L * Y2
  let pTL : Polynomial ℂ :=
    (Polynomial.C (A 0 0) + Polynomial.C (B 0 0) * Polynomial.X) *
      (Polynomial.C (A 1 1) + Polynomial.C (B 1 1) * Polynomial.X) -
    (Polynomial.C (A 0 1) + Polynomial.C (B 0 1) * Polynomial.X) *
      (Polynomial.C (A 1 0) + Polynomial.C (B 1 0) * Polynomial.X)
  let pBR : Polynomial ℂ :=
    (Polynomial.C (A 2 2) + Polynomial.C (B 2 2) * Polynomial.X) *
      (Polynomial.C (A 3 3) + Polynomial.C (B 3 3) * Polynomial.X) -
    (Polynomial.C (A 2 3) + Polynomial.C (B 2 3) * Polynomial.X) *
      (Polynomial.C (A 3 2) + Polynomial.C (B 3 2) * Polynomial.X)
  have hpTLne : pTL ≠ 0 := fun h0 => by
    have h := congrArg (Polynomial.eval 0) h0
    simp [pTL, A, hLY1_tl] at h
  have hpBRne : pBR ≠ 0 := fun h0 => hLY2_br (by
    have h := congrArg (fun f : Polynomial ℂ => f.coeff 2) h0
    have h2 : pBR.coeff 2 = B 2 2 * B 3 3 - B 2 3 * B 3 2 := by
      simp [pBR, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Polynomial.coeff_C, Polynomial.coeff_X]
    rwa [h2, Polynomial.coeff_zero] at h)
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero Finset.univ ![pTL, pBR]
    (fun i _ => by fin_cases i <;> [exact hpTLne; exact hpBRne])
  refine ⟨Y1 + t • Y2, (S' ^ 3).add_mem hY1S ((S' ^ 3).smul_mem t hY2S),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun hdet0 => ?_)⟩
  have hDetEq : (L * (Y1 + t • Y2)).det = pTL.eval t * pBR.eval t := by
    rw [det_block_upper_two_two _ (by
      simp [Matrix.mul_add, hLY1_bl.1, hLY1_bl.2.1, hLY1_bl.2.2.1, hLY1_bl.2.2.2,
        hLY2_bl.1, hLY2_bl.2.1, hLY2_bl.2.2.1, hLY2_bl.2.2.2])]
    simp [pTL, pBR, A, B, Matrix.mul_add]; ring
  have h0 : pTL.eval t * pBR.eval t = 0 := by
    rw [← hDetEq, Matrix.det_mul, hLdet, one_mul, hdet0]
  exact (mul_eq_zero.mp h0).elim
    (fun h => ht 0 (Finset.mem_univ 0) (by simpa using h))
    (fun h => ht 1 (Finset.mem_univ 1) (by simpa using h))

/-- **`S ^ 3` invertibility for the `s_q = 1` normal form**:
every subspace `S ≤ M_4(ℂ)` in the `s_q = 1` normal form (`a ≡ 0`, `c ≡ 0`, `b(S) = v(S) = ℂ²`,
`f(S) = ℂ`) contains an invertible matrix in `S ^ 3`. -/
theorem exists_isUnit_mem_cube_of_compressed_sq_one_std
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hForm : ∀ M ∈ S, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hb : ∀ w : Fin 2 → ℂ, ∃ M ∈ S, M 0 3 = w 0 ∧ M 1 3 = w 1)
    (hv : ∀ w : Fin 2 → ℂ, ∃ M ∈ S, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hf : ∃ M ∈ S, M 3 2 = 1) :
    ∃ G ∈ S ^ 3, IsUnit G := by
  obtain ⟨A0, hA0S, A1, hA1S, hA0f, hA1f, hDet01, hA1v⟩ :=
    exists_basis_pair_of_sq_one S hb hv hf
  let T : Mat2 := Matrix.of ![![A0 0 3, A1 0 3], ![A0 1 3, A1 1 3]]
  have hTdet : T.det ≠ 0 := fun h0 => hDet01 (by
    rw [Matrix.det_fin_two] at h0
    simp only [T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linear_combination h0)
  obtain ⟨⟨T', Tinv, hTTi, hTiT⟩, hTeq⟩ :=
    (Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hTdet)
  have hT' : T' = T := hTeq; subst hT'
  let P : Mat4 := Matrix.of ![![T 0 0, T 0 1, 0, 0], ![T 1 0, T 1 1, 0, 0],
    ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let Pinv : Mat4 := Matrix.of ![![Tinv 0 0, Tinv 0 1, 0, 0], ![Tinv 1 0, Tinv 1 1, 0, 0],
    ![0, 0, 1, 0], ![0, 0, 0, 1]]
  have hPPi : P * Pinv = 1 := Matrix.ext fun i j => by
    have hE (a b : Fin 2) : T a 0 * Tinv 0 b + T a 1 * Tinv 1 b = if a = b then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] using
        congrFun (congrFun hTTi a) b
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [P, Pinv, hE]
  have hPiP : Pinv * P = 1 := Matrix.ext fun i j => by
    have hE (a b : Fin 2) : Tinv a 0 * T 0 b + Tinv a 1 * T 1 b = if a = b then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] using
        congrFun (congrFun hTiT a) b
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [P, Pinv, hE]
  let conj : Mat4 ≃ₐ[ℂ] Mat4 := conjByMat P Pinv hPPi hPiP
  let S' : Submodule ℂ Mat4 := S.map conj.toAlgHom.toLinearMap
  suffices hCube' : ∃ G ∈ S' ^ 3, IsUnit G by
    obtain ⟨G', hG'mem, hG'u⟩ := hCube'
    have hPowMap : (S ^ 3).map conj.toAlgHom.toLinearMap = S' ^ 3 := by
      simp only [pow_three, Submodule.map_mul, S']
    obtain ⟨G, hGmem, hGeq⟩ := mem_map.mp (hPowMap ▸ hG'mem)
    refine ⟨G, hGmem, ?_⟩
    have hdet : (conj G).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (hGeq ▸ hG'u))
    refine (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr fun h0 => hdet ?_)
    change (Pinv * G * P).det = 0; simp [Matrix.det_mul, h0]
  have hForm' : ∀ M ∈ S', M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 := by
    rintro _ ⟨M, hM, rfl⟩
    have h := hForm M hM
    change (Pinv * M * P) 0 0 = 0 ∧ (Pinv * M * P) 0 1 = 0 ∧ (Pinv * M * P) 0 2 = 0 ∧
      (Pinv * M * P) 1 0 = 0 ∧ (Pinv * M * P) 1 1 = 0 ∧ (Pinv * M * P) 1 2 = 0 ∧
      (Pinv * M * P) 2 2 = 0 ∧ (Pinv * M * P) 3 0 = 0 ∧ (Pinv * M * P) 3 1 = 0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_four];
       simp [P, Pinv, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
         h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2])
  have hb' : ∀ w : Vec2, ∃ M ∈ S', M 0 3 = w 0 ∧ M 1 3 = w 1 := fun w => by
    obtain ⟨M, hMS, hM0, hM1⟩ := hb (T *ᵥ w)
    refine ⟨conj M, mem_map_of_mem hMS, ?_, ?_⟩
    · have hE := congrFun (by rw [Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec] :
        Tinv *ᵥ (T *ᵥ w) = w) 0
      change (Pinv * M * P) 0 3 = w 0
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P, Pinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, hM0, hM1]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hE
    · have hE := congrFun (by rw [Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec] :
        Tinv *ᵥ (T *ᵥ w) = w) 1
      change (Pinv * M * P) 1 3 = w 1
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P, Pinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, hM0, hM1]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hE
  have hv' : ∀ w : Vec2, ∃ M ∈ S', M 2 0 = w 0 ∧ M 2 1 = w 1 := fun w => by
    obtain ⟨M, hMS, hM0, hM1⟩ := hv (Tinvᵀ *ᵥ w)
    refine ⟨conj M, mem_map_of_mem hMS, ?_, ?_⟩
    · have hE := congrFun (by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hTiT, Matrix.transpose_one,
          Matrix.one_mulVec] : Tᵀ *ᵥ (Tinvᵀ *ᵥ w) = w) 0
      change (Pinv * M * P) 2 0 = w 0
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P, Pinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, hM0, hM1]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hE
    · have hE := congrFun (by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hTiT, Matrix.transpose_one,
          Matrix.one_mulVec] : Tᵀ *ᵥ (Tinvᵀ *ᵥ w) = w) 1
      change (Pinv * M * P) 2 1 = w 1
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P, Pinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, hM0, hM1]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hE
  let C0 : Mat4 := conj A0; let C1 : Mat4 := conj A1
  have hC0S : C0 ∈ S' := mem_map_of_mem hA0S; have hC1S : C1 ∈ S' := mem_map_of_mem hA1S
  have hC0b : C0 0 3 = 1 ∧ C0 1 3 = 0 := by
    have hE0 := congrFun (congrFun hTiT 0) 0; have hE1 := congrFun (congrFun hTiT 1) 0
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte,
      Fin.reduceEq] at hE0 hE1
    constructor
    · change (Pinv * A0 * P) 0 3 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P, Pinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one]
      simpa [T] using hE0
    · change (Pinv * A0 * P) 1 3 = 0
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P, Pinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one]
      simpa [T] using hE1
  have hC1b : C1 0 3 = 0 ∧ C1 1 3 = 1 := by
    have hE0 := congrFun (congrFun hTiT 0) 1; have hE1 := congrFun (congrFun hTiT 1) 1
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte,
      Fin.reduceEq] at hE0 hE1
    constructor
    · change (Pinv * A1 * P) 0 3 = 0
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P, Pinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one]
      simpa [T] using hE0
    · change (Pinv * A1 * P) 1 3 = 1
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [P, Pinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one]
      simpa [T] using hE1
  have hC0f : C0 3 2 = 1 := by
    change (Pinv * A0 * P) 3 2 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [P, Pinv, hA0f]
  have hC1f : C1 3 2 = 0 := by
    change (Pinv * A1 * P) 3 2 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [P, Pinv, hA1f]
  have hC1v : C1 2 0 ≠ 0 ∨ C1 2 1 ≠ 0 := by
    by_contra h0; push Not at h0
    have h1 : Tᵀ *ᵥ ![A1 2 0, A1 2 1] = 0 := funext fun j => by
      have hj : C1 2 j.castSucc.castSucc = 0 := by fin_cases j <;> [exact h0.1; exact h0.2]
      change (Pinv * A1 * P) 2 j.castSucc.castSucc = 0 at hj
      simp only [Matrix.mul_apply, Fin.sum_univ_four] at hj
      fin_cases j <;>
        (simp [P, Pinv] at hj;
         simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two];
         linear_combination hj)
    have h2 := congrArg (Tinvᵀ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hTTi, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact hA1v.elim (· (congrFun h2 0)) (· (congrFun h2 1))
  exact exists_isUnit_mem_cube_of_sq_one_basis S' hForm' hb' hv' hC0S hC1S hC0b hC1b hC0f hC1f hC1v

/-- **Step-3 word expansion for the `s_q = 1` normal form**:
for every subspace `S ≤ M_4(ℂ)` in the `s_q = 1` normal form (`a ≡ 0`, `c ≡ 0`, `b(S) = v(S) = ℂ²`,
`f(S) = ℂ`, trivial common right kernel) and every `K ≤ S`, `dim K ≤ dim (wordExpand S K 3)`. -/
theorem finrank_le_wordExpand_three_of_compressed_sq_one_std
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hForm : ∀ M ∈ S, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hb : ∀ w : Fin 2 → ℂ, ∃ M ∈ S, M 0 3 = w 0 ∧ M 1 3 = w 1)
    (hv : ∀ w : Fin 2 → ℂ, ∃ M ∈ S, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hf : ∃ M ∈ S, M 3 2 = 1)
    (hNoR : ∀ x : Fin 4 → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    {K : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤ finrank ℂ (wordExpand S K 3) := by
  rw [wordExpand_three]
  let T3 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := S ^ 2 * K + S * K * S + K * S ^ 2
  change finrank ℂ K ≤ finrank ℂ T3
  obtain ⟨Mf, hMfS, hMf1⟩ := hf
  have hPiL3 (M1 M2 M3 : Matrix (Fin 4) (Fin 4) ℂ) (h2 : M2 ∈ S) (h3 : M3 ∈ S) :
      c2piL 2 (M1 * M2 * M3) =
        Matrix.of (fun i j => c2pLM 2 M1 i * c2fLM 2 M2 * c2vLM 2 M3 j) := by
    obtain ⟨_, _, h02, _, _, h12, h22, _, _⟩ := hForm M2 h2
    obtain ⟨h00, h01, _, h10, h11, _, _, h30, h31⟩ := hForm M3 h3
    ext i j
    rw [c2piL_apply, Matrix.of_apply, c2pLM_apply, c2fLM_apply, c2vLM_apply]
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases j
    · change (M1 i 0 * M2 0 0 + M1 i 1 * M2 1 0 + M1 i 2 * M2 2 0 + M1 i 3 * M2 3 0) * M3 0 0 +
          (M1 i 0 * M2 0 1 + M1 i 1 * M2 1 1 + M1 i 2 * M2 2 1 + M1 i 3 * M2 3 1) * M3 1 0 +
          (M1 i 0 * M2 0 2 + M1 i 1 * M2 1 2 + M1 i 2 * M2 2 2 + M1 i 3 * M2 3 2) * M3 2 0 +
          (M1 i 0 * M2 0 3 + M1 i 1 * M2 1 3 + M1 i 2 * M2 2 3 + M1 i 3 * M2 3 3) * M3 3 0 =
        M1 i 3 * M2 3 2 * M3 2 0
      simp [h02, h12, h22, h00, h10, h30]
    · change (M1 i 0 * M2 0 0 + M1 i 1 * M2 1 0 + M1 i 2 * M2 2 0 + M1 i 3 * M2 3 0) * M3 0 1 +
          (M1 i 0 * M2 0 1 + M1 i 1 * M2 1 1 + M1 i 2 * M2 2 1 + M1 i 3 * M2 3 1) * M3 1 1 +
          (M1 i 0 * M2 0 2 + M1 i 1 * M2 1 2 + M1 i 2 * M2 2 2 + M1 i 3 * M2 3 2) * M3 2 1 +
          (M1 i 0 * M2 0 3 + M1 i 1 * M2 1 3 + M1 i 2 * M2 2 3 + M1 i 3 * M2 3 3) * M3 3 1 =
        M1 i 3 * M2 3 2 * M3 2 1
      simp [h02, h12, h22, h01, h11, h31]
  have hSp2 : 2 ≤ finrank ℂ (S.map (c2pLM 2)) := by
    let proj01 : Vec4 →ₗ[ℂ] Vec2 :=
      ⟨⟨fun x => ![x 0, x 1], fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
       fun _ _ => funext fun i => by fin_cases i <;> simp⟩
    have hTop : (S.map (c2pLM 2)).map proj01 = ⊤ := eq_top_iff.mpr fun w _ => by
      obtain ⟨M, hMS, hM0, hM1⟩ := hb w
      refine ⟨c2pLM 2 M, mem_map_of_mem hMS, funext fun i => ?_⟩
      fin_cases i
      · exact hM0
      · exact hM1
    calc 2 = finrank ℂ ((S.map (c2pLM 2)).map proj01) := by
          rw [hTop, finrank_top, Module.finrank_fin_fun]
      _ ≤ finrank ℂ (S.map (c2pLM 2)) := Submodule.finrank_map_le _ _
  let Kv : Submodule ℂ Mat4 := K ⊓ ker (c2vLM 2)
  let K0 : Submodule ℂ Mat4 := Kv ⊓ ker (c2fLM 2)
  have hKrn : finrank ℂ (K.map (c2vLM 2)) + finrank ℂ Kv = finrank ℂ K :=
    Submodule.finrank_map_add_finrank_inf_ker (c2vLM 2) K
  have hKvrn : finrank ℂ (Kv.map (c2fLM 2)) + finrank ℂ K0 = finrank ℂ Kv :=
    Submodule.finrank_map_add_finrank_inf_ker (c2fLM 2) Kv
  have hTrn : finrank ℂ (T3.map (c2piL 2)) +
      finrank ℂ (T3 ⊓ ker (c2piL 2) : Submodule ℂ Mat4) = finrank ℂ T3 :=
    Submodule.finrank_map_add_finrank_inf_ker (c2piL 2) T3
  have hP0inj : Function.Injective ((c2pLM 2).comp K0.subtype) := fun A B hAB =>
    Subtype.ext <| Matrix.ext fun i j => by
      have hA := hForm A.val (hKS A.property.1.1); have hB := hForm B.val (hKS B.property.1.1)
      have hvA : c2vLM 2 A.val = 0 := mem_ker.mp A.property.1.2
      have hvB : c2vLM 2 B.val = 0 := mem_ker.mp B.property.1.2
      have hfA : A.val 3 2 = 0 := mem_ker.mp A.property.2
      have hfB : B.val 3 2 = 0 := mem_ker.mp B.property.2
      fin_cases j
      · fin_cases i
        · simp [hA.1, hB.1]
        · simp [hA.2.2.2.1, hB.2.2.2.1]
        · exact (congrFun hvA 0).trans (congrFun hvB 0).symm
        · simp [hA.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1]
      · fin_cases i
        · simp [hA.2.1, hB.2.1]
        · simp [hA.2.2.2.2.1, hB.2.2.2.2.1]
        · exact (congrFun hvA 1).trans (congrFun hvB 1).symm
        · simp [hA.2.2.2.2.2.2.2.2, hB.2.2.2.2.2.2.2.2]
      · fin_cases i
        · simp [hA.2.2.1, hB.2.2.1]
        · simp [hA.2.2.2.2.2.1, hB.2.2.2.2.2.1]
        · simp [hA.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.1]
        · simp [hfA, hfB]
      · exact congrFun hAB i
  have hP0dim : finrank ℂ K0 = finrank ℂ (K0.map (c2pLM 2)) := by
    rw [← show range ((c2pLM 2).comp K0.subtype) = K0.map (c2pLM 2) by
        rw [LinearMap.range_comp, K0.range_subtype],
      LinearMap.finrank_range_of_inj hP0inj]
  have hRvLe2 : finrank ℂ (K.map (c2vLM 2)) ≤ 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (K.map (c2vLM 2))
  have hRfLe1 : finrank ℂ (Kv.map (c2fLM 2)) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (Kv.map (c2fLM 2))
  have hK0lePk : finrank ℂ (K0.map (c2pLM 2)) ≤ finrank ℂ (K.map (c2pLM 2)) :=
    finrank_mono (Submodule.map_mono (inf_le_left.trans inf_le_left))
  have hPklePs : finrank ℂ (K.map (c2pLM 2)) ≤ finrank ℂ (S.map (c2pLM 2)) :=
    finrank_mono (Submodule.map_mono hKS)
  by_cases hfK : ∃ N ∈ K, c2fLM 2 N ≠ 0
  · obtain ⟨Nf, hNfK, hNff⟩ := hfK
    let Nf1 : Matrix (Fin 4) (Fin 4) ℂ := (c2fLM 2 Nf)⁻¹ • Nf
    have hNf1K : Nf1 ∈ K := K.smul_mem _ hNfK
    have hNf1f : c2fLM 2 Nf1 = 1 := by
      change (c2fLM 2 Nf)⁻¹ * c2fLM 2 Nf = 1; exact inv_mul_cancel₀ hNff
    have hPiL_ge : 2 * finrank ℂ (S.map (c2pLM 2)) ≤ finrank ℂ (T3.map (c2piL 2)) := by
      have h := finrank_outer_add_compl_le (le_refl (S.map (c2pLM 2))) (⊥ : Submodule ℂ Vec2)
        (U := T3.map (c2piL 2)) (fun p hp w => by
          obtain ⟨M1, hM1S, rfl⟩ := mem_map.mp hp
          obtain ⟨M3, hM3S, hM30, hM31⟩ := hv w
          refine ⟨M1 * Nf1 * M3, mem_sup_left (mem_sup_right
            (mul_mem_mul (mul_mem_mul hM1S hNf1K) hM3S)), ?_⟩
          rw [hPiL3 M1 Nf1 M3 (hKS hNf1K) hM3S, hNf1f]
          ext i j; simp only [Matrix.of_apply, mul_one]
          fin_cases j
          · exact congrArg (c2pLM 2 M1 i * ·) hM30
          · exact congrArg (c2pLM 2 M1 i * ·) hM31)
        (fun _ _ _ hw => by
          rw [Submodule.mem_bot] at hw; subst hw
          exact ⟨0, T3.zero_mem, by ext i j; simp⟩)
      simpa using h
    by_cases hSp3 : 3 ≤ finrank ℂ (S.map (c2pLM 2))
    · omega
    · have hSpEq2 : finrank ℂ (S.map (c2pLM 2)) = 2 := by omega
      by_cases hKgt4 : 4 < finrank ℂ K
      · have hK0eq2 : finrank ℂ (K0.map (c2pLM 2)) = 2 := by omega
        obtain ⟨_, ⟨N0, hN0, rfl⟩, hpN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (p := K0.map (c2pLM 2)) fun hb => by rw [hb, finrank_bot] at hK0eq2; omega
        obtain ⟨M1, hM1S, hM1p⟩ : ∃ M1 ∈ S, M1 *ᵥ c2pLM 2 N0 ≠ 0 := by
          by_contra h; push Not at h; exact hpN0 (hNoR _ h)
        obtain ⟨M0, hM0S, hM0p⟩ : ∃ M0 ∈ S, M0 *ᵥ (M1 *ᵥ c2pLM 2 N0) ≠ 0 := by
          by_contra h; push Not at h; exact hM1p (hNoR _ h)
        have hMem : M0 * M1 * N0 ∈ (T3 ⊓ ker (c2piL 2) : Submodule ℂ Mat4) := by
          refine ⟨mem_sup_left (mem_sup_left ?_), mem_ker.mpr ?_⟩
          · rw [pow_two]; exact mul_mem_mul (mul_mem_mul hM0S hM1S) hN0.1.1
          · rw [hPiL3 M0 M1 N0 hM1S (hKS hN0.1.1), mem_ker.mp hN0.1.2]; ext i j; simp
        have hNe0 : M0 * M1 * N0 ≠ 0 := fun h0 => hM0p (funext fun i => by
          have h := congrFun (congrFun h0 i) 3
          have hcol : (M0 * M1 * N0) i 3 = (M0 *ᵥ (M1 *ᵥ c2pLM 2 N0)) i := by
            rw [Matrix.mulVec_mulVec]
            change ∑ j, (M0 * M1) i j * N0 j 3 = ∑ j, (M0 * M1) i j * N0 j 3
            rfl
          rwa [hcol] at h)
        have hKerPos : 1 ≤ finrank ℂ (T3 ⊓ ker (c2piL 2) : Submodule ℂ Mat4) :=
          Nat.pos_of_ne_zero fun h0 => hNe0 ((Submodule.mem_bot (R := ℂ)).mp
            (Submodule.finrank_eq_zero.mp h0 ▸ hMem))
        omega
      · omega
  · push Not at hfK
    have hRf0 : finrank ℂ (Kv.map (c2fLM 2)) = 0 := Submodule.finrank_eq_zero.mpr <|
      (Submodule.eq_bot_iff _).mpr (by rintro _ ⟨N, hNKv, rfl⟩; exact hfK N hNKv.1)
    have hPiL_ge :
        2 * finrank ℂ (K.map (c2pLM 2)) +
          (finrank ℂ (S.map (c2pLM 2)) - finrank ℂ (K.map (c2pLM 2))) *
            finrank ℂ (K.map (c2vLM 2)) ≤
        finrank ℂ (T3.map (c2piL 2)) := by
      refine finrank_outer_add_compl_le (Submodule.map_mono hKS) (K.map (c2vLM 2)) ?_ ?_
      · rintro _ ⟨N, hNK, rfl⟩ w
        obtain ⟨M3, hM3S, hM30, hM31⟩ := hv w
        refine ⟨N * Mf * M3, mem_sup_right ?_, ?_⟩
        · rw [Matrix.mul_assoc, pow_two]; exact mul_mem_mul hNK (mul_mem_mul hMfS hM3S)
        · rw [hPiL3 N Mf M3 hMfS hM3S, show c2fLM 2 Mf = 1 from hMf1]
          ext i j; simp only [Matrix.of_apply, mul_one]
          fin_cases j
          · exact congrArg (c2pLM 2 N i * ·) hM30
          · exact congrArg (c2pLM 2 N i * ·) hM31
      · rintro _ ⟨M1, hM1S, rfl⟩ _ ⟨N, hNK, rfl⟩
        refine ⟨M1 * Mf * N, mem_sup_left (mem_sup_left ?_), ?_⟩
        · rw [pow_two]; exact mul_mem_mul (mul_mem_mul hM1S hMfS) hNK
        · rw [hPiL3 M1 Mf N hMfS (hKS hNK), show c2fLM 2 Mf = 1 from hMf1]
          ext i j; simp
    have hArith : finrank ℂ (K.map (c2vLM 2)) + finrank ℂ (K.map (c2pLM 2)) ≤
        2 * finrank ℂ (K.map (c2pLM 2)) +
          (finrank ℂ (S.map (c2pLM 2)) - finrank ℂ (K.map (c2pLM 2))) *
            finrank ℂ (K.map (c2vLM 2)) := by
      rcases (by omega : finrank ℂ (K.map (c2vLM 2)) = 0 ∨ finrank ℂ (K.map (c2vLM 2)) = 1 ∨
          finrank ℂ (K.map (c2vLM 2)) = 2) with h | h | h <;> rw [h] <;> omega
    omega

/-- **Full `q = 3` `HasWordExpansion` for the `s_q = 1` normal form** (`a ≡ 0`, `c ≡ 0`,
`b(S) = v(S) = ℂ²`, `f(S) = ℂ`, trivial common right kernel). -/
theorem hasWordExpansion_of_compressed_sq_one_std
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hForm : ∀ M ∈ S, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hb : ∀ w : Fin 2 → ℂ, ∃ M ∈ S, M 0 3 = w 0 ∧ M 1 3 = w 1)
    (hv : ∀ w : Fin 2 → ℂ, ∃ M ∈ S, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hf : ∃ M ∈ S, M 3 2 = 1)
    (hNoR : ∀ x : Fin 4 → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0) :
    HasWordExpansion S := by
  have hNoL : ∀ y : Vec4, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0 := fun y hy => by
    obtain ⟨Mv, hMvS, hMv0, _⟩ := hv ![1, 0]
    have hy2 : y 2 = 0 := by
      obtain ⟨h00, _, _, h10, _, _, _, h30, _⟩ := hForm Mv hMvS
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h00, h10, h30, hMv0] using
        congrFun (hy Mv hMvS) 0
    obtain ⟨Mf, hMfS, hMf1⟩ := hf
    have hy3 : y 3 = 0 := by
      obtain ⟨_, _, h02, _, _, h12, h22, _, _⟩ := hForm Mf hMfS
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h02, h12, h22, hMf1] using
        congrFun (hy Mf hMfS) 2
    obtain ⟨Mb0, hMb0S, hMb00, hMb01⟩ := hb ![1, 0]
    have hy0 : y 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hy2, hy3, hMb00, hMb01] using
        congrFun (hy Mb0 hMb0S) 3
    obtain ⟨Mb1, hMb1S, hMb10, hMb11⟩ := hb ![0, 1]
    have hy1 : y 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hy2, hy3, hMb10, hMb11] using
        congrFun (hy Mb1 hMb1S) 3
    ext i; fin_cases i <;> assumption
  have hStd : CodimTwoStd (m := 2) S :=
    ⟨fun M hM i j => by
        obtain ⟨h00, h01, _, h10, h11, _, _, _, _⟩ := hForm M hM
        fin_cases i <;> fin_cases j <;> [exact h00; exact h01; exact h10; exact h11],
      fun M hM j => by
        obtain ⟨_, _, _, _, _, _, _, h30, h31⟩ := hForm M hM
        fin_cases j <;> [exact h30; exact h31],
      fun w => by
        obtain ⟨M, hM, h0, h1⟩ := hv w
        exact ⟨M, hM, funext fun j => by fin_cases j <;> [exact h0; exact h1]⟩,
      hf, hNoR, hNoL⟩
  obtain ⟨G, hG3, hGu⟩ := exists_isUnit_mem_cube_of_compressed_sq_one_std S hForm hb hv hf
  refine hasWordExpansion_of_unit_mem_pow (q := 3) (by norm_num) hG3 hGu fun m hm hle K hKS => ?_
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl
  · rw [wordExpand_one]
  · rw [wordExpand_two]
    exact finrank_le_mul_add_mul_of_codimTwoStd (le_refl 2) hStd hKS
  · exact finrank_le_wordExpand_three_of_compressed_sq_one_std S hForm hb hv hf hNoR hKS

end Matrix
