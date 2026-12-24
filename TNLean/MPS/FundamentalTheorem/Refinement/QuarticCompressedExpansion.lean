/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingular
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticCompressedAhat
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticCompressedNormForm
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticKoszulExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticSkewExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.QutritRootRank
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedStepTwo
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankTwoCompression
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Full `HasWordExpansion` for all irreducible subspaces of `M_4(ℂ)`

Completes the `(2, 1)`-compressed branch of `M_4(ℂ)` and assembles the full
`HasWordExpansion` theorem for every irreducible subspace of `M_d(ℂ)` (`d ≤ 4`), feeding the
unconditional `D = 4` and multi-4-block Theorem 4.1 proofs for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.hasWordExpansion_of_compressed_two_one_fin_four`: `(2, 1)`-compressed word expansion
   combining step-2 expansion (`CodimTwoCompressedStepTwo`), the `dim ahat(S) ≥ 2` and
   `dim range(c, f) = dim range(f, g) = 2` invertible-square branches (`QuarticCompressedAhat`),
   and transpose reduction to the `s_q = 1` normal form (`QuarticCompressedNormForm`).
2. `Matrix.hasWordExpansion_of_irreducible_fin_four`: complete `HasWordExpansion` for every
   irreducible subspace of `M_4(ℂ)`.
3. `Matrix.hasWordExpansion_of_irreducible_le_four`: unified `HasWordExpansion` for all
   irreducible subspaces of dimension `d ≤ 4`.

**Scope restriction (irreducible subspaces of dimension `d ≤ 4`):** Establishes
`HasWordExpansion` for every irreducible matrix subspace of dimension `≤ 4`; irreducible
singular nonunital subspaces at `d ≥ 5` remain open. See
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem mem_sup_left mem_sup_right)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Vec2 := Fin 2 → ℂ

private def shearCol3 (a0 a1 a2 : ℂ) : Mat4 :=
  Matrix.of ![![1, 0, 0, a0], ![0, 1, 0, a1], ![0, 0, 1, a2], ![0, 0, 0, 1]]

private lemma shearCol3_mul_apply (a0 a1 a2 : ℂ) (N : Mat4) (i j : Fin 4) :
    (shearCol3 a0 a1 a2 * N) i j = N i j + (![a0, a1, a2, 0] : Vec4) i * N 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  match i with
  | 0 => change 1 * _ + 0 * _ + 0 * _ + a0 * _ = N 0 j + a0 * N 3 j; ring
  | 1 => change 0 * _ + 1 * _ + 0 * _ + a1 * _ = N 1 j + a1 * N 3 j; ring
  | 2 => change 0 * _ + 0 * _ + 1 * _ + a2 * _ = N 2 j + a2 * N 3 j; ring
  | 3 => change 0 * _ + 0 * _ + 0 * _ + 1 * _ = N 3 j + 0 * N 3 j; ring

private lemma mul_shearCol3_apply (a0 a1 a2 : ℂ) (N : Mat4) (i j : Fin 4) :
    (N * shearCol3 a0 a1 a2) i j =
      N i j + if j = 3 then a0 * N i 0 + a1 * N i 1 + a2 * N i 2 else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  match j with
  | 0 => change _ * 1 + _ * 0 + _ * 0 + _ * 0 = N i 0 + 0; ring
  | 1 => change _ * 0 + _ * 1 + _ * 0 + _ * 0 = N i 1 + 0; ring
  | 2 => change _ * 0 + _ * 0 + _ * 1 + _ * 0 = N i 2 + 0; ring
  | 3 =>
    change _ * a0 + _ * a1 + _ * a2 + _ * 1 = N i 3 + (a0 * N i 0 + a1 * N i 1 + a2 * N i 2)
    ring

private lemma shearCol3_mul_inv (a0 a1 a2 : ℂ) :
    shearCol3 a0 a1 a2 * shearCol3 (-a0) (-a1) (-a2) = 1 := Matrix.ext fun i j => by
  rw [shearCol3_mul_apply]
  match j with
  | 0 | 1 | 2 =>
    refine (congrArg _ (mul_zero _)).trans ((add_zero _).trans ?_)
    match i with
    | 0 | 1 | 2 | 3 => rfl
  | 3 =>
    match i with
    | 0 => change -a0 + a0 * 1 = 0; ring
    | 1 => change -a1 + a1 * 1 = 0; ring
    | 2 => change -a2 + a2 * 1 = 0; ring
    | 3 => change (1 : ℂ) + 0 * 1 = 1; ring

private lemma shearCol3_inv_mul (a0 a1 a2 : ℂ) :
    shearCol3 (-a0) (-a1) (-a2) * shearCol3 a0 a1 a2 = 1 := by
  simpa using shearCol3_mul_inv (-a0) (-a1) (-a2)

private lemma shearCol3_conj_apply (a0 a1 a2 : ℂ) (M : Mat4) (i j : Fin 4) :
    let a : Vec4 := ![a0, a1, a2, 0]
    (shearCol3 (-a0) (-a1) (-a2) * M * shearCol3 a0 a1 a2) i j =
      (M i j - a i * M 3 j) +
        if j = 3 then a0 * (M i 0 - a i * M 3 0) + a1 * (M i 1 - a i * M 3 1) +
          a2 * (M i 2 - a i * M 3 2) else 0 := by
  have hneg : ∀ i, (![-a0, -a1, -a2, 0] : Vec4) i = -(![a0, a1, a2, 0] : Vec4) i := fun
    | 0 | 1 | 2 => rfl
    | 3 => neg_zero.symm
  simp only [mul_shearCol3_apply, shearCol3_mul_apply, hneg]
  split_ifs <;> ring

/-- The permutation matrix exchanging the last two basis vectors. -/
private def swapLast : Mat4 :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]

private lemma swapLast_mul_apply (N : Mat4) (i j : Fin 4) :
    (swapLast * N) i j = N ((![0, 1, 3, 2] : Fin 4 → Fin 4) i) j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  match i with
  | 0 => change 1 * _ + 0 * _ + 0 * _ + 0 * _ = N 0 j; ring
  | 1 => change 0 * _ + 1 * _ + 0 * _ + 0 * _ = N 1 j; ring
  | 2 => change 0 * _ + 0 * _ + 0 * _ + 1 * _ = N 3 j; ring
  | 3 => change 0 * _ + 0 * _ + 1 * _ + 0 * _ = N 2 j; ring

private lemma mul_swapLast_apply (N : Mat4) (i j : Fin 4) :
    (N * swapLast) i j = N i ((![0, 1, 3, 2] : Fin 4 → Fin 4) j) := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  match j with
  | 0 => change _ * 1 + _ * 0 + _ * 0 + _ * 0 = N i 0; ring
  | 1 => change _ * 0 + _ * 1 + _ * 0 + _ * 0 = N i 1; ring
  | 2 => change _ * 0 + _ * 0 + _ * 0 + _ * 1 = N i 3; ring
  | 3 => change _ * 0 + _ * 0 + _ * 1 + _ * 0 = N i 2; ring

private lemma swapLast_mul_self : swapLast * swapLast = 1 := Matrix.ext fun i j => by
  rw [swapLast_mul_apply]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 => rfl
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl

/-- Step 2 of the `(2, 1)`-compressed branch: in the standard form, the absence of a common
right kernel forces `v(S0) = ℂ²`. -/
private lemma exists_mem_row_two_of_std (S0 : Submodule ℂ Mat4)
    (hNoR0 : ∀ x : Vec4, (∀ M ∈ S0, M *ᵥ x = 0) → x = 0)
    (h210 : ∀ M ∈ S0,
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0) :
    ∀ w : Vec2, ∃ M ∈ S0, M 2 0 = w 0 ∧ M 2 1 = w 1 := by
  let vL : Mat4 →ₗ[ℂ] Vec2 :=
    ⟨⟨fun M => ![M 2 0, M 2 1], fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
     fun _ _ => funext fun i => by fin_cases i <;> simp⟩
  have hTop : S0.map vL = ⊤ := by
    by_contra hne
    obtain ⟨ψ, hψne, hψker⟩ := (S0.map vL).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let x : Vec4 := ![ψ ![1, 0], ψ ![0, 1], 0, 0]
    have hx0 : x = 0 := hNoR0 x fun M hMS => funext fun i => by
      have hM := h210 M hMS
      have hψM : ψ (vL M) = 0 := mem_ker.mp (hψker (mem_map_of_mem hMS))
      have hvDecomp : vL M = M 2 0 • (![1, 0] : Vec2) + M 2 1 • (![0, 1] : Vec2) :=
        funext fun j => by fin_cases j <;> simp [vL]
      rw [hvDecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hψM
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x, hM.1, hM.2.1]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x, hM.2.2.1, hM.2.2.2.1]
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x] using hψM
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x, hM.2.2.2.2.1, hM.2.2.2.2.2]
    exact hψne <| LinearMap.ext fun w => by
      have hw : w = w 0 • (![1, 0] : Vec2) + w 1 • (![0, 1] : Vec2) :=
        funext fun j => by fin_cases j <;> simp
      rw [hw, map_add, map_smul, map_smul]
      have h0 : ψ ![1, 0] = 0 := by simpa [x] using congrFun hx0 0
      have h1 : ψ ![0, 1] = 0 := by simpa [x] using congrFun hx0 1
      simp [h0, h1]
  intro w
  obtain ⟨M, hMS, hMw⟩ := mem_map.mp (hTop ▸ Submodule.mem_top : w ∈ S0.map vL)
  exact ⟨M, hMS, by simpa [vL] using congrFun hMw 0, by simpa [vL] using congrFun hMw 1⟩

/-- Step 2 of the `(2, 1)`-compressed branch: in the standard form, irreducibility forces
`f(S0) = ℂ`. -/
private lemma exists_mem_entry_three_two_of_std (S0 : Submodule ℂ Mat4)
    (hIrr0 : ∀ U : Submodule ℂ Vec4, (∀ M ∈ S0, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (h210 : ∀ M ∈ S0,
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0) :
    ∃ M ∈ S0, M 3 2 = 1 := by
  obtain ⟨M, hMS, hMf⟩ : ∃ M ∈ S0, M 3 2 ≠ 0 := by
    by_contra h; push Not at h
    let U3 : Submodule ℂ Vec4 := ker (LinearMap.proj (3 : Fin 4))
    rcases hIrr0 U3 (fun M hMS v hv => by
      have hM := h210 M hMS; have hfM := h M hMS; have hv3 : v 3 = 0 := mem_ker.mp hv
      refine mem_ker.mpr ?_
      change (M *ᵥ v) 3 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hM.2.2.2.2.1, hM.2.2.2.2.2, hfM, hv3])
      with hbot | htop
    · have h0 : (Pi.single 0 (1 : ℂ) : Vec4) ∈ U3 := mem_ker.mpr rfl
      have := (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ h0)
      simpa using congrFun this 0
    · have h3 : (Pi.single 3 (1 : ℂ) : Vec4) ∈ U3 := htop ▸ Submodule.mem_top
      exact one_ne_zero (mem_ker.mp h3)
  exact ⟨(M 3 2)⁻¹ • M, S0.smul_mem _ hMS, by simp [inv_mul_cancel₀ hMf]⟩

/-- In the sheared standard form, the absence of a common left kernel forces `b(S1) = ℂ²`. -/
private lemma exists_mem_col_three_of_std (S1 : Submodule ℂ Mat4)
    (hNoL1 : ∀ y : Vec4, (∀ M ∈ S1, Mᵀ *ᵥ y = 0) → y = 0)
    (hForm1 : ∀ M ∈ S1, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0) :
    ∀ w : Vec2, ∃ M ∈ S1, M 0 3 = w 0 ∧ M 1 3 = w 1 := by
  let bL : Mat4 →ₗ[ℂ] Vec2 :=
    ⟨⟨fun M => ![M 0 3, M 1 3], fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
     fun _ _ => funext fun i => by fin_cases i <;> simp⟩
  have hTop : S1.map bL = ⊤ := by
    by_contra hne
    obtain ⟨ψ, hψne, hψker⟩ := (S1.map bL).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let y : Vec4 := ![ψ ![1, 0], ψ ![0, 1], 0, 0]
    have hy0 : y = 0 := hNoL1 y fun M hMS => funext fun i => by
      have hM := hForm1 M hMS
      have hψM : ψ (bL M) = 0 := mem_ker.mp (hψker (mem_map_of_mem hMS))
      have hbDecomp : bL M = M 0 3 • (![1, 0] : Vec2) + M 1 3 • (![0, 1] : Vec2) :=
        funext fun j => by fin_cases j <;> simp [bL]
      rw [hbDecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hψM
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y, hM.1, hM.2.2.2.1]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y, hM.2.1, hM.2.2.2.2.1]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y, hM.2.2.1, hM.2.2.2.2.2.1]
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, y, mul_comm] using hψM
    exact hψne <| LinearMap.ext fun w => by
      have hw : w = w 0 • (![1, 0] : Vec2) + w 1 • (![0, 1] : Vec2) :=
        funext fun j => by fin_cases j <;> simp
      rw [hw, map_add, map_smul, map_smul]
      have h0 : ψ ![1, 0] = 0 := by simpa [y] using congrFun hy0 0
      have h1 : ψ ![0, 1] = 0 := by simpa [y] using congrFun hy0 1
      simp [h0, h1]
  intro w
  obtain ⟨M, hMS, hMw⟩ := mem_map.mp (hTop ▸ Submodule.mem_top : w ∈ S1.map bL)
  exact ⟨M, hMS, by simpa [bL] using congrFun hMw 0, by simpa [bL] using congrFun hMw 1⟩

/-- The sheared standard form with `dim range(c, f) = 2` and `dim range(f, g) = 1`: writing
`g = g0 * f`, a shear, a transpose and the swap `2 ↔ 3` reach the `s_q = 1` normal form. -/
private lemma hasWordExpansion_of_std_of_g_dep (S1 : Submodule ℂ Mat4)
    (hIrr1 : ∀ U : Submodule ℂ Vec4, (∀ M ∈ S1, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hForm1 : ∀ M ∈ S1, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hv1 : ∀ w : Vec2, ∃ M ∈ S1, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hb1 : ∀ w : Vec2, ∃ M ∈ S1, M 0 3 = w 0 ∧ M 1 3 = w 1)
    {Mf1 : Mat4} (hMf1S : Mf1 ∈ S1) (hMf1f : Mf1 3 2 = 1)
    (hg : ∀ M ∈ S1, M 3 2 = 0 → M 3 3 = 0) :
    HasWordExpansion S1 := by
  let g0 := Mf1 3 3
  have hgProp (M : Mat4) (hM : M ∈ S1) : M 3 3 = M 3 2 * g0 := by
    have h := hg (M - M 3 2 • Mf1) (S1.sub_mem hM (S1.smul_mem _ hMf1S)) (by simp [hMf1f])
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h; linear_combination h
  let c3 := conjByMat (shearCol3 0 0 (-g0)) (shearCol3 (-0) (-0) (-(-g0)))
    (shearCol3_mul_inv 0 0 (-g0)) (shearCol3_inv_mul 0 0 (-g0))
  refine hasWordExpansion_of_algEquiv c3 ?_
  let S3 : Submodule ℂ Mat4 := S1.map c3.toAlgHom.toLinearMap
  change HasWordExpansion S3
  let P23 : Mat4 := swapLast
  have hP23sq : P23 * P23 = 1 := swapLast_mul_self
  let cSwap := conjByMat P23 P23 hP23sq hP23sq
  rw [hasWordExpansion_iff_transpose]
  refine hasWordExpansion_of_algEquiv cSwap ?_
  let S4 : Submodule ℂ Mat4 :=
    (S3.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap).map
      cSwap.toAlgHom.toLinearMap
  change HasWordExpansion S4
  have hNoL3 := no_left_ker_of_irreducible (by norm_num)
    (isIrreducible_map_conjByMat hIrr1 _ _
      (shearCol3_mul_inv 0 0 (-g0)) (shearCol3_inv_mul 0 0 (-g0)))
  let sw : Fin 4 → Fin 4 := ![0, 1, 3, 2]
  have hP23_apply (N : Mat4) (i j : Fin 4) :
      (P23 * N * P23) i j = N (sw i) (sw j) :=
    (mul_swapLast_apply _ i j).trans (swapLast_mul_apply N i _)
  have hForm3 : ∀ M ∈ S3, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 3 = 0 := by
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨m00, m01, m02, m10, m11, m12, m30, m31⟩ := hForm1 M hM
    have mg := hgProp M hM
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (change (shearCol3 (-0) (-0) (-(-g0)) * M * shearCol3 0 0 (-g0)) _ _ = 0;
       rw [shearCol3_conj_apply];
       simp [m00, m01, m02, m10, m11, m12, m30, m31, mg, mul_comm])
  have hForm4 : ∀ M ∈ S4, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 := by
    rintro _ ⟨_, ⟨N, hN, rfl⟩, rfl⟩
    obtain ⟨n00, n01, n02, n10, n11, n12, n30, n31, n33⟩ := hForm3 N hN
    change (P23 * Nᵀ * P23) 0 0 = 0 ∧ (P23 * Nᵀ * P23) 0 1 = 0 ∧ (P23 * Nᵀ * P23) 0 2 = 0 ∧
      (P23 * Nᵀ * P23) 1 0 = 0 ∧ (P23 * Nᵀ * P23) 1 1 = 0 ∧ (P23 * Nᵀ * P23) 1 2 = 0 ∧
      (P23 * Nᵀ * P23) 2 2 = 0 ∧ (P23 * Nᵀ * P23) 3 0 = 0 ∧ (P23 * Nᵀ * P23) 3 1 = 0
    simp [hP23_apply, sw, n00, n01, n02, n10, n11, n12, n30, n31, n33]
  have hb4 : ∀ w : Vec2, ∃ M ∈ S4, M 0 3 = w 0 ∧ M 1 3 = w 1 := fun w => by
    obtain ⟨M, hM, hM0, hM1⟩ := hv1 w
    obtain ⟨_, _, _, _, _, _, m30, m31⟩ := hForm1 M hM
    refine ⟨cSwap ((c3 M)ᵀ), mem_map_of_mem (mem_map_of_mem (mem_map_of_mem hM)), ?_, ?_⟩
    · change (P23 * (shearCol3 (-0) (-0) (-(-g0)) * M * shearCol3 0 0 (-g0))ᵀ * P23) 0 3 =
        w 0
      rw [hP23_apply]; simp only [sw, Matrix.transpose_apply]; rw [shearCol3_conj_apply]
      simp [hM0, m30]
    · change (P23 * (shearCol3 (-0) (-0) (-(-g0)) * M * shearCol3 0 0 (-g0))ᵀ * P23) 1 3 =
        w 1
      rw [hP23_apply]; simp only [sw, Matrix.transpose_apply]; rw [shearCol3_conj_apply]
      simp [hM1, m31]
  have hv4 : ∀ w : Vec2, ∃ M ∈ S4, M 2 0 = w 0 ∧ M 2 1 = w 1 := fun w => by
    obtain ⟨M, hM, hM0, hM1⟩ := hb1 w
    obtain ⟨_, _, m02, _, _, m12, _, _⟩ := hForm1 M hM
    refine ⟨cSwap ((c3 M)ᵀ), mem_map_of_mem (mem_map_of_mem (mem_map_of_mem hM)), ?_, ?_⟩
    · change (P23 * (shearCol3 (-0) (-0) (-(-g0)) * M * shearCol3 0 0 (-g0))ᵀ * P23) 2 0 =
        w 0
      rw [hP23_apply]; simp only [sw, Matrix.transpose_apply]; rw [shearCol3_conj_apply]
      simp [hM0, m02]
    · change (P23 * (shearCol3 (-0) (-0) (-(-g0)) * M * shearCol3 0 0 (-g0))ᵀ * P23) 2 1 =
        w 1
      rw [hP23_apply]; simp only [sw, Matrix.transpose_apply]; rw [shearCol3_conj_apply]
      simp [hM1, m12]
  have hf4 : ∃ M ∈ S4, M 3 2 = 1 :=
    ⟨cSwap ((c3 Mf1)ᵀ), mem_map_of_mem (mem_map_of_mem (mem_map_of_mem hMf1S)), by
      change (P23 * (shearCol3 (-0) (-0) (-(-g0)) * Mf1 * shearCol3 0 0 (-g0))ᵀ * P23) 3 2 =
        1
      rw [hP23_apply]; simp only [sw, Matrix.transpose_apply]; rw [shearCol3_conj_apply]
      simp [hMf1f]⟩
  have hNoR4 : ∀ x : Vec4, (∀ M ∈ S4, M *ᵥ x = 0) → x = 0 := fun x hx => by
    have hPx : P23 *ᵥ x = 0 := hNoL3 (P23 *ᵥ x) fun M hMS3 => by
      have h := congrArg (P23 *ᵥ ·) (hx (cSwap Mᵀ) (mem_map_of_mem (mem_map_of_mem hMS3)))
      change P23 *ᵥ ((P23 * Mᵀ * P23) *ᵥ x) = P23 *ᵥ 0 at h
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP23sq,
        Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h
    simpa [Matrix.mulVec_mulVec, hP23sq] using congrArg (P23 *ᵥ ·) hPx
  exact hasWordExpansion_of_compressed_sq_one_std S4 hForm4 hb4 hv4 hf4 hNoR4

/-- The sheared standard form with `dim range(c, f) = 1`: a shear conjugates `c` to zero,
giving the `s_q = 1` normal form. -/
private lemma hasWordExpansion_of_std_of_c_dep (S1 : Submodule ℂ Mat4)
    (hIrr1 : ∀ U : Submodule ℂ Vec4, (∀ M ∈ S1, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hForm1 : ∀ M ∈ S1, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hv1 : ∀ w : Vec2, ∃ M ∈ S1, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hb1 : ∀ w : Vec2, ∃ M ∈ S1, M 0 3 = w 0 ∧ M 1 3 = w 1)
    {Mf1 : Mat4} (hMf1S : Mf1 ∈ S1) (hMf1f : Mf1 3 2 = 1)
    (hc : ∀ M ∈ S1, M 3 2 = 0 → M 2 2 = 0) :
    HasWordExpansion S1 := by
  let c0val := Mf1 2 2
  have hcProp (M : Mat4) (hM : M ∈ S1) : M 2 2 = M 3 2 * c0val := by
    have h := hc (M - M 3 2 • Mf1) (S1.sub_mem hM (S1.smul_mem _ hMf1S)) (by simp [hMf1f])
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h; linear_combination h
  let c2 := conjByMat (shearCol3 0 0 c0val) (shearCol3 (-0) (-0) (-c0val))
    (shearCol3_mul_inv 0 0 c0val) (shearCol3_inv_mul 0 0 c0val)
  refine hasWordExpansion_of_algEquiv c2 ?_
  let S2 : Submodule ℂ Mat4 := S1.map c2.toAlgHom.toLinearMap
  change HasWordExpansion S2
  have hForm2 : ∀ M ∈ S2, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 := by
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨m00, m01, m02, m10, m11, m12, m30, m31⟩ := hForm1 M hM
    have mc := hcProp M hM
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (change (shearCol3 (-0) (-0) (-c0val) * M * shearCol3 0 0 c0val) _ _ = 0;
       rw [shearCol3_conj_apply];
       simp [m00, m01, m02, m10, m11, m12, m30, m31, mc, mul_comm])
  have hb2 : ∀ w : Vec2, ∃ M ∈ S2, M 0 3 = w 0 ∧ M 1 3 = w 1 := fun w => by
    obtain ⟨M, hM, hM0, hM1⟩ := hb1 w
    obtain ⟨_, _, m02, _, _, m12, _, _⟩ := hForm1 M hM
    refine ⟨c2 M, mem_map_of_mem hM, ?_, ?_⟩
    · change (shearCol3 (-0) (-0) (-c0val) * M * shearCol3 0 0 c0val) 0 3 = w 0
      rw [shearCol3_conj_apply]; simp [hM0, m02]
    · change (shearCol3 (-0) (-0) (-c0val) * M * shearCol3 0 0 c0val) 1 3 = w 1
      rw [shearCol3_conj_apply]; simp [hM1, m12]
  have hv2 : ∀ w : Vec2, ∃ M ∈ S2, M 2 0 = w 0 ∧ M 2 1 = w 1 := fun w => by
    obtain ⟨M, hM, hM0, hM1⟩ := hv1 w
    obtain ⟨_, _, _, _, _, _, m30, m31⟩ := hForm1 M hM
    refine ⟨c2 M, mem_map_of_mem hM, ?_, ?_⟩
    · change (shearCol3 (-0) (-0) (-c0val) * M * shearCol3 0 0 c0val) 2 0 = w 0
      rw [shearCol3_conj_apply]; simp [hM0, m30]
    · change (shearCol3 (-0) (-0) (-c0val) * M * shearCol3 0 0 c0val) 2 1 = w 1
      rw [shearCol3_conj_apply]; simp [hM1, m31]
  have hf2 : ∃ M ∈ S2, M 3 2 = 1 := ⟨c2 Mf1, mem_map_of_mem hMf1S, by
    change (shearCol3 (-0) (-0) (-c0val) * Mf1 * shearCol3 0 0 c0val) 3 2 = 1
    rw [shearCol3_conj_apply]; simp [hMf1f]⟩
  have hNoR2 := no_right_ker_of_irreducible (by norm_num)
    (isIrreducible_map_conjByMat hIrr1 _ _
      (shearCol3_mul_inv 0 0 c0val) (shearCol3_inv_mul 0 0 c0val))
  exact hasWordExpansion_of_compressed_sq_one_std S2 hForm2 hb2 hv2 hf2 hNoR2

private lemma codimTwoStd_fin_four {S : Submodule ℂ Mat4}
    (h21 : ∀ M ∈ S, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hv : ∀ w : Vec2, ∃ M ∈ S, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hf : ∃ M ∈ S, M 3 2 = 1)
    (hNoR : ∀ x : Vec4, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Vec4, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0) :
    CodimTwoStd (m := 2) S :=
  ⟨fun M hM i j => by
      obtain ⟨h00, h01, h10, h11, _, _⟩ := h21 M hM
      fin_cases i <;> fin_cases j <;> [exact h00; exact h01; exact h10; exact h11],
    fun M hM j => by
      obtain ⟨_, _, _, _, h30, h31⟩ := h21 M hM
      fin_cases j <;> [exact h30; exact h31],
    fun w => by
      obtain ⟨M, hM, h0, h1⟩ := hv w
      exact ⟨M, hM, funext fun j => by fin_cases j <;> [exact h0; exact h1]⟩,
    hf, hNoR, hNoL⟩

/-- Step 3 of the `(2, 1)`-compressed branch after the `â`-shear: split on `dim range(c, f)` and
`dim range(f, g)`. -/
private lemma hasWordExpansion_of_std (S1 : Submodule ℂ Mat4)
    (hIrr1 : ∀ U : Submodule ℂ Vec4, (∀ M ∈ S1, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hForm1 : ∀ M ∈ S1, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0)
    (hv1 : ∀ w : Vec2, ∃ M ∈ S1, M 2 0 = w 0 ∧ M 2 1 = w 1)
    (hf1 : ∃ M ∈ S1, M 3 2 = 1) :
    HasWordExpansion S1 := by
  have hNoR1 := no_right_ker_of_irreducible (by norm_num) hIrr1
  have hNoL1 := no_left_ker_of_irreducible (by norm_num) hIrr1
  have h211 (M : Mat4) (hM : M ∈ S1) :
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 := by
    have h := hForm1 M hM
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  have hb1 := exists_mem_col_three_of_std S1 hNoL1 hForm1
  obtain ⟨Mf1, hMf1S, hMf1f⟩ := hf1
  -- Split on `dim range(c, f) = 2` vs `= 1`.
  by_cases hc : ∃ M ∈ S1, M 3 2 = 0 ∧ M 2 2 ≠ 0
  · by_cases hg : ∃ M ∈ S1, M 3 2 = 0 ∧ M 3 3 ≠ 0
    · obtain ⟨G, hGsq, hGu⟩ := exists_isUnit_mem_sq_of_compressed_cf_fg_two_std S1 hForm1 hb1 hv1
        ⟨Mf1, hMf1S, hMf1f⟩ hc hg
      refine hasWordExpansion_of_unit_mem_pow (q := 2) (by norm_num)
        (by rwa [pow_two]) hGu fun m hm hle K hKS => ?_
      rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
      · rw [wordExpand_one]
      · rw [wordExpand_two]
        exact finrank_le_mul_add_mul_of_codimTwoStd (le_refl 2)
          (codimTwoStd_fin_four h211 hv1 ⟨Mf1, hMf1S, hMf1f⟩ hNoR1 hNoL1) hKS
    · push Not at hg
      exact hasWordExpansion_of_std_of_g_dep S1 hIrr1 hForm1 hv1 hb1 hMf1S hMf1f hg
  · push Not at hc
    exact hasWordExpansion_of_std_of_c_dep S1 hIrr1 hForm1 hv1 hb1 hMf1S hMf1f hc


/-- **`(2, 1)`-compressed word expansion**: every irreducible `(2, 1)`-compressed
subspace `S ≤ M_4(ℂ)` containing a rank-3 matrix satisfies `HasWordExpansion S`. -/
theorem hasWordExpansion_of_compressed_two_one_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hIrr : ∀ U : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hRk3 : ∃ M ∈ S, finrank ℂ (range M.mulVecLin) = 3)
    (V W : Submodule ℂ (Fin 4 → ℂ)) (hV : finrank ℂ V = 2) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) :
    HasWordExpansion S := by
  -- Step 1: Conjugate `(V, W)` to `(span(e₀, e₁), span(e₂))`.
  have hDisjVW : V ⊓ W = ⊥ := by
    by_contra hne
    have hWleV : W ≤ V := by
      have hInf : V ⊓ W = W := Submodule.eq_of_le_of_finrank_eq inf_le_right (by
        have hpos : 0 < finrank ℂ (V ⊓ W : Submodule ℂ (Fin 4 → ℂ)) :=
          Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
        have hle : finrank ℂ (V ⊓ W : Submodule ℂ (Fin 4 → ℂ)) ≤ finrank ℂ W :=
          finrank_mono inf_le_right
        omega)
      exact hInf ▸ inf_le_left
    rcases hIrr V (fun M hM v hv => hWleV (hComp M hM v hv)) with hbot | htop
    · rw [hbot, finrank_bot] at hV; omega
    · rw [htop, finrank_top, Module.finrank_fin_fun] at hV; omega
  have hVWdim : finrank ℂ (V ⊔ W : Submodule ℂ (Fin 4 → ℂ)) = 3 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hDisjVW, finrank_bot, add_zero, hV, hW] at hs; exact hs
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (V ⊔ W)
  have hCdim : finrank ℂ C = 1 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (V ⊔ W) C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun, hVWdim] at hs
    omega
  let bV := Module.finBasisOfFinrankEq ℂ V hV
  let bW := Module.finBasisOfFinrankEq ℂ W hW
  let bC := Module.finBasisOfFinrankEq ℂ C hCdim
  let cols : Fin 4 → Vec4 := ![(bV 0 : Vec4), (bV 1 : Vec4), (bW 0 : Vec4), (bC 0 : Vec4)]
  let P : Mat4 := Matrix.of fun r c => cols c r
  have hPunit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr <| isUnit_iff_ne_zero.mpr <| by
    intro hdet
    obtain ⟨c, hc0, hPc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hLin : c 0 • (bV 0 : Vec4) + c 1 • (bV 1 : Vec4) + c 2 • (bW 0 : Vec4) +
        c 3 • (bC 0 : Vec4) = 0 := funext fun r => by
      have hr := congrFun hPc r
      simpa [-map_zero, P, cols, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm,
        add_assoc] using hr
    have hCmem : c 3 • (bC 0 : Vec4) ∈ (V ⊔ W) ⊓ C :=
      ⟨by
        rw [show c 3 • (bC 0 : Vec4) =
          -(c 0 • (bV 0 : Vec4) + c 1 • (bV 1 : Vec4) + c 2 • (bW 0 : Vec4)) by
          rw [eq_neg_of_add_eq_zero_right hLin]]
        exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (mem_sup_left (V.smul_mem _ (bV 0).property))
          (mem_sup_left (V.smul_mem _ (bV 1).property)))
          (mem_sup_right (W.smul_mem _ (bW 0).property))),
       C.smul_mem _ (bC 0).property⟩
    have hc3 : c 3 = 0 := (smul_eq_zero.mp ((Submodule.mem_bot (R := ℂ)).mp
      (hC.inf_eq_bot ▸ hCmem))).resolve_right fun h => bC.ne_zero 0 (Subtype.ext h)
    have hWmem : c 2 • (bW 0 : Vec4) ∈ V ⊓ W :=
      ⟨by
        have h0 : c 0 • (bV 0 : Vec4) + c 1 • (bV 1 : Vec4) + c 2 • (bW 0 : Vec4) = 0 := by
          rwa [hc3, zero_smul, add_zero] at hLin
        rw [eq_neg_of_add_eq_zero_right h0]
        exact Submodule.neg_mem _
          (V.add_mem (V.smul_mem _ (bV 0).property) (V.smul_mem _ (bV 1).property)),
       W.smul_mem _ (bW 0).property⟩
    have hc2 : c 2 = 0 := (smul_eq_zero.mp ((Submodule.mem_bot (R := ℂ)).mp
      (hDisjVW ▸ hWmem))).resolve_right fun h => bW.ne_zero 0 (Subtype.ext h)
    have hV0 : ∑ i : Fin 2, c i.castSucc.castSucc • (bV i : Vec4) = 0 := by
      rw [hc3, hc2, zero_smul, zero_smul, add_zero, add_zero] at hLin
      exact (Fin.sum_univ_two _).trans hLin
    have hc01 := Fintype.linearIndependent_iff.mp
      (bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V))
      (fun i => c i.castSucc.castSucc) hV0
    exact hc0 <| funext fun i => by
      fin_cases i <;> [exact hc01 0; exact hc01 1; exact hc2; exact hc3]
  obtain ⟨⟨P', Pinv, hPPi, hPiP⟩, hPeq⟩ := hPunit
  have hP' : P' = P := hPeq; subst hP'
  let c0 := conjByMat P Pinv hPPi hPiP
  refine hasWordExpansion_of_algEquiv c0 ?_
  let S0 : Submodule ℂ Mat4 := S.map c0.toAlgHom.toLinearMap
  change HasWordExpansion S0
  have hIrr0 := isIrreducible_map_conjByMat hIrr P Pinv hPPi hPiP
  have hNoR0 := no_right_ker_of_irreducible (by norm_num) hIrr0
  have hNoL0 := no_left_ker_of_irreducible (by norm_num) hIrr0
  have hRk30 : ∃ M ∈ S0, finrank ℂ (range M.mulVecLin) = 3 := by
    obtain ⟨M, hMS, hMr⟩ := hRk3
    refine ⟨c0 M, mem_map_of_mem hMS, ?_⟩
    have hEq : range (c0 M).mulVecLin = (range M.mulVecLin).map Pinv.mulVecLin := by
      ext y; simp only [LinearMap.mem_range, mem_map]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨M *ᵥ (P *ᵥ x), ⟨P *ᵥ x, rfl⟩, by
          change Pinv *ᵥ (M *ᵥ (P *ᵥ x)) = (Pinv * M * P) *ᵥ x
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨Pinv *ᵥ x, by
          change (Pinv * M * P) *ᵥ (Pinv *ᵥ x) = Pinv *ᵥ (M *ᵥ x)
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hPPi, Matrix.mul_one,
            ← Matrix.mulVec_mulVec]⟩
    have hinj : Function.Injective Pinv.mulVecLin := fun _ _ e => by
      simpa [Matrix.mulVec_mulVec, hPPi] using congrArg (P *ᵥ ·) e
    rw [hEq, (Submodule.equivMapOfInjective _ hinj (range M.mulVecLin)).symm.finrank_eq, hMr]
  have h210 : ∀ M ∈ S0,
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 := by
    have hWsp : Submodule.span ℂ {(bW 0 : Vec4)} = W := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (bW 0).property))
      (by rw [finrank_span_singleton (fun h => bW.ne_zero 0 (Subtype.ext h)), hW])
    have hPcol (j : Fin 4) : P *ᵥ Pi.single j (1 : ℂ) = cols j := funext fun r => by
      simp [P]
    rintro _ ⟨M, hMS, rfl⟩
    have hcol (j : Fin 2) : ∃ t : ℂ, c0 M *ᵥ Pi.single j.castSucc.castSucc 1 =
        t • Pi.single 2 (1 : ℂ) := by
      have hvMem : cols j.castSucc.castSucc ∈ V := by
        fin_cases j <;> [exact (bV 0).property; exact (bV 1).property]
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hWsp.symm ▸ hComp M hMS _ hvMem)
      refine ⟨t, ?_⟩
      change (Pinv * M * P) *ᵥ Pi.single j.castSucc.castSucc 1 = t • Pi.single 2 1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPcol, ← ht,
        show (bW 0 : Vec4) = P *ᵥ Pi.single 2 1 from (hPcol 2).symm, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hPiP, Matrix.one_mulVec]
    obtain ⟨t0, ht0⟩ := hcol 0; obtain ⟨t1, ht1⟩ := hcol 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Matrix.mulVec_single_one] using congrFun ht0 0
    · simpa [Matrix.mulVec_single_one] using congrFun ht1 0
    · simpa [Matrix.mulVec_single_one] using congrFun ht0 1
    · simpa [Matrix.mulVec_single_one] using congrFun ht1 1
    · simpa [Matrix.mulVec_single_one] using congrFun ht0 3
    · simpa [Matrix.mulVec_single_one] using congrFun ht1 3
  -- Step 2: Deduce `v(S0) = ℂ²` and `f(S0) = ℂ` from irreducibility.
  have hv0 := exists_mem_row_two_of_std S0 hNoR0 h210
  have hf0 := exists_mem_entry_three_two_of_std S0 hIrr0 h210
  -- Step 3: Split on `dim â(S0) ≥ 2` vs `dim â(S0) = 1`.
  by_cases hAhat : ∃ M ∈ S0, M 3 2 = 0 ∧ (M 0 2 ≠ 0 ∨ M 1 2 ≠ 0)
  · obtain ⟨G, hGsq, hGu⟩ :=
      exists_isUnit_mem_sq_of_compressed_dim_ahat_ge_two_std S0 h210 hv0 hf0 hNoL0 hRk30 hAhat
    refine hasWordExpansion_of_unit_mem_pow (q := 2) (by norm_num)
      (by rwa [pow_two]) hGu fun m hm hle K hKS => ?_
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · rw [wordExpand_one]
    · rw [wordExpand_two]
      exact finrank_le_mul_add_mul_of_codimTwoStd (le_refl 2)
        (codimTwoStd_fin_four h210 hv0 hf0 hNoR0 hNoL0) hKS
  · push Not at hAhat
    obtain ⟨Mf, hMfS, hMf1⟩ := hf0
    let w0 := Mf 0 2; let w1 := Mf 1 2
    have haProp (M : Mat4) (hM : M ∈ S0) : M 0 2 = M 3 2 * w0 ∧ M 1 2 = M 3 2 * w1 := by
      have h := hAhat (M - M 3 2 • Mf) (S0.sub_mem hM (S0.smul_mem _ hMfS)) (by simp [hMf1])
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
      exact ⟨by linear_combination h.1, by linear_combination h.2⟩
    let c1 := conjByMat (shearCol3 w0 w1 0) (shearCol3 (-w0) (-w1) (-0))
      (shearCol3_mul_inv w0 w1 0) (shearCol3_inv_mul w0 w1 0)
    refine hasWordExpansion_of_algEquiv c1 ?_
    let S1 : Submodule ℂ Mat4 := S0.map c1.toAlgHom.toLinearMap
    change HasWordExpansion S1
    have hIrr1 := isIrreducible_map_conjByMat hIrr0 _ _
      (shearCol3_mul_inv w0 w1 0) (shearCol3_inv_mul w0 w1 0)
    have hForm1 : ∀ M ∈ S1, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
        M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 := by
      rintro _ ⟨M, hM, rfl⟩
      have h := h210 M hM; have hp := haProp M hM
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (change (shearCol3 (-w0) (-w1) (-0) * M * shearCol3 w0 w1 0) _ _ = 0;
         rw [shearCol3_conj_apply];
         simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hp.1, hp.2, mul_comm])
    have hv1 : ∀ w : Vec2, ∃ M ∈ S1, M 2 0 = w 0 ∧ M 2 1 = w 1 := fun w => by
      obtain ⟨M, hM, hM0, hM1⟩ := hv0 w
      refine ⟨c1 M, mem_map_of_mem hM, ?_, ?_⟩
      · change (shearCol3 (-w0) (-w1) (-0) * M * shearCol3 w0 w1 0) 2 0 = w 0
        rw [shearCol3_conj_apply]; simp [hM0]
      · change (shearCol3 (-w0) (-w1) (-0) * M * shearCol3 w0 w1 0) 2 1 = w 1
        rw [shearCol3_conj_apply]; simp [hM1]
    have hf1 : ∃ M ∈ S1, M 3 2 = 1 := ⟨c1 Mf, mem_map_of_mem hMfS, by
      change (shearCol3 (-w0) (-w1) (-0) * Mf * shearCol3 w0 w1 0) 3 2 = 1
      rw [shearCol3_conj_apply]; simp [hMf1]⟩
    exact hasWordExpansion_of_std S1 hIrr1 hForm1 hv1 hf1

/-- **Unconditional `D = 4` `HasWordExpansion`**: every irreducible subspace `S ≤ M_4(ℂ)`
satisfies `HasWordExpansion S`. Source: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_irreducible_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    HasWordExpansion S := by
  by_cases hUnit : ∃ G ∈ S, IsUnit G
  · obtain ⟨G, hGS, hGu⟩ := hUnit; exact hasWordExpansion_of_unit_mem hGS hGu
  push Not at hUnit
  have hDet : ∀ M ∈ S, M.det = 0 := fun M hM => by
    have h := hUnit M hM; rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h
  let ST : Submodule ℂ Mat4 :=
    S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap
  have hIrrT : ∀ W : Submodule ℂ Vec4, (∀ M ∈ ST, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ :=
    (isIrreducible_iff_transpose S).mp hIrr
  by_cases h31 : ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W
  · obtain ⟨V, W, hV, hW, hComp⟩ := h31
    exact hasWordExpansion_of_compressed_pred_one (by norm_num) S hIrr V W hV hW hComp
  by_cases h31T : ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ ST, ∀ v ∈ V, M *ᵥ v ∈ W
  · obtain ⟨V, W, hV, hW, hComp⟩ := h31T
    exact (hasWordExpansion_iff_transpose S).mpr
      (hasWordExpansion_of_compressed_pred_one (by norm_num) ST hIrrT V W hV hW hComp)
  have hNoR := no_right_ker_of_irreducible (by norm_num) hIrr
  have hNoL := no_left_ker_of_irreducible (by norm_num) hIrr
  have hRk3 : ∃ M ∈ S, finrank ℂ (range M.mulVecLin) = 3 := by
    by_contra hNo3; push Not at hNo3
    have hLe2 : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 2 := fun M hM => by
      have hle4 : finrank ℂ (range M.mulVecLin) ≤ 4 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (range M.mulVecLin)
      have hne4 : finrank ℂ (range M.mulVecLin) ≠ 4 := fun h4 => by
        have hker : ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by
          have hr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
          rw [h4, Module.finrank_fin_fun] at hr; omega)
        obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hDet M hM)
        exact hv0 ((Submodule.mem_bot (R := ℂ)).mp (hker ▸ mem_ker.mpr hMv))
      have hne3 := hNo3 M hM; omega
    exact h31 (allSingular_rank_le_two_compressed_pred_one (le_refl 4) S hNoR hNoL hLe2)
  have hRk3T : ∃ M ∈ ST, finrank ℂ (range M.mulVecLin) = 3 := by
    obtain ⟨M, hMS, hMr⟩ := hRk3
    refine ⟨Mᵀ, mem_map_of_mem hMS, ?_⟩
    rw [Matrix.finrank_range_mulVecLin] at hMr ⊢
    exact (Matrix.rank_transpose M).trans hMr
  by_cases h21 : ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W
  · obtain ⟨V, W, hV, hW, hComp⟩ := h21
    exact hasWordExpansion_of_compressed_two_one_fin_four S hIrr hRk3 V W hV hW hComp
  by_cases h21T : ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W
  · obtain ⟨V, W, hV, hW, hComp⟩ := h21T
    refine (hasWordExpansion_iff_transpose S).mpr
      (hasWordExpansion_of_compressed_two_one_fin_four ST hIrrT hRk3T V W hV hW ?_)
    rintro _ ⟨M, hMS, rfl⟩ v hv; exact hComp M hMS v hv
  have hNo21_ST : ¬ ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ ST, ∀ v ∈ V, M *ᵥ v ∈ W := fun ⟨V, W, hV, hW, hVW⟩ =>
    h21T ⟨V, W, hV, hW, fun M hM v hv => hVW Mᵀ (mem_map_of_mem hM) v hv⟩
  have hNo21T_ST : ¬ ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ ST, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W := fun ⟨V, W, hV, hW, hVW⟩ =>
    h21 ⟨V, W, hV, hW, fun M hM v hv => by simpa using hVW Mᵀ (mem_map_of_mem hM) v hv⟩
  rcases allSingular_classification_fin_four S hDet with
    ⟨x, hx0, hx⟩ | ⟨y, hy0, hy⟩ | h | h | h | h | h | h | h
  · exact (hx0 (hNoR x hx)).elim
  · exact (hy0 (hNoL y hy)).elim
  · exact (h31 h).elim
  · exact (h21 h).elim
  · exact (h21T h).elim
  · exact hasWordExpansion_of_isRowBorderedSkewThree S hIrr h21 h21T h
  · exact (hasWordExpansion_iff_transpose S).mpr
      (hasWordExpansion_of_isRowBorderedSkewThree ST hIrrT hNo21_ST hNo21T_ST h)
  · exact hasWordExpansion_of_isKoszulSubspace S hIrr h31 h
  · exact (hasWordExpansion_iff_transpose S).mpr
      (hasWordExpansion_of_isKoszulSubspace ST hIrrT h31T h)

/-- **Unified `HasWordExpansion` for all irreducible matrix subspaces of dimension `d ≤ 4`.**
Source: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_irreducible_le_four {d : ℕ} (hd : d ≤ 4)
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    HasWordExpansion S := by
  rcases (by omega : d ≤ 3 ∨ d = 4) with h3 | rfl
  · exact hasWordExpansion_of_irreducible_le_three h3 S hIrr
  · exact hasWordExpansion_of_irreducible_fin_four S hIrr

end Matrix
