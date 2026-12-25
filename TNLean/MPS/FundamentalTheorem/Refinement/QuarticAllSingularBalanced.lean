/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularSmallU
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rank-3 all-singular subspaces of `M_4(ℂ)` with 2D border column and row

Handles the balanced rank-3 branch (`diag(1, 1, 1, 0) ∈ S`, `dim U = dim V = 2`) of the
`M_4(ℂ)` all-singular classification feeding de las Cuevas--Cirac--Schuch--Pérez-García,
arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.isRowBorderedSkewThree_transpose_of_mul_left_right`: pullback of transposed
   row-bordered `Skew_3(ℂ)` structure along `M ↦ P * M * Q`.
2. `Matrix.isKoszulSubspace_transpose_of_mul_left_right`: pullback of transposed Koszul
   structure along `M ↦ P * M * Q`.
3. `Matrix.allSingular_rank_three_dim_u_v_eq_two_fin_four`: every all-singular subspace
   `S ⊆ M_4(ℂ)` containing `diag(1, 1, 1, 0)` with `dim range(u) = dim range(v) = 2`
   satisfies `IsRowBorderedSkewThree S` or `IsRowBorderedSkewThree Sᵀ`.

**Scope restriction (algebraic `M_4(ℂ)` classification):** Supplies the balanced rank-3
classification branch on `M_4(ℂ)` feeding the unconditional `D = 4` root-rank proof; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open scoped Matrix BigOperators

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Vec3 := Fin 3 → ℂ

private theorem isUnit_transpose_four {P : Mat4} (hP : IsUnit P) : IsUnit Pᵀ := by
  obtain ⟨⟨P, Pinv, h1, h2⟩, rfl⟩ := hP
  exact ⟨⟨Pᵀ, Pinvᵀ, by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]⟩, rfl⟩

private theorem map_mul_left_right_transpose (S : Submodule ℂ Mat4) (P Q : Mat4) :
    (S.map ((LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P))).map
      (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap =
    (S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap).map
      ((LinearMap.mulRight ℂ Pᵀ).comp (LinearMap.mulLeft ℂ Qᵀ)) := by
  ext M; simp only [Submodule.mem_map, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, LinearEquiv.coe_toLinearMap, Matrix.transposeLinearEquiv_apply]
  constructor
  · rintro ⟨_, ⟨B, hBS, rfl⟩, rfl⟩
    exact ⟨Bᵀ, ⟨B, hBS, rfl⟩, by simp [Matrix.transpose_mul, Matrix.mul_assoc]⟩
  · rintro ⟨_, ⟨B, hBS, rfl⟩, rfl⟩
    exact ⟨P * B * Q, ⟨B, hBS, rfl⟩, by simp [Matrix.transpose_mul, Matrix.mul_assoc]⟩

/-- Pullback of `IsRowBorderedSkewThree Sᵀ` along an invertible left-right transformation
`M ↦ P * M * Q`. -/
theorem isRowBorderedSkewThree_transpose_of_mul_left_right
    {S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)} {P Q : Matrix (Fin 4) (Fin 4) ℂ}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (h : IsRowBorderedSkewThree
      ((S.map ((LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P))).map
        (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap)) :
    IsRowBorderedSkewThree
      (S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) := by
  rw [map_mul_left_right_transpose] at h
  exact h.of_mul_left_right (isUnit_transpose_four hQ) (isUnit_transpose_four hP)

/-- Pullback of `IsKoszulSubspace Sᵀ` along an invertible left-right transformation
`M ↦ P * M * Q`. -/
theorem isKoszulSubspace_transpose_of_mul_left_right
    {S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)} {P Q : Matrix (Fin 4) (Fin 4) ℂ}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (h : IsKoszulSubspace
      ((S.map ((LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P))).map
        (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap)) :
    IsKoszulSubspace
      (S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) := by
  rw [map_mul_left_right_transpose] at h
  exact h.of_mul_left_right (isUnit_transpose_four hQ) (isUnit_transpose_four hP)

private theorem swap_mul_shear (s z : ℂ) (M : Mat4) :
    (Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, s], ![0, 0, 1, 0]] : Mat4) * M *
      (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, z]] : Mat4) =
    Matrix.of ![![M 1 0, M 1 1, M 1 3, M 1 2 + z * M 1 3],
      ![-M 0 0, -M 0 1, -M 0 3, -M 0 2 + z * -M 0 3],
      ![s * M 3 0, s * M 3 1, s * M 3 3, s * M 3 2 + z * (s * M 3 3)],
      ![M 2 0, M 2 1, M 2 3, M 2 2 + z * M 2 3]] := by
  have hP : (Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, s], ![0, 0, 1, 0]] : Mat4) *
      M = Matrix.of ![M 1, -M 0, s • M 3, M 2] := by
    ext i k; rw [Matrix.mul_apply, Fin.sum_univ_four]
    match i with
    | 0 => change 0 * M 0 k + 1 * M 1 k + 0 * M 2 k + 0 * M 3 k = M 1 k; ring
    | 1 => change -1 * M 0 k + 0 * M 1 k + 0 * M 2 k + 0 * M 3 k = -M 0 k; ring
    | 2 => change 0 * M 0 k + 0 * M 1 k + 0 * M 2 k + s * M 3 k = s * M 3 k; ring
    | 3 => change 0 * M 0 k + 0 * M 1 k + 1 * M 2 k + 0 * M 3 k = M 2 k; ring
  have hQ (N : Mat4) (i : Fin 4) :
      (N * (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, z]] : Mat4)) i =
        ![N i 0, N i 1, N i 3, N i 2 + z * N i 3] := by
    ext k; rw [Matrix.mul_apply, Fin.sum_univ_four]
    match k with
    | 0 => change N i 0 * 1 + N i 1 * 0 + N i 2 * 0 + N i 3 * 0 = N i 0; ring
    | 1 => change N i 0 * 0 + N i 1 * 1 + N i 2 * 0 + N i 3 * 0 = N i 1; ring
    | 2 => change N i 0 * 0 + N i 1 * 0 + N i 2 * 0 + N i 3 * 1 = N i 3; ring
    | 3 => change N i 0 * 0 + N i 1 * 0 + N i 2 * 1 + N i 3 * z = N i 2 + z * N i 3; ring
  rw [hP]; funext i; rw [hQ]
  match i with | 0 | 1 | 2 | 3 => rfl

private theorem isUnit_swap {s : ℂ} (hs : s ≠ 0) : IsUnit
    (Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, s], ![0, 0, 1, 0]] : Mat4) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
    rw [det_fin_four_row3]; simp [hs]))

private theorem isUnit_shear (z : ℂ) : IsUnit
    (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, z]] : Mat4) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
    rw [det_fin_four_row3]; simp))

private theorem isRowBorderedSkewThree_of_forall_eq {S : Submodule ℂ Mat4} {P Q : Mat4}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (hForm : ∀ M ∈ S, ∃ a b c d e g l : ℂ, P * M * Q =
      Matrix.of ![![0, a, b, 0], ![-a, 0, c, 0], ![-b, -c, 0, 0], ![d, e, g, l]])
    (hSurj : ∀ a b c : ℂ, ∃ M ∈ S, ∃ d e g l : ℂ, P * M * Q =
      Matrix.of ![![0, a, b, 0], ![-a, 0, c, 0], ![-b, -c, 0, 0], ![d, e, g, l]])
    (hLam : ∃ M ∈ S, (P * M * Q) 3 3 ≠ 0) : IsRowBorderedSkewThree S := by
  refine ⟨P, Q, hP, hQ, fun M hM => ?_, fun K hK => ?_, hLam⟩
  · obtain ⟨a, b, c, d, e, g, l, h⟩ := hForm M hM
    rw [h]
    exact ⟨fun | 0 => rfl | 1 => rfl | 2 => rfl, fun
      | 0, 0 => neg_zero.symm | 0, 1 => rfl | 0, 2 => rfl
      | 1, 0 => (neg_neg a).symm | 1, 1 => neg_zero.symm | 1, 2 => rfl
      | 2, 0 => (neg_neg b).symm | 2, 1 => (neg_neg c).symm | 2, 2 => neg_zero.symm⟩
  · have hoff (i j : Fin 3) : -K i j = K j i := (congrFun (congrFun hK i) j).symm
    have hdiag (i : Fin 3) : 0 = K i i := (self_eq_neg.mp (hoff i i).symm).symm
    obtain ⟨M, hM, d, e, g, l, h⟩ := hSurj (K 0 1) (K 0 2) (K 1 2)
    refine ⟨M, hM, ?_⟩
    rw [h]
    exact fun
      | 0, 0 => hdiag 0 | 0, 1 => rfl | 0, 2 => rfl | 1, 0 => hoff 0 1 | 1, 1 => hdiag 1
      | 1, 2 => rfl | 2, 0 => hoff 0 2 | 2, 1 => hoff 1 2 | 2, 2 => hdiag 2

private theorem balanced_finish
    (S2 : Submodule ℂ Mat4) (hES2 : Matrix.diagonal ![1, 1, 1, 0] ∈ S2)
    (hDet2 : ∀ M ∈ S2, M.det = 0)
    (hS2form : ∀ M ∈ S2, M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 3 = 0 ∧ M 3 2 = 0 ∧
      M 3 3 = 0 ∧ M 3 0 = -M 1 3 ∧ M 3 1 = M 0 3)
    {N0 N1 : Mat4} (hN0S : N0 ∈ S2) (hN1S : N1 ∈ S2)
    (hN0u : N0 0 3 = 1 ∧ N0 1 3 = 0) (hN1u : N1 0 3 = 0 ∧ N1 1 3 = 1) :
    IsRowBorderedSkewThree S2 ∨
      IsRowBorderedSkewThree
        (S2.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) := by
  have hI4_2 (M : S2) :
      (M.val 1 2 * M.val 0 3 - M.val 0 2 * M.val 1 3) *
        (M.val 2 0 * M.val 0 3 + M.val 2 1 * M.val 1 3) = 0 := by
    have h := (det_add_diag1110_identities M.val fun t =>
      hDet2 _ (S2.add_mem (S2.smul_mem t hES2) M.property)).2.2.2
    obtain ⟨h01, h10, h11, h23, h32, _, h30, h31⟩ := hS2form M.val M.property
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, h01, h10, h11, h23,
      h32, h30, h31] at h
    linear_combination h
  have hSurj (x y z : ℂ) : ∃ B ∈ S2, B 0 0 = x ∧ B 0 3 = y ∧ B 1 3 = z := by
    refine ⟨(x - y * N0 0 0 - z * N1 0 0) • Matrix.diagonal ![1, 1, 1, 0] + y • N0 + z • N1,
      S2.add_mem (S2.add_mem (S2.smul_mem _ hES2) (S2.smul_mem _ hN0S)) (S2.smul_mem _ hN1S),
      ?_, ?_, ?_⟩
    · change (x - y * N0 0 0 - z * N1 0 0) * 1 + y * N0 0 0 + z * N1 0 0 = x; ring
    · change (x - y * N0 0 0 - z * N1 0 0) * 0 + y * N0 0 3 + z * N1 0 3 = y
      rw [hN0u.1, hN1u.1]; ring
    · change (x - y * N0 0 0 - z * N1 0 0) * 0 + y * N0 1 3 + z * N1 1 3 = z
      rw [hN0u.2, hN1u.2]; ring
  rcases eq_zero_or_eq_zero_of_quad_mul_quad
    (fun M : S2 => M.val 1 2 * M.val 0 3 - M.val 0 2 * M.val 1 3)
    (fun M : S2 => M.val 2 0 * M.val 0 3 + M.val 2 1 * M.val 1 3)
    (fun X Y => ⟨X.val 1 2 * X.val 0 3 - X.val 0 2 * X.val 1 3,
      X.val 1 2 * Y.val 0 3 + Y.val 1 2 * X.val 0 3 - X.val 0 2 * Y.val 1 3 - Y.val 0 2 * X.val 1 3,
      Y.val 1 2 * Y.val 0 3 - Y.val 0 2 * Y.val 1 3, fun t => by simp; ring⟩)
    (fun X Y => ⟨X.val 2 0 * X.val 0 3 + X.val 2 1 * X.val 1 3,
      X.val 2 0 * Y.val 0 3 + Y.val 2 0 * X.val 0 3 + X.val 2 1 * Y.val 1 3 + Y.val 2 1 * X.val 1 3,
      Y.val 2 0 * Y.val 0 3 + Y.val 2 1 * Y.val 1 3, fun t => by simp; ring⟩) hI4_2 with hX0 | hY0
  · let lam : ℂ := N0 0 2
    have hN0_12 : N0 1 2 = 0 := by
      have h : N0 1 2 * N0 0 3 - N0 0 2 * N0 1 3 = 0 := hX0 ⟨N0, hN0S⟩
      simp only [hN0u.1, hN0u.2] at h; linear_combination h
    have hN1_02 : N1 0 2 = 0 := by
      have h : N1 1 2 * N1 0 3 - N1 0 2 * N1 1 3 = 0 := hX0 ⟨N1, hN1S⟩
      simp only [hN1u.1, hN1u.2] at h; linear_combination -h
    have hPolX (X Y : Mat4) (hX : X ∈ S2) (hY : Y ∈ S2) :
        X 1 2 * Y 0 3 - X 0 2 * Y 1 3 + Y 1 2 * X 0 3 - Y 0 2 * X 1 3 = 0 := by
      have hxy := hX0 ⟨X + Y, S2.add_mem hX hY⟩
      have hx := hX0 ⟨X, hX⟩; have hy := hX0 ⟨Y, hY⟩
      simp only [Matrix.add_apply] at hxy; linear_combination hxy - hx - hy
    have hN1_12 : N1 1 2 = lam := by
      have h := hPolX N0 N1 hN0S hN1S
      simp only [hN0u.1, hN0u.2, hN1u.1, hN1u.2, hN0_12, hN1_02] at h; linear_combination h
    have hxProp (B : Mat4) (hB : B ∈ S2) : B 0 2 = lam * B 0 3 ∧ B 1 2 = lam * B 1 3 := by
      have p0 := hPolX B N0 hB hN0S; have p1 := hPolX B N1 hB hN1S
      simp only [hN0u.1, hN0u.2, hN1u.1, hN1u.2, hN0_12, hN1_02, hN1_12] at p0 p1
      exact ⟨by linear_combination -p1, by linear_combination p0⟩
    have hEval (B : Mat4) (hB : B ∈ S2) :
        (Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]] : Mat4) * B *
          (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, -lam]] : Mat4) =
        Matrix.of ![![0, B 0 0, B 1 3, 0], ![-B 0 0, 0, -B 0 3, 0], ![-B 1 3, - -B 0 3, 0, 0],
          ![B 2 0, B 2 1, 0, B 2 2]] := by
      obtain ⟨h01, h10, h11, h23, h32, h33, h30, h31⟩ := hS2form B hB
      obtain ⟨h02, h12⟩ := hxProp B hB
      have h (x : ℂ) : lam * x + -lam * x = 0 := by ring
      have h' (x : ℂ) : -(lam * x) + -lam * -x = 0 := by ring
      simp only [swap_mul_shear, h01, h10, h11, h23, h32, h33, h30, h31, h02, h12, h, h', neg_zero,
        neg_neg, mul_zero, add_zero, one_mul]
    refine Or.inl (isRowBorderedSkewThree_of_forall_eq (isUnit_swap one_ne_zero) (isUnit_shear _)
      (fun B hB => ⟨_, _, _, _, _, _, _, hEval B hB⟩) (fun a b c => ?_) ⟨_, hES2, ?_⟩)
    · obtain ⟨B, hB, h00, h03, h13⟩ := hSurj a (-c) b
      have h := hEval B hB
      rw [h00, h03, h13, neg_neg] at h
      exact ⟨B, hB, _, _, _, _, h⟩
    · rw [hEval _ hES2]; exact one_ne_zero
  · have hN0_20 : N0 2 0 = 0 := by
      have h : N0 2 0 * N0 0 3 + N0 2 1 * N0 1 3 = 0 := hY0 ⟨N0, hN0S⟩
      simp only [hN0u.1, hN0u.2] at h; linear_combination h
    have hN1_21 : N1 2 1 = 0 := by
      have h : N1 2 0 * N1 0 3 + N1 2 1 * N1 1 3 = 0 := hY0 ⟨N1, hN1S⟩
      simp only [hN1u.1, hN1u.2] at h; linear_combination h
    have hPolY (X Y : Mat4) (hX : X ∈ S2) (hY : Y ∈ S2) :
        X 2 0 * Y 0 3 + X 2 1 * Y 1 3 + Y 2 0 * X 0 3 + Y 2 1 * X 1 3 = 0 := by
      have hxy := hY0 ⟨X + Y, S2.add_mem hX hY⟩
      have hx := hY0 ⟨X, hX⟩; have hy := hY0 ⟨Y, hY⟩
      simp only [Matrix.add_apply] at hxy; linear_combination hxy - hx - hy
    let nu : ℂ := N1 2 0
    have hN0_21 : N0 2 1 = -nu := by
      have h := hPolY N0 N1 hN0S hN1S
      simp only [hN0u.1, hN0u.2, hN1u.1, hN1u.2, hN0_20, hN1_21] at h; linear_combination h
    have hyProp (B : Mat4) (hB : B ∈ S2) : B 2 0 = nu * B 1 3 ∧ B 2 1 = -nu * B 0 3 := by
      have p0 := hPolY B N0 hB hN0S; have p1 := hPolY B N1 hB hN1S
      simp only [hN0u.1, hN0u.2, hN1u.1, hN1u.2, hN0_20, hN1_21, hN0_21] at p0 p1
      exact ⟨by linear_combination p0, by linear_combination p1⟩
    have hEvalT (B : Mat4) (hB : B ∈ S2) :
        (Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]] : Mat4) * Bᵀ *
          (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, nu]] : Mat4) =
        Matrix.of ![![0, B 0 0, B 0 3, 0], ![-B 0 0, 0, B 1 3, 0], ![-B 0 3, -B 1 3, 0, 0],
          ![B 0 2, B 1 2, 0, B 2 2]] := by
      obtain ⟨h01, h10, h11, h23, h32, h33, h30, h31⟩ := hS2form B hB
      obtain ⟨h20, h21⟩ := hyProp B hB
      have h (x : ℂ) : -nu * x + nu * x = 0 := by ring
      have h' (x : ℂ) : -(nu * x) + nu * x = 0 := by ring
      simp only [swap_mul_shear, Matrix.transpose_apply, h01, h10, h11, h23, h32, h33, h30, h31,
        h20, h21, h, h', neg_zero, neg_neg, mul_zero, add_zero, neg_one_mul]
    refine Or.inr (isRowBorderedSkewThree_of_forall_eq (isUnit_swap (neg_ne_zero.mpr one_ne_zero))
      (isUnit_shear nu) ?_ (fun a b c => ?_) ⟨_, ⟨_, hES2, rfl⟩, ?_⟩)
    · rintro _ ⟨B, hB, rfl⟩
      exact ⟨_, _, _, _, _, _, _, hEvalT B hB⟩
    · obtain ⟨B, hB, h00, h03, h13⟩ := hSurj a b c
      have h := hEvalT B hB
      rw [h00, h03, h13] at h
      exact ⟨Bᵀ, ⟨B, hB, rfl⟩, _, _, _, _, h⟩
    · exact fun h => one_ne_zero ((congrFun (congrFun (hEvalT _ hES2) 3) 3).symm.trans h)

/-- A nonzero vector orthogonal to the border-row space is not in the border-column space, when
both spaces are two-dimensional and every border row is orthogonal to its own border column. -/
private theorem notMem_map_of_forall_dotProduct_eq_zero (S : Submodule ℂ Mat4)
    (u3LM v3LM : Mat4 →ₗ[ℂ] Vec3) (hU2' : finrank ℂ (S.map u3LM) = 2)
    (hV2' : finrank ℂ (S.map v3LM) = 2) (hvu : ∀ B ∈ S, v3LM B ⬝ᵥ u3LM B = 0) {u₂ : Vec3}
    (hu₂0 : u₂ ≠ 0) (hu₂Perp : ∀ w ∈ S.map v3LM, w ⬝ᵥ u₂ = 0) : u₂ ∉ S.map u3LM := by
  set U := S.map u3LM
  set V := S.map v3LM
  intro hu₂U
  have hspNe : Submodule.span ℂ {u₂} ≠ U := fun hEq => by
    have h1 := finrank_span_singleton (K := ℂ) hu₂0; rw [hEq, hU2'] at h1; omega
  obtain ⟨u₁, hu₁U, hu₁Not⟩ : ∃ u₁ ∈ U, u₁ ∉ Submodule.span ℂ {u₂} := by
    by_contra h; push Not at h
    exact hspNe (le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₂U)) h)
  have hVperp1 : ∀ w : Vec3, (∀ v ∈ V, v ⬝ᵥ w = 0) → w ∈ Submodule.span ℂ {u₂} := fun w hw => by
    let fV : Vec3 →ₗ[ℂ] (V →ₗ[ℂ] ℂ) :=
      ⟨⟨fun x => ⟨⟨fun y => y.val ⬝ᵥ x, fun _ _ => add_dotProduct _ _ _⟩,
        fun _ _ => by simp [smul_dotProduct]⟩,
        fun _ _ => LinearMap.ext fun y => by simp [dotProduct_add]⟩,
       fun _ _ => LinearMap.ext fun y => by simp [dotProduct_smul]⟩
    have hKdim : finrank ℂ (LinearMap.ker fV) ≤ 1 := by
      let bV := Module.finBasisOfFinrankEq ℂ V hV2'
      let g : Vec3 →ₗ[ℂ] (Fin 2 → ℂ) :=
        ⟨⟨fun x i => (bV i : Vec3) ⬝ᵥ x, fun _ _ => funext fun _ => dotProduct_add _ _ _⟩,
         fun _ _ => funext fun _ => by simp [dotProduct_smul]⟩
      have hkerLe : LinearMap.ker fV ≤ LinearMap.ker g := fun x hx => LinearMap.mem_ker.mpr <|
        funext fun i => congrArg (fun l => l (bV i)) (LinearMap.mem_ker.mp hx)
      have hgTop : LinearMap.range g = ⊤ := by
        by_contra hne
        obtain ⟨ψ, hψne, hψker⟩ :=
          (LinearMap.range g).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
        let c0 := ψ ![1, 0]; let c1 := ψ ![0, 1]
        have hlin : c0 • (bV 0 : Vec3) + c1 • (bV 1 : Vec3) = 0 := funext fun j => by
          have hj := LinearMap.mem_ker.mp (hψker ⟨Pi.single j 1, rfl⟩)
          have hψe (w : Fin 2 → ℂ) : ψ w = c0 * w 0 + c1 * w 1 := by
            conv_lhs =>
              rw [show w = w 0 • ![1, 0] + w 1 • ![0, 1] by ext i; fin_cases i <;> simp]
            rw [map_add, map_smul, map_smul]; simp [c0, c1, mul_comm]
          rw [hψe] at hj
          change c0 * ((bV 0 : Vec3) ⬝ᵥ Pi.single j 1) + c1 * ((bV 1 : Vec3) ⬝ᵥ Pi.single j 1) = 0
            at hj
          rwa [dotProduct_single, dotProduct_single, mul_one, mul_one] at hj
        have hc01 := Fintype.linearIndependent_iff.mp
          (bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)) ![c0, c1]
          ((Fin.sum_univ_two _).trans hlin)
        have h0z : ψ ![1, 0] = 0 := hc01 0
        have h1z : ψ ![0, 1] = 0 := hc01 1
        exact hψne <| LinearMap.ext fun w => by
          conv_lhs =>
            rw [show w = w 0 • ![1, 0] + w 1 • ![0, 1] by ext i; fin_cases i <;> simp]
          rw [map_add, map_smul, map_smul]; simp [h0z, h1z]
      have hr := LinearMap.finrank_range_add_finrank_ker g
      rw [hgTop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hr
      exact (Submodule.finrank_mono hkerLe).trans (by omega)
    have hEq : Submodule.span ℂ {u₂} = LinearMap.ker fV := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr <|
        LinearMap.ext fun y : V => hu₂Perp y.val y.property)))
      (le_antisymm
        (by rw [finrank_span_singleton hu₂0]; exact Nat.pos_of_ne_zero fun h0 =>
          hu₂0 ((Submodule.mem_bot (R := ℂ)).mp (Submodule.finrank_eq_zero.mp h0 ▸
            (LinearMap.mem_ker.mpr (LinearMap.ext fun y : V => hu₂Perp y.val y.property) :
              u₂ ∈ LinearMap.ker fV))))
        (by rw [finrank_span_singleton hu₂0]; exact hKdim))
    rw [hEq]; exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => hw y.val y.property)
  obtain ⟨Bv, hBvS, hBvne⟩ : ∃ Bv ∈ S, v3LM Bv ⬝ᵥ u₁ ≠ 0 := by
    by_contra h; push Not at h
    exact hu₁Not (hVperp1 u₁ fun v ⟨B, hBS, hEq⟩ => hEq ▸ h B hBS)
  let v₁ : Vec3 := (v3LM Bv ⬝ᵥ u₁)⁻¹ • v3LM Bv
  have hv₁u₁ : v₁ ⬝ᵥ u₁ = 1 := by simp [v₁, smul_dotProduct, inv_mul_cancel₀ hBvne]
  have hv₁u₂ : v₁ ⬝ᵥ u₂ = 0 := by simp [v₁, smul_dotProduct, hu₂Perp _ ⟨Bv, hBvS, rfl⟩]
  have hUsp : Submodule.span ℂ {u₂, u₁} = U := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hu₂U, hu₁U⟩))
    (by
      have hli : LinearIndependent ℂ ![u₂, u₁] := Fintype.linearIndependent_iff.mpr fun c hc => by
        have hs : c 0 • u₂ + c 1 • u₁ = 0 := (Fin.sum_univ_two _).symm.trans hc
        have hc1 : c 1 = 0 := by
          have := congrArg (v₁ ⬝ᵥ ·) hs
          simpa [dotProduct_add, dotProduct_smul, hv₁u₂, hv₁u₁] using this
        have hc0 : c 0 = 0 := (smul_eq_zero.mp (by simpa [hc1] using hs)).resolve_right hu₂0
        intro i; fin_cases i <;> assumption
      rw [show ({u₂, u₁} : Set Vec3) = Set.range ![u₂, u₁] by
        ext x; simp [eq_comm, or_comm], finrank_span_eq_card hli,
        Fintype.card_fin, hU2'])
  let f1 : S →ₗ[ℂ] ℂ := ⟨⟨fun B => v₁ ⬝ᵥ u3LM B.val, fun _ _ => by simp [dotProduct_add]⟩,
    fun _ _ => by simp [dotProduct_smul]⟩
  let f2 : S →ₗ[ℂ] ℂ := ⟨⟨fun B => v3LM B.val ⬝ᵥ u₁, fun _ _ => by simp [add_dotProduct]⟩,
    fun _ _ => by simp [smul_dotProduct]⟩
  have hprod (B : S) : f1 B * f2 B = 0 := by
    have huM : u3LM B.val ∈ Submodule.span ℂ {u₂, u₁} := hUsp.symm ▸ ⟨B.val, B.property, rfl⟩
    rw [Submodule.mem_span_pair] at huM; obtain ⟨α, β, hαβ⟩ := huM
    have hβ : f1 B = β := by
      change v₁ ⬝ᵥ u3LM B.val = β; rw [← hαβ, dotProduct_add, dotProduct_smul, dotProduct_smul,
        hv₁u₂, hv₁u₁, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add]
    have hvu := hvu B.val B.property
    rw [← hαβ, dotProduct_add, dotProduct_smul, dotProduct_smul,
      hu₂Perp _ ⟨B.val, B.property, rfl⟩, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hvu
    rw [hβ]; exact hvu
  obtain ⟨Bu, hBuS, hBuEq⟩ := hu₁U
  rcases eq_zero_or_eq_zero_of_quad_mul_quad (fun B : S => f1 B) (fun B : S => f2 B)
    (fun X Y => ⟨f1 X, f1 Y, 0, fun t => by simp; ring⟩)
    (fun X Y => ⟨f2 X, f2 Y, 0, fun t => by simp; ring⟩) hprod with h1 | h2
  · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [f1, hBuEq, hv₁u₁] using h1 ⟨Bu, hBuS⟩)
  · exact hBvne (h2 ⟨Bv, hBvS⟩)

private theorem borderShear_mul (a b c : ℂ) (M : Mat4) :
    (Matrix.of ![![1, 0, 0, a], ![0, 1, 0, b], ![0, 0, 1, 0], ![0, 0, 0, c]] : Mat4) * M =
      Matrix.of ![M 0 + a • M 3, M 1 + b • M 3, M 2, c • M 3] := by
  ext i k; rw [Matrix.mul_apply, Fin.sum_univ_four]
  match i with
  | 0 => change 1 * M 0 k + 0 * M 1 k + 0 * M 2 k + a * M 3 k = M 0 k + a * M 3 k; ring
  | 1 => change 0 * M 0 k + 1 * M 1 k + 0 * M 2 k + b * M 3 k = M 1 k + b * M 3 k; ring
  | 2 => change 0 * M 0 k + 0 * M 1 k + 1 * M 2 k + 0 * M 3 k = M 2 k; ring
  | 3 => change 0 * M 0 k + 0 * M 1 k + 0 * M 2 k + c * M 3 k = c * M 3 k; ring

/-- The normalized case of `allSingular_rank_three_dim_u_v_eq_two_fin_four`: the border
column of `S1` is supported in the first two coordinates, spanned by those of `A0` and `A1`, and
the border row of `S1` is nonzero. -/
private theorem balanced_normalized (S1 : Submodule ℂ Mat4)
    (hES1 : Matrix.diagonal ![1, 1, 1, 0] ∈ S1) (hDet1 : ∀ M ∈ S1, M.det = 0)
    (hS1z : ∀ M ∈ S1, M 2 3 = 0 ∧ M 3 2 = 0 ∧ M 3 3 = 0)
    {A0 A1 : Mat4} (hA0S : A0 ∈ S1) (hA0u : A0 0 3 = 1 ∧ A0 1 3 = 0)
    (hA1S : A1 ∈ S1) (hA1u : A1 0 3 = 0 ∧ A1 1 3 = 1)
    (hnz : ∃ B ∈ S1, B 3 0 ≠ 0 ∨ B 3 1 ≠ 0) :
    IsRowBorderedSkewThree S1 ∨
      IsRowBorderedSkewThree
        (S1.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) := by
  have hIds1 (M : Mat4) (hM : M ∈ S1) :=
    det_add_diag1110_identities M fun t => hDet1 _ (S1.add_mem (S1.smul_mem t hES1) hM)
  let κ : ℂ := A0 3 1
  have hPol (X Y : Mat4) (hX : X ∈ S1) (hY : Y ∈ S1) :
      X 3 0 * Y 0 3 + X 3 1 * Y 1 3 + Y 3 0 * X 0 3 + Y 3 1 * X 1 3 = 0 := by
    have hxy := (hIds1 (X + Y) (S1.add_mem hX hY)).2.1
    have hx := (hIds1 X hX).2.1; have hy := (hIds1 Y hY).2.1
    obtain ⟨x23, x32, _⟩ := hS1z X hX; obtain ⟨y23, y32, _⟩ := hS1z Y hY
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc, Matrix.add_apply, x23, x32, y23, y32] at hxy hx hy
    linear_combination hxy - hx - hy
  have hA0_30 : A0 3 0 = 0 := by
    have h := (hIds1 A0 hA0S).2.1; obtain ⟨z23, z32, _⟩ := hS1z A0 hA0S
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc, hA0u.1, hA0u.2, z23, z32] at h; linear_combination h
  have hA1_31 : A1 3 1 = 0 := by
    have h := (hIds1 A1 hA1S).2.1; obtain ⟨z23, z32, _⟩ := hS1z A1 hA1S
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc, hA1u.1, hA1u.2, z23, z32] at h; linear_combination h
  have hA1_30 : A1 3 0 = -κ := by
    have h := hPol A0 A1 hA0S hA1S
    simp only [hA0u.1, hA0u.2, hA1u.1, hA1u.2, hA0_30, hA1_31] at h; linear_combination h
  have hvForm (B : Mat4) (hB : B ∈ S1) : B 3 0 = -κ * B 1 3 ∧ B 3 1 = κ * B 0 3 := by
    have p0 := hPol B A0 hB hA0S; have p1 := hPol B A1 hB hA1S
    simp only [hA0u.1, hA0u.2, hA1u.1, hA1u.2, hA0_30, hA1_30, hA1_31] at p0 p1
    exact ⟨by linear_combination p0, by linear_combination p1⟩
  have hκ0 : κ ≠ 0 := fun h0 => by
    obtain ⟨B, hB, hne⟩ := hnz
    obtain ⟨v0, v1⟩ := hvForm B hB
    rw [v0, v1, h0] at hne
    simp at hne
  let M0 : Mat4 := A0 - A0 0 0 • Matrix.diagonal ![1, 1, 1, 0]
  let M1 : Mat4 := A1 - A1 1 1 • Matrix.diagonal ![1, 1, 1, 0]
  have hM0S : M0 ∈ S1 := S1.sub_mem hA0S (S1.smul_mem _ hES1)
  have hM1S : M1 ∈ S1 := S1.sub_mem hA1S (S1.smul_mem _ hES1)
  have hM0u : M0 0 3 = 1 ∧ M0 1 3 = 0 ∧ M0 0 0 = 0 :=
    ⟨by simp [M0, hA0u.1], by simp [M0, hA0u.2], by simp [M0]⟩
  have hM1u : M1 0 3 = 0 ∧ M1 1 3 = 1 ∧ M1 1 1 = 0 :=
    ⟨by simp [M1, hA1u.1], by simp [M1, hA1u.2], by simp [M1]⟩
  have hCub (B : S1) :
      B.val 1 0 * (B.val 0 3) ^ 2 + (B.val 1 1 - B.val 0 0) * B.val 0 3 * B.val 1 3 -
        B.val 0 1 * (B.val 1 3) ^ 2 = 0 := by
    have h := (hIds1 B.val B.property).2.2.1; obtain ⟨b23, b32, _⟩ := hS1z B.val B.property
    obtain ⟨b30, b31⟩ := hvForm B.val B.property
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, b23, b32, b30, b31] at h
    exact (mul_eq_zero.mp (show κ * _ = 0 by linear_combination h)).resolve_left hκ0
  let ent (i j : Fin 4) : S1 →ₗ[ℂ] ℂ := ⟨⟨fun Z => Z.val i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨⟨hM0_10, hM1_01, hC1, hC2⟩, hKer⟩ := cubic_skew_two_var
    (ent 0 0) (ent 0 1) (ent 1 0) (ent 1 1) (ent 0 3) (ent 1 3)
    (M₀ := ⟨M0, hM0S⟩) (M₁ := ⟨M1, hM1S⟩) hM0u hM1u hCub
  have hM0_10' : M0 1 0 = 0 := hM0_10; have hM1_01' : M1 0 1 = 0 := hM1_01
  let p : ℂ := M1 1 0; let q : ℂ := M1 0 0
  have hM0_11 : M0 1 1 = -p := by linear_combination hC1
  have hM0_01 : M0 0 1 = -q := by linear_combination hC2
  let L : Mat4 :=
    Matrix.of ![![1, 0, 0, q / κ], ![0, 1, 0, p / κ], ![0, 0, 1, 0], ![0, 0, 0, 1 / κ]]
  have hLu : IsUnit L := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
    rw [det_fin_four_row3]; simp [L, hκ0]))
  let S2 : Submodule ℂ Mat4 :=
    S1.map ((LinearMap.mulRight ℂ (1 : Mat4)).comp (LinearMap.mulLeft ℂ L))
  suffices hS2 : IsRowBorderedSkewThree S2 ∨
      IsRowBorderedSkewThree
        (S2.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) from
    hS2.elim (Or.inl ∘ IsRowBorderedSkewThree.of_mul_left_right hLu isUnit_one)
      (Or.inr ∘ isRowBorderedSkewThree_transpose_of_mul_left_right hLu isUnit_one)
  have hLE : L * Matrix.diagonal ![1, 1, 1, 0] * 1 = Matrix.diagonal ![1, 1, 1, 0] := by
    have h3 : (Matrix.diagonal ![1, 1, 1, 0] : Mat4) 3 = 0 := by
      funext j; match j with | 0 | 1 | 2 | 3 => rfl
    rw [Matrix.mul_one, borderShear_mul, h3, smul_zero, smul_zero, smul_zero, add_zero, add_zero]
    funext i
    match i with | 0 | 1 | 2 => rfl | 3 => exact h3.symm
  have hES2 : Matrix.diagonal ![1, 1, 1, 0] ∈ S2 := ⟨Matrix.diagonal ![1, 1, 1, 0], hES1, hLE⟩
  have hDet2 (M : Mat4) (hM : M ∈ S2) : M.det = 0 := by
    obtain ⟨B, hBS, rfl⟩ := hM; simp [Matrix.det_mul, hDet1 B hBS]
  have hS2form (M : Mat4) (hM : M ∈ S2) :
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 3 = 0 ∧ M 3 2 = 0 ∧ M 3 3 = 0 ∧
      M 3 0 = -M 1 3 ∧ M 3 1 = M 0 3 := by
    obtain ⟨B, hBS, rfl⟩ := hM
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      Matrix.mul_one]
    let K := B - B 0 3 • M0 - B 1 3 • M1
    have hKS : K ∈ S1 := S1.sub_mem (S1.sub_mem hBS (S1.smul_mem _ hM0S)) (S1.smul_mem _ hM1S)
    obtain ⟨hK10, hK01, hK11⟩ := hKer ⟨K, hKS⟩
      (by change K 0 3 = 0; simp [K, hM0u.1, hM1u.1])
      (by change K 1 3 = 0; simp [K, hM0u.2.1, hM1u.2.1])
    change K 1 0 = 0 at hK10; change K 0 1 = 0 at hK01; change K 1 1 = K 0 0 at hK11
    obtain ⟨b23, b32, b33⟩ := hS1z B hBS; obtain ⟨b30, b31⟩ := hvForm B hBS
    have b00 : B 0 0 = K 0 0 + q * B 1 3 := by
      have h : K 0 0 = B 0 0 - B 0 3 * M0 0 0 - B 1 3 * M1 0 0 := rfl
      rw [hM0u.2.2] at h; linear_combination -h
    have b01 : B 0 1 = -q * B 0 3 := by
      have h : K 0 1 = B 0 1 - B 0 3 * M0 0 1 - B 1 3 * M1 0 1 := rfl
      rw [hK01, hM0_01, hM1_01'] at h; linear_combination -h
    have b10 : B 1 0 = p * B 1 3 := by
      have h : K 1 0 = B 1 0 - B 0 3 * M0 1 0 - B 1 3 * M1 1 0 := rfl
      rw [hK10, hM0_10'] at h; linear_combination -h
    have b11 : B 1 1 = K 0 0 - p * B 0 3 := by
      have h : K 1 1 = B 1 1 - B 0 3 * M0 1 1 - B 1 3 * M1 1 1 := rfl
      rw [hK11, hM0_11, hM1u.2.2] at h; linear_combination -h
    have hq : q / κ * κ = q := div_mul_cancel₀ q hκ0
    have hp : p / κ * κ = p := div_mul_cancel₀ p hκ0
    have h1 : 1 / κ * κ = 1 := div_mul_cancel₀ 1 hκ0
    rw [borderShear_mul]
    change B 0 1 + q / κ * B 3 1 = 0 ∧ B 1 0 + p / κ * B 3 0 = 0 ∧
      B 1 1 + p / κ * B 3 1 = B 0 0 + q / κ * B 3 0 ∧ B 2 3 = 0 ∧ 1 / κ * B 3 2 = 0 ∧
      1 / κ * B 3 3 = 0 ∧ 1 / κ * B 3 0 = -(B 1 3 + p / κ * B 3 3) ∧
      1 / κ * B 3 1 = B 0 3 + q / κ * B 3 3
    rw [b00, b01, b10, b11, b23, b32, b33, b30, b31]
    exact ⟨by linear_combination B 0 3 * hq, by linear_combination -B 1 3 * hp,
      by linear_combination B 0 3 * hp + B 1 3 * hq, rfl, mul_zero _, mul_zero _,
      by linear_combination -B 1 3 * h1, by linear_combination B 0 3 * h1⟩
  let N0 : Mat4 := L * M0 * 1; let N1 : Mat4 := L * M1 * 1
  have hN0S : N0 ∈ S2 := ⟨M0, hM0S, rfl⟩; have hN1S : N1 ∈ S2 := ⟨M1, hM1S, rfl⟩
  have hN0u : N0 0 3 = 1 ∧ N0 1 3 = 0 := by
    obtain ⟨_, _, b33⟩ := hS1z M0 hM0S
    simp only [N0, L, Matrix.mul_one, borderShear_mul]
    change M0 0 3 + q / κ * M0 3 3 = 1 ∧ M0 1 3 + p / κ * M0 3 3 = 0
    rw [b33, hM0u.1, hM0u.2.1, mul_zero, mul_zero, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have hN1u : N1 0 3 = 0 ∧ N1 1 3 = 1 := by
    obtain ⟨_, _, b33⟩ := hS1z M1 hM1S
    simp only [N1, L, Matrix.mul_one, borderShear_mul]
    change M1 0 3 + q / κ * M1 3 3 = 0 ∧ M1 1 3 + p / κ * M1 3 3 = 1
    rw [b33, hM1u.1, hM1u.2.1, mul_zero, mul_zero, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  exact balanced_finish S2 hES2 hDet2 hS2form hN0S hN1S hN0u hN1u

private theorem mul_blockDiag31One_apply_three (M : Mat4) (B : Mat3) (i : Fin 4) :
    (M * blockDiag31One B) i 3 = M i 3 := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  change M i 0 * 0 + M i 1 * 0 + M i 2 * 0 + M i 3 * 1 = _; ring

private theorem blockDiag31One_mul_apply_three (A : Mat3) (M : Mat4) (j : Fin 4) :
    (blockDiag31One A * M) 3 j = M 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  change 0 * M 0 j + 0 * M 1 j + 0 * M 2 j + 1 * M 3 j = _; ring

private theorem blockDiag31One_conj_col (A B : Mat3) (M : Mat4) (i : Fin 3) :
    (blockDiag31One A * M * blockDiag31One B) i.castSucc 3 =
      (A *ᵥ fun k : Fin 3 => M k.castSucc 3) i := by
  rw [mul_blockDiag31One_apply_three, Matrix.mul_apply, Fin.sum_univ_four, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  match i with
  | 0 => exact (congrArg _ (zero_mul (M 3 3))).trans (add_zero _)
  | 1 => exact (congrArg _ (zero_mul (M 3 3))).trans (add_zero _)
  | 2 => exact (congrArg _ (zero_mul (M 3 3))).trans (add_zero _)

private theorem blockDiag31One_conj_row (A B : Mat3) (M : Mat4) (j : Fin 3) :
    (blockDiag31One A * M * blockDiag31One B) 3 j.castSucc =
      (Bᵀ *ᵥ fun k : Fin 3 => M 3 k.castSucc) j := by
  rw [Matrix.mul_assoc, blockDiag31One_mul_apply_three, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  match j with
  | 0 => exact (congrArg _ (mul_zero (M 3 3))).trans (add_zero _)
  | 1 => exact (congrArg _ (mul_zero (M 3 3))).trans (add_zero _)
  | 2 => exact (congrArg _ (mul_zero (M 3 3))).trans (add_zero _)

/-- For an all-singular subspace `S ⊆ M_4(ℂ)` containing `diag(1, 1, 1, 0)` whose border column
and border row both span 2-dimensional subspaces of `ℂ³`, either `S` or `Sᵀ` satisfies
`IsRowBorderedSkewThree`. -/
theorem allSingular_rank_three_dim_u_v_eq_two_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hE : Matrix.diagonal ![1, 1, 1, 0] ∈ S) (hDet : ∀ M ∈ S, M.det = 0)
    (hU2 : finrank ℂ (S.map (⟨⟨fun B i => B i.castSucc 3, fun _ _ => rfl⟩,
      fun _ _ => rfl⟩ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] (Fin 3 → ℂ))) = 2)
    (hV2 : finrank ℂ (S.map (⟨⟨fun B j => B 3 j.castSucc, fun _ _ => rfl⟩,
      fun _ _ => rfl⟩ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] (Fin 3 → ℂ))) = 2) :
    IsRowBorderedSkewThree S ∨
      IsRowBorderedSkewThree
        (S.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) := by
  let u3LM : Mat4 →ₗ[ℂ] Vec3 := ⟨⟨fun B i => B i.castSucc 3, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let v3LM : Mat4 →ₗ[ℂ] Vec3 := ⟨⟨fun B j => B 3 j.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hIds (M : Mat4) (hM : M ∈ S) :=
    det_add_diag1110_identities M fun t => hDet _ (S.add_mem (S.smul_mem t hE) hM)
  let U : Submodule ℂ Vec3 := S.map u3LM
  let V : Submodule ℂ Vec3 := S.map v3LM
  have hU2' : finrank ℂ U = 2 := hU2
  have hV2' : finrank ℂ V = 2 := hV2
  have hVneTop : V ≠ ⊤ := fun ht => by rw [ht, finrank_top, Module.finrank_fin_fun] at hV2'; omega
  obtain ⟨φ, hφne, hφker⟩ := V.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hVneTop)
  let u₂ : Vec3 := fun i => φ (Pi.single i 1)
  have hφdot (w : Vec3) : w ⬝ᵥ u₂ = φ w := by
    conv_rhs => rw [show w = ∑ i : Fin 3, w i • Pi.single i (1 : ℂ) from
      funext fun k => by simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; simp [dotProduct, u₂, smul_eq_mul]
  have hu₂0 : u₂ ≠ 0 := fun h0 => hφne <| LinearMap.ext fun w => by simp [← hφdot w, h0]
  have hu₂Perp (w : Vec3) (hw : w ∈ V) : w ⬝ᵥ u₂ = 0 := by
    rw [hφdot]; exact LinearMap.mem_ker.mp (hφker hw)
  have hu₂NotU : u₂ ∉ U := notMem_map_of_forall_dotProduct_eq_zero S u3LM v3LM hU2' hV2'
    (fun B hB => (hIds B hB).2.1) hu₂0 hu₂Perp
  let bU := Module.finBasisOfFinrankEq ℂ U hU2'
  let T3 : Mat3 := Matrix.of fun i j => ![(bU 0 : Vec3), (bU 1 : Vec3), u₂] j i
  have hT3u : IsUnit T3 := Matrix.linearIndependent_col_iff_isUnit.mp <| by
    change LinearIndependent ℂ ![(bU 0 : Vec3), (bU 1 : Vec3), u₂]
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hs : c 0 • (bU 0 : Vec3) + c 1 • (bU 1 : Vec3) + c 2 • u₂ = 0 :=
      (Fin.sum_univ_three _).symm.trans hc
    have hc2 : c 2 = 0 := by_contra fun hc2ne => hu₂NotU <| by
      have hu : u₂ = (-(c 2)⁻¹ * c 0) • (bU 0 : Vec3) + (-(c 2)⁻¹ * c 1) • (bU 1 : Vec3) := by
        have h1 : c 2 • u₂ = (-c 0) • (bU 0 : Vec3) + (-c 1) • (bU 1 : Vec3) := by
          rw [eq_neg_of_add_eq_zero_right hs]; module
        have h2 := congrArg ((c 2)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hc2ne, one_smul, smul_add, smul_smul, smul_smul] at h2
        rwa [← neg_mul_comm, ← neg_mul_comm] at h2
      rw [hu]; exact U.add_mem (U.smul_mem _ (bU 0).property) (U.smul_mem _ (bU 1).property)
    have hc01 := Fintype.linearIndependent_iff.mp
      (bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)) ![c 0, c 1]
      (by rw [hc2, zero_smul, add_zero] at hs; exact (Fin.sum_univ_two _).trans hs)
    intro i; fin_cases i <;> [exact hc01 0; exact hc01 1; exact hc2]
  obtain ⟨⟨T3, T3inv, hTTi, hTiT⟩, rfl⟩ := hT3u
  let P0 : Mat4 := blockDiag31One T3inv; let Q0 : Mat4 := blockDiag31One T3
  have hP0u : IsUnit P0 := ⟨⟨P0, Q0, by rw [blockDiag31One_mul, hTiT, blockDiag31One_one],
    by rw [blockDiag31One_mul, hTTi, blockDiag31One_one]⟩, rfl⟩
  have hQ0u : IsUnit Q0 := ⟨⟨Q0, P0, by rw [blockDiag31One_mul, hTTi, blockDiag31One_one],
    by rw [blockDiag31One_mul, hTiT, blockDiag31One_one]⟩, rfl⟩
  let S1 : Submodule ℂ Mat4 := S.map ((LinearMap.mulRight ℂ Q0).comp (LinearMap.mulLeft ℂ P0))
  suffices hS1 : IsRowBorderedSkewThree S1 ∨
      IsRowBorderedSkewThree
        (S1.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap) from
    hS1.elim (Or.inl ∘ IsRowBorderedSkewThree.of_mul_left_right hP0u hQ0u)
      (Or.inr ∘ isRowBorderedSkewThree_transpose_of_mul_left_right hP0u hQ0u)
  have hES1 : Matrix.diagonal ![1, 1, 1, 0] ∈ S1 :=
    ⟨Matrix.diagonal ![1, 1, 1, 0], hE, blockDiag31One_conj_diag1110 hTiT⟩
  have hDet1 (M : Mat4) (hM : M ∈ S1) : M.det = 0 := by
    obtain ⟨B, hBS, rfl⟩ := hM; simp [Matrix.det_mul, hDet B hBS]
  have hIds1 (M : Mat4) (hM : M ∈ S1) :=
    det_add_diag1110_identities M fun t => hDet1 _ (S1.add_mem (S1.smul_mem t hES1) hM)
  have huConj (B : Mat4) : u3LM (P0 * B * Q0) = T3inv *ᵥ u3LM B := by
    exact funext fun i => blockDiag31One_conj_col T3inv T3 B i
  have hvConj (B : Mat4) : v3LM (P0 * B * Q0) = T3ᵀ *ᵥ v3LM B := by
    exact funext fun j => blockDiag31One_conj_row T3inv T3 B j
  have hT3c (k : Fin 2) : T3 *ᵥ Pi.single k.castSucc (1 : ℂ) = (bU k : Vec3) := by
    rw [Matrix.mulVec_single_one]
    match k with | 0 | 1 => rfl
  have hT3c2 : T3 *ᵥ Pi.single (2 : Fin 3) (1 : ℂ) = u₂ := by
    rw [Matrix.mulVec_single_one]; rfl
  have hS1z (M : Mat4) (hM : M ∈ S1) : M 2 3 = 0 ∧ M 3 2 = 0 ∧ M 3 3 = 0 := by
    obtain ⟨B, hBS, rfl⟩ := hM
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    have huM : u3LM B ∈ U := ⟨B, hBS, rfl⟩
    let c := bU.repr ⟨u3LM B, huM⟩
    have huEq : u3LM B = c 0 • (bU 0 : Vec3) + c 1 • (bU 1 : Vec3) := by
      have h := congrArg Subtype.val (bU.sum_repr ⟨u3LM B, huM⟩)
      rw [Fin.sum_univ_two] at h; exact h.symm
    have h23 : (P0 * B * Q0) 2 3 = 0 := by
      have h := huConj B
      rw [huEq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hT3c 0, ← hT3c 1,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec, Matrix.one_mulVec] at h
      refine (congrFun h 2).trans ?_
      change c 0 * 0 + c 1 * 0 = 0; ring
    have h32 : (P0 * B * Q0) 3 2 = 0 := by
      have h2 := congrFun (hvConj B) 2
      change (P0 * B * Q0) 3 2 = (T3ᵀ *ᵥ v3LM B) 2 at h2
      rw [show (T3ᵀ *ᵥ v3LM B) 2 = v3LM B ⬝ᵥ (T3 *ᵥ Pi.single 2 1) by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one],
        hT3c2] at h2
      exact h2.trans (hu₂Perp _ ⟨B, hBS, rfl⟩)
    exact ⟨h23, h32, (hIds1 (P0 * B * Q0) ⟨B, hBS, rfl⟩).1⟩
  obtain ⟨A0, hA0S, hA0u⟩ : ∃ A ∈ S1, A 0 3 = 1 ∧ A 1 3 = 0 := by
    obtain ⟨B, hBS, hBu⟩ := (bU 0).property
    refine ⟨P0 * B * Q0, ⟨B, hBS, rfl⟩, ?_⟩
    have h := huConj B
    rw [hBu, ← hT3c 0, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec] at h
    exact ⟨congrFun h 0, congrFun h 1⟩
  obtain ⟨A1, hA1S, hA1u⟩ : ∃ A ∈ S1, A 0 3 = 0 ∧ A 1 3 = 1 := by
    obtain ⟨B, hBS, hBu⟩ := (bU 1).property
    refine ⟨P0 * B * Q0, ⟨B, hBS, rfl⟩, ?_⟩
    have h := huConj B
    rw [hBu, ← hT3c 1, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec] at h
    exact ⟨congrFun h 0, congrFun h 1⟩
  have hnz : ∃ B ∈ S1, B 3 0 ≠ 0 ∨ B 3 1 ≠ 0 := by
    by_contra hcon; push Not at hcon
    have hVbot : V = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨B, hBS, hEq⟩ => by
      rw [← hEq]; obtain ⟨v0, v1⟩ := hcon (P0 * B * Q0) ⟨B, hBS, rfl⟩
      have h32 := (hS1z (P0 * B * Q0) ⟨B, hBS, rfl⟩).2.1
      have hTv : T3ᵀ *ᵥ v3LM B = 0 := funext fun j => by
        rw [← hvConj B]; change (P0 * B * Q0) 3 j.castSucc = 0
        match j with | 0 => exact v0 | 1 => exact v1 | 2 => exact h32
      have h1 := congrArg (T3invᵀ *ᵥ ·) hTv
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hTTi, Matrix.transpose_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    rw [hVbot, finrank_bot] at hV2'; omega
  exact balanced_normalized S1 hES1 hDet1 hS1z hA0S hA0u hA1S hA1u hnz

end Matrix
