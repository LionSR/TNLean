/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularSmallU
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Surjective-border rank-3 branch of the `M_4(ℂ)` all-singular classification

Handles the `dim range(u) = 3` rank-3 branch of the elementary algebraic classification of
all-singular complex matrix subspaces `S ⊆ M_4(ℂ)` feeding the unconditional `D = 4` root-rank
bound of de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines
715--818:

1. `Matrix.exists_congruence_skew_three`: normal-form congruence for every nonzero
   `3 × 3` skew-symmetric matrix over `ℂ`.
2. `Matrix.allSingular_rank_three_dim_u_eq_three_normalized_fin_four`: normalized surjective-column
   dichotomy into `IsRowBorderedSkewThree` or `IsKoszulSubspace`.
3. `Matrix.allSingular_rank_three_dim_u_eq_three_fin_four`: general `dim range(u) = 3` branch.

**Scope restriction (surjective-border rank-3 branch):** Supplies the `dim range(u) = 3` case of
`Matrix.allSingular_classification_fin_four`; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open scoped Matrix

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Vec3 := Fin 3 → ℂ

private theorem vec4_ext {x y : Vec4} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) : x = y :=
  funext fun | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3

private theorem diagonal_apply_three (i : Fin 4) :
    (Matrix.diagonal ![1, 1, 1, 0] : Mat4) i 3 = 0 := by
  match i with | 0 | 1 | 2 | 3 => rfl

private theorem P1_mul (M : Mat4) (i k : Fin 4) :
    ((Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]] : Mat4) * M) i k =
      (match i with
        | 0 => fun k => M 1 k | 1 => fun k => -M 0 k
        | 2 => fun k => M 3 k | 3 => fun k => M 2 k : Fin 4 → ℂ) k := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  match i with
  | 0 => change 0 * M 0 k + 1 * M 1 k + 0 * M 2 k + 0 * M 3 k = M 1 k; ring
  | 1 => change -1 * M 0 k + 0 * M 1 k + 0 * M 2 k + 0 * M 3 k = -M 0 k; ring
  | 2 => change 0 * M 0 k + 0 * M 1 k + 0 * M 2 k + 1 * M 3 k = M 3 k; ring
  | 3 => change 0 * M 0 k + 0 * M 1 k + 1 * M 2 k + 0 * M 3 k = M 2 k; ring

private theorem mul_P1_Q1 (p q1 z0 : ℂ) (M : Mat4) (i j : Fin 4) :
    ((Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]] : Mat4) * M *
      (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![-p, -q1, 1, -z0]] : Mat4)) i j =
      let r : Fin 4 → ℂ := match i with
        | 0 => fun k => M 1 k | 1 => fun k => -M 0 k
        | 2 => fun k => M 3 k | 3 => fun k => M 2 k
      match j with
      | 0 => r 0 - p * r 3 | 1 => r 1 - q1 * r 3
      | 2 => r 3 | 3 => r 2 - z0 * r 3 := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, P1_mul, P1_mul, P1_mul, P1_mul]
  generalize (match i with
    | 0 => fun k => M 1 k | 1 => fun k => -M 0 k
    | 2 => fun k => M 3 k | 3 => fun k => M 2 k : Fin 4 → ℂ) = r
  match j with
  | 0 => change r 0 * 1 + r 1 * 0 + r 2 * 0 + r 3 * -p = r 0 - p * r 3; ring
  | 1 => change r 0 * 0 + r 1 * 1 + r 2 * 0 + r 3 * -q1 = r 1 - q1 * r 3; ring
  | 2 => change r 0 * 0 + r 1 * 0 + r 2 * 0 + r 3 * 1 = r 3; ring
  | 3 => change r 0 * 0 + r 1 * 0 + r 2 * 1 + r 3 * -z0 = r 2 - z0 * r 3; ring

private theorem eta_skew_three {K : Matrix (Fin 3) (Fin 3) ℂ} (hSkew : Kᵀ = -K) :
    K = !![0, -K 1 0, K 0 2; K 1 0, 0, -K 2 1; -K 0 2, K 2 1, 0] := by
  have hoff (i j : Fin 3) : K j i = -K i j := congrFun (congrFun hSkew i) j
  have hdiag (i : Fin 3) : K i i = 0 := self_eq_neg.mp (hoff i i)
  conv_lhs => rw [Matrix.eta_fin_three K, hoff 1 0, hoff 2 1, hoff 0 2, hdiag, hdiag, hdiag]

/-- Every nonzero complex `3 × 3` skew-symmetric matrix is congruent to
`![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]`. -/
theorem exists_congruence_skew_three {K : Matrix (Fin 3) (Fin 3) ℂ}
    (hSkew : Kᵀ = -K) (hKne : K ≠ 0) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℂ, IsUnit T ∧
      Tᵀ * K * T = Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] := by
  have hKeq := eta_skew_three hSkew
  generalize K 2 1 = a at hKeq
  generalize K 0 2 = b at hKeq
  generalize K 1 0 = c at hKeq
  subst hKeq
  have hcomm (x y : ℂ) : x * y + -(y * x) = 0 := by ring
  have hcomm' (x y : ℂ) : -(y * x) + x * y = 0 := by ring
  have hinv (x y : ℂ) (hx : x ≠ 0) : x⁻¹ * y * x = y := by
    rw [mul_right_comm, inv_mul_cancel₀ hx, one_mul]
  by_cases hc : c ≠ 0
  · refine ⟨!![1, 0, a; 0, c⁻¹, b; 0, 0, c],
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
        rw [Matrix.det_fin_three]; simp [hc])), ?_⟩
    rw [show !![1, 0, a; 0, c⁻¹, b; 0, 0, c]ᵀ = !![1, 0, 0; 0, c⁻¹, 0; a, b, c] from
      Matrix.eta_fin_three _, Matrix.mul_fin_three, Matrix.mul_fin_three]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg,
      neg_zero, mul_inv_cancel₀ hc, inv_mul_cancel₀ hc, hinv c a hc, hcomm, hcomm', add_neg_cancel]
  · by_cases hb : b ≠ 0
    · refine ⟨!![1, 0, a; 0, 0, b; 0, -b⁻¹, c],
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_fin_three]; simp [hb])), ?_⟩
      rw [show !![1, 0, a; 0, 0, b; 0, -b⁻¹, c]ᵀ = !![1, 0, 0; 0, 0, -b⁻¹; a, b, c] from
        Matrix.eta_fin_three _, Matrix.mul_fin_three, Matrix.mul_fin_three]
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg,
        neg_zero, mul_inv_cancel₀ hb, inv_mul_cancel₀ hb, hinv b a hb, hcomm, hcomm',
        add_neg_cancel, neg_neg]
    · have ha : a ≠ 0 := by
        rintro rfl
        rw [not_not.mp hb, not_not.mp hc] at hKne
        exact hKne (by rw [neg_zero]; exact (Matrix.eta_fin_three 0).symm)
      refine ⟨!![0, 0, a; 1, 0, b; 0, a⁻¹, c],
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_fin_three]; simp [ha])), ?_⟩
      rw [show !![0, 0, a; 1, 0, b; 0, a⁻¹, c]ᵀ = !![0, 1, 0; 0, 0, a⁻¹; a, b, c] from
        Matrix.eta_fin_three _, Matrix.mul_fin_three, Matrix.mul_fin_three]
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg,
        neg_zero, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha, hinv a b ha, hcomm, hcomm',
        neg_add_cancel]

private theorem normalized_extract
    (S1 : Submodule ℂ Mat4) (hES1 : Matrix.diagonal ![1, 1, 1, 0] ∈ S1)
    (hDet1 : ∀ M ∈ S1, M.det = 0)
    (hvForm : ∀ M ∈ S1, M 3 0 = -M 1 3 ∧ M 3 1 = M 0 3 ∧ M 3 2 = 0 ∧ M 3 3 = 0)
    {A0 A1 A2 : Mat4} (hA0S : A0 ∈ S1) (hA1S : A1 ∈ S1) (hA2S : A2 ∈ S1)
    (hA0u : A0 0 3 = 1 ∧ A0 1 3 = 0 ∧ A0 2 3 = 0 ∧ A0 1 1 = 0)
    (hA1u : A1 0 3 = 0 ∧ A1 1 3 = 1 ∧ A1 2 3 = 0 ∧ A1 0 0 = 0)
    (hA2u : A2 0 3 = 0 ∧ A2 1 3 = 0 ∧ A2 2 3 = 1 ∧ A2 2 2 = 0) :
    A0 1 0 = 0 ∧ A1 0 1 = 0 ∧ (A0 1 2 = -A2 1 0 ∧ A2 1 2 = 0) ∧
    (A1 0 2 = -A2 0 1 ∧ A2 0 2 = 0) ∧ (A1 1 0 = A0 0 0 ∧ A0 0 1 = A1 1 1) ∧
    A2 0 0 + A0 0 2 = A2 1 1 + A1 1 2 ∧
    (∀ K0 ∈ S1, K0 0 3 = 0 → K0 1 3 = 0 → K0 2 3 = 0 →
      K0 1 0 = 0 ∧ K0 0 1 = 0 ∧ K0 1 1 = K0 0 0 ∧ K0 1 2 = 0 ∧ K0 0 2 = 0) ∧
    (∀ K0 ∈ S1, K0 0 3 = 0 → K0 1 3 = 0 → K0 2 3 = 0 → ∀ s0 s1 s2 : ℂ,
      (K0 2 0 * s0 + K0 2 1 * s1 + (K0 2 2 - K0 0 0) * s2 +
        ((s0 * A0 2 0 + s1 * A1 2 0 + s2 * A2 2 0) * s0 +
         (s0 * A0 2 1 + s1 * A1 2 1 + s2 * A2 2 1) * s1 +
         (s0 * A0 2 2 + s1 * A1 2 2) * s2) -
        (A0 0 0 * s0 + A1 1 1 * s1) * s2 - (A2 0 0 + A0 0 2) * s2 ^ 2) *
        (A2 1 0 * s0 ^ 2 + (A2 1 1 - A2 0 0) * s0 * s1 - A2 0 1 * s1 ^ 2) = 0) := by
  have hIds1 (M : Mat4) (hM : M ∈ S1) :=
    det_add_diag1110_identities M fun t => hDet1 _ (S1.add_mem (S1.smul_mem t hES1) hM)
  have hI3 (M : Mat4) (hM : M ∈ S1) :
      M 1 0 * (M 0 3) ^ 2 + (M 1 1 - M 0 0) * M 0 3 * M 1 3 - M 0 1 * (M 1 3) ^ 2 +
        M 1 2 * M 0 3 * M 2 3 - M 0 2 * M 1 3 * M 2 3 = 0 := by
    have h := (hIds1 M hM).2.2.1; obtain ⟨v0, v1, v2, _⟩ := hvForm M hM
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, v0, v1, v2] at h
    linear_combination h
  have hI4 (M : Mat4) (hM : M ∈ S1) :
      M 0 3 * ((M 1 0 * M 0 0 + M 1 1 * M 1 0 + M 1 2 * M 2 0) * M 0 3 +
               (M 1 0 * M 0 1 + M 1 1 * M 1 1 + M 1 2 * M 2 1) * M 1 3 +
               (M 1 0 * M 0 2 + M 1 1 * M 1 2 + M 1 2 * M 2 2) * M 2 3) -
      M 1 3 * ((M 0 0 * M 0 0 + M 0 1 * M 1 0 + M 0 2 * M 2 0) * M 0 3 +
               (M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1) * M 1 3 +
               (M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2) * M 2 3) = 0 := by
    have h := (hIds1 M hM).2.2.2; obtain ⟨v0, v1, v2, _⟩ := hvForm M hM
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, v0, v1, v2] at h
    linear_combination h
  have h2 : ∀ z : ℂ, 2 * z = 0 → z = 0 := fun _ h => (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hA0_10 : A0 1 0 = 0 := by
    have h := hI3 A0 hA0S; simp only [hA0u.1, hA0u.2.1, hA0u.2.2.1] at h; linear_combination h
  have hA1_01 : A1 0 1 = 0 := by
    have h := hI3 A1 hA1S; simp only [hA1u.1, hA1u.2.1, hA1u.2.2.1] at h; linear_combination -h
  have hA02 : A0 1 2 = -A2 1 0 ∧ A2 1 2 = 0 := by
    have ev (t : ℂ) : (A0 1 2 + A2 1 0) * t + A2 1 2 * t ^ 2 = 0 := by
      have h := hI3 (A0 + t • A2) (S1.add_mem hA0S (S1.smul_mem t hA2S))
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA0u.1, hA0u.2.1, hA0u.2.2.1,
        hA2u.1, hA2u.2.1, hA2u.2.2.1, hA0_10] at h; linear_combination h
    have h1 := ev 1; have hm1 := ev (-1)
    have hs : A0 1 2 + A2 1 0 = 0 := h2 _ (by linear_combination h1 - hm1)
    exact ⟨by linear_combination hs, h2 _ (by linear_combination h1 + hm1)⟩
  have hA12 : A1 0 2 = -A2 0 1 ∧ A2 0 2 = 0 := by
    have ev (t : ℂ) : -(A1 0 2 + A2 0 1) * t - A2 0 2 * t ^ 2 = 0 := by
      have h := hI3 (A1 + t • A2) (S1.add_mem hA1S (S1.smul_mem t hA2S))
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA1u.1, hA1u.2.1, hA1u.2.2.1,
        hA2u.1, hA2u.2.1, hA2u.2.2.1, hA1_01] at h; linear_combination h
    have h1 := ev 1; have hm1 := ev (-1)
    have hs : A1 0 2 + A2 0 1 = 0 := h2 _ (by linear_combination -(h1 - hm1))
    exact ⟨by linear_combination hs, h2 _ (by linear_combination -(h1 + hm1))⟩
  have hA01 : A1 1 0 = A0 0 0 ∧ A0 0 1 = A1 1 1 := by
    have ev (u v : ℂ) : (A1 1 0 - A0 0 0) * u ^ 2 * v + (A1 1 1 - A0 0 1) * u * v ^ 2 = 0 := by
      have h := hI3 (u • A0 + v • A1) (S1.add_mem (S1.smul_mem u hA0S) (S1.smul_mem v hA1S))
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA0u.1, hA0u.2.1, hA0u.2.2.1,
        hA0u.2.2.2, hA1u.1, hA1u.2.1, hA1u.2.2.1, hA1u.2.2.2, hA0_10, hA1_01] at h
      linear_combination h
    have h11 := ev 1 1; have h1m := ev 1 (-1)
    have hd1 : A1 1 0 - A0 0 0 = 0 := h2 _ (by linear_combination h11 - h1m)
    have hd2 : A1 1 1 - A0 0 1 = 0 := h2 _ (by linear_combination h11 + h1m)
    exact ⟨by linear_combination hd1, by linear_combination -hd2⟩
  have hwEq : A2 0 0 + A0 0 2 = A2 1 1 + A1 1 2 := by
    have h := hI3 (A0 + A1 + A2) (S1.add_mem (S1.add_mem hA0S hA1S) hA2S)
    simp only [Matrix.add_apply, hA0u.1, hA0u.2.1, hA0u.2.2.1, hA0u.2.2.2,
      hA1u.1, hA1u.2.1, hA1u.2.2.1, hA1u.2.2.2, hA2u.1, hA2u.2.1, hA2u.2.2.1,
      hA0_10, hA1_01, hA02.1, hA02.2, hA12.1, hA12.2, hA01.1, hA01.2] at h
    linear_combination -h
  have hKerU (K0 : Mat4) (hK0 : K0 ∈ S1) (hu0 : K0 0 3 = 0) (hu1 : K0 1 3 = 0) (hu2 : K0 2 3 = 0) :
      K0 1 0 = 0 ∧ K0 0 1 = 0 ∧ K0 1 1 = K0 0 0 ∧ K0 1 2 = 0 ∧ K0 0 2 = 0 := by
    have h10 : K0 1 0 = 0 := by
      have h := hI3 (K0 + A0) (S1.add_mem hK0 hA0S)
      simp only [Matrix.add_apply, hu0, hu1, hu2, hA0u.1, hA0u.2.1, hA0u.2.2.1, hA0_10] at h
      linear_combination h
    have h01 : K0 0 1 = 0 := by
      have h := hI3 (K0 + A1) (S1.add_mem hK0 hA1S)
      simp only [Matrix.add_apply, hu0, hu1, hu2, hA1u.1, hA1u.2.1, hA1u.2.2.1, hA1_01] at h
      linear_combination -h
    have h11 : K0 1 1 = K0 0 0 := by
      have h := hI3 (K0 + A0 + A1) (S1.add_mem (S1.add_mem hK0 hA0S) hA1S)
      simp only [Matrix.add_apply, hu0, hu1, hu2, hA0u.1, hA0u.2.1, hA0u.2.2.1, hA0u.2.2.2,
        hA1u.1, hA1u.2.1, hA1u.2.2.1, hA1u.2.2.2, hA0_10, hA1_01, hA01.1, hA01.2, h10, h01] at h
      linear_combination h
    have h12 : K0 1 2 = 0 := by
      have h := hI3 (K0 + A0 + A2) (S1.add_mem (S1.add_mem hK0 hA0S) hA2S)
      simp only [Matrix.add_apply, hu0, hu1, hu2, hA0u.1, hA0u.2.1, hA0u.2.2.1,
        hA2u.1, hA2u.2.1, hA2u.2.2.1, hA0_10, hA02.1, hA02.2, h10] at h
      linear_combination h
    have h02 : K0 0 2 = 0 := by
      have h := hI3 (K0 + A1 + A2) (S1.add_mem (S1.add_mem hK0 hA1S) hA2S)
      simp only [Matrix.add_apply, hu0, hu1, hu2, hA1u.1, hA1u.2.1, hA1u.2.2.1,
        hA2u.1, hA2u.2.1, hA2u.2.2.1, hA1_01, hA12.1, hA12.2, h01] at h
      linear_combination -h
    exact ⟨h10, h01, h11, h12, h02⟩
  refine ⟨hA0_10, hA1_01, hA02, hA12, hA01, hwEq, hKerU,
    fun K0 hK0 hu0 hu1 hu2 s0 s1 s2 => ?_⟩
  obtain ⟨k10, k01, k11, k12, k02⟩ := hKerU K0 hK0 hu0 hu1 hu2
  let M : Mat4 := K0 + s0 • A0 + s1 • A1 + s2 • A2
  have h := hI4 M (S1.add_mem (S1.add_mem (S1.add_mem hK0 (S1.smul_mem s0 hA0S))
    (S1.smul_mem s1 hA1S)) (S1.smul_mem s2 hA2S))
  have m03 : M 0 3 = s0 := by simp [M, hu0, hA0u.1, hA1u.1, hA2u.1]
  have m13 : M 1 3 = s1 := by simp [M, hu1, hA0u.2.1, hA1u.2.1, hA2u.2.1]
  have m23 : M 2 3 = s2 := by simp [M, hu2, hA0u.2.2.1, hA1u.2.2.1, hA2u.2.2.1]
  have m00 : M 0 0 = K0 0 0 + A0 0 0 * s0 + A2 0 0 * s2 := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA1u.2.2.2]; ring
  have m01 : M 0 1 = A1 1 1 * s0 + A2 0 1 * s2 := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, k01, hA01.2, hA1_01]; ring
  have m02 : M 0 2 = A0 0 2 * s0 - A2 0 1 * s1 := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, k02, hA12.1, hA12.2]; ring
  have m10 : M 1 0 = A0 0 0 * s1 + A2 1 0 * s2 := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, k10, hA0_10, hA01.1]; ring
  have m11 : M 1 1 = K0 0 0 + A1 1 1 * s1 + A2 1 1 * s2 := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, k11, hA0u.2.2.2]; ring
  have m12 : M 1 2 = -A2 1 0 * s0 + (A2 0 0 + A0 0 2 - A2 1 1) * s1 := by
    have hA1_12 : A1 1 2 = A2 0 0 + A0 0 2 - A2 1 1 := by linear_combination -hwEq
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, k12, hA02.1, hA02.2, hA1_12]
    ring
  have m20 : M 2 0 = K0 2 0 + s0 * A0 2 0 + s1 * A1 2 0 + s2 * A2 2 0 := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have m21 : M 2 1 = K0 2 1 + s0 * A0 2 1 + s1 * A1 2 1 + s2 * A2 2 1 := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have m22 : M 2 2 = K0 2 2 + s0 * A0 2 2 + s1 * A1 2 2 := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA2u.2.2.2]; ring
  rw [m03, m13, m23, m00, m01, m02, m10, m11, m12, m20, m21, m22] at h
  linear_combination -h

private theorem normalized_skew_branch
    (S1 : Submodule ℂ Mat4) (hES1 : Matrix.diagonal ![1, 1, 1, 0] ∈ S1)
    (hvForm : ∀ M ∈ S1, M 3 0 = -M 1 3 ∧ M 3 1 = M 0 3 ∧ M 3 2 = 0 ∧ M 3 3 = 0)
    {A0 A1 A2 : Mat4} (hA0S : A0 ∈ S1) (hA1S : A1 ∈ S1) (hA2S : A2 ∈ S1)
    (hA0u : A0 0 3 = 1 ∧ A0 1 3 = 0 ∧ A0 2 3 = 0 ∧ A0 1 1 = 0)
    (hA1u : A1 0 3 = 0 ∧ A1 1 3 = 1 ∧ A1 2 3 = 0 ∧ A1 0 0 = 0)
    (hA2u : A2 0 3 = 0 ∧ A2 1 3 = 0 ∧ A2 2 3 = 1 ∧ A2 2 2 = 0)
    (hA0_10 : A0 1 0 = 0) (hA1_01 : A1 0 1 = 0)
    (hA02 : A0 1 2 = -A2 1 0 ∧ A2 1 2 = 0) (hA12 : A1 0 2 = -A2 0 1 ∧ A2 0 2 = 0)
    (hA01 : A1 1 0 = A0 0 0 ∧ A0 0 1 = A1 1 1) (hwEq : A2 0 0 + A0 0 2 = A2 1 1 + A1 1 2)
    (hKerU : ∀ K0 ∈ S1, K0 0 3 = 0 → K0 1 3 = 0 → K0 2 3 = 0 →
      K0 1 0 = 0 ∧ K0 0 1 = 0 ∧ K0 1 1 = K0 0 0 ∧ K0 1 2 = 0 ∧ K0 0 2 = 0)
    (hβ0 : A2 0 1 = 0) (hγ0 : A2 1 0 = 0) (hδα : A2 1 1 = A2 0 0) :
    IsRowBorderedSkewThree S1 := by
  let p : ℂ := A0 0 0; let q1 : ℂ := A1 1 1; let z0 : ℂ := A0 0 2
  have hA1_12 : A1 1 2 = z0 := by linear_combination -hwEq - hδα
  let P₁ : Mat4 := Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]
  let Q₁ : Mat4 := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![-p, -q1, 1, -z0]]
  have hP₁ : IsUnit P₁ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
    rw [det_fin_four_row3]; simp [P₁]))
  have hQ₁ : IsUnit Q₁ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
    rw [det_fin_four_row3]; simp [Q₁]))
  have hEval (B : Mat4) (hB : B ∈ S1) :
      let K0 := B - B 0 3 • A0 - B 1 3 • A1 - B 2 3 • A2
      let a := K0 0 0 + A2 0 0 * B 2 3
      (∀ i : Fin 3, (P₁ * B * Q₁) i.castSucc 3 = 0) ∧
      (P₁ * B * Q₁) 0 0 = 0 ∧ (P₁ * B * Q₁) 0 1 = a ∧ (P₁ * B * Q₁) 0 2 = B 1 3 ∧
      (P₁ * B * Q₁) 1 0 = -a ∧ (P₁ * B * Q₁) 1 1 = 0 ∧ (P₁ * B * Q₁) 1 2 = -B 0 3 ∧
      (P₁ * B * Q₁) 2 0 = -B 1 3 ∧ (P₁ * B * Q₁) 2 1 = B 0 3 ∧ (P₁ * B * Q₁) 2 2 = 0 ∧
      (P₁ * B * Q₁) 3 3 = B 2 2 - z0 * B 2 3 := by
    intro K0 a
    have hK0S : K0 ∈ S1 := S1.sub_mem (S1.sub_mem (S1.sub_mem hB (S1.smul_mem _ hA0S))
      (S1.smul_mem _ hA1S)) (S1.smul_mem _ hA2S)
    obtain ⟨k10, k01, k11, k12, k02⟩ := hKerU K0 hK0S
      (by simp [K0, hA0u.1, hA1u.1, hA2u.1])
      (by simp [K0, hA0u.2.1, hA1u.2.1, hA2u.2.1])
      (by simp [K0, hA0u.2.2.1, hA1u.2.2.1, hA2u.2.2.1])
    obtain ⟨v0, v1, v2, v3⟩ := hvForm B hB
    have b00 : B 0 0 = a + p * B 0 3 := by
      have h : K0 0 0 = B 0 0 - B 0 3 * A0 0 0 - B 1 3 * A1 0 0 - B 2 3 * A2 0 0 := rfl
      rw [hA1u.2.2.2] at h; linear_combination -h
    have b01 : B 0 1 = q1 * B 0 3 := by
      have h : K0 0 1 = B 0 1 - B 0 3 * A0 0 1 - B 1 3 * A1 0 1 - B 2 3 * A2 0 1 := rfl
      rw [k01, hA01.2, hA1_01, hβ0] at h; linear_combination -h
    have b02 : B 0 2 = z0 * B 0 3 := by
      have h : K0 0 2 = B 0 2 - B 0 3 * A0 0 2 - B 1 3 * A1 0 2 - B 2 3 * A2 0 2 := rfl
      rw [k02, hA12.1, hβ0, hA12.2] at h; linear_combination -h
    have b10 : B 1 0 = p * B 1 3 := by
      have h : K0 1 0 = B 1 0 - B 0 3 * A0 1 0 - B 1 3 * A1 1 0 - B 2 3 * A2 1 0 := rfl
      rw [k10, hA0_10, hA01.1, hγ0] at h; linear_combination -h
    have b11 : B 1 1 = a + q1 * B 1 3 := by
      have h : K0 1 1 = B 1 1 - B 0 3 * A0 1 1 - B 1 3 * A1 1 1 - B 2 3 * A2 1 1 := rfl
      rw [k11, hA0u.2.2.2, hδα] at h; linear_combination -h
    have b12 : B 1 2 = z0 * B 1 3 := by
      have h : K0 1 2 = B 1 2 - B 0 3 * A0 1 2 - B 1 3 * A1 1 2 - B 2 3 * A2 1 2 := rfl
      rw [k12, hA02.1, hγ0, hA1_12, hA02.2] at h; linear_combination -h
    refine ⟨fun i => by
        fin_cases i
        · change (P₁ * B * Q₁) 0 3 = 0; rw [mul_P1_Q1]; dsimp only; linear_combination b12
        · change (P₁ * B * Q₁) 1 3 = 0; rw [mul_P1_Q1]; dsimp only; linear_combination -b02
        · change (P₁ * B * Q₁) 2 3 = 0; rw [mul_P1_Q1]; dsimp only
          linear_combination v2 - z0 * v3,
      by rw [mul_P1_Q1]; dsimp only; linear_combination b10,
      by rw [mul_P1_Q1]; dsimp only; linear_combination b11,
      by rw [mul_P1_Q1],
      by rw [mul_P1_Q1]; dsimp only; linear_combination -b00,
      by rw [mul_P1_Q1]; dsimp only; linear_combination -b01,
      by rw [mul_P1_Q1],
      by rw [mul_P1_Q1]; dsimp only; linear_combination v0 - p * v3,
      by rw [mul_P1_Q1]; dsimp only; linear_combination v1 - q1 * v3,
      by rw [mul_P1_Q1]; exact v3,
      by rw [mul_P1_Q1]⟩
  refine ⟨P₁, Q₁, hP₁, hQ₁, fun B hB => ?_, fun K hK => ?_, ?_⟩
  · obtain ⟨hc3, e00, e01, e02, e10, e11, e12, e20, e21, e22, _⟩ := hEval B hB
    refine ⟨hc3, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [e00, e01, e02, e10, e11, e12, e20, e21, e22]
  · have hdiag (i : Fin 3) : K i i = 0 :=
      (mul_eq_zero.mp (show (2 : ℂ) * K i i = 0 by
        have h := congrFun (congrFun hK i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        linear_combination h)).resolve_left two_ne_zero
    have hoff (i j : Fin 3) : K j i = -K i j := congrFun (congrFun hK i) j
    let B : Mat4 := K 0 1 • Matrix.diagonal ![1, 1, 1, 0] + (-K 1 2) • A0 + K 0 2 • A1
    have hBS : B ∈ S1 :=
      S1.add_mem (S1.add_mem (S1.smul_mem _ hES1) (S1.smul_mem _ hA0S)) (S1.smul_mem _ hA1S)
    obtain ⟨_, e00, e01, e02, e10, e11, e12, e20, e21, e22, _⟩ := hEval B hBS
    have hB03 : B 0 3 = -K 1 2 := by simp [B, hA0u.1, hA1u.1]
    have hB13 : B 1 3 = K 0 2 := by simp [B, hA0u.2.1, hA1u.2.1]
    have hB23 : B 2 3 = 0 := by simp [B, hA0u.2.2.1, hA1u.2.2.1]
    have haEq : (B - B 0 3 • A0 - B 1 3 • A1 - B 2 3 • A2) 0 0 + A2 0 0 * B 2 3 = K 0 1 := by
      rw [hB03, hB13, hB23]; simp [B]; ring
    rw [haEq] at e01 e10
    refine ⟨B, hBS, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [e00, e01, e02, e10, e11, e12, e20, e21, e22, hB03, hB13,
        hdiag 0, hdiag 1, hdiag 2, hoff 0 1, hoff 0 2, hoff 1 2]
  · refine ⟨Matrix.diagonal ![1, 1, 1, 0], hES1, ?_⟩
    rw [(hEval _ hES1).2.2.2.2.2.2.2.2.2.2]; simp

private theorem normalized_koszul_branch
    (S1 : Submodule ℂ Mat4) (hES1 : Matrix.diagonal ![1, 1, 1, 0] ∈ S1)
    (hvForm : ∀ M ∈ S1, M 3 0 = -M 1 3 ∧ M 3 1 = M 0 3 ∧ M 3 2 = 0 ∧ M 3 3 = 0)
    {A0 A1 A2 : Mat4} (hA0S : A0 ∈ S1) (hA1S : A1 ∈ S1) (hA2S : A2 ∈ S1)
    (hA0u : A0 0 3 = 1 ∧ A0 1 3 = 0 ∧ A0 2 3 = 0 ∧ A0 1 1 = 0)
    (hA1u : A1 0 3 = 0 ∧ A1 1 3 = 1 ∧ A1 2 3 = 0 ∧ A1 0 0 = 0)
    (hA2u : A2 0 3 = 0 ∧ A2 1 3 = 0 ∧ A2 2 3 = 1 ∧ A2 2 2 = 0)
    (hA0_10 : A0 1 0 = 0) (hA1_01 : A1 0 1 = 0)
    (hA02 : A0 1 2 = -A2 1 0 ∧ A2 1 2 = 0) (hA12 : A1 0 2 = -A2 0 1 ∧ A2 0 2 = 0)
    (hA01 : A1 1 0 = A0 0 0 ∧ A0 0 1 = A1 1 1) (hwEq : A2 0 0 + A0 0 2 = A2 1 1 + A1 1 2)
    (hKerU : ∀ K0 ∈ S1, K0 0 3 = 0 → K0 1 3 = 0 → K0 2 3 = 0 →
      K0 1 0 = 0 ∧ K0 0 1 = 0 ∧ K0 1 1 = K0 0 0 ∧ K0 1 2 = 0 ∧ K0 0 2 = 0)
    (hI4_gen : ∀ K0 ∈ S1, K0 0 3 = 0 → K0 1 3 = 0 → K0 2 3 = 0 → ∀ s0 s1 s2 : ℂ,
      (K0 2 0 * s0 + K0 2 1 * s1 + (K0 2 2 - K0 0 0) * s2 +
        ((s0 * A0 2 0 + s1 * A1 2 0 + s2 * A2 2 0) * s0 +
         (s0 * A0 2 1 + s1 * A1 2 1 + s2 * A2 2 1) * s1 +
         (s0 * A0 2 2 + s1 * A1 2 2) * s2) -
        (A0 0 0 * s0 + A1 1 1 * s1) * s2 - (A2 0 0 + A0 0 2) * s2 ^ 2) *
        (A2 1 0 * s0 ^ 2 + (A2 1 1 - A2 0 0) * s0 * s1 - A2 0 1 * s1 ^ 2) = 0)
    (hPhi0 : ¬ (A2 0 1 = 0 ∧ A2 1 0 = 0 ∧ A2 1 1 = A2 0 0)) :
    IsKoszulSubspace S1 := by
  have hPhiNz : ∃ s0 s1 : ℂ,
      A2 1 0 * s0 ^ 2 + (A2 1 1 - A2 0 0) * s0 * s1 - A2 0 1 * s1 ^ 2 ≠ 0 := by
    by_contra h; push Not at h
    have h10 := h 1 0; have h01 := h 0 1; have h11 := h 1 1
    exact hPhi0 ⟨by linear_combination -h01, by linear_combination h10,
      by linear_combination h11 - h10 - h01⟩
  obtain ⟨s0s, s1s, hPhis⟩ := hPhiNz
  have hw0 : A2 0 0 + A0 0 2 = 0 := by
    have ev (s2 : ℂ) := hI4_gen 0 S1.zero_mem rfl rfl rfl s0s s1s s2
    have e0 := ev 0; have e1 := ev 1; have em1 := ev (-1)
    simp only [Matrix.zero_apply] at e0 e1 em1
    have hmul : (2 : ℂ) * ((A2 0 0 + A0 0 2) *
        (A2 1 0 * s0s ^ 2 + (A2 1 1 - A2 0 0) * s0s * s1s - A2 0 1 * s1s ^ 2)) = 0 := by
      linear_combination -(e1 + em1 - 2 * e0)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left two_ne_zero)).resolve_right hPhis
  have hA0_02 : A0 0 2 = -A2 0 0 := by linear_combination hw0
  have hA1_12 : A1 1 2 = -A2 1 1 := by linear_combination hw0 - hwEq
  let Qpoly (s : Vec3) : ℂ :=
    (s 0 * A0 2 0 + s 1 * A1 2 0 + s 2 * A2 2 0) * s 0 +
    (s 0 * A0 2 1 + s 1 * A1 2 1 + s 2 * A2 2 1) * s 1 +
    (s 0 * A0 2 2 + s 1 * A1 2 2) * s 2
  have hQprod (s : Vec3) :
      (Qpoly s - (A0 0 0 * s 0 + A1 1 1 * s 1) * s 2) *
        (A2 1 0 * (s 0) ^ 2 + (A2 1 1 - A2 0 0) * s 0 * s 1 - A2 0 1 * (s 1) ^ 2) = 0 := by
    have h := hI4_gen 0 S1.zero_mem rfl rfl rfl (s 0) (s 1) (s 2)
    rw [hw0] at h; simpa [Qpoly] using h
  have hQeq : ∀ s : Vec3, Qpoly s - (A0 0 0 * s 0 + A1 1 1 * s 1) * s 2 = 0 :=
    (eq_zero_or_eq_zero_of_quad_mul_quad
      (fun s : Vec3 => Qpoly s - (A0 0 0 * s 0 + A1 1 1 * s 1) * s 2)
      (fun s : Vec3 => A2 1 0 * (s 0) ^ 2 + (A2 1 1 - A2 0 0) * s 0 * s 1 - A2 0 1 * (s 1) ^ 2)
      (fun x y =>
        let b (u v : Vec3) : ℂ :=
          (u 0 * A0 2 0 + u 1 * A1 2 0 + u 2 * A2 2 0) * v 0 +
          (u 0 * A0 2 1 + u 1 * A1 2 1 + u 2 * A2 2 1) * v 1 +
          (u 0 * A0 2 2 + u 1 * A1 2 2) * v 2 - (A0 0 0 * u 0 + A1 1 1 * u 1) * v 2
        ⟨b x x, b x y + b y x, b y y, fun t => by simp [Qpoly, b]; ring⟩)
      (fun x y => ⟨A2 1 0 * (x 0) ^ 2 + (A2 1 1 - A2 0 0) * x 0 * x 1 - A2 0 1 * (x 1) ^ 2,
        2 * A2 1 0 * x 0 * y 0 + (A2 1 1 - A2 0 0) * (x 0 * y 1 + y 0 * x 1) -
          2 * A2 0 1 * x 1 * y 1,
        A2 1 0 * (y 0) ^ 2 + (A2 1 1 - A2 0 0) * y 0 * y 1 - A2 0 1 * (y 1) ^ 2,
        fun t => by simp; ring⟩) hQprod).resolve_right fun h => hPhis (h ![s0s, s1s, 0])
  have hKerE (K0 : Mat4) (hK0 : K0 ∈ S1)
      (hu0 : K0 0 3 = 0) (hu1 : K0 1 3 = 0) (hu2 : K0 2 3 = 0) :
      K0 = K0 0 0 • Matrix.diagonal ![1, 1, 1, 0] := by
    obtain ⟨k10, k01, k11, k12, k02⟩ := hKerU K0 hK0 hu0 hu1 hu2
    have hKlin (s0 s1 s2 : ℂ) :
        (K0 2 0 * s0 + K0 2 1 * s1 + (K0 2 2 - K0 0 0) * s2) *
          (A2 1 0 * s0 ^ 2 + (A2 1 1 - A2 0 0) * s0 * s1 - A2 0 1 * s1 ^ 2) = 0 := by
      have h := hI4_gen K0 hK0 hu0 hu1 hu2 s0 s1 s2
      have hQ := hQeq ![s0, s1, s2]
      simp only [Qpoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hQ
      rw [hw0] at h
      linear_combination h - hQ * (A2 1 0 * s0 ^ 2 + (A2 1 1 - A2 0 0) * s0 * s1 - A2 0 1 * s1 ^ 2)
    have hda : K0 2 2 = K0 0 0 := by
      have h1 := (mul_eq_zero.mp (hKlin s0s s1s 1)).resolve_right hPhis
      have h0 := (mul_eq_zero.mp (hKlin s0s s1s 0)).resolve_right hPhis
      linear_combination h1 - h0
    have hr01 : ∀ x : Fin 2 → ℂ, K0 2 0 * x 0 + K0 2 1 * x 1 = 0 :=
      (eq_zero_or_eq_zero_of_quad_mul_quad
        (fun x : Fin 2 → ℂ => K0 2 0 * x 0 + K0 2 1 * x 1)
        (fun x : Fin 2 → ℂ =>
          A2 1 0 * (x 0) ^ 2 + (A2 1 1 - A2 0 0) * x 0 * x 1 - A2 0 1 * (x 1) ^ 2)
        (fun x y => ⟨K0 2 0 * x 0 + K0 2 1 * x 1, K0 2 0 * y 0 + K0 2 1 * y 1, 0,
          fun t => by simp; ring⟩)
        (fun x y => ⟨A2 1 0 * (x 0) ^ 2 + (A2 1 1 - A2 0 0) * x 0 * x 1 - A2 0 1 * (x 1) ^ 2,
          2 * A2 1 0 * x 0 * y 0 + (A2 1 1 - A2 0 0) * (x 0 * y 1 + y 0 * x 1) -
            2 * A2 0 1 * x 1 * y 1,
          A2 1 0 * (y 0) ^ 2 + (A2 1 1 - A2 0 0) * y 0 * y 1 - A2 0 1 * (y 1) ^ 2,
          fun t => by simp; ring⟩) (fun x => by
            have h := hKlin (x 0) (x 1) 0; simpa using h)).resolve_right fun h =>
              hPhis (h ![s0s, s1s])
    have hK20 : K0 2 0 = 0 := by simpa using hr01 ![1, 0]
    have hK21 : K0 2 1 = 0 := by simpa using hr01 ![0, 1]
    obtain ⟨kv0, kv1, kv2, kv3⟩ := hvForm K0 hK0
    exact Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [hu0, hu1, hu2, k10, k01, k11, k12, k02, hda, hK20, hK21, kv0, kv1, kv2, kv3]
  let fwd : Vec4 →ₗ[ℂ] S1 :=
    ⟨⟨fun x => ⟨(-(x 3 + A0 0 0 * x 0 + A1 1 1 * x 1)) • Matrix.diagonal ![1, 1, 1, 0] +
        x 0 • A0 + x 1 • A1 + x 2 • A2,
        S1.add_mem (S1.add_mem (S1.add_mem (S1.smul_mem _ hES1) (S1.smul_mem _ hA0S))
          (S1.smul_mem _ hA1S)) (S1.smul_mem _ hA2S)⟩,
      fun x y => Subtype.ext <| Matrix.ext fun i j => by
        simp only [AddMemClass.coe_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Pi.add_apply]; ring⟩,
     fun c x => Subtype.ext <| Matrix.ext fun i j => by
       simp only [SetLike.val_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
         Pi.smul_apply, RingHom.id_apply]; ring⟩
  let bwd : S1 →ₗ[ℂ] Vec4 :=
    ⟨⟨fun B => ![B.val 0 3, B.val 1 3, B.val 2 3, -(B.val 0 0 + A1 1 1 * B.val 1 3 - A2 0 0 *
      B.val 2 3)],
      fun B C => vec4_ext rfl rfl rfl (by
        change -(B.val 0 0 + C.val 0 0 + A1 1 1 * (B.val 1 3 + C.val 1 3) - A2 0 0 *
          (B.val 2 3 + C.val 2 3)) = -(B.val 0 0 + A1 1 1 * B.val 1 3 - A2 0 0 * B.val 2 3) +
            -(C.val 0 0 + A1 1 1 * C.val 1 3 - A2 0 0 * C.val 2 3)
        ring)⟩,
     fun c B => vec4_ext rfl rfl rfl (by
       change -(c * B.val 0 0 + A1 1 1 * (c * B.val 1 3) - A2 0 0 * (c * B.val 2 3)) =
         c * -(B.val 0 0 + A1 1 1 * B.val 1 3 - A2 0 0 * B.val 2 3)
       ring)⟩
  have hfwd (x : Vec4) (i j : Fin 4) : (fwd x : Mat4) i j =
      -(x 3 + A0 0 0 * x 0 + A1 1 1 * x 1) * (Matrix.diagonal ![1, 1, 1, 0] : Mat4) i j +
        x 0 * A0 i j + x 1 * A1 i j + x 2 * A2 i j := rfl
  have hu0 (x : Vec4) : (fwd x : Mat4) 0 3 = x 0 := by
    rw [hfwd, diagonal_apply_three, hA0u.1, hA1u.1, hA2u.1]; ring
  have hu1 (x : Vec4) : (fwd x : Mat4) 1 3 = x 1 := by
    rw [hfwd, diagonal_apply_three, hA0u.2.1, hA1u.2.1, hA2u.2.1]; ring
  have hu2 (x : Vec4) : (fwd x : Mat4) 2 3 = x 2 := by
    rw [hfwd, diagonal_apply_three, hA0u.2.2.1, hA1u.2.2.1, hA2u.2.2.1]; ring
  have hLeft : bwd.comp fwd = LinearMap.id := LinearMap.ext fun x =>
    vec4_ext (hu0 x) (hu1 x) (hu2 x) (by
      change -((fwd x : Mat4) 0 0 + A1 1 1 * (fwd x : Mat4) 1 3 - A2 0 0 * (fwd x : Mat4) 2 3) =
        x 3
      rw [hu1, hu2, hfwd, hA1u.2.2.2, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      ring)
  have hRight : fwd.comp bwd = LinearMap.id := LinearMap.ext fun B => Subtype.ext <| by
    let K0 := B.val - B.val 0 3 • A0 - B.val 1 3 • A1 - B.val 2 3 • A2
    have hK0S : K0 ∈ S1 := S1.sub_mem (S1.sub_mem (S1.sub_mem B.property (S1.smul_mem _ hA0S))
      (S1.smul_mem _ hA1S)) (S1.smul_mem _ hA2S)
    have hK0eq := hKerE K0 hK0S
      (by simp [K0, hA0u.1, hA1u.1, hA2u.1])
      (by simp [K0, hA0u.2.1, hA1u.2.1, hA2u.2.1])
      (by simp [K0, hA0u.2.2.1, hA1u.2.2.1, hA2u.2.2.1])
    have hCoeff :
        -(-(B.val 0 0 + A1 1 1 * B.val 1 3 - A2 0 0 * B.val 2 3) +
          A0 0 0 * B.val 0 3 + A1 1 1 * B.val 1 3) = K0 0 0 := by
      have h : K0 0 0 = B.val 0 0 - B.val 0 3 * A0 0 0 - B.val 1 3 * A1 0 0 - B.val 2 3 * A2 0 0 :=
          rfl
      rw [hA1u.2.2.2] at h; linear_combination -h
    change (-(-(B.val 0 0 + A1 1 1 * B.val 1 3 - A2 0 0 * B.val 2 3) +
      A0 0 0 * B.val 0 3 + A1 1 1 * B.val 1 3)) • Matrix.diagonal ![1, 1, 1, 0] +
      B.val 0 3 • A0 + B.val 1 3 • A1 + B.val 2 3 • A2 = B.val
    rw [hCoeff, ← hK0eq]; simp only [K0]; abel
  refine ⟨LinearEquiv.ofLinearMap fwd bwd hRight hLeft, fun x => ?_⟩
  change (fwd x : Mat4) *ᵥ x = 0
  obtain ⟨v0, v1, v2, v3⟩ := hvForm (fwd x : Mat4) (fwd x).property
  have hQ := hQeq ![x 0, x 1, x 2]
  simp only [Qpoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hQ
  refine vec4_ext ?_ ?_ ?_ ?_
  · simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Fin.isValue, Matrix.cons_val_zero, ↓reduceIte, Fin.reduceEq,
      Pi.zero_apply, hA0u.1, hA1u.1, hA1u.2.2.2, hA2u.1, hA1_01, hA01.2, hA0_02, hA12.1, hA12.2]
    ring
  · simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, Fin.reduceEq,
      Pi.zero_apply, hA0u.2.1, hA0u.2.2.2, hA1u.2.1, hA2u.2.1, hA0_10, hA01.1, hA02.1, hA02.2,
      hA1_12]
    ring
  · simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
      Fin.reduceEq, Pi.zero_apply, hA0u.2.2.1, hA1u.2.2.1, hA2u.2.2.1, hA2u.2.2.2]
    linear_combination hQ
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, v0, v1, v2, v3, hu0, hu1, Pi.zero_apply]
    ring

/-- Normalized surjective-border dichotomy: an all-singular subspace `S1 ⊆ M_4(ℂ)` containing
`diag(1, 1, 1, 0)` with normalized border relation `v = ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] u`
and basis elements `A0, A1, A2` for the border column satisfies either
`IsRowBorderedSkewThree S1` or `IsKoszulSubspace S1`. -/
theorem allSingular_rank_three_dim_u_eq_three_normalized_fin_four
    (S1 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) (hES1 : Matrix.diagonal ![1, 1, 1, 0] ∈ S1)
    (hDet1 : ∀ M ∈ S1, M.det = 0)
    (hvForm : ∀ M ∈ S1, M 3 0 = -M 1 3 ∧ M 3 1 = M 0 3 ∧ M 3 2 = 0 ∧ M 3 3 = 0)
    {A0 A1 A2 : Matrix (Fin 4) (Fin 4) ℂ} (hA0S : A0 ∈ S1) (hA1S : A1 ∈ S1) (hA2S : A2 ∈ S1)
    (hA0u : A0 0 3 = 1 ∧ A0 1 3 = 0 ∧ A0 2 3 = 0 ∧ A0 1 1 = 0)
    (hA1u : A1 0 3 = 0 ∧ A1 1 3 = 1 ∧ A1 2 3 = 0 ∧ A1 0 0 = 0)
    (hA2u : A2 0 3 = 0 ∧ A2 1 3 = 0 ∧ A2 2 3 = 1 ∧ A2 2 2 = 0) :
    IsRowBorderedSkewThree S1 ∨ IsKoszulSubspace S1 := by
  obtain ⟨hA0_10, hA1_01, hA02, hA12, hA01, hwEq, hKerU, hI4_gen⟩ :=
    normalized_extract S1 hES1 hDet1 hvForm hA0S hA1S hA2S hA0u hA1u hA2u
  by_cases hPhi0 : A2 0 1 = 0 ∧ A2 1 0 = 0 ∧ A2 1 1 = A2 0 0
  · exact Or.inl (normalized_skew_branch S1 hES1 hvForm hA0S hA1S hA2S hA0u hA1u hA2u
      hA0_10 hA1_01 hA02 hA12 hA01 hwEq hKerU hPhi0.1 hPhi0.2.1 hPhi0.2.2)
  · exact Or.inr (normalized_koszul_branch S1 hES1 hvForm hA0S hA1S hA2S hA0u hA1u hA2u
      hA0_10 hA1_01 hA02 hA12 hA01 hwEq hKerU hI4_gen hPhi0)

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

private theorem skewNormal_mulVec (u : Vec3) :
    ((Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] : Mat3) *ᵥ u) = ![-u 1, u 0, 0] := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  match i with
  | 0 => change 0 * u 0 + -1 * u 1 + 0 * u 2 = -u 1; ring
  | 1 => change 1 * u 0 + 0 * u 1 + 0 * u 2 = u 0; ring
  | 2 => change 0 * u 0 + 0 * u 1 + 0 * u 2 = 0; ring

/-- For a kernel-free all-singular subspace `S ⊆ M_4(ℂ)` containing `diag(1, 1, 1, 0)` whose
border column `M ↦ (M 0 3, M 1 3, M 2 3)` surjects onto `ℂ³`, `S` satisfies either
`IsRowBorderedSkewThree S` or `IsKoszulSubspace S`. -/
theorem allSingular_rank_three_dim_u_eq_three_fin_four
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hE : Matrix.diagonal ![1, 1, 1, 0] ∈ S) (hDet : ∀ M ∈ S, M.det = 0)
    (hNoL : ∀ y : Fin 4 → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0)
    (hU3 : finrank ℂ (S.map (⟨⟨fun B i => B i.castSucc 3, fun _ _ => rfl⟩,
      fun _ _ => rfl⟩ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] (Fin 3 → ℂ))) = 3) :
    IsRowBorderedSkewThree S ∨ IsKoszulSubspace S := by
  let u3LM : Mat4 →ₗ[ℂ] Vec3 := ⟨⟨fun B i => B i.castSucc 3, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let v3LM : Mat4 →ₗ[ℂ] Vec3 := ⟨⟨fun B j => B 3 j.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hUtop : S.map u3LM = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_fin_fun]; exact hU3)
  have hIds (M : Mat4) (hM : M ∈ S) :=
    det_add_diag1110_identities M fun t => hDet _ (S.add_mem (S.smul_mem t hE) hM)
  have hPol (X Y : Mat4) (hX : X ∈ S) (hY : Y ∈ S) :
      v3LM X ⬝ᵥ u3LM Y + v3LM Y ⬝ᵥ u3LM X = 0 := by
    have hxy := (hIds (X + Y) (S.add_mem hX hY)).2.1
    have hx := (hIds X hX).2.1; have hy := (hIds Y hY).2.1
    change v3LM (X + Y) ⬝ᵥ u3LM (X + Y) = 0 at hxy
    change v3LM X ⬝ᵥ u3LM X = 0 at hx; change v3LM Y ⬝ᵥ u3LM Y = 0 at hy
    rw [map_add, map_add, add_dotProduct, dotProduct_add, dotProduct_add] at hxy
    linear_combination hxy - hx - hy
  have hexE (j : Fin 3) : ∃ B ∈ S, u3LM B = Pi.single j 1 :=
    Submodule.mem_map.mp (hUtop ▸ Submodule.mem_top)
  choose B hBS hBu using hexE
  let K : Mat3 := Matrix.of fun i j => v3LM (B j) i
  have hKskew : Kᵀ = -K := Matrix.ext fun i j => by
    have h := hPol (B j) (B i) (hBS j) (hBS i)
    rw [hBu i, hBu j, dotProduct_single, dotProduct_single, mul_one, mul_one] at h
    change v3LM (B i) j = -v3LM (B j) i; linear_combination h
  have hvEq (M : Mat4) (hM : M ∈ S) : v3LM M = K *ᵥ u3LM M := funext fun i => by
    have h := hPol M (B i) hM (hBS i)
    rw [hBu i, dotProduct_single, mul_one] at h
    have hsum : (K *ᵥ u3LM M) i = -(v3LM (B i) ⬝ᵥ u3LM M) := by
      simp only [Matrix.mulVec, dotProduct, K, Matrix.of_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : v3LM (B j) i = -v3LM (B i) j := by
        have hp := hPol (B i) (B j) (hBS i) (hBS j)
        rw [hBu i, hBu j, dotProduct_single, dotProduct_single, mul_one, mul_one] at hp
        linear_combination hp
      rw [hs, neg_mul]
    rw [hsum]; linear_combination h
  have hKne : K ≠ 0 := fun hK0 => by
    have h0 := hNoL (Pi.single 3 1) fun M hM => by
      have hv0 : v3LM M = 0 := by rw [hvEq M hM, hK0, Matrix.zero_mulVec]
      rw [Matrix.mulVec_single_one]
      exact vec4_ext (congrFun hv0 0) (congrFun hv0 1) (congrFun hv0 2) (hIds M hM).1
    exact one_ne_zero ((Pi.single_eq_same (M := fun _ => ℂ) 3 1).symm.trans (congrFun h0 3))
  obtain ⟨T3, ⟨⟨T3, T3inv, hTTi, hTiT⟩, rfl⟩, hTKT⟩ := exists_congruence_skew_three hKskew hKne
  let P0 : Mat4 := blockDiag31One T3inv; let Q0 : Mat4 := blockDiag31One T3
  have hP0u : IsUnit P0 := ⟨⟨P0, Q0, by rw [blockDiag31One_mul, hTiT, blockDiag31One_one],
    by rw [blockDiag31One_mul, hTTi, blockDiag31One_one]⟩, rfl⟩
  have hQ0u : IsUnit Q0 := ⟨⟨Q0, P0, by rw [blockDiag31One_mul, hTTi, blockDiag31One_one],
    by rw [blockDiag31One_mul, hTiT, blockDiag31One_one]⟩, rfl⟩
  let S1 : Submodule ℂ Mat4 := S.map ((LinearMap.mulRight ℂ Q0).comp (LinearMap.mulLeft ℂ P0))
  suffices hS1 : IsRowBorderedSkewThree S1 ∨ IsKoszulSubspace S1 from
    hS1.elim (Or.inl ∘ IsRowBorderedSkewThree.of_mul_left_right hP0u hQ0u)
      (Or.inr ∘ IsKoszulSubspace.of_mul_left_right hP0u hQ0u)
  have hES1 : Matrix.diagonal ![1, 1, 1, 0] ∈ S1 :=
    ⟨Matrix.diagonal ![1, 1, 1, 0], hE, blockDiag31One_conj_diag1110 hTiT⟩
  have hDet1 (M : Mat4) (hM : M ∈ S1) : M.det = 0 := by
    obtain ⟨M₀, hM₀, rfl⟩ := hM; simp [Matrix.det_mul, hDet M₀ hM₀]
  have huConj (M : Mat4) : u3LM (P0 * M * Q0) = T3inv *ᵥ u3LM M := by
    exact funext fun i => blockDiag31One_conj_col T3inv T3 M i
  have hvConj (M : Mat4) : v3LM (P0 * M * Q0) = T3ᵀ *ᵥ v3LM M := by
    exact funext fun j => blockDiag31One_conj_row T3inv T3 M j
  have hvForm1 (M : Mat4) (hM : M ∈ S1) :
      M 3 0 = -M 1 3 ∧ M 3 1 = M 0 3 ∧ M 3 2 = 0 ∧ M 3 3 = 0 := by
    obtain ⟨M₀, hM₀, rfl⟩ := hM
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    have hvEq1 : v3LM (P0 * M₀ * Q0) =
        Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] *ᵥ u3LM (P0 * M₀ * Q0) := by
      rw [hvConj, huConj, hvEq M₀ hM₀, ← hTKT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.mul_assoc, hTTi, Matrix.mul_one]
    rw [skewNormal_mulVec] at hvEq1
    exact ⟨congrFun hvEq1 0, congrFun hvEq1 1, congrFun hvEq1 2, by
      rw [mul_blockDiag31One_apply_three, blockDiag31One_mul_apply_three, (hIds M₀ hM₀).1]⟩
  have hexS1 (j : Fin 3) : ∃ A ∈ S1, u3LM A = Pi.single j 1 := by
    obtain ⟨M₀, hM₀, hM₀u⟩ := Submodule.mem_map.mp (hUtop ▸ Submodule.mem_top :
      T3 *ᵥ Pi.single j (1 : ℂ) ∈ S.map u3LM)
    refine ⟨P0 * M₀ * Q0, ⟨M₀, hM₀, rfl⟩, ?_⟩
    rw [huConj, hM₀u, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
  obtain ⟨A0', hA0'S, hA0'u⟩ := hexS1 0
  obtain ⟨A1', hA1'S, hA1'u⟩ := hexS1 1
  obtain ⟨A2', hA2'S, hA2'u⟩ := hexS1 2
  have hcol {A : Mat4} {j : Fin 3} (hA : u3LM A = Pi.single j 1) (c : ℂ) (i : Fin 3) :
      (A - c • Matrix.diagonal ![1, 1, 1, 0] : Mat4) i.castSucc 3 = (Pi.single j 1 : Vec3) i := by
    rw [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_three, smul_zero, sub_zero]
    exact congrFun hA i
  exact allSingular_rank_three_dim_u_eq_three_normalized_fin_four S1 hES1 hDet1 hvForm1
    (S1.sub_mem hA0'S (S1.smul_mem _ hES1))
    (S1.sub_mem hA1'S (S1.smul_mem _ hES1))
    (S1.sub_mem hA2'S (S1.smul_mem _ hES1))
    ⟨hcol hA0'u _ 0, hcol hA0'u _ 1, hcol hA0'u _ 2,
      sub_eq_zero.mpr (mul_one (A0' 1 1)).symm⟩
    ⟨hcol hA1'u _ 0, hcol hA1'u _ 1, hcol hA1'u _ 2,
      sub_eq_zero.mpr (mul_one (A1' 0 0)).symm⟩
    ⟨hcol hA2'u _ 0, hcol hA2'u _ 1, hcol hA2'u _ 2,
      sub_eq_zero.mpr (mul_one (A2' 2 2)).symm⟩

end Matrix
