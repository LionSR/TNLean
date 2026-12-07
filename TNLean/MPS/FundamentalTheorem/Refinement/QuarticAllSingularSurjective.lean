/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularBalanced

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

open Module (finrank)
open scoped Matrix BigOperators Pointwise

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Vec3 := Fin 3 → ℂ

private def blockDiag31 (T : Mat3) : Mat4 :=
  Matrix.of ![![T 0 0, T 0 1, T 0 2, 0],
    ![T 1 0, T 1 1, T 1 2, 0],
    ![T 2 0, T 2 1, T 2 2, 0],
    ![0, 0, 0, 1]]

private theorem blockDiag31_mul (A B : Mat3) :
    blockDiag31 A * blockDiag31 B = blockDiag31 (A * B) := by
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [blockDiag31, Matrix.mul_apply, Fin.sum_univ_three]

private theorem blockDiag31_one : blockDiag31 (1 : Mat3) = (1 : Mat4) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag31]

private theorem blockDiag31_conj_diag1110 {T Tinv : Mat3} (hTiT : Tinv * T = 1) :
    blockDiag31 Tinv * Matrix.diagonal ![1, 1, 1, 0] * blockDiag31 T =
      Matrix.diagonal ![1, 1, 1, 0] := by
  ext i j
  have hEntry (a b : Fin 3) :
      Tinv a 0 * T 0 b + Tinv a 1 * T 1 b + Tinv a 2 * T 2 b = if a = b then 1 else 0 := by
    have h := congrFun (congrFun hTiT a) b
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] using h
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [blockDiag31, hEntry]

private theorem mul_P1_Q1 (p q1 z0 : ℂ) (M : Mat4) (i j : Fin 4) :
    ((Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]] : Mat4) * M *
      (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![-p, -q1, 1, -z0]] : Mat4)) i j =
      let r : Fin 4 → ℂ := match i with
        | 0 => fun k => M 1 k | 1 => fun k => -M 0 k
        | 2 => fun k => M 3 k | 3 => fun k => M 2 k
      match j with
      | 0 => r 0 - p * r 3 | 1 => r 1 - q1 * r 3
      | 2 => r 3 | 3 => r 2 - z0 * r 3 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> (simp; try ring)

/-- Every nonzero complex `3 × 3` skew-symmetric matrix is congruent to
`![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]`. -/
theorem exists_congruence_skew_three {K : Matrix (Fin 3) (Fin 3) ℂ}
    (hSkew : Kᵀ = -K) (hKne : K ≠ 0) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℂ, IsUnit T ∧
      Tᵀ * K * T = Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] := by
  have hdiag (i : Fin 3) : K i i = 0 := (mul_eq_zero.mp (show (2 : ℂ) * K i i = 0 by
    have h := congrFun (congrFun hSkew i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linear_combination h)).resolve_left
    two_ne_zero
  have hoff (i j : Fin 3) : K j i = -K i j := congrFun (congrFun hSkew i) j
  let a : ℂ := K 2 1; let b : ℂ := K 0 2; let c : ℂ := K 1 0
  have h10 : K 1 0 = c := rfl; have h21 : K 2 1 = a := rfl; have h02 : K 0 2 = b := rfl
  have h01 : K 0 1 = -c := hoff 1 0; have h12 : K 1 2 = -a := hoff 2 1
  have h20 : K 2 0 = -b := hoff 0 2
  have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra h; push Not at h
    exact hKne <| Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hdiag, h01, h12, h20, a, b, c, h.1, h.2.1, h.2.2]
  have hKeq : K = Matrix.of ![![0, -c, b], ![c, 0, -a], ![-b, a, 0]] := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hdiag, h01, h12, h20, h10, h21, h02]
  rw [hKeq]
  by_cases hc : c ≠ 0
  · refine ⟨Matrix.of ![![1, 0, a], ![0, c⁻¹, b], ![0, 0, c]],
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
        rw [Matrix.det_fin_three]; simp [hc])), ?_⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons];
       field_simp [hc]; ring)
  · by_cases hb : b ≠ 0
    · refine ⟨Matrix.of ![![1, 0, a], ![0, 0, b], ![0, -b⁻¹, c]],
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_fin_three]; simp [hb])), ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons];
         field_simp [hb]; ring)
    · have ha : a ≠ 0 := habc.resolve_right (fun h => h.elim hb hc)
      refine ⟨Matrix.of ![![0, 0, a], ![1, 0, b], ![0, a⁻¹, c]],
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_fin_three]; simp [ha])), ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons];
         field_simp [ha]; ring)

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
    ⟨⟨fun B => ![B.1 0 3, B.1 1 3, B.1 2 3, -(B.1 0 0 + A1 1 1 * B.1 1 3 - A2 0 0 * B.1 2 3)],
      fun _ _ => funext fun i => by
        fin_cases i <;>
          (simp only [AddMemClass.coe_add, Matrix.add_apply, Pi.add_apply, Fin.zero_eta,
            Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons];
           try ring)⟩,
     fun _ _ => funext fun i => by
       fin_cases i <;>
         (simp only [SetLike.val_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
           RingHom.id_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
           Matrix.tail_cons];
          try ring)⟩
  have hLeft : bwd.comp fwd = LinearMap.id := LinearMap.ext fun x => funext fun i => by
    fin_cases i
    · simp [fwd, bwd, hA0u.1, hA1u.1, hA2u.1]
    · simp [fwd, bwd, hA0u.2.1, hA1u.2.1, hA2u.2.1]
    · simp [fwd, bwd, hA0u.2.2.1, hA1u.2.2.1, hA2u.2.2.1]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.reduceFinMk, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        hA0u.1, hA0u.2.1, hA0u.2.2.1, hA1u.1, hA1u.2.1, hA1u.2.2.1, hA1u.2.2.2,
        hA2u.1, hA2u.2.1, hA2u.2.2.1]
      ring
  have hRight : fwd.comp bwd = LinearMap.id := LinearMap.ext fun B => Subtype.ext <| by
    let K0 := B.1 - B.1 0 3 • A0 - B.1 1 3 • A1 - B.1 2 3 • A2
    have hK0S : K0 ∈ S1 := S1.sub_mem (S1.sub_mem (S1.sub_mem B.2 (S1.smul_mem _ hA0S))
      (S1.smul_mem _ hA1S)) (S1.smul_mem _ hA2S)
    have hK0eq := hKerE K0 hK0S
      (by simp [K0, hA0u.1, hA1u.1, hA2u.1])
      (by simp [K0, hA0u.2.1, hA1u.2.1, hA2u.2.1])
      (by simp [K0, hA0u.2.2.1, hA1u.2.2.1, hA2u.2.2.1])
    have hCoeff :
        -(-(B.1 0 0 + A1 1 1 * B.1 1 3 - A2 0 0 * B.1 2 3) +
          A0 0 0 * B.1 0 3 + A1 1 1 * B.1 1 3) = K0 0 0 := by
      have h : K0 0 0 = B.1 0 0 - B.1 0 3 * A0 0 0 - B.1 1 3 * A1 0 0 - B.1 2 3 * A2 0 0 := rfl
      rw [hA1u.2.2.2] at h; linear_combination -h
    change (-(-(B.1 0 0 + A1 1 1 * B.1 1 3 - A2 0 0 * B.1 2 3) +
      A0 0 0 * B.1 0 3 + A1 1 1 * B.1 1 3)) • Matrix.diagonal ![1, 1, 1, 0] +
      B.1 0 3 • A0 + B.1 1 3 • A1 + B.1 2 3 • A2 = B.1
    rw [hCoeff, ← hK0eq]; simp only [K0]; abel
  refine ⟨LinearEquiv.ofLinearMap fwd bwd hRight hLeft, fun x => ?_⟩
  change (fwd x : Mat4) *ᵥ x = 0
  obtain ⟨v0, v1, v2, v3⟩ := hvForm (fwd x : Mat4) (fwd x).2
  have hQ := hQeq ![x 0, x 1, x 2]
  simp only [Qpoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hQ
  funext i; fin_cases i
  · simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Fin.zero_eta,
      Fin.isValue, Matrix.cons_val_zero, ↓reduceIte, Fin.reduceEq,
      Pi.zero_apply, hA0u.1, hA1u.1, hA1u.2.2.2, hA2u.1, hA1_01, hA01.2, hA0_02, hA12.1, hA12.2]
    ring
  · simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, Fin.reduceEq,
      Pi.zero_apply, hA0u.2.1, hA0u.2.2.2, hA1u.2.1, hA2u.2.1, hA0_10, hA01.1, hA02.1, hA02.2,
      hA1_12]
    ring
  · simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
      Fin.reduceEq, Pi.zero_apply, hA0u.2.2.1, hA1u.2.2.1, hA2u.2.2.1, hA2u.2.2.2]
    linear_combination hQ
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.reduceFinMk, Pi.zero_apply,
      v0, v1, v2, v3]
    have hu0 : (fwd x : Mat4) 0 3 = x 0 := by simp [fwd, hA0u.1, hA1u.1, hA2u.1]
    have hu1 : (fwd x : Mat4) 1 3 = x 1 := by simp [fwd, hA0u.2.1, hA1u.2.1, hA2u.2.1]
    rw [hu0, hu1]; ring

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
    have h0 := hNoL ![0, 0, 0, 1] fun M hM => funext fun j => by
      have hv0 : v3LM M = 0 := by rw [hvEq M hM, hK0, Matrix.zero_mulVec]
      have h30 : M 3 0 = 0 := congrFun hv0 0
      have h31 : M 3 1 = 0 := congrFun hv0 1
      have h32 : M 3 2 = 0 := congrFun hv0 2
      have hm33 : M 3 3 = 0 := (hIds M hM).1
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h30, h31, h32, hm33]
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 3)
  obtain ⟨T3, ⟨⟨T3, T3inv, hTTi, hTiT⟩, rfl⟩, hTKT⟩ := exists_congruence_skew_three hKskew hKne
  let P0 : Mat4 := blockDiag31 T3inv; let Q0 : Mat4 := blockDiag31 T3
  have hP0u : IsUnit P0 := ⟨⟨P0, Q0, by rw [blockDiag31_mul, hTiT, blockDiag31_one],
    by rw [blockDiag31_mul, hTTi, blockDiag31_one]⟩, rfl⟩
  have hQ0u : IsUnit Q0 := ⟨⟨Q0, P0, by rw [blockDiag31_mul, hTTi, blockDiag31_one],
    by rw [blockDiag31_mul, hTiT, blockDiag31_one]⟩, rfl⟩
  let S1 : Submodule ℂ Mat4 := S.map ((LinearMap.mulRight ℂ Q0).comp (LinearMap.mulLeft ℂ P0))
  suffices hS1 : IsRowBorderedSkewThree S1 ∨ IsKoszulSubspace S1 from
    hS1.elim (Or.inl ∘ IsRowBorderedSkewThree.of_mul_left_right hP0u hQ0u)
      (Or.inr ∘ IsKoszulSubspace.of_mul_left_right hP0u hQ0u)
  have hES1 : Matrix.diagonal ![1, 1, 1, 0] ∈ S1 :=
    ⟨Matrix.diagonal ![1, 1, 1, 0], hE, blockDiag31_conj_diag1110 hTiT⟩
  have hDet1 (M : Mat4) (hM : M ∈ S1) : M.det = 0 := by
    obtain ⟨M₀, hM₀, rfl⟩ := hM; simp [Matrix.det_mul, hDet M₀ hM₀]
  have huConj (M : Mat4) : u3LM (P0 * M * Q0) = T3inv *ᵥ u3LM M := by
    ext i; change (P0 * M * Q0) i.castSucc 3 = (T3inv *ᵥ fun k : Fin 3 => M k.castSucc 3) i
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [P0, Q0, blockDiag31, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hvConj (M : Mat4) : v3LM (P0 * M * Q0) = T3ᵀ *ᵥ v3LM M := by
    ext j; change (P0 * M * Q0) 3 j.castSucc = (T3ᵀ *ᵥ fun k : Fin 3 => M 3 k.castSucc) j
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases j <;>
      (simp [P0, Q0, blockDiag31, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
  have hvForm1 (M : Mat4) (hM : M ∈ S1) :
      M 3 0 = -M 1 3 ∧ M 3 1 = M 0 3 ∧ M 3 2 = 0 ∧ M 3 3 = 0 := by
    obtain ⟨M₀, hM₀, rfl⟩ := hM
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    have hvEq1 : v3LM (P0 * M₀ * Q0) =
        Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] *ᵥ u3LM (P0 * M₀ * Q0) := by
      rw [hvConj, huConj, hvEq M₀ hM₀, ← hTKT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.mul_assoc, hTTi, Matrix.mul_one]
    have hm33 : (P0 * M₀ * Q0) 3 3 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      simp [P0, Q0, blockDiag31, (hIds M₀ hM₀).1]
    have h0 : (P0 * M₀ * Q0) 3 0 = -(P0 * M₀ * Q0) 1 3 := by
      have h : (P0 * M₀ * Q0) 3 0 =
          (Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] *ᵥ
            fun k : Fin 3 => (P0 * M₀ * Q0) k.castSucc 3) 0 := congrFun hvEq1 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    have h1 : (P0 * M₀ * Q0) 3 1 = (P0 * M₀ * Q0) 0 3 := by
      have h : (P0 * M₀ * Q0) 3 1 =
          (Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] *ᵥ
            fun k : Fin 3 => (P0 * M₀ * Q0) k.castSucc 3) 1 := congrFun hvEq1 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    have h2 : (P0 * M₀ * Q0) 3 2 = 0 := by
      have h : (P0 * M₀ * Q0) 3 2 =
          (Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] *ᵥ u3LM (P0 * M₀ * Q0)) 2 :=
        congrFun hvEq1 2
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    exact ⟨h0, h1, h2, hm33⟩
  have hexS1 (j : Fin 3) : ∃ A ∈ S1, u3LM A = Pi.single j 1 := by
    obtain ⟨M₀, hM₀, hM₀u⟩ := Submodule.mem_map.mp (hUtop ▸ Submodule.mem_top :
      T3 *ᵥ Pi.single j (1 : ℂ) ∈ S.map u3LM)
    refine ⟨P0 * M₀ * Q0, ⟨M₀, hM₀, rfl⟩, ?_⟩
    rw [huConj, hM₀u, Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
  obtain ⟨A0', hA0'S, hA0'u⟩ := hexS1 0
  obtain ⟨A1', hA1'S, hA1'u⟩ := hexS1 1
  obtain ⟨A2', hA2'S, hA2'u⟩ := hexS1 2
  have hA0'0 : A0' 0 3 = 1 := (congrFun hA0'u 0).trans (by simp)
  have hA0'1 : A0' 1 3 = 0 := (congrFun hA0'u 1).trans (by simp)
  have hA0'2 : A0' 2 3 = 0 := (congrFun hA0'u 2).trans (by simp)
  have hA1'0 : A1' 0 3 = 0 := (congrFun hA1'u 0).trans (by simp)
  have hA1'1 : A1' 1 3 = 1 := (congrFun hA1'u 1).trans (by simp)
  have hA1'2 : A1' 2 3 = 0 := (congrFun hA1'u 2).trans (by simp)
  have hA2'0 : A2' 0 3 = 0 := (congrFun hA2'u 0).trans (by simp)
  have hA2'1 : A2' 1 3 = 0 := (congrFun hA2'u 1).trans (by simp)
  have hA2'2 : A2' 2 3 = 1 := (congrFun hA2'u 2).trans (by simp)
  let A0 : Mat4 := A0' - A0' 1 1 • Matrix.diagonal ![1, 1, 1, 0]
  let A1 : Mat4 := A1' - A1' 0 0 • Matrix.diagonal ![1, 1, 1, 0]
  let A2 : Mat4 := A2' - A2' 2 2 • Matrix.diagonal ![1, 1, 1, 0]
  exact allSingular_rank_three_dim_u_eq_three_normalized_fin_four S1 hES1 hDet1 hvForm1
    (A0 := A0) (A1 := A1) (A2 := A2)
    (S1.sub_mem hA0'S (S1.smul_mem _ hES1))
    (S1.sub_mem hA1'S (S1.smul_mem _ hES1))
    (S1.sub_mem hA2'S (S1.smul_mem _ hES1))
    ⟨by simp [A0, hA0'0], by simp [A0, hA0'1], by simp [A0, hA0'2], by simp [A0]⟩
    ⟨by simp [A1, hA1'0], by simp [A1, hA1'1], by simp [A1, hA1'2], by simp [A1]⟩
    ⟨by simp [A2, hA2'0], by simp [A2, hA2'1], by simp [A2, hA2'2], by simp [A2]⟩

end Matrix
