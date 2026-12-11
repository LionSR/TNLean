/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.RowBorderedSkewRect

/-!
# Classification of `4 × n` (`n ≥ 5`) Kernel-Free Rank-`≤ 3` Matrix Subspaces

This module proves `Matrix.rank_le_three_four_by_ge_five_classification`: every kernel-free
complex linear subspace `L ≤ M_{4 × n}(ℂ)` (`n ≥ 5`) of dimension at least `5` whose elements all
have rank at most `3` is `(n - 1, 1)`-compressed, `(n - 2, 1)`-compressed, `(n - 1, 2)`-compressed,
or satisfies `Matrix.IsRowBorderedSkewThreeRect L`.

## Main results

- `Matrix.finrank_range_le_one_of_two_minor`: a rectangular complex matrix whose `2 × 2` minors
  all vanish has rank at most `1`.
- `Matrix.rank_le_three_four_by_ge_five_dim_v_one`: the `dim v(L) = 1` branch.
- `Matrix.rank_le_three_four_by_ge_five_classification`: the full four-branch classification.

## Source reference

- `arXiv:1708.00029`, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module Submodule LinearMap

namespace Matrix

/-- A rectangular complex matrix whose `2 × 2` minors all vanish has rank at most `1`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_range_le_one_of_two_minor {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℂ}
    (hMin : ∀ i₁ i₂ : Fin p, ∀ j₁ j₂ : Fin q,
      M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) :
    finrank ℂ (range M.mulVecLin) ≤ 1 := by
  by_cases hM0 : M = 0
  · rw [hM0, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot]; exact Nat.zero_le _
  obtain ⟨i₀, j₀, hMij⟩ : ∃ i₀ : Fin p, ∃ j₀ : Fin q, M i₀ j₀ ≠ 0 :=
    by_contra fun h => hM0 <| by push Not at h; exact Matrix.ext h
  set w : Fin p → ℂ := M *ᵥ Pi.single j₀ 1
  refine (finrank_mono (show range M.mulVecLin ≤ ℂ ∙ w by
    rintro _ ⟨v, rfl⟩
    rw [show v = ∑ j : Fin q, v j • Pi.single j (1 : ℂ) from funext fun a => by
      simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Submodule.sum_mem _ fun j _ => by
      rw [map_smul]; refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.mpr
        ⟨M i₀ j / M i₀ j₀, funext fun i => ?_⟩)
      change M i₀ j / M i₀ j₀ * (M *ᵥ Pi.single j₀ 1) i = (M *ᵥ Pi.single j 1) i
      simp only [Matrix.mulVec_single_one, Matrix.col_apply]
      field_simp [hMij]; linear_combination -(hMin i₀ i j₀ j))).trans
    (by rw [finrank_span_singleton fun h0 => hMij (by
      simpa [w, Matrix.mulVec_single_one] using congrFun h0 i₀)])

/-! ## Section 1: `3 + (n - 3)` block-diagonal conjugation and compression reductions -/

private def CompRect4 {n : ℕ} (L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ))
    (a b : ℕ) : Prop :=
  ∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin 4 → ℂ)),
    finrank ℂ V = a ∧ finrank ℂ W = b ∧ ∀ M ∈ L, ∀ v ∈ V, M *ᵥ v ∈ W

private def diag3Mat4 (n : ℕ) : Matrix (Fin 4) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0

private def lrMap4 {n : ℕ} (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin 4) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin n) ℂ :=
  ⟨⟨fun M => P * M * Q, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩,
    fun _ _ => by simp⟩

private def blockDiag3Right {n : ℕ} (_hn : 3 ≤ n) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if hi : (i : ℕ) < 3 then if hj : (j : ℕ) < 3 then T ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0

private lemma blockDiag3Right_one {n : ℕ} (hn : 3 ≤ n) :
    blockDiag3Right hn (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext i j; simp only [blockDiag3Right, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp [Fin.ext_iff] at * <;> omega

private lemma blockDiag3Right_mul {n : ℕ} (hn : 3 ≤ n) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    blockDiag3Right hn A * blockDiag3Right hn B = blockDiag3Right hn (A * B) := by
  let e : Fin 3 ⊕ Fin (n - 3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  ext i j; simp only [Matrix.mul_apply, blockDiag3Right, Matrix.of_apply]
  by_cases hi : (i : ℕ) < 3
  · rw [← e.sum_comp, Fintype.sum_sum_type]
    have hInr : ∑ b : Fin (n - 3),
        (if hi' : (i : ℕ) < 3 then if hj' : (e (.inr b) : ℕ) < 3 then
          A ⟨i.val, hi'⟩ ⟨(e (.inr b) : ℕ), hj'⟩ else 0
          else if i = e (.inr b) then 1 else 0) *
        (if hi' : (e (.inr b) : ℕ) < 3 then if hj' : (j : ℕ) < 3 then
          B ⟨(e (.inr b) : ℕ), hi'⟩ ⟨j.val, hj'⟩ else 0
          else if e (.inr b) = j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [hi, show ¬ (e (.inr b) : ℕ) < 3 by simp [e]]
    rw [hInr, add_zero]
    by_cases hj : (j : ℕ) < 3
    · simp only [hi, hj, ↓reduceDIte,
        show ∀ a : Fin 3, (e (.inl a) : ℕ) < 3 from fun a => a.isLt]
      exact Finset.sum_congr rfl fun a _ => rfl
    · simp only [hi, hj, ↓reduceDIte]
      exact Finset.sum_eq_zero fun a _ => by simp [show (e (.inl a) : ℕ) < 3 from a.isLt]
  · simp only [hi, ↓reduceDIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]

private lemma blockDiag3_conj_diag3 {n : ℕ} (hn : 3 ≤ n) {T Tinv : Matrix (Fin 3) (Fin 3) ℂ}
    (hTiT : Tinv * T = 1) :
    blockDiag31One Tinv * diag3Mat4 n * blockDiag3Right hn T = diag3Mat4 n := by
  let e : Fin 3 ⊕ Fin (n - 3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  ext i j; rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
  have hInr : ∑ b : Fin (n - 3),
      (blockDiag31One Tinv * diag3Mat4 n) i (e (.inr b)) * blockDiag3Right hn T (e (.inr b)) j =
      0 := Finset.sum_eq_zero fun b _ => by
    have h0 (x : Fin 4) : diag3Mat4 n x (e (.inr b)) = 0 := by
      have : ¬ (e (.inr b) : ℕ) < 3 := by simp [e]
      simp [diag3Mat4]; omega
    simp [Matrix.mul_apply, h0]
  rw [hInr, add_zero]
  have h1 (a : Fin 3) : (blockDiag31One Tinv * diag3Mat4 n) i (e (.inl a)) =
      blockDiag31One Tinv i a.castSucc := by
    rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases a <;> simp [diag3Mat4, e]
  simp_rw [h1]
  by_cases hj : (j : ℕ) < 3
  · rw [show ∑ a : Fin 3,
          blockDiag31One Tinv i a.castSucc * blockDiag3Right hn T (e (.inl a)) j =
        ∑ a : Fin 3, blockDiag31One Tinv i a.castSucc * T a ⟨j.val, hj⟩ from
      Finset.sum_congr rfl fun a _ => by simp [blockDiag3Right, hj, e]]
    fin_cases i
    · simpa [blockDiag31One, diag3Mat4, hj, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three, Fin.ext_iff] using congrFun (congrFun hTiT 0) ⟨j.val, hj⟩
    · simpa [blockDiag31One, diag3Mat4, hj, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three, Fin.ext_iff] using congrFun (congrFun hTiT 1) ⟨j.val, hj⟩
    · simpa [blockDiag31One, diag3Mat4, hj, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three, Fin.ext_iff] using congrFun (congrFun hTiT 2) ⟨j.val, hj⟩
    · simp [blockDiag31One, diag3Mat4, Fin.sum_univ_three]
  · rw [Finset.sum_eq_zero fun a _ => by simp [blockDiag3Right, e, hj, a.isLt]]
    simp [diag3Mat4]; omega

private theorem blockDiag3_conj_lt_ge {n : ℕ} (hn : 3 ≤ n) (T1 T2 : Matrix (Fin 3) (Fin 3) ℂ)
    (B : Matrix (Fin 4) (Fin n) ℂ) {i : Fin 4} {j : Fin n}
    (hi : (i : ℕ) < 3) (hj : 3 ≤ (j : ℕ)) :
    (blockDiag31One T1 * B * blockDiag3Right hn T2) i j =
      (T1 *ᵥ fun r : Fin 3 => B r.castSucc j) ⟨i.val, hi⟩ := by
  have hR (k : Fin n) : blockDiag3Right hn T2 k j = if k = j then 1 else 0 := by
    simp only [blockDiag3Right, Matrix.of_apply, show ¬ (j : ℕ) < 3 by omega, ↓reduceDIte]
    split_ifs with hk hkj; · exfalso; subst hkj; omega
    · rfl
    · rfl
    · rfl
  simp only [Matrix.mul_apply, hR, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Fin.sum_univ_four, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · simp [blockDiag31One]
  · simp [blockDiag31One]
  · simp [blockDiag31One]
  · simp at hi

private theorem blockDiag3_conj_row3_lt {n : ℕ} (hn : 3 ≤ n)
    (T1 T2 : Matrix (Fin 3) (Fin 3) ℂ)
    (B : Matrix (Fin 4) (Fin n) ℂ) {j : Fin n} (hj : (j : ℕ) < 3) :
    (blockDiag31One T1 * B * blockDiag3Right hn T2) 3 j =
      (T2ᵀ *ᵥ fun c : Fin 3 => B 3 ⟨c.val, by omega⟩) ⟨j.val, hj⟩ := by
  let e : Fin 3 ⊕ Fin (n - 3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have hRow3 (k : Fin n) : (blockDiag31One T1 * B) 3 k = B 3 k := by
    simp [Matrix.mul_apply, Fin.sum_univ_four, blockDiag31One]
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
  have hInr : ∑ b : Fin (n - 3), (blockDiag31One T1 * B) 3 (e (.inr b)) *
      blockDiag3Right hn T2 (e (.inr b)) j = 0 := Finset.sum_eq_zero fun b _ => by
    have hb : ¬ (e (.inr b) : ℕ) < 3 := by simp [e]
    have hne : e (.inr b) ≠ j := fun h => by rw [h] at hb; exact hb hj
    simp [blockDiag3Right, hb, hne]
  rw [hInr, add_zero]
  simp only [hRow3, blockDiag3Right, Matrix.of_apply, hj, ↓reduceDIte, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun c _ => by
    have he : e (.inl c) = ⟨c.val, by omega⟩ := Fin.ext rfl
    rw [he]; simp only [c.isLt, ↓reduceDIte]; exact mul_comm _ _

private lemma fin3_mul_one {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ∀ i j : Fin 3, A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j = if i = j then 1 else 0) :
    A * B = 1 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] using h i j

private theorem exists_unit_fin3_map_zero {a : Fin 3 → ℂ} (ha : a ≠ 0) :
    ∃ T Tinv : Matrix (Fin 3) (Fin 3) ℂ,
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ Tinv *ᵥ a = Pi.single 0 1 := by
  have mk (T Tinv : Matrix (Fin 3) (Fin 3) ℂ) (h1 : T * Tinv = 1)
      (h3 : T *ᵥ Pi.single 0 1 = a) :
      ∃ T Tinv : Matrix (Fin 3) (Fin 3) ℂ,
        T * Tinv = 1 ∧ Tinv * T = 1 ∧ Tinv *ᵥ a = Pi.single 0 1 :=
    have h2 := mul_eq_one_comm.mp h1
    ⟨T, Tinv, h1, h2, by rw [← h3, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩
  by_cases h0 : a 0 ≠ 0
  · exact mk (Matrix.of ![![a 0, 0, 0], ![a 1, 1, 0], ![a 2, 0, 1]])
      (Matrix.of ![![(a 0)⁻¹, 0, 0], ![-a 1 * (a 0)⁻¹, 1, 0], ![-a 2 * (a 0)⁻¹, 0, 1]])
      (fin3_mul_one fun i j => by fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ h0,
        mul_comm]) (funext fun i => by fin_cases i <;> simp)
  · push Not at h0; by_cases h1 : a 1 ≠ 0
    · exact mk (Matrix.of ![![0, 1, 0], ![a 1, 0, 0], ![a 2, 0, 1]])
        (Matrix.of ![![0, (a 1)⁻¹, 0], ![1, 0, 0], ![0, -a 2 * (a 1)⁻¹, 1]])
        (fin3_mul_one fun i j => by fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ h1,
          mul_comm]) (funext fun i => by fin_cases i <;> simp [h0])
    · push Not at h1
      have h2 : a 2 ≠ 0 := fun h2 => ha (funext fun i => by fin_cases i <;> assumption)
      exact mk (Matrix.of ![![0, 0, 1], ![0, 1, 0], ![a 2, 0, 0]])
        (Matrix.of ![![0, 0, (a 2)⁻¹], ![0, 1, 0], ![1, 0, 0]])
        (fin3_mul_one fun i j => by fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ h2])
        (funext fun i => by fin_cases i <;> simp [h0, h1])

private theorem exists_unit_fin3_fix_zero_col1 {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    ∃ R Rinv : Matrix (Fin 3) (Fin 3) ℂ,
      R * Rinv = 1 ∧ Rinv * R = 1 ∧ R 0 1 = 0 ∧ R 0 2 = 0 ∧ R 0 0 = 1 ∧
      Rinv *ᵥ ![0, u 0, u 1] = Pi.single 1 1 := by
  by_cases h0 : u 0 ≠ 0
  · let R : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, u 0, 0], ![0, u 1, 1]]
    let Ri : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![1, 0, 0], ![0, (u 0)⁻¹, 0], ![0, -u 1 * (u 0)⁻¹, 1]]
    have h1 : R * Ri = 1 :=
      fin3_mul_one fun i j => by fin_cases i <;> fin_cases j <;> simp [R, Ri, mul_inv_cancel₀ h0,
        mul_comm]
    refine ⟨R, Ri, h1, mul_eq_one_comm.mp h1, rfl, rfl, rfl, funext fun i => ?_⟩
    fin_cases i <;> simp [Ri, Matrix.mulVec, dotProduct, Fin.sum_univ_three, inv_mul_cancel₀ h0]
    field_simp [h0]; ring
  · push Not at h0
    have h1u : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> assumption)
    let R : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, u 1, 0]]
    let Ri : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, (u 1)⁻¹], ![0, 1, 0]]
    have h1 : R * Ri = 1 :=
      fin3_mul_one fun i j => by fin_cases i <;> fin_cases j <;> simp [R, Ri, mul_inv_cancel₀ h1u]
    refine ⟨R, Ri, h1, mul_eq_one_comm.mp h1, rfl, rfl, rfl, funext fun i => ?_⟩
    fin_cases i <;> simp [Ri, h0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      inv_mul_cancel₀ h1u]

private theorem lr_conj_pullback {n a b : ℕ} {L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)}
    {P Pinv : Matrix (Fin 4) (Fin 4) ℂ} {Q Qinv : Matrix (Fin n) (Fin n) ℂ}
    (hPPi : P * Pinv = 1) (hPiP : Pinv * P = 1) (hQiQ : Qinv * Q = 1)
    (hC : CompRect4 (L.map (lrMap4 P Q)) a b) : CompRect4 L a b := by
  obtain ⟨V', W', hV', hW', hM⟩ := hC
  refine ⟨V'.map Q.mulVecLin, W'.map Pinv.mulVecLin,
    (Submodule.equivMapOfInjective _ (fun _ _ h => by
      simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) h) V').symm.finrank_eq.trans
      hV',
    (Submodule.equivMapOfInjective _ (fun _ _ h => by
      simpa [Matrix.mulVec_mulVec, hPPi] using congrArg (P *ᵥ ·) h) W').symm.finrank_eq.trans
      hW',
    fun M hML _ ⟨v, hv, hEq⟩ => hEq ▸ mem_map.mpr
      ⟨(P * M * Q) *ᵥ v, hM _ ⟨M, hML, rfl⟩ v hv, by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP,
          Matrix.one_mul]⟩⟩

private theorem lr_conj_props {n : ℕ} {L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)}
    {P Pinv : Matrix (Fin 4) (Fin 4) ℂ} {Q Qinv : Matrix (Fin n) (Fin n) ℂ}
    (hPPi : P * Pinv = 1) (hPiP : Pinv * P = 1) (hQQi : Q * Qinv = 1) (hQiQ : Qinv * Q = 1)
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ L, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin 4 → ℂ, (∀ M ∈ L, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ L, finrank ℂ (range M.mulVecLin) ≤ 3) :
    (∀ x : Fin n → ℂ, (∀ M ∈ L.map (lrMap4 P Q), M *ᵥ x = 0) → x = 0) ∧
    (∀ y : Fin 4 → ℂ, (∀ M ∈ L.map (lrMap4 P Q), Mᵀ *ᵥ y = 0) → y = 0) ∧
    (∀ M ∈ L.map (lrMap4 P Q), finrank ℂ (range M.mulVecLin) ≤ 3) ∧
    finrank ℂ (L.map (lrMap4 P Q)) = finrank ℂ L := by
  have hInj : Function.Injective (lrMap4 P Q) := fun A B h => by
    simpa [lrMap4, Matrix.mul_assoc, ← Matrix.mul_assoc Pinv P, hPiP, hQQi] using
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
    by rintro _ ⟨B, hBL, rfl⟩
       exact (finrank_mono (show range (P * B * Q).mulVecLin ≤ (range B.mulVecLin).map P.mulVecLin
         by rintro _ ⟨v, rfl⟩; exact ⟨B *ᵥ (Q *ᵥ v), ⟨Q *ᵥ v, rfl⟩, by
           simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩)).trans
         ((Submodule.finrank_map_le _ _).trans (hRank B hBL)),
    (Submodule.equivMapOfInjective (lrMap4 P Q) hInj L).symm.finrank_eq⟩

private theorem comp_of_row03_col0 {n : ℕ} (hn : 5 ≤ n)
    {L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)}
    (h0 : ∀ M ∈ L, ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → M 0 j = 0)
    (h3 : ∀ M ∈ L, ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → M 3 j = 0) :
    CompRect4 L (n - 1) 2 := by
  let c0 : Fin n := ⟨0, by omega⟩
  let pr := LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c0
  let W : Submodule ℂ (Fin 4 → ℂ) :=
    Submodule.span ℂ
      (Set.range ![(Pi.single (1 : Fin 4) (1 : ℂ) : Fin 4 → ℂ), Pi.single 2 1])
  refine ⟨ker pr, W, by
    have hr := LinearMap.finrank_range_add_finrank_ker pr
    rw [LinearMap.range_eq_top.mpr fun c => ⟨Pi.single c0 c, by simp [pr]⟩,
      finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr; omega, by
    rw [finrank_span_eq_card (Fintype.linearIndependent_iff.mpr fun a ha i => by
      have h1 := congrFun ha 1; have h2 := congrFun ha 2
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, Pi.zero_apply] at h1 h2
      fin_cases i <;> [simpa using h1; simpa using h2]), Fintype.card_fin], fun M hM v hv => ?_⟩
  have hv0 : v c0 = 0 := mem_ker.mp hv
  rw [show M *ᵥ v = (M *ᵥ v) 1 • Pi.single 1 1 + (M *ᵥ v) 2 • Pi.single 2 1 from
    funext fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      Matrix.mulVec, dotProduct, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · exact Finset.sum_eq_zero fun j _ => by
        by_cases hj : j = c0; · rw [hj, hv0, mul_zero]
        · rw [h0 M hM j hj, zero_mul]
    · exact Finset.sum_eq_zero fun j _ => by
        by_cases hj : j = c0; · rw [hj, hv0, mul_zero]
        · rw [h3 M hM j hj, zero_mul]]
  exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
    (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))

private theorem comp_codim2_of_rows {n : ℕ} (hn : 5 ≤ n)
    {L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)} (rkeep : Fin 4)
    (cA cB : Fin n) (hAB : cA ≠ cB)
    (hZero : ∀ M ∈ L, ∀ i : Fin 4, i ≠ rkeep →
      ∀ j : Fin n, j ≠ cA → j ≠ cB → M i j = 0) :
    CompRect4 L (n - 2) 1 := by
  let f : (Fin n → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    ⟨⟨fun v => ![v cA, v cB], fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
      fun _ _ => funext fun i => by fin_cases i <;> simp⟩
  refine ⟨ker f, ℂ ∙ (Pi.single rkeep (1 : ℂ) : Fin 4 → ℂ), by
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr fun w => ⟨w 0 • Pi.single cA 1 + w 1 • Pi.single cB 1,
      funext fun i => by fin_cases i <;> simp [f, Pi.single_eq_of_ne hAB,
        Pi.single_eq_of_ne hAB.symm]⟩,
      finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hr; omega,
    finrank_span_singleton fun h =>
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h rkeep),
    fun M hM v hv => Submodule.mem_span_singleton.mpr ⟨(M *ᵥ v) rkeep, funext fun i => ?_⟩⟩
  have hv' := congrFun (mem_ker.mp hv); have hvA : v cA = 0 := hv' 0; have hvB : v cB = 0 := hv' 1
  by_cases hi : i = rkeep; · subst hi; simp
  simp only [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, Matrix.mulVec, dotProduct]; symm
  exact Finset.sum_eq_zero fun j _ => by
    by_cases h1 : j = cA; · rw [h1, hvA, mul_zero]
    by_cases h2 : j = cB; · rw [h2, hvB, mul_zero]
    rw [hZero M hM i hi j h1 h2, zero_mul]

private lemma lin_mul_lin_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : V →ₗ[ℂ] ℂ) (h : ∀ x, f x * g x = 0) : (∀ x, f x = 0) ∨ (∀ x, g x = 0) :=
  eq_zero_or_eq_zero_of_quad_mul_quad f g
    (fun X Y => ⟨f X, f Y, 0, fun t => by simp; ring⟩)
    (fun X Y => ⟨g X, g Y, 0, fun t => by simp; ring⟩) h

/-- The rows `1, 2` and columns `3, …, n - 1` block of a `4 × n` matrix. -/
private def u12Map (n : ℕ) : Matrix (Fin 4) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin (n - 3)) ℂ :=
  ⟨⟨fun M i j => M ⟨1 + i.val, by omega⟩ ⟨3 + j.val, by omega⟩, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩

/-- If the block `u12Map n` has rank at most one on a kernel-free `L` whose rows `0` and `3`
vanish beyond column `2`, then all these blocks have range in one common line. -/
private lemma exists_u12Map_range_le_span {n : ℕ} (hn : 5 ≤ n)
    {L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)}
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ L, M *ᵥ x = 0) → x = 0)
    (hU0 : ∀ M ∈ L, ∀ {b : Fin n}, 3 ≤ (b : ℕ) → M 0 b = 0)
    (hY : ∀ M ∈ L, ∀ {b : Fin n}, 3 ≤ (b : ℕ) → M 3 b = 0)
    (hRk2 : ∀ MU ∈ L, ∀ j₁ j₂ : Fin (n - 3),
      u12Map n MU 0 j₁ * u12Map n MU 1 j₂ - u12Map n MU 0 j₂ * u12Map n MU 1 j₁ = 0) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ M ∈ L, range (u12Map n M).mulVecLin ≤ ℂ ∙ w := by
  have hU12rk : ∀ N ∈ L.map (u12Map n), finrank ℂ (range N.mulVecLin) ≤ 1 := by
    rintro _ ⟨M, hM, rfl⟩
    refine finrank_range_le_one_of_two_minor fun i₁ i₂ j₁ j₂ => ?_
    fin_cases i₁ <;> fin_cases i₂ <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      [ring; exact hRk2 M hM j₁ j₂; linear_combination -(hRk2 M hM j₁ j₂); ring]
  rcases rank_le_one_dichotomy_rect (L.map (u12Map n)) hU12rk with ⟨w, hw0, hw⟩ | ⟨K, hK, hKer⟩
  · exact ⟨w, hw0, fun M hM => hw (u12Map n M) (mem_map_of_mem hM)⟩
  · exfalso
    obtain ⟨z, hzK, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := K)
      fun hbot => by rw [hbot, finrank_bot] at hK; omega
    let x : Fin n → ℂ :=
      fun j => if hj : 3 ≤ (j : ℕ) then z ⟨j.val - 3, by omega⟩ else 0
    have hx0 : x = 0 := hNoR x fun M hM => funext fun i => by
      let e : Fin 3 ⊕ Fin (n - 3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← e.sum_comp, Fintype.sum_sum_type, Finset.sum_eq_zero fun a _ => by
        simp [x, e, show ¬ 3 ≤ a.val by omega], zero_add]
      have hSum (r : Fin 2) : ∑ b : Fin (n - 3), M ⟨1 + r.val, by omega⟩ (e (.inr b)) *
          x (e (.inr b)) = (u12Map n M *ᵥ z) r :=
        Finset.sum_congr rfl fun b _ => by
          have hb : (e (.inr b) : ℕ) = 3 + b.val := by simp [e]
          simp only [x, hb, show 3 ≤ 3 + b.val by omega, ↓reduceDIte]
          have hfin : (⟨3 + b.val - 3, by omega⟩ : Fin (n - 3)) = b :=
            Fin.ext (by dsimp; omega)
          have heq : e (.inr b) = ⟨3 + b.val, by omega⟩ := Fin.ext hb
          rw [hfin, heq]; rfl
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact Finset.sum_eq_zero fun b _ => by rw [hU0 M hM (by simp [e]), zero_mul]
      · exact (hSum 0).trans (congrFun (hKer (u12Map n M) (mem_map_of_mem hM) z hzK) 0)
      · exact (hSum 1).trans (congrFun (hKer (u12Map n M) (mem_map_of_mem hM) z hzK) 1)
      · exact Finset.sum_eq_zero fun b _ => by rw [hY M hM (by simp [e]), zero_mul]
    exact hz0 (funext fun b => by simpa [x] using congrFun hx0 ⟨3 + b.val, by omega⟩)

/-! ## Section 2: The `dim v(L) = 1` branch and the four-branch classification -/

/-- The `dim v(L) = 1` branch of the `4 × n` (`n ≥ 5`) kernel-free rank-`≤ 3` classification:
if `diag(1, 1, 1, 0) ∈ L` and `M 3 1 = M 3 2 = 0` on `L`, then `L` is `(n - 2, 1)`-compressed
or `(n - 1, 2)`-compressed. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem rank_le_three_four_by_ge_five_dim_v_one {n : ℕ} (hn : 5 ≤ n)
    (L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ))
    (hE₃ : (Matrix.of fun (i : Fin 4) (j : Fin n) =>
      if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0) ∈ L)
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ L, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin 4 → ℂ, (∀ M ∈ L, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ L, finrank ℂ (range M.mulVecLin) ≤ 3)
    (hV12 : ∀ M ∈ L, M 3 ⟨1, by omega⟩ = 0 ∧ M 3 ⟨2, by omega⟩ = 0) :
    (∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin 4 → ℂ)),
      finrank ℂ V = n - 2 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ L, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin 4 → ℂ)),
      finrank ℂ V = n - 1 ∧ finrank ℂ W = 2 ∧
      ∀ M ∈ L, ∀ v ∈ V, M *ᵥ v ∈ W) := by
  let c0 : Fin n := ⟨0, by omega⟩; let c1 : Fin n := ⟨1, by omega⟩
  let c2 : Fin n := ⟨2, by omega⟩; let c3 : Fin n := ⟨3, by omega⟩
  have hY (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L) {b : Fin n} (hb : 3 ≤ (b : ℕ)) :
      M 3 b = 0 :=
    (diag3_block_identities_four_rect (by omega) hE₃ hRank hM hb).1
  obtain ⟨Mv, hMv, hMv0⟩ : ∃ M ∈ L, M 3 c0 ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hNoL (Pi.single 3 1) fun M hM => funext fun j => by
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply, Pi.zero_apply]
      rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ 3 ≤ (j : ℕ)) with
        hj | hj | hj | hj
      · exact (show j = c0 from Fin.ext hj) ▸ h M hM
      · exact (show j = c1 from Fin.ext hj) ▸ (hV12 M hM).1
      · exact (show j = c2 from Fin.ext hj) ▸ (hV12 M hM).2
      · exact hY M hM hj
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 3)
  let ev (r : Fin 4) (c : Fin n) : L →ₗ[ℂ] ℂ :=
    ⟨⟨fun Z => Z.val r c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hU0 (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L) {b : Fin n} (hb : 3 ≤ (b : ℕ)) :
      M 0 b = 0 :=
    (lin_mul_lin_eq_zero (ev 3 c0) (ev 0 b) fun Z => by
      have hvu := (diag3_block_identities_four_rect (by omega) hE₃ hRank Z.property hb).2.1
      rw [(hV12 Z.val Z.property).1, (hV12 Z.val Z.property).2] at hvu
      change Z.val 3 c0 * Z.val 0 b = 0; linear_combination hvu).resolve_left
      (fun h => hMv0 (h ⟨Mv, hMv⟩)) ⟨M, hM⟩
  let u12 := u12Map n
  by_cases hRk2 : ∃ MU ∈ L, ∃ j₁ j₂ : Fin (n - 3),
      u12 MU 0 j₁ * u12 MU 1 j₂ - u12 MU 0 j₂ * u12 MU 1 j₁ ≠ 0
  · obtain ⟨MU, hMU, j₁, j₂, hMinNe⟩ := hRk2
    let b₁ : Fin n := ⟨3 + j₁.val, by omega⟩; let b₂ : Fin n := ⟨3 + j₂.val, by omega⟩
    have hM0c (c : Fin n) (hc : c = c1 ∨ c = c2) (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L) :
        M 0 c = 0 := by
      have h3c (Z : L) : Z.val 3 c = 0 := hc.elim (fun e => e ▸ (hV12 Z.val Z.property).1)
        (fun e => e ▸ (hV12 Z.val Z.property).2)
      have h12 : ∀ Z : L, Z.val 3 c0 * Z.val 0 c = 0 :=
        (eq_zero_or_eq_zero_of_quad_mul_quad (fun Z : L => Z.val 3 c0 * Z.val 0 c)
          (fun Z : L => Z.val 1 b₁ * Z.val 2 b₂ - Z.val 1 b₂ * Z.val 2 b₁)
          (fun X Y => ⟨X.val 3 c0 * X.val 0 c, X.val 3 c0 * Y.val 0 c + Y.val 3 c0 * X.val 0 c,
            Y.val 3 c0 * Y.val 0 c, fun t => by simp; ring⟩)
          (fun X Y => ⟨X.val 1 b₁ * X.val 2 b₂ - X.val 1 b₂ * X.val 2 b₁,
            X.val 1 b₁ * Y.val 2 b₂ + Y.val 1 b₁ * X.val 2 b₂ -
              X.val 1 b₂ * Y.val 2 b₁ - Y.val 1 b₂ * X.val 2 b₁,
            Y.val 1 b₁ * Y.val 2 b₂ - Y.val 1 b₂ * Y.val 2 b₁,
            fun t => by simp; ring⟩) fun Z => by
            have hdet := submatrix_four_det_eq_zero_of_rank_le_three_rect (hRank Z.val Z.property)
              _root_.id ![c0, c, b₁, b₂]
            rw [det_fin_four_row3] at hdet
            simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
              h3c Z, hY Z.val Z.property (b := b₁) (by simp [b₁]),
              hY Z.val Z.property (b := b₂) (by simp [b₂]),
              hU0 Z.val Z.property (b := b₁) (by simp [b₁]),
              hU0 Z.val Z.property (b := b₂) (by simp [b₂])] at hdet
            linear_combination -hdet).resolve_right fun h0 => hMinNe (h0 ⟨MU, hMU⟩)
      exact (lin_mul_lin_eq_zero (ev 3 c0) (ev 0 c) h12).resolve_left
        (fun h => hMv0 (h ⟨Mv, hMv⟩)) ⟨M, hM⟩
    refine Or.inr (comp_of_row03_col0 hn (fun M hM j hj => ?_) (fun M hM j hj => ?_)) <;>
      (rcases (by have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h); omega :
        (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ 3 ≤ (j : ℕ)) with h1 | h2 | h3)
    · exact (show j = c1 from Fin.ext h1) ▸ hM0c c1 (Or.inl rfl) M hM
    · exact (show j = c2 from Fin.ext h2) ▸ hM0c c2 (Or.inr rfl) M hM
    · exact hU0 M hM h3
    · exact (show j = c1 from Fin.ext h1) ▸ (hV12 M hM).1
    · exact (show j = c2 from Fin.ext h2) ▸ (hV12 M hM).2
    · exact hY M hM h3
  · push Not at hRk2
    obtain ⟨w, hw0, hwImg⟩ := exists_u12Map_range_le_span hn hNoR hU0 hY hRk2
    obtain ⟨R, Rinv, hRRi, hRiR, hR01, hR02, hR00, hRiw⟩ := exists_unit_fin3_fix_zero_col1 hw0
    have hn3 : 3 ≤ n := by omega
    let P := blockDiag31One Rinv; let Pinv := blockDiag31One R
    let Q := blockDiag3Right hn3 R; let Qinv := blockDiag3Right hn3 Rinv
    have hPPi : P * Pinv = 1 := by rw [blockDiag31One_mul, hRiR, blockDiag31One_one]
    have hPiP : Pinv * P = 1 := by rw [blockDiag31One_mul, hRRi, blockDiag31One_one]
    have hQQi : Q * Qinv = 1 := by rw [blockDiag3Right_mul hn3, hRRi, blockDiag3Right_one]
    have hQiQ : Qinv * Q = 1 := by rw [blockDiag3Right_mul hn3, hRiR, blockDiag3Right_one]
    obtain ⟨hNoR₁, _, hRank₁, _⟩ := lr_conj_props hPPi hPiP hQQi hQiQ hNoR hNoL hRank
    suffices hL1 : CompRect4 (L.map (lrMap4 P Q)) (n - 2) 1 ∨
        CompRect4 (L.map (lrMap4 P Q)) (n - 1) 2 from
      hL1.imp (lr_conj_pullback hPPi hPiP hQiQ) (lr_conj_pullback hPPi hPiP hQiQ)
    let L₁ := L.map (lrMap4 P Q)
    have hE₃₁ : diag3Mat4 n ∈ L₁ := ⟨_, hE₃, blockDiag3_conj_diag3 hn3 hRiR⟩
    have hY₁ (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) {b : Fin n}
        (hb : 3 ≤ (b : ℕ)) : M 3 b = 0 :=
      (diag3_block_identities_four_rect (by omega) hE₃₁ hRank₁ hM hb).1
    have hV12₁ (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) :
        M 3 c1 = 0 ∧ M 3 c2 = 0 := by
      obtain ⟨B, hB, rfl⟩ := hM
      refine ⟨?_, ?_⟩
      · rw [show lrMap4 _ _ B 3 c1 = _ from blockDiag3_conj_row3_lt hn3 _ _ _ (by simp)]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hR01, (hV12 B hB).1, (hV12 B hB).2]
      · rw [show lrMap4 _ _ B 3 c2 = _ from blockDiag3_conj_row3_lt hn3 _ _ _ (by simp)]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hR02, (hV12 B hB).1, (hV12 B hB).2]
    have hU02₁ (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) {b : Fin n}
        (hb : 3 ≤ (b : ℕ)) : M 0 b = 0 ∧ M 2 b = 0 := by
      obtain ⟨B, hB, rfl⟩ := hM
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (hwImg B hB ⟨Pi.single ⟨b.val - 3, by omega⟩ 1, rfl⟩)
      have hvec : (fun r : Fin 3 => B r.castSucc b) = t • ![0, w 0, w 1] := funext fun r => by
        fin_cases r
        · simp [hU0 B hB hb]
        · have hb' : (⟨3 + (b.val - 3), by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
          have h0 := congrFun ht 0; rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h0
          change t * w 0 = B 1 ⟨3 + (b.val - 3), by omega⟩ at h0; rw [hb'] at h0; exact h0.symm
        · have hb' : (⟨3 + (b.val - 3), by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
          have h1 := congrFun ht 1; rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h1
          change t * w 1 = B 2 ⟨3 + (b.val - 3), by omega⟩ at h1; rw [hb'] at h1; exact h1.symm
      exact ⟨by rw [show lrMap4 _ _ B 0 b = _ from blockDiag3_conj_lt_ge hn3 _ _ _ (by simp) hb,
          hvec, Matrix.mulVec_smul, hRiw]; simp,
        by rw [show lrMap4 _ _ B 2 b = _ from blockDiag3_conj_lt_ge hn3 _ _ _ (by simp) hb,
          hvec, Matrix.mulVec_smul, hRiw]; simp⟩
    obtain ⟨Mv₁, hMv₁, hMv₁0⟩ : ∃ M ∈ L₁, M 3 c0 ≠ 0 :=
      ⟨lrMap4 P Q Mv, mem_map_of_mem hMv, by
        rw [show lrMap4 P Q Mv 3 c0 = _ from blockDiag3_conj_row3_lt hn3 _ _ _ (by simp [c0])]
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c0, hR00, (hV12 Mv hMv).1,
          (hV12 Mv hMv).2] using hMv0⟩
    obtain ⟨Mu₁, hMu₁, hMu₁0⟩ : ∃ M ∈ L₁, M 1 c3 ≠ 0 := by
      by_contra h; push Not at h
      have h0 := hNoR₁ (Pi.single c3 1) fun M hM => funext fun i => by
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · exact (hU02₁ M hM (b := c3) (le_refl 3)).1
        · exact h M hM
        · exact (hU02₁ M hM (b := c3) (le_refl 3)).2
        · exact hY₁ M hM (b := c3) (le_refl 3)
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 c3)
    let ev₁ (r : Fin 4) (c : Fin n) : L₁ →ₗ[ℂ] ℂ :=
      ⟨⟨fun Z => Z.val r c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hX01 (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) : M 0 c1 = 0 :=
      mul_three_lin_force_third (ev₁ 3 c0) (ev₁ 1 c3) (ev₁ 0 c1) (fun Z => by
        have hvxu := (diag3_block_identities_four_rect (by omega) hE₃₁ hRank₁ Z.property
          (b := c3) (le_refl 3)).2.2
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero,
          Fin.castSucc_one, Fin.reduceCastSucc] at hvxu
        rw [(hV12₁ Z.val Z.property).1, (hV12₁ Z.val Z.property).2,
          (hU02₁ Z.val Z.property (b := c3) (le_refl 3)).1,
          (hU02₁ Z.val Z.property (b := c3) (le_refl 3)).2] at hvxu
        change Z.val 3 c0 * Z.val 1 c3 * Z.val 0 c1 = 0; linear_combination hvxu)
        ⟨⟨Mv₁, hMv₁⟩, hMv₁0⟩ ⟨⟨Mu₁, hMu₁⟩, hMu₁0⟩ ⟨M, hM⟩
    have hProd : ∀ Z : L₁, Z.val 0 c2 * Z.val 2 c1 = 0 :=
      (eq_zero_or_eq_zero_of_quad_mul_quad (fun Z : L₁ => Z.val 3 c0 * Z.val 1 c3)
        (fun Z : L₁ => Z.val 0 c2 * Z.val 2 c1)
        (fun X Y => ⟨X.val 3 c0 * X.val 1 c3, X.val 3 c0 * Y.val 1 c3 + Y.val 3 c0 * X.val 1 c3,
          Y.val 3 c0 * Y.val 1 c3, fun t => by simp; ring⟩)
        (fun X Y => ⟨X.val 0 c2 * X.val 2 c1, X.val 0 c2 * Y.val 2 c1 + Y.val 0 c2 * X.val 2 c1,
          Y.val 0 c2 * Y.val 2 c1, fun t => by simp; ring⟩) fun Z => by
          have hdet := submatrix_four_det_eq_zero_of_rank_le_three_rect (hRank₁ Z.val Z.property)
            _root_.id ![c0, c1, c2, c3]
          rw [det_fin_four_row3] at hdet
          simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            (hV12₁ Z.val Z.property).1, (hV12₁ Z.val Z.property).2,
            hY₁ Z.val Z.property (b := c3) (le_refl 3),
            (hU02₁ Z.val Z.property (b := c3) (le_refl 3)).1,
            (hU02₁ Z.val Z.property (b := c3) (le_refl 3)).2,
            hX01 Z.val Z.property] at hdet
          linear_combination -hdet).resolve_left fun h0 =>
        (lin_mul_lin_eq_zero (ev₁ 3 c0) (ev₁ 1 c3) h0).elim
          (fun h => hMv₁0 (h ⟨Mv₁, hMv₁⟩)) (fun h => hMu₁0 (h ⟨Mu₁, hMu₁⟩))
    rcases lin_mul_lin_eq_zero (ev₁ 0 c2) (ev₁ 2 c1) hProd with h02 | h21
    · refine Or.inr (comp_of_row03_col0 hn (fun M hM j hj => ?_) (fun M hM j hj => ?_)) <;>
        (rcases (by have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h); omega :
          (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ 3 ≤ (j : ℕ)) with h1 | h2 | h3)
      · exact (show j = c1 from Fin.ext h1) ▸ hX01 M hM
      · exact (show j = c2 from Fin.ext h2) ▸ h02 ⟨M, hM⟩
      · exact (hU02₁ M hM h3).1
      · exact (show j = c1 from Fin.ext h1) ▸ (hV12₁ M hM).1
      · exact (show j = c2 from Fin.ext h2) ▸ (hV12₁ M hM).2
      · exact hY₁ M hM h3
    · refine Or.inl (comp_codim2_of_rows hn 1 c0 c2 (by simp [Fin.ext_iff, c0, c2])
        fun M hM i hi j hj0 hj2 => ?_)
      have hj' : (j : ℕ) = 1 ∨ 3 ≤ (j : ℕ) := by
        have : (j : ℕ) ≠ 0 := fun h => hj0 (Fin.ext h)
        have : (j : ℕ) ≠ 2 := fun h => hj2 (Fin.ext h); omega
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hj'.elim (fun h1 => (show j = c1 from Fin.ext h1) ▸ hX01 M hM)
          (fun h3 => (hU02₁ M hM h3).1)
      · exact absurd rfl hi
      · exact hj'.elim (fun h1 => (show j = c1 from Fin.ext h1) ▸ h21 ⟨M, hM⟩)
          (fun h3 => (hU02₁ M hM h3).2)
      · exact hj'.elim (fun h1 => (show j = c1 from Fin.ext h1) ▸ (hV12₁ M hM).1)
          (fun h3 => hY₁ M hM h3)

/-- **Classification of `4 × n` (`n ≥ 5`) kernel-free rank-`≤ 3` subspaces of dim `≥ 5`.**
Every kernel-free complex linear subspace `L ≤ M_{4 × n}(ℂ)` (`n ≥ 5`) with
`5 ≤ finrank ℂ L` whose elements all have rank at most `3` is `(n - 1, 1)`-compressed,
`(n - 2, 1)`-compressed, `(n - 1, 2)`-compressed, or satisfies `IsRowBorderedSkewThreeRect L`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem rank_le_three_four_by_ge_five_classification {n : ℕ} (hn : 5 ≤ n)
    (L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ))
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ L, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin 4 → ℂ, (∀ M ∈ L, Mᵀ *ᵥ y = 0) → y = 0)
    (hRank : ∀ M ∈ L, finrank ℂ (range M.mulVecLin) ≤ 3)
    (hDim : 5 ≤ finrank ℂ L) :
    (∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin 4 → ℂ)),
      finrank ℂ V = n - 1 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ L, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin 4 → ℂ)),
      finrank ℂ V = n - 2 ∧ finrank ℂ W = 1 ∧ ∀ M ∈ L, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ (V : Submodule ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin 4 → ℂ)),
      finrank ℂ V = n - 1 ∧ finrank ℂ W = 2 ∧ ∀ M ∈ L, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    IsRowBorderedSkewThreeRect L := by
  by_cases hLe2 : ∀ M ∈ L, finrank ℂ (range M.mulVecLin) ≤ 2
  · exact Or.inl (rank_le_two_compressed_pred_one_rect (by norm_num) (by omega) L hNoR hNoL hLe2)
  · push Not at hLe2; obtain ⟨A, hAL, hAgt2⟩ := hLe2
    obtain ⟨P, Q, ⟨⟨P, Pinv, hPPi, hPiP⟩, rfl⟩,
      ⟨⟨Q, Qinv, hQQi, hQiQ⟩, rfl⟩, hPAQ⟩ :=
      exists_units_mul_eq_diag_rect (show finrank ℂ (range A.mulVecLin) = 3 by
        have := hRank A hAL; omega)
    obtain ⟨hNoR', hNoL', hRank', hDimEq'⟩ :=
      lr_conj_props hPPi hPiP hQQi hQiQ hNoR hNoL hRank
    have hDim' : 5 ≤ finrank ℂ (L.map (lrMap4 P Q)) := hDimEq'.symm ▸ hDim
    have pbAll {L₀ : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)}
        {P₀ P₀i : Matrix (Fin 4) (Fin 4) ℂ} {Q₀ Q₀i : Matrix (Fin n) (Fin n) ℂ}
        (h1 : P₀ * P₀i = 1) (h2 : P₀i * P₀ = 1)
        (h3 : Q₀ * Q₀i = 1) (h4 : Q₀i * Q₀ = 1)
        (hOut : CompRect4 (L₀.map (lrMap4 P₀ Q₀)) (n - 1) 1 ∨
          CompRect4 (L₀.map (lrMap4 P₀ Q₀)) (n - 2) 1 ∨
          CompRect4 (L₀.map (lrMap4 P₀ Q₀)) (n - 1) 2 ∨
          IsRowBorderedSkewThreeRect (L₀.map (lrMap4 P₀ Q₀))) :
        CompRect4 L₀ (n - 1) 1 ∨ CompRect4 L₀ (n - 2) 1 ∨ CompRect4 L₀ (n - 1) 2 ∨
          IsRowBorderedSkewThreeRect L₀ := by
      rcases hOut with c | c | c | c
      · exact Or.inl (lr_conj_pullback h1 h2 h4 c)
      · exact Or.inr (Or.inl (lr_conj_pullback h1 h2 h4 c))
      · exact Or.inr (Or.inr (Or.inl (lr_conj_pullback h1 h2 h4 c)))
      · exact Or.inr (Or.inr (Or.inr (c.of_mul_left_right ⟨⟨P₀, P₀i, h1, h2⟩, rfl⟩
          ⟨⟨Q₀, Q₀i, h3, h4⟩, rfl⟩ fun _ => Submodule.mem_map)))
    refine pbAll hPPi hPiP hQQi hQiQ ?_
    let L' := L.map (lrMap4 P Q)
    have hE₃ : diag3Mat4 n ∈ L' := ⟨A, hAL, hPAQ⟩
    let vLM : L' →ₗ[ℂ] (Fin 3 → ℂ) :=
      ⟨⟨fun M j => M.val 3 ⟨j.val, by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hVle3 : finrank ℂ (range vLM) ≤ 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (range vLM)
    have hVpos : 1 ≤ finrank ℂ (range vLM) := by
      by_contra h0; push Not at h0
      have hbot : range vLM = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have h0' := hNoL' (Pi.single 3 1) fun M hM => funext fun j => by
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply,
          Pi.zero_apply]
        by_cases hj : (j : ℕ) < 3
        · have hv0 : vLM ⟨M, hM⟩ = 0 :=
            (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ ⟨⟨M, hM⟩, rfl⟩)
          have := congrFun hv0 ⟨j.val, hj⟩
          exact (show (⟨j.val, by omega⟩ : Fin n) = j from Fin.ext rfl) ▸ this
        · exact (diag3_block_identities_four_rect (by omega) hE₃ hRank' hM (by omega)).1
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0' 3)
    have hn3 : 3 ≤ n := by omega
    rcases (by omega : finrank ℂ (range vLM) = 1 ∨ finrank ℂ (range vLM) = 2 ∨
        finrank ℂ (range vLM) = 3) with hv1 | hv2 | hv3
    · obtain ⟨a, haV, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := range vLM)
        fun hbot => by rw [hbot, finrank_bot] at hv1; omega
      have hVeq : ℂ ∙ a = range vLM := Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haV))
        (by rw [finrank_span_singleton ha0, hv1])
      obtain ⟨T0, T0i, hT0, hT0i, hT0ia⟩ := exists_unit_fin3_map_zero ha0
      let T := T0iᵀ; let Tinv := T0ᵀ
      have hTTi : T * Tinv = 1 := by rw [← Matrix.transpose_mul, hT0, Matrix.transpose_one]
      have hTiT : Tinv * T = 1 := by rw [← Matrix.transpose_mul, hT0i, Matrix.transpose_one]
      have h1 : blockDiag31One Tinv * blockDiag31One T = 1 := by
        rw [blockDiag31One_mul, hTiT, blockDiag31One_one]
      have h2 : blockDiag31One T * blockDiag31One Tinv = 1 := by
        rw [blockDiag31One_mul, hTTi, blockDiag31One_one]
      have h3 : blockDiag3Right hn3 T * blockDiag3Right hn3 Tinv = 1 := by
        rw [blockDiag3Right_mul hn3, hTTi, blockDiag3Right_one]
      have h4 : blockDiag3Right hn3 Tinv * blockDiag3Right hn3 T = 1 := by
        rw [blockDiag3Right_mul hn3, hTiT, blockDiag3Right_one]
      obtain ⟨hNoR₁, hNoL₁, hRank₁, _⟩ :=
        lr_conj_props h1 h2 h3 h4 hNoR' hNoL' hRank'
      refine pbAll h1 h2 h3 h4 ?_
      let L₁ := L'.map (lrMap4 (blockDiag31One Tinv) (blockDiag3Right hn3 T))
      rcases rank_le_three_four_by_ge_five_dim_v_one hn L₁
          ⟨_, hE₃, blockDiag3_conj_diag3 hn3 hTiT⟩ hNoR₁ hNoL₁ hRank₁ (by
            rintro _ ⟨B, hB, rfl⟩
            have hMem : vLM ⟨B, hB⟩ ∈ ℂ ∙ a := by rw [hVeq]; exact ⟨⟨B, hB⟩, rfl⟩
            obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hMem
            have hr1 := blockDiag3_conj_row3_lt hn3 Tinv T B (j := ⟨1, by omega⟩) (by norm_num)
            have hr2 := blockDiag3_conj_row3_lt hn3 Tinv T B (j := ⟨2, by omega⟩) (by norm_num)
            have hTt : Tᵀ = T0i := Matrix.transpose_transpose T0i
            have hvt : (fun c : Fin 3 => B 3 ⟨c.val, by omega⟩) = t • a := ht.symm
            change (blockDiag31One Tinv * B * blockDiag3Right hn3 T) 3 ⟨1, by omega⟩ = 0 ∧
              (blockDiag31One Tinv * B * blockDiag3Right hn3 T) 3 ⟨2, by omega⟩ = 0
            rw [hr1, hr2, hTt, hvt, Matrix.mulVec_smul, hT0ia]; simp) with c2 | c3
      · exact Or.inr (Or.inl c2)
      · exact Or.inr (Or.inr (Or.inl c3))
    · let ann : Submodule ℂ (Fin 3 → ℂ) :=
        ⟨⟨⟨{x | ∀ y ∈ range vLM, y ⬝ᵥ x = 0},
          fun ha hb y hy => by rw [dotProduct_add, ha y hy, hb y hy, add_zero]⟩,
          fun _ _ => dotProduct_zero _⟩,
          fun _ _ hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero]⟩
      have hann : finrank ℂ ann = 1 := by
        have h := finrank_dotProduct_annihilator_add (range vLM)
        change finrank ℂ ann + finrank ℂ (range vLM) = 3 at h; rw [hv2] at h; omega
      obtain ⟨a, haAnn, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ann)
        fun hbot => by rw [hbot, finrank_bot] at hann; omega
      obtain ⟨T, Tinv, hTTi, hTiT, hTia⟩ := exists_unit_fin3_map_zero ha0
      have hTe0 : T *ᵥ Pi.single 0 1 = a := by
        rw [← hTia, Matrix.mulVec_mulVec, hTTi, Matrix.one_mulVec]
      have h1 : blockDiag31One Tinv * blockDiag31One T = 1 := by
        rw [blockDiag31One_mul, hTiT, blockDiag31One_one]
      have h2 : blockDiag31One T * blockDiag31One Tinv = 1 := by
        rw [blockDiag31One_mul, hTTi, blockDiag31One_one]
      have h3 : blockDiag3Right hn3 T * blockDiag3Right hn3 Tinv = 1 := by
        rw [blockDiag3Right_mul hn3, hTTi, blockDiag3Right_one]
      have h4 : blockDiag3Right hn3 Tinv * blockDiag3Right hn3 T = 1 := by
        rw [blockDiag3Right_mul hn3, hTiT, blockDiag3Right_one]
      obtain ⟨hNoR₁, _, hRank₁, _⟩ := lr_conj_props h1 h2 h3 h4 hNoR' hNoL' hRank'
      refine pbAll h1 h2 h3 h4 ?_
      let L₁ := L'.map (lrMap4 (blockDiag31One Tinv) (blockDiag3Right hn3 T))
      have hDot0 (y : Fin 3 → ℂ) (hy : y ∈ range vLM) : (Tᵀ *ᵥ y) 0 = 0 := by
        have h : (Tᵀ *ᵥ y) 0 = y ⬝ᵥ (T *ᵥ Pi.single 0 1) := by
          rw [Matrix.mulVec_single_one]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply, mul_comm]
        rw [h, hTe0]; exact haAnn y hy
      have hV0₁ (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) :
          M 3 ⟨0, by omega⟩ = 0 := by
        obtain ⟨B, hB, rfl⟩ := hM
        rw [show lrMap4 _ _ B 3 ⟨0, by omega⟩ = _ from
          blockDiag3_conj_row3_lt hn3 Tinv T B (by norm_num)]
        exact hDot0 (vLM ⟨B, hB⟩) ⟨⟨B, hB⟩, rfl⟩
      let v12 : L₁ →ₗ[ℂ] (Fin 2 → ℂ) :=
        ⟨⟨fun M => ![M.val 3 ⟨1, by omega⟩, M.val 3 ⟨2, by omega⟩],
          fun _ _ => funext fun i => by fin_cases i <;> simp⟩,
         fun _ _ => funext fun i => by fin_cases i <;> simp⟩
      have hv12Top : range v12 = ⊤ := Submodule.eq_top_of_finrank_eq <| by
        have hle : finrank ℂ (range v12) ≤ 2 := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (range v12)
        let f : range vLM →ₗ[ℂ] range v12 :=
          ⟨⟨fun y => ⟨![(Tᵀ *ᵥ y.val) 1, (Tᵀ *ᵥ y.val) 2], by
              obtain ⟨⟨B, hB⟩, hBy⟩ := y.property
              refine ⟨⟨lrMap4 (blockDiag31One Tinv) (blockDiag3Right hn3 T) B,
                mem_map_of_mem hB⟩, funext fun i => ?_⟩
              have hr1 :=
                blockDiag3_conj_row3_lt hn3 Tinv T B (j := ⟨1, by omega⟩) (by norm_num)
              have hr2 :=
                blockDiag3_conj_row3_lt hn3 Tinv T B (j := ⟨2, by omega⟩) (by norm_num)
              fin_cases i <;> simpa [v12, lrMap4, ← hBy, vLM] using ‹_›⟩,
            fun _ _ => Subtype.ext (funext fun i => by fin_cases i <;> simp [Matrix.mulVec_add])⟩,
           fun _ _ => Subtype.ext (funext fun i => by fin_cases i <;> simp [Matrix.mulVec_smul])⟩
        have hfInj : Function.Injective f := fun y₁ y₂ heq => Subtype.ext <| by
          have h12 := congrArg Subtype.val heq
          have hTmul : Tᵀ *ᵥ y₁.val = Tᵀ *ᵥ y₂.val := funext fun i => by
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
            · rw [hDot0 y₁.val y₁.property, hDot0 y₂.val y₂.property]
            · exact congrFun h12 0
            · exact congrFun h12 1
          have hTT : Tinvᵀ * Tᵀ = 1 := by
            rw [← Matrix.transpose_mul, hTTi, Matrix.transpose_one]
          simpa [Matrix.mulVec_mulVec, hTT] using congrArg (Tinvᵀ *ᵥ ·) hTmul
        have hge := LinearMap.finrank_le_finrank_of_injective hfInj
        rw [hv2] at hge; rw [Module.finrank_fin_fun]; omega
      obtain ⟨M1, hM1⟩ := (eq_top_iff.mp hv12Top : ⊤ ≤ range v12)
        (Submodule.mem_top : (![1, 0] : Fin 2 → ℂ) ∈ ⊤)
      obtain ⟨M2, hM2⟩ := (eq_top_iff.mp hv12Top : ⊤ ≤ range v12)
        (Submodule.mem_top : (![0, 1] : Fin 2 → ℂ) ∈ ⊤)
      rcases rank_le_three_four_by_ge_five_dim_v_two hn L₁
          ⟨_, hE₃, blockDiag3_conj_diag3 hn3 hTiT⟩ hNoR₁ hRank₁ hV0₁ M1.property M2.property
          ⟨congrFun hM1 0, congrFun hM1 1⟩ ⟨congrFun hM2 0, congrFun hM2 1⟩ with c2 | c4
      · exact Or.inr (Or.inl c2)
      · exact Or.inr (Or.inr (Or.inr c4))
    · exact (rank_le_three_four_by_ge_five_dim_v_three_false hn L' hE₃ hNoR' hRank' hDim'
        (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun, hv3]))).elim

end Matrix
