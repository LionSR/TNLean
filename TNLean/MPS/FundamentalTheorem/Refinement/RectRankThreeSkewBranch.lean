/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankThreeCompression
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Skew-Symmetric Intertwining Rigidity and the `dim v(L) = 3` Branch

This module establishes the `3 × 3` skew-symmetric intertwining rigidity lemma and eliminates the
`dim v(L) = 3` branch of the `4 × n` (`n ≥ 5`) kernel-free rank-`≤ 3` classification when
`5 ≤ finrank ℂ L`.

## Main results

- `Matrix.diag3_block_identities_four_rect`: polynomial identities for a `4 × n` (`n ≥ 4`)
  rank-`≤ 3` subspace containing `diag(1, 1, 1, 0)`.
- `Matrix.skew_intertwine_pair_eq_smul_one`: any `X ∈ M_3(ℂ)` intertwining two linearly
  independent `3 × 3` skew-symmetric matrices (`X * K = K * Xᵀ`) is a scalar multiple of `1`.
- `Matrix.rank_le_three_four_by_ge_five_dim_v_three_false`: no kernel-free rank-`≤ 3` subspace
  `L ≤ M_{4 × n}(ℂ)` (`n ≥ 5`) containing `diag(1, 1, 1, 0)` with surjective border row
  `v : L → ℂ³` can have dimension at least `5`.

## Source reference

- `arXiv:1708.00029`, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module Submodule LinearMap

namespace Matrix

/-- Polynomial identities for a `4 × n` (`n ≥ 4`) rank-`≤ 3` subspace containing
`diag(1, 1, 1, 0)`: for every `B ∈ L` and column `b ≥ 3`, the `(3, b)` entry vanishes, the
border dot product `v(B) · u_b(B)` vanishes, and the cubic `v(B) X(B) u_b(B)` vanishes.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem diag3_block_identities_four_rect {n : ℕ} (hn : 4 ≤ n)
    {L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)}
    (hE₃ : (Matrix.of fun (i : Fin 4) (j : Fin n) =>
      if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0) ∈ L)
    (hRank : ∀ M ∈ L, finrank ℂ (range M.mulVecLin) ≤ 3)
    {B : Matrix (Fin 4) (Fin n) ℂ} (hB : B ∈ L) {b : Fin n} (hb : 3 ≤ (b : ℕ)) :
    B 3 b = 0 ∧
    B 3 ⟨0, by omega⟩ * B 0 b + B 3 ⟨1, by omega⟩ * B 1 b +
      B 3 ⟨2, by omega⟩ * B 2 b = 0 ∧
    ∑ j : Fin 3, (∑ k : Fin 3, B 3 ⟨k.val, by omega⟩ * B k.castSucc ⟨j.val, by omega⟩) *
      B j.castSucc b = 0 := by
  let cFn : Fin 4 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, b]
  let B4 : Matrix (Fin 4) (Fin 4) ℂ := B.submatrix _root_.id cFn
  have hDet (t : ℂ) : (t • Matrix.diagonal ![1, 1, 1, 0] + B4).det = 0 := by
    have hdiag : Matrix.diagonal (![1, 1, 1, 0] : Fin 4 → ℂ) =
        (Matrix.of fun (i : Fin 4) (j : Fin n) =>
          if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0).submatrix _root_.id cFn :=
      Matrix.ext fun
        | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => rfl
        | 0, 3 | 1, 3 | 2, 3 =>
          (ite_eq_right fun h => absurd (hb.trans_eq h.1.symm) (Nat.not_le.2 h.2)).symm
        | 3, 0 | 3, 1 | 3, 2 => rfl
        | 3, 3 =>
          (ite_eq_right fun h : (3 : ℕ) = _ ∧ (3 : ℕ) < 3 => absurd h.2 (lt_irrefl 3)).symm
    rw [show t • Matrix.diagonal (![1, 1, 1, 0] : Fin 4 → ℂ) + B4 =
        (t • (Matrix.of fun (i : Fin 4) (j : Fin n) =>
          if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0) +
            B).submatrix _root_.id cFn by rw [hdiag]; rfl]
    exact submatrix_four_det_eq_zero_of_rank_le_three_rect
      (hRank _ (L.add_mem (L.smul_mem t hE₃) hB)) _root_.id cFn
  obtain ⟨hY, hVU, hVXU, _⟩ := det_add_diag1110_identities B4 hDet
  refine ⟨by simpa [B4, cFn] using hY,
    by simpa [B4, cFn, dotProduct, Fin.sum_univ_three] using hVU, ?_⟩
  simp only [B4, cFn, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.submatrix_apply, id_eq, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two] at hVXU ⊢
  linear_combination hVXU

/-- Two vectors of `ℂ³` with vanishing cross product have vanishing `2 × 2` minors. -/
private lemma mul_eq_mul_of_cross3_eq_zero {p q : Fin 3 → ℂ} (h : cross3 p q = 0) (k i : Fin 3) :
    q k * p i = q i * p k := by
  have u0 : p 1 * q 2 - p 2 * q 1 = 0 := congrFun h 0
  have u1 : p 2 * q 0 - p 0 * q 2 = 0 := congrFun h 1
  have u2 : p 0 * q 1 - p 1 * q 0 = 0 := congrFun h 2
  match k, i with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 => linear_combination -u2
  | 1, 0 => linear_combination u2
  | 1, 2 => linear_combination -u0
  | 2, 1 => linear_combination u0
  | 2, 0 => linear_combination -u1
  | 0, 2 => linear_combination u1

/-- A vector orthogonal to `p` and to `q` is proportional to their cross product. -/
private lemma mul_cross3_of_orthogonal {p q y : Fin 3 → ℂ}
    (h1 : y 0 * p 0 + y 1 * p 1 + y 2 * p 2 = 0) (h2 : y 0 * q 0 + y 1 * q 1 + y 2 * q 2 = 0)
    (k i : Fin 3) : y i * cross3 p q k = cross3 p q i * y k := by
  match k, i with
  | 0, 0 | 1, 1 | 2, 2 => exact mul_comm _ _
  | 0, 1 =>
    change y 1 * (p 1 * q 2 - p 2 * q 1) = (p 2 * q 0 - p 0 * q 2) * y 0
    linear_combination q 2 * h1 - p 2 * h2
  | 1, 0 =>
    change y 0 * (p 2 * q 0 - p 0 * q 2) = (p 1 * q 2 - p 2 * q 1) * y 1
    linear_combination p 2 * h2 - q 2 * h1
  | 0, 2 =>
    change y 2 * (p 1 * q 2 - p 2 * q 1) = (p 0 * q 1 - p 1 * q 0) * y 0
    linear_combination p 1 * h2 - q 1 * h1
  | 2, 0 =>
    change y 0 * (p 0 * q 1 - p 1 * q 0) = (p 1 * q 2 - p 2 * q 1) * y 2
    linear_combination q 1 * h1 - p 1 * h2
  | 1, 2 =>
    change y 2 * (p 2 * q 0 - p 0 * q 2) = (p 0 * q 1 - p 1 * q 0) * y 1
    linear_combination q 0 * h1 - p 0 * h2
  | 2, 1 =>
    change y 1 * (p 0 * q 1 - p 1 * q 0) = (p 2 * q 0 - p 0 * q 2) * y 2
    linear_combination p 0 * h2 - q 0 * h1

/-- If `X ∈ M_3(ℂ)` satisfies `X * Kᵢ = Kᵢ * Xᵀ` for two linearly independent `3 × 3`
skew-symmetric matrices `K₁, K₂`, then `X` is a scalar multiple of the identity matrix.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem skew_intertwine_pair_eq_smul_one {K₁ K₂ X : Matrix (Fin 3) (Fin 3) ℂ}
    (hK₁ : K₁ᵀ = -K₁) (hK₂ : K₂ᵀ = -K₂)
    (hInd : ∀ α β : ℂ, α • K₁ + β • K₂ = 0 → α = 0 ∧ β = 0)
    (hX₁ : X * K₁ = K₁ * Xᵀ) (hX₂ : X * K₂ = K₂ * Xᵀ) :
    ∃ lam : ℂ, X = lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  let ax (K : Matrix (Fin 3) (Fin 3) ℂ) : Fin 3 → ℂ := ![K 2 1, K 0 2, K 1 0]
  have hEnt (K : Matrix (Fin 3) (Fin 3) ℂ) (hK : Kᵀ = -K) :
      K 0 0 = 0 ∧ K 1 1 = 0 ∧ K 2 2 = 0 ∧
      K 0 1 = -K 1 0 ∧ K 1 2 = -K 2 1 ∧ K 2 0 = -K 0 2 := by
    have e (i j : Fin 3) : K j i = -K i j := congrFun (congrFun hK i) j
    exact ⟨by linear_combination (1 / 2 : ℂ) * e 0 0,
      by linear_combination (1 / 2 : ℂ) * e 1 1,
      by linear_combination (1 / 2 : ℂ) * e 2 2, e 1 0, e 2 1, e 0 2⟩
  have hKax (K : Matrix (Fin 3) (Fin 3) ℂ) (hK : Kᵀ = -K) : K *ᵥ ax K = 0 := by
    obtain ⟨d0, d1, d2, o01, o12, o20⟩ := hEnt K hK
    ext i; fin_cases i <;>
      simp [ax, Matrix.mulVec, dotProduct, Fin.sum_univ_three, d0, d1, d2, o01, o12, o20] <;> ring
  have hKerAx (K : Matrix (Fin 3) (Fin 3) ℂ) (hK : Kᵀ = -K) (hne : ax K ≠ 0)
      {v : Fin 3 → ℂ} (hv : K *ᵥ v = 0) : ∃ t : ℂ, v = t • ax K := by
    obtain ⟨d0, d1, d2, o01, o12, o20⟩ := hEnt K hK
    have e0 := congrFun hv 0; have e1 := congrFun hv 1; have e2 := congrFun hv 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, d0, d1, d2, o01, o12,
      o20] at e0 e1 e2
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, ax K k ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have hcr : cross3 (ax K) v = 0 := funext fun
      | 0 => by change K 0 2 * v 2 - K 1 0 * v 1 = 0; linear_combination e0
      | 1 => by change K 1 0 * v 0 - K 2 1 * v 2 = 0; linear_combination e1
      | 2 => by change K 2 1 * v 1 - K 0 2 * v 0 = 0; linear_combination e2
    refine ⟨v k / ax K k, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
    exact (mul_eq_mul_of_cross3_eq_zero hcr k i).symm
  have hAxInd (α β : ℂ) (h : α • ax K₁ + β • ax K₂ = 0) : α = 0 ∧ β = 0 :=
    hInd α β <| by
    obtain ⟨d10, d11, d12, o101, o112, o120⟩ := hEnt K₁ hK₁
    obtain ⟨d20, d21, d22, o201, o212, o220⟩ := hEnt K₂ hK₂
    have c0 : α * K₁ 2 1 + β * K₂ 2 1 = 0 := congrFun h 0
    have c1 : α * K₁ 0 2 + β * K₂ 0 2 = 0 := congrFun h 1
    have c2 : α * K₁ 1 0 + β * K₂ 1 0 = 0 := congrFun h 2
    exact Matrix.ext fun
      | 0, 0 => by change α * K₁ 0 0 + β * K₂ 0 0 = 0; rw [d10, d20]; ring
      | 1, 1 => by change α * K₁ 1 1 + β * K₂ 1 1 = 0; rw [d11, d21]; ring
      | 2, 2 => by change α * K₁ 2 2 + β * K₂ 2 2 = 0; rw [d12, d22]; ring
      | 2, 1 => c0
      | 0, 2 => c1
      | 1, 0 => c2
      | 1, 2 => by change α * K₁ 1 2 + β * K₂ 1 2 = 0; rw [o112, o212]; linear_combination -c0
      | 2, 0 => by change α * K₁ 2 0 + β * K₂ 2 0 = 0; rw [o120, o220]; linear_combination -c1
      | 0, 1 => by change α * K₁ 0 1 + β * K₂ 0 1 = 0; rw [o101, o201]; linear_combination -c2
  have hEig (K : Matrix (Fin 3) (Fin 3) ℂ) (hK : Kᵀ = -K) (hne : ax K ≠ 0)
      (hXK : X * K = K * Xᵀ) : ∃ t : ℂ, Xᵀ *ᵥ ax K = t • ax K :=
    hKerAx K hK hne <| by rw [Matrix.mulVec_mulVec, ← hXK, ← Matrix.mulVec_mulVec, hKax K hK,
      Matrix.mulVec_zero]
  have h1ne : ax K₁ ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
    (hAxInd 1 0 (by simp [h])).1
  have h2ne : ax K₂ ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
    (hAxInd 0 1 (by simp [h])).2
  have hax12 : ax (K₁ + K₂) = ax K₁ + ax K₂ := funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  have h12ne : ax (K₁ + K₂) ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
    (hAxInd 1 1 (by rw [one_smul, one_smul, ← hax12, h])).1
  obtain ⟨t1, ht1⟩ := hEig K₁ hK₁ h1ne hX₁
  obtain ⟨t2, ht2⟩ := hEig K₂ hK₂ h2ne hX₂
  obtain ⟨lam, hlam⟩ := hEig (K₁ + K₂)
    (by rw [Matrix.transpose_add, hK₁, hK₂, neg_add]) h12ne
    (by rw [Matrix.mul_add, Matrix.add_mul, hX₁, hX₂])
  rw [hax12, Matrix.mulVec_add, ht1, ht2, smul_add] at hlam
  have ht12 := hAxInd (t1 - lam) (t2 - lam) <| by
    ext i; have hi := congrFun hlam i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hi ⊢; linear_combination hi
  let Y : Matrix (Fin 3) (Fin 3) ℂ := X - lam • 1
  have hY1 : Yᵀ *ᵥ ax K₁ = 0 := by
    simp [Y, Matrix.sub_mulVec, Matrix.smul_mulVec, ht1, sub_eq_zero.mp ht12.1]
  have hY2 : Yᵀ *ᵥ ax K₂ = 0 := by
    simp [Y, Matrix.sub_mulVec, Matrix.smul_mulVec, ht2, sub_eq_zero.mp ht12.2]
  have hYK (K : Matrix (Fin 3) (Fin 3) ℂ) (hK : Kᵀ = -K) (hXK : X * K = K * Xᵀ) :
      (Y * K)ᵀ = -(Y * K) := by
    have h1 : Y * K = K * Yᵀ := by simp [Y, Matrix.sub_mul, Matrix.mul_sub, hXK]
    rw [Matrix.transpose_mul, hK, Matrix.neg_mul, ← h1]
  let u : Fin 3 → ℂ := cross3 (ax K₁) (ax K₂)
  have huNe : u ≠ 0 := fun hu0 => by
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, ax K₁ k ≠ 0 := by
      by_contra h; push Not at h; exact h1ne (funext h)
    exact hk (neg_eq_zero.mp (hAxInd (ax K₂ k) (-ax K₁ k) (funext fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination mul_eq_mul_of_cross3_eq_zero hu0 k i)).2)
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, u k ≠ 0 := by
    by_contra h; push Not at h; exact huNe (funext h)
  let w : Fin 3 → ℂ := fun j => Y k j / u k
  have hYuw (i j : Fin 3) : Y i j = u i * w j := by
    dsimp only [w]; rw [mul_div_assoc', eq_div_iff hk]
    have e1 := congrFun hY1 j; have e2 := congrFun hY2 j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
      Pi.zero_apply] at e1 e2
    exact mul_cross3_of_orthogonal (y := fun r => Y r j) e1 e2 k i
  have hKw (K : Matrix (Fin 3) (Fin 3) ℂ) (hK : Kᵀ = -K) (hXK : X * K = K * Xᵀ) :
      K *ᵥ w = 0 := by
    have hsk := hYK K hK hXK
    have hEntYK (i j : Fin 3) : (Y * K) i j = -u i * (K *ᵥ w) j := by
      have he : ∀ r, K r j = -K j r := fun r => congrFun (congrFun hK j) r
      simp only [Matrix.mul_apply, hYuw, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [he 0, he 1, he 2]; ring
    have hkk : (K *ᵥ w) k = 0 := by
      have h := congrFun (congrFun hsk k) k
      simp only [Matrix.transpose_apply, Matrix.neg_apply, hEntYK] at h
      exact (mul_eq_zero.mp
        (by linear_combination -(1 / 2 : ℂ) * h : u k * (K *ᵥ w) k = 0)).resolve_left hk
    ext j; have h := congrFun (congrFun hsk j) k
    simp only [Matrix.transpose_apply, Matrix.neg_apply, hEntYK, hkk, mul_zero, neg_zero] at h
    exact (mul_eq_zero.mp (by linear_combination -h : u k * (K *ᵥ w) j = 0)).resolve_left hk
  obtain ⟨α, hα⟩ := hKerAx K₁ hK₁ h1ne (hKw K₁ hK₁ hX₁)
  obtain ⟨β, hβ⟩ := hKerAx K₂ hK₂ h2ne (hKw K₂ hK₂ hX₂)
  have hw0 : w = 0 := by
    have hα0 := (hAxInd α (-β) (by rw [neg_smul, ← hα, ← hβ, add_neg_cancel])).1
    rw [hα, hα0, zero_smul]
  refine ⟨lam, sub_eq_zero.mp (Matrix.ext fun i j => ?_)⟩
  change Y i j = 0; rw [hYuw, hw0, Pi.zero_apply, mul_zero]

private lemma exists_skew_col_of_surj_v {n : ℕ} (hn : 4 ≤ n)
    {L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)}
    (hE₃ : (Matrix.of fun (i : Fin 4) (j : Fin n) =>
      if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0) ∈ L)
    (hRank : ∀ M ∈ L, finrank ℂ (range M.mulVecLin) ≤ 3)
    (hSurj : ∀ w : Fin 3 → ℂ, ∃ M : L, (fun j : Fin 3 => M.val 3 ⟨j.val, by omega⟩) = w)
    {b : Fin n} (hb : 3 ≤ (b : ℕ)) :
    ∃ Kb : Matrix (Fin 3) (Fin 3) ℂ,
      Kbᵀ = -Kb ∧ ∀ M : L, (fun i : Fin 3 => M.val i.castSucc b) =
        Kb *ᵥ (fun j : Fin 3 => M.val 3 ⟨j.val, by omega⟩) := by
  choose B hBv using fun k : Fin 3 => hSurj (Pi.single k 1)
  let Kb : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (B j).val i.castSucc b
  have hvu (M : L) : ∑ k : Fin 3, M.val 3 ⟨k.val, by omega⟩ * M.val k.castSucc b = 0 := by
    rw [Fin.sum_univ_three]; exact (diag3_block_identities_four_rect hn hE₃ hRank M.property hb).2.1
  have hpol (X Y : L) :
      ∑ k : Fin 3, (X.val 3 ⟨k.val, by omega⟩ * Y.val k.castSucc b +
        Y.val 3 ⟨k.val, by omega⟩ * X.val k.castSucc b) = 0 := by
    have h := hvu (X + Y); have hx := hvu X; have hy := hvu Y
    simp only [Submodule.coe_add, Matrix.add_apply, Fin.sum_univ_three] at h hx hy ⊢
    linear_combination h - hx - hy
  have hBvE (k j : Fin 3) : (B k).val 3 ⟨j.val, by omega⟩ = if j = k then 1 else 0 := by
    have h := congrFun (hBv k) j; rw [Pi.single_apply] at h; exact h
  have hsk : Kbᵀ = -Kb := Matrix.ext fun i j => by
    have h := hpol (B i) (B j)
    simp only [hBvE, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    simp only [Kb, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    linear_combination h
  refine ⟨Kb, hsk, fun M => funext fun i => ?_⟩
  have h := hpol M (B i)
  have hneg (j : Fin 3) : (B i).val j.castSucc b = -(B j).val i.castSucc b := by
    simpa [Kb, Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hsk i) j
  simp only [hBvE, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hneg, mul_neg, Finset.sum_neg_distrib] at h
  change M.val i.castSucc b = ∑ j : Fin 3, (B j).val i.castSucc b * M.val 3 ⟨j.val, by omega⟩
  rw [show ∑ j : Fin 3, (B j).val i.castSucc b * M.val 3 ⟨j.val, by omega⟩ =
      ∑ j : Fin 3, M.val 3 ⟨j.val, by omega⟩ * (B j).val i.castSucc b from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  linear_combination h

private lemma skew_intertwine_of_ker_v {n : ℕ} (hn : 4 ≤ n)
    {L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)}
    (hE₃ : (Matrix.of fun (i : Fin 4) (j : Fin n) =>
      if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0) ∈ L)
    (hRank : ∀ M ∈ L, finrank ℂ (range M.mulVecLin) ≤ 3)
    (hSurj : ∀ w : Fin 3 → ℂ, ∃ M : L, (fun j : Fin 3 => M.val 3 ⟨j.val, by omega⟩) = w)
    {b : Fin n} (hb : 3 ≤ (b : ℕ)) {Kb : Matrix (Fin 3) (Fin 3) ℂ}
    (hKSkew : Kbᵀ = -Kb)
    (hKU : ∀ M : L, (fun i : Fin 3 => M.val i.castSucc b) =
      Kb *ᵥ (fun j : Fin 3 => M.val 3 ⟨j.val, by omega⟩))
    {Z : L} (hZv : (fun j : Fin 3 => Z.val 3 ⟨j.val, by omega⟩) = 0) :
    (Matrix.of fun i j : Fin 3 => Z.val i.castSucc ⟨j.val, by omega⟩) * Kb =
      Kb * (Matrix.of fun i j : Fin 3 => Z.val i.castSucc ⟨j.val, by omega⟩)ᵀ := by
  let XZ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => Z.val i.castSucc ⟨j.val, by omega⟩
  have hQuad (w : Fin 3 → ℂ) : w ⬝ᵥ ((XZ * Kb) *ᵥ w) = 0 := by
    obtain ⟨M, hMw⟩ := hSurj w
    have h1 := (diag3_block_identities_four_rect hn hE₃ hRank (M + Z).property hb).2.2
    have h0 := (diag3_block_identities_four_rect hn hE₃ hRank M.property hb).2.2
    have hvZ (k : Fin 3) : Z.val 3 ⟨k.val, by omega⟩ = 0 := congrFun hZv k
    have huZ (j : Fin 3) : Z.val j.castSucc b = 0 := by
      have := congrFun (hKU Z) j; rwa [hZv, Matrix.mulVec_zero] at this
    have huM (j : Fin 3) : M.val j.castSucc b = (Kb *ᵥ w) j := by
      rw [← hMw]; exact congrFun (hKU M) j
    have hvM (k : Fin 3) : M.val 3 ⟨k.val, by omega⟩ = w k := congrFun hMw k
    simp only [Submodule.coe_add, Matrix.add_apply, hvZ, add_zero, huZ, hvM, huM] at h1 h0
    have htr : w ⬝ᵥ ((XZ * Kb) *ᵥ w) =
        ∑ j : Fin 3, (∑ k : Fin 3, w k * Z.val k.castSucc ⟨j.val, by omega⟩) *
          (Kb *ᵥ w) j := by
      rw [← Matrix.mulVec_mulVec]; set kw : Fin 3 → ℂ := Kb *ᵥ w
      simp only [dotProduct, Matrix.mulVec, XZ, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
        ← mul_assoc]
      exact Finset.sum_comm
    rw [htr]
    have hsplit : ∑ j : Fin 3, (∑ k : Fin 3, w k * (M.val k.castSucc ⟨j.val, by omega⟩ +
        Z.val k.castSucc ⟨j.val, by omega⟩)) * (Kb *ᵥ w) j =
        (∑ j : Fin 3, (∑ k : Fin 3, w k * M.val k.castSucc ⟨j.val, by omega⟩) * (Kb *ᵥ w) j) +
        (∑ j : Fin 3, (∑ k : Fin 3, w k * Z.val k.castSucc ⟨j.val, by omega⟩) *
          (Kb *ᵥ w) j) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, ← Finset.sum_add_distrib]
      exact congrArg (· * (Kb *ᵥ w) j) (Finset.sum_congr rfl fun k _ => mul_add _ _ _)
    rw [hsplit, h0, zero_add] at h1; exact h1
  have hsk : (XZ * Kb)ᵀ = -(XZ * Kb) := Matrix.ext fun i j => by
    have hij := hQuad (Pi.single i 1 + Pi.single j 1)
    have hi := hQuad (Pi.single i 1); have hj := hQuad (Pi.single j 1)
    simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add, single_dotProduct, one_mul,
      Matrix.mulVec_single_one, Matrix.col_apply] at hij hi hj
    simp only [Matrix.transpose_apply, Matrix.neg_apply]; linear_combination hij - hi - hj
  rw [Matrix.transpose_mul, hKSkew, Matrix.neg_mul] at hsk
  exact neg_injective hsk.symm

/-- Elimination of the `dim v(L) = 3` branch when `5 ≤ finrank ℂ L`: if `diag(1, 1, 1, 0) ∈ L`
and `L ≤ M_{4 × n}(ℂ)` (`n ≥ 5`) has trivial right kernel, rank `≤ 3`, and surjective border row
`v : L → ℂ³`, then `finrank ℂ L ≤ 4`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem rank_le_three_four_by_ge_five_dim_v_three_false {n : ℕ} (hn : 5 ≤ n)
    (L : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ))
    (hE₃ : (Matrix.of fun (i : Fin 4) (j : Fin n) =>
      if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0) ∈ L)
    (hNoR : ∀ x : Fin n → ℂ, (∀ M ∈ L, M *ᵥ x = 0) → x = 0)
    (hRank : ∀ M ∈ L, finrank ℂ (range M.mulVecLin) ≤ 3) (hDim : 5 ≤ finrank ℂ L)
    (hVTop : range (⟨⟨fun M : L => (fun j : Fin 3 => M.val 3 ⟨j.val, by omega⟩),
        fun _ _ => rfl⟩, fun _ _ => rfl⟩ : L →ₗ[ℂ] (Fin 3 → ℂ)) = ⊤) : False := by
  let vLM : L →ₗ[ℂ] (Fin 3 → ℂ) :=
    ⟨⟨fun M j => M.val 3 ⟨j.val, by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hSurj : ∀ w : Fin 3 → ℂ, ∃ M : L, (fun j : Fin 3 => M.val 3 ⟨j.val, by omega⟩) = w :=
    fun w => (eq_top_iff.mp hVTop : ⊤ ≤ range vLM) (Submodule.mem_top : w ∈ ⊤)
  choose K hKSkew hKU using fun (b : Fin n) (hb : 3 ≤ (b : ℕ)) =>
    exists_skew_col_of_surj_v (by omega) hE₃ hRank hSurj hb
  let c3 : Fin n := ⟨3, by omega⟩; let c4 : Fin n := ⟨4, by omega⟩
  have hc3 : 3 ≤ (c3 : ℕ) := le_refl 3
  have hc4 : 3 ≤ (c4 : ℕ) := by simp [c4]
  have hInd : ∀ α β : ℂ, α • K c3 hc3 + β • K c4 hc4 = 0 → α = 0 ∧ β = 0 :=
    fun α β h => by
    let x : Fin n → ℂ := α • Pi.single c3 1 + β • Pi.single c4 1
    have hx0 : x = 0 := hNoR x fun M hM => funext fun i => by
      have hMx : (M *ᵥ x) i = α * M i c3 + β * M i c4 := by
        simp [x, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hMx, Pi.zero_apply]
      by_cases hi : (i : ℕ) < 3
      · let r : Fin 3 := ⟨i.val, hi⟩
        have hrc : r.castSucc = i := Fin.ext rfl
        have h1 : M r.castSucc c3 = (K c3 hc3 *ᵥ vLM ⟨M, hM⟩) r :=
          congrFun (hKU c3 hc3 ⟨M, hM⟩) r
        have h2 : M r.castSucc c4 = (K c4 hc4 *ᵥ vLM ⟨M, hM⟩) r :=
          congrFun (hKU c4 hc4 ⟨M, hM⟩) r
        have h3 := congrFun (congrArg (· *ᵥ vLM ⟨M, hM⟩) h) r
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [hrc] at h1 h2; rw [h1, h2]; exact h3
      · have hi3 : i = 3 := Fin.ext (by omega); subst hi3
        rw [(diag3_block_identities_four_rect (by omega) hE₃ hRank hM hc3).1,
          (diag3_block_identities_four_rect (by omega) hE₃ hRank hM hc4).1]; ring
    have hc34 : c3 ≠ c4 := by simp [Fin.ext_iff, c3, c4]
    exact ⟨by simpa [x, Pi.single_eq_of_ne hc34] using congrFun hx0 c3,
      by simpa [x, Pi.single_eq_of_ne hc34.symm] using congrFun hx0 c4⟩
  let E3 : Matrix (Fin 4) (Fin n) ℂ :=
    Matrix.of fun i j => if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 3 then (1 : ℂ) else 0
  have hKerLe : ker vLM ≤ ℂ ∙ (⟨E3, hE₃⟩ : L) := fun Z hZker => by
    have hZv : (fun j : Fin 3 => Z.val 3 ⟨j.val, by omega⟩) = 0 := mem_ker.mp hZker
    obtain ⟨lam, hlam⟩ := skew_intertwine_pair_eq_smul_one (hKSkew c3 hc3) (hKSkew c4 hc4) hInd
      (skew_intertwine_of_ker_v (by omega) hE₃ hRank hSurj hc3 (hKSkew c3 hc3) (hKU c3 hc3) hZv)
      (skew_intertwine_of_ker_v (by omega) hE₃ hRank hSurj hc4 (hKSkew c4 hc4) (hKU c4 hc4) hZv)
    rw [Submodule.mem_span_singleton]
    refine ⟨lam, Subtype.ext ?_⟩
    ext i j
    change lam * E3 i j = Z.val i j
    by_cases hi : (i : ℕ) < 3
    · by_cases hj : (j : ℕ) < 3
      · have h := congrFun (congrFun hlam ⟨i.val, hi⟩) ⟨j.val, hj⟩
        simpa [E3, Matrix.one_apply, Fin.ext_iff, hi] using h.symm
      · have huZ := congrFun (hKU j (by omega) Z) ⟨i.val, hi⟩
        rw [hZv, Matrix.mulVec_zero] at huZ
        simpa [E3, show (i : ℕ) ≠ (j : ℕ) by omega] using huZ.symm
    · have hi3 : i = 3 := Fin.ext (by omega); subst hi3
      by_cases hj : (j : ℕ) < 3
      · have hv0 : Z.val 3 ⟨j.val, by omega⟩ = 0 := congrFun hZv ⟨j.val, hj⟩
        rw [show (⟨j.val, by omega⟩ : Fin n) = j from Fin.ext rfl] at hv0
        simp [E3, hv0]
      · rw [(diag3_block_identities_four_rect (by omega) hE₃ hRank Z.property (by omega)).1]
        simp [E3]
  have hE3ne : (⟨E3, hE₃⟩ : L) ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0) <| by
    simpa [E3] using congrFun (congrFun (congrArg Subtype.val h) 0) ⟨0, by omega⟩
  have hvTop' : range vLM = ⊤ := hVTop
  have hKerDim : finrank ℂ (ker vLM) ≤ 1 :=
    (Submodule.finrank_mono hKerLe).trans_eq (finrank_span_singleton hE3ne)
  have hr := LinearMap.finrank_range_add_finrank_ker vLM
  rw [hvTop', finrank_top, Module.finrank_fin_fun] at hr; omega

end Matrix
