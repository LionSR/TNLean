/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedNormForm
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedStepTwo
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoHighAhatFull
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoHighAhatM
import Mathlib.Analysis.CStarAlgebra.Classes
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# High-`â` (`dim â(S) ∈ {m, m + 1}`) expansion for `(m, 1)`-compressed subspaces

Completes the `dim â(S) = m` invertible-square theorem (`g ≡ 0` branch) for irreducible
`(m, 1)`-compressed subspaces in `CodimTwoStd` normal form (`m ≥ 3`, `d = m + 2 ≥ 5`),
combines it with `CodimTwoHighAhatM`, `CodimTwoHighAhatFull`, and `CodimTwoCompressedStepTwo`,
and establishes `HasWordExpansion` for all `m ≥ 3` whenever `m ≤ dim â(S)`. Source context:
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818.

1. `Matrix.exists_isUnit_mem_sq_dim_ahat_m_g_zero`: `g ≡ 0` branch for `dim â(S) = m`.
2. `Matrix.exists_isUnit_mem_sq_of_codimTwoStd_dim_ahat_ge`: `∃ Z ∈ S^2, IsUnit Z` whenever
   `m ≤ dim â(S)` (`m ≥ 3`).
3. `Matrix.hasWordExpansion_of_codimTwoStd_dim_ahat_ge`: `HasWordExpansion S` whenever
   `m ≤ dim â(S)` (`m ≥ 3`).

**Scope restriction (high-`â` codimension-2 expansion):** Covers irreducible `(m, 1)`-compressed
subspaces with `m ≥ 3` (`d ≥ 5`) and `m ≤ dim â(S)`; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (mem_map mem_map_of_mem mul_mem_mul)
open scoped Matrix BigOperators

namespace Matrix

/-- Single-row reduction for `g ≡ 0, a₀ ≡ 0`: if `Z₁ ∈ S^2` has invertible `(idxE, idxW)`
minor in `(L * Z₁).submatrix σ id`, adding `s • (Mb * A₀)` yields a unit in `S^2`. -/
private lemma exists_isUnit_mem_sq_of_dim_ahat_m_minor {k : ℕ}
    {S : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)}
    (hStd : CodimTwoStd S) (hg0 : ∀ M ∈ S, c2gLM (k + 1) M = 0)
    (ha0 : ∀ M ∈ S, c2aLM (k + 1) M 0 = 0)
    {r : Fin (k + 1) → ℂ} {rf : ℂ}
    {Mb A0 Z₁ : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ}
    (hMbS : Mb ∈ S) (hMbb0 : c2bLM (k + 1) Mb 0 = 1)
    (hA0S : A0 ∈ S) (hA0f : c2fLM (k + 1) A0 = 1)
    (hZ1S : Z₁ ∈ (S * S : Submodule ℂ _))
    (hMin : (((c2LeftRowOp r rf * Z₁).submatrix
      (Equiv.swap (castM (0 : Fin (k + 1))) (idxE (k + 1))) id).submatrix
      (idxE (k + 1)).succAbove (idxW (k + 1)).succAbove).det ≠ 0) :
    ∃ Z ∈ (S * S : Submodule ℂ _), IsUnit Z := by
  let m := k + 1
  let L := c2LeftRowOp r rf
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (castM (0 : Fin m)) (idxE m)
  have hσE : σ (idxE m) = castM (0 : Fin m) := Equiv.swap_apply_right _ _
  have hRowE (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hZ : Z ∈ (S * S : Submodule ℂ _))
      (j : Fin (m + 2)) (hj : j ≠ idxW m) : ((L * Z).submatrix σ id) (idxE m) j = 0 := by
    rw [Matrix.submatrix_apply, id_eq, hσE]
    refine Submodule.mul_induction_on hZ (fun M hM N hN => ?_) (fun X Y hX hY => by
      simp only [Matrix.mul_add, Matrix.add_apply, hX, hY, add_zero])
    rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with h1 | h2 | h3
    · rw [show j = castM ⟨j.val, h1⟩ from Fin.ext rfl]
      have h := (c2LeftRowOp_mul_prod hStd r rf hM hN).1 0 ⟨j.val, h1⟩
      rw [ha0 M hM] at h; simpa [L] using h
    · exact absurd (Fin.ext h2) hj
    · rw [show j = idxE m from Fin.ext h3]
      have h := (c2LeftRowOp_mul_prod hStd r rf hM hN).2.2.1 0
      rw [ha0 M hM, hg0 N hN] at h; simpa [L] using h
  have hMbA0_ew : ((L * (Mb * A0)).submatrix σ id) (idxE m) (idxW m) = 1 := by
    rw [Matrix.submatrix_apply, id_eq, hσE]
    have h := (c2LeftRowOp_mul_prod hStd r rf hMbS hA0S).2.1 0
    rw [ha0 Mb hMbS, hMbb0, hA0f] at h; simpa [L] using h
  let Q := (L * Z₁).submatrix σ id
  let P := (L * (Mb * A0)).submatrix σ id
  let pE := linPolyC (Q (idxE m) (idxW m)) 1
  let pM := polyDetLinear (P.submatrix (idxE m).succAbove (idxW m).succAbove)
    (Q.submatrix (idxE m).succAbove (idxW m).succAbove)
  obtain ⟨s, hs⟩ := exists_forall_eval_ne_zero Finset.univ ![pE, pM] (fun i _ => by
    fin_cases i
    · exact linPolyC_ne_zero_right _ one_ne_zero
    · exact polyDetLinear_ne_zero_of_isUnit_right _
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hMin)))
  let Z := Z₁ + s • (Mb * A0)
  have hZS : Z ∈ (S * S : Submodule ℂ _) :=
    (S * S).add_mem hZ1S ((S * S).smul_mem s (mul_mem_mul hMbS hA0S))
  refine ⟨Z, hZS, ?_⟩
  have hDet : ((L * Z).submatrix σ id).det ≠ 0 := by
    refine det_ne_zero_of_single_row (idxE m) (idxW m) (hRowE Z hZS) ?_ ?_
    · have hEq : ((L * Z).submatrix σ id) (idxE m) (idxW m) =
          Q (idxE m) (idxW m) + 1 * s := by
        have hP1 : P (idxE m) (idxW m) = 1 := hMbA0_ew
        change (L * (Z₁ + s • (Mb * A0))) (σ (idxE m)) (idxW m) = _
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hQ : (L * Z₁) (σ (idxE m)) (idxW m) = Q (idxE m) (idxW m) := rfl
        have hP : (L * (Mb * A0)) (σ (idxE m)) (idxW m) = P (idxE m) (idxW m) := rfl
        rw [hQ, hP, hP1]; ring
      rw [hEq]; simpa [pE] using hs 0 (Finset.mem_univ 0)
    · have hEq : ((L * Z).submatrix σ id).submatrix (idxE m).succAbove (idxW m).succAbove =
          s • P.submatrix (idxE m).succAbove (idxW m).succAbove +
          Q.submatrix (idxE m).succAbove (idxW m).succAbove := Matrix.ext fun i j => by
        change (L * (Z₁ + s • (Mb * A0))) _ _ = s * (L * (Mb * A0)) _ _ + (L * Z₁) _ _
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          add_comm]
      rw [hEq]; simpa [pM, polyDetLinear_eval] using hs 1 (Finset.mem_univ 1)
  rw [Matrix.det_permute σ] at hDet
  have hLZ : (L * Z).det ≠ 0 := fun h0 => hDet (by rw [h0, mul_zero])
  rw [Matrix.det_mul] at hLZ
  exact (Matrix.isUnit_iff_isUnit_det Z).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hLZ))

/-- The nilpotent matrix with first column `(0, b₁, …, b_k)` and zeros elsewhere. -/
private def c2Shear {k : ℕ} (b : Fin (k + 1) → ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun i j => if i ≠ 0 ∧ j = 0 then b i else 0

private lemma c2Shear_mul_self {k : ℕ} (b : Fin (k + 1) → ℂ) : c2Shear b * c2Shear b = 0 :=
  Matrix.ext fun i j => by
    simp only [Matrix.mul_apply, c2Shear, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = 0 <;> simp [hl]

private lemma one_add_c2Shear_mul_one_sub {k : ℕ} (b : Fin (k + 1) → ℂ) :
    (1 + c2Shear b) * (1 - c2Shear b) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]; simp [c2Shear_mul_self]

private lemma one_sub_c2Shear_mul_one_add {k : ℕ} (b : Fin (k + 1) → ℂ) :
    (1 - c2Shear b) * (1 + c2Shear b) = 1 := by
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]; simp [c2Shear_mul_self]

private lemma one_sub_c2Shear_mulVec {k : ℕ} (b x : Fin (k + 1) → ℂ) (i : Fin (k + 1)) :
    ((1 - c2Shear b) *ᵥ x) i = if i = 0 then x 0 else x i - b i * x 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  simp only [Matrix.mulVec, dotProduct, c2Shear, Matrix.of_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

private lemma one_add_c2Shear_transpose_mulVec_zero {k : ℕ} {b : Fin (k + 1) → ℂ} (hb : b 0 = 1)
    (x : Fin (k + 1) → ℂ) : ((1 + c2Shear b)ᵀ *ᵥ x) 0 = x ⬝ᵥ b := by
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, c2Shear, Matrix.of_apply,
    and_true]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1))), hb, mul_one]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj, mul_comm]

/-- Normalized `g ≡ 0` branch in which `b` is supported on the first coordinate and some `N ∈ S₁`
has `b(N) 0 + κ (d(N) - ∑ v(N) j * d(V' j)) ≠ 0`: `S₁^2` contains a unit. -/
private lemma exists_isUnit_mem_sq_of_witness_ne_zero {k : ℕ}
    {S₁ : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)} (hStd₁ : CodimTwoStd S₁)
    (hg0₁ : ∀ M ∈ S₁, c2gLM (k + 1) M = 0) (ha0₁ : ∀ M ∈ S₁, c2aLM (k + 1) M 0 = 0)
    (hb0₁ : ∀ M ∈ S₁, ∀ i : Fin (k + 1), i ≠ 0 → c2bLM (k + 1) M i = 0)
    {A' : Fin (k + 1) → Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ} (hA'S : ∀ j, A' j ∈ S₁)
    (hA'nz : ∀ j : Fin (k + 1), j ≠ 0 → c2aLM (k + 1) (A' j) = Pi.single j 1 ∧
      c2fLM (k + 1) (A' j) = 0)
    (hA'0a : c2aLM (k + 1) (A' 0) = 0) (hA'0f : c2fLM (k + 1) (A' 0) = 1) {κ : ℂ} (hKappa : κ ≠ 0)
    (hct₁ : ∀ M ∈ S₁, c2ct1bLM (fun j => if j = 0 then 0 else c2cLM (k + 1) (A' j))
      (c2cLM (k + 1) (A' 0)) M = κ * c2vLM (k + 1) M 0)
    {Mb₁ : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ} (hMb₁S : Mb₁ ∈ S₁)
    (hMb₁b0 : c2bLM (k + 1) Mb₁ 0 = 1)
    {V' : Fin (k + 1) → Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ} (hV'S : ∀ j, V' j ∈ S₁)
    (hV'v : ∀ j, c2vLM (k + 1) (V' j) = Pi.single j 1)
    {N : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ} (hNS : N ∈ S₁)
    (hPsi : c2bLM (k + 1) N 0 + κ * (c2dLM (k + 1) N -
      ∑ j : Fin (k + 1), c2vLM (k + 1) N j * c2dLM (k + 1) (V' j)) ≠ 0) :
    ∃ Z ∈ (S₁ * S₁ : Submodule ℂ _), IsUnit Z := by
  let m := k + 1
  let r : Fin m → ℂ := fun j => if j = 0 then 0 else c2cLM m (A' j)
  let rf : ℂ := c2cLM m (A' 0)
  let L := c2LeftRowOp r rf
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (castM (0 : Fin m)) (idxE m)
  have hσW : σ (idxW m) = idxW m :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  let Z₀' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ j : Fin m, A' j * V' j
  have hZ0'S : Z₀' ∈ (S₁ * S₁ : Submodule ℂ _) :=
    Submodule.sum_mem _ fun j _ => mul_mem_mul (hA'S j) (hV'S j)
  obtain ⟨hctA', hZ0'_tl, hZ0'_w, _⟩ :
      (∀ j : Fin m, c2ct1bLM r rf (A' j) = 0) ∧
      (∀ i c : Fin m,
        ((L * Z₀').submatrix σ id) (castM i) (castM c) = if i = c then 1 else 0) ∧
      (∀ c : Fin m, ((L * Z₀').submatrix σ id) (idxW m) (castM c) = 0) ∧
      (∀ c : Fin m, ((L * Z₀').submatrix σ id) (idxE m) (castM c) = 0) :=
    c2DimM_Z0_entries hStd₁ ha0₁ hA'S hA'nz hA'0a hA'0f hV'S hV'v
  have hA'v0 (j : Fin m) : c2vLM m (A' j) 0 = 0 := by
    have h := hct₁ (A' j) (hA'S j)
    rw [show c2ct1bLM _ _ (A' j) = 0 from hctA' j] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hKappa
  let M₀ := ((L * Z₀').submatrix σ id).submatrix (idxE m).succAbove (idxW m).succAbove
  let M₁ := ((L * (V' 0 * N)).submatrix σ id).submatrix
    (idxE m).succAbove (idxW m).succAbove
  let x₀ : Fin (m + 1) → ℂ := Fin.snoc (fun i : Fin m => -c2dLM m (V' i)) 1
  have hZ0'_te (i : Fin m) : ((L * Z₀').submatrix σ id) (castM i) (idxE m) =
      c2dLM m (V' i) := by
    simp only [Matrix.submatrix_apply, id_eq, Z₀', Matrix.mul_sum, Matrix.sum_apply]
    by_cases hi : i = 0
    · subst hi
      rw [show σ (castM (0 : Fin m)) = idxE m from Equiv.swap_apply_left _ _]
      rw [Finset.sum_eq_single (0 : Fin m) (fun j _ hj => by
        have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S j) (hV'S j)).2.2.2.2.2.2.2.2
        rw [(hA'nz j hj).2, hg0₁ _ (hA'S j)] at h; simpa [L] using h)
        (fun h => absurd (Finset.mem_univ _) h)]
      have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S 0) (hV'S 0)).2.2.2.2.2.2.2.2
      rw [hA'0f, hg0₁ _ (hA'S 0)] at h; simpa [L] using h
    · have hne1 : castM i ≠ castM (0 : Fin m) := fun h =>
        hi (Fin.ext (by simpa using Fin.val_eq_of_eq h))
      have hne2 : castM i ≠ idxE m := fun h => by
        have hv := Fin.val_eq_of_eq h; dsimp only [castM, idxE] at hv; omega
      rw [show σ (castM i) = castM i from Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [Finset.sum_eq_single i (fun j _ hj => by
        have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S j) (hV'S j)).2.2.1 i
        rw [hg0₁ _ (hV'S j)] at h
        by_cases hj0 : j = 0
        · subst hj0; rw [hA'0a] at h; simpa [L] using h
        · rw [(hA'nz j hj0).1] at h
          simpa [L, Pi.single_eq_of_ne (Ne.symm hj)] using h)
        (fun h => absurd (Finset.mem_univ _) h)]
      have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S i) (hV'S i)).2.2.1 i
      rw [(hA'nz i hi).1, hg0₁ _ (hV'S i)] at h; simpa [L] using h
  have hZ0'_we : ((L * Z₀').submatrix σ id) (idxW m) (idxE m) = 0 := by
    simp only [Matrix.submatrix_apply, id_eq, hσW, Z₀', Matrix.mul_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S j) (hV'S j)).2.2.2.2.2.1
    have hct := hctA' j; rw [c2ct1bLM_apply] at hct
    have hvb : c2vLM m (A' j) ⬝ᵥ c2bLM m (V' j) = 0 := by
      rw [dotProduct, Finset.sum_eq_single (0 : Fin m)
        (fun l _ hl => by rw [hb0₁ _ (hV'S j) l hl, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), hA'v0 j, zero_mul]
    rw [show L = c2LeftRowOp r rf from rfl, h, hvb, hct, hg0₁ _ (hV'S j)]; simp
  have hBot : ∀ j : Fin (m + 1), M₀ (Fin.last m) j = 0 := Fin.lastCases
    (by
      change ((L * Z₀').submatrix σ id) ((idxE m).succAbove (Fin.last m))
        ((idxW m).succAbove (Fin.last m)) = 0
      rw [succAbove_idxE_last, succAbove_idxW_last, hZ0'_we])
    (fun j => by
      change ((L * Z₀').submatrix σ id) ((idxE m).succAbove (Fin.last m))
        ((idxW m).succAbove j.castSucc) = 0
      rw [succAbove_idxE_last, succAbove_idxW_castSucc, hZ0'_w j])
  have hTL : IsUnit (M₀.submatrix Fin.castSucc Fin.castSucc) := by
    have hEq : M₀.submatrix Fin.castSucc Fin.castSucc = 1 := Matrix.ext fun i j => by
      change ((L * Z₀').submatrix σ id) ((idxE m).succAbove i.castSucc)
        ((idxW m).succAbove j.castSucc) = _
      rw [succAbove_idxE_castSucc, succAbove_idxW_castSucc, hZ0'_tl i j, Matrix.one_apply]
    rw [hEq]; exact isUnit_one
  have hx0 : M₀ *ᵥ x₀ = 0 := funext (Fin.lastCases (by
    simp [Matrix.mulVec, dotProduct, hBot]) fun i => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, x₀, Fin.snoc_castSucc,
      Fin.snoc_last, Pi.zero_apply]
    have h1 (j : Fin m) : M₀ i.castSucc j.castSucc = if i = j then 1 else 0 := by
      change ((L * Z₀').submatrix σ id) ((idxE m).succAbove i.castSucc)
        ((idxW m).succAbove j.castSucc) = _
      rw [succAbove_idxE_castSucc, succAbove_idxW_castSucc, hZ0'_tl i j]
    have h2 : M₀ i.castSucc (Fin.last m) = c2dLM m (V' i) := by
      change ((L * Z₀').submatrix σ id) ((idxE m).succAbove i.castSucc)
        ((idxW m).succAbove (Fin.last m)) = _
      rw [succAbove_idxE_castSucc, succAbove_idxW_last, hZ0'_te i]
    simp [h1, h2])
  have hM1x0 : (M₁ *ᵥ x₀) (Fin.last m) ≠ 0 := by
    have hctV0 : c2ct1bLM r rf (V' 0) = κ := by
      rw [hct₁ _ (hV'S 0), hV'v 0]; simp
    have hM1_bl (j : Fin m) : M₁ (Fin.last m) j.castSucc = κ * c2vLM m N j := by
      change ((L * (V' 0 * N)).submatrix σ id) ((idxE m).succAbove (Fin.last m))
        ((idxW m).succAbove j.castSucc) = _
      rw [succAbove_idxE_last, succAbove_idxW_castSucc, Matrix.submatrix_apply, id_eq, hσW]
      have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hV'S 0) hNS).2.2.2.1 j
      rw [c2ct1bLM_apply] at hctV0
      rw [show L = c2LeftRowOp r rf from rfl, h, hctV0]
    have hM1_br : M₁ (Fin.last m) (Fin.last m) = c2bLM m N 0 + κ * c2dLM m N := by
      change ((L * (V' 0 * N)).submatrix σ id) ((idxE m).succAbove (Fin.last m))
        ((idxW m).succAbove (Fin.last m)) = _
      rw [succAbove_idxE_last, succAbove_idxW_last, Matrix.submatrix_apply, id_eq, hσW]
      have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hV'S 0) hNS).2.2.2.2.2.1
      rw [c2ct1bLM_apply] at hctV0
      rw [show L = c2LeftRowOp r rf from rfl, h, hctV0, hg0₁ N hNS, hV'v 0,
        single_dotProduct, one_mul]; ring
    have hEq : (M₁ *ᵥ x₀) (Fin.last m) =
        c2bLM m N 0 + κ * (c2dLM m N - ∑ j : Fin m, c2vLM m N j * c2dLM m (V' j)) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, x₀, Fin.snoc_castSucc,
        Fin.snoc_last, hM1_bl, hM1_br, mul_neg, Finset.sum_neg_distrib, mul_one, mul_assoc,
        ← Finset.mul_sum]
      ring
    rw [hEq]; exact hPsi
  obtain ⟨t, htU⟩ := exists_isUnit_smul_add_of_topLeft_unit_botRow_zero hBot hTL hx0
    (by simp [x₀]) hM1x0
  refine exists_isUnit_mem_sq_of_dim_ahat_m_minor (r := r) (rf := rf) hStd₁ hg0₁ ha0₁
    hMb₁S hMb₁b0 (hA'S 0) hA'0f ((S₁ * S₁).add_mem ((S₁ * S₁).smul_mem t hZ0'S)
      (mul_mem_mul (hV'S 0) hNS)) ?_
  have hEq : ((L * (t • Z₀' + V' 0 * N)).submatrix σ id).submatrix
      (idxE m).succAbove (idxW m).succAbove = t • M₀ + M₁ := Matrix.ext fun i j => by
    simp only [M₀, M₁, Matrix.submatrix_apply, Matrix.mul_add, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hEq]; exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp htU)

/-- Normalized `g ≡ 0` branch in which `b(N) 0 + κ (d(N) - ∑ v(N) j * d(V' j)) = 0` for every
`N ∈ S₁`: `S₁^2` contains a unit. -/
private lemma exists_isUnit_mem_sq_of_witness_eq_zero {k : ℕ}
    {S₁ : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)} (hStd₁ : CodimTwoStd S₁)
    (hg0₁ : ∀ M ∈ S₁, c2gLM (k + 1) M = 0) (ha0₁ : ∀ M ∈ S₁, c2aLM (k + 1) M 0 = 0)
    {A' : Fin (k + 1) → Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ} (hA'S : ∀ j, A' j ∈ S₁)
    (hA'nz : ∀ j : Fin (k + 1), j ≠ 0 → c2aLM (k + 1) (A' j) = Pi.single j 1 ∧
      c2fLM (k + 1) (A' j) = 0)
    (hA'0a : c2aLM (k + 1) (A' 0) = 0) (hA'0f : c2fLM (k + 1) (A' 0) = 1) {κ : ℂ} (hKappa : κ ≠ 0)
    (hct₁ : ∀ M ∈ S₁, c2ct1bLM (fun j => if j = 0 then 0 else c2cLM (k + 1) (A' j))
      (c2cLM (k + 1) (A' 0)) M = κ * c2vLM (k + 1) M 0)
    {Mb₁ : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ} (hMb₁S : Mb₁ ∈ S₁)
    (hMb₁b0 : c2bLM (k + 1) Mb₁ 0 = 1)
    {V' : Fin (k + 1) → Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ} (hV'S : ∀ j, V' j ∈ S₁)
    (hV'v : ∀ j, c2vLM (k + 1) (V' j) = Pi.single j 1)
    (hB1 : ∀ N ∈ S₁, c2bLM (k + 1) N 0 + κ * (c2dLM (k + 1) N -
      ∑ j : Fin (k + 1), c2vLM (k + 1) N j * c2dLM (k + 1) (V' j)) = 0) :
    ∃ Z ∈ (S₁ * S₁ : Submodule ℂ _), IsUnit Z := by
  let m := k + 1
  let r : Fin m → ℂ := fun j => if j = 0 then 0 else c2cLM m (A' j)
  let rf : ℂ := c2cLM m (A' 0)
  let L := c2LeftRowOp r rf
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (castM (0 : Fin m)) (idxE m)
  have hσW : σ (idxW m) = idxW m :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have hctA' : ∀ j : Fin m, c2ct1bLM r rf (A' j) = 0 :=
    (c2DimM_Z0_entries hStd₁ ha0₁ hA'S hA'nz hA'0a hA'0f hV'S hV'v).1
  have hV'v' (j : Fin m) : c2vLM m (V' j) = Pi.single j 1 := hV'v j
  have hMb₁b0' : c2bLM m Mb₁ 0 = 1 := hMb₁b0
  have ha0' : ∀ M ∈ S₁, c2aLM m M 0 = 0 := ha0₁
  have hB1' : ∀ N ∈ S₁, c2bLM m N 0 + κ * (c2dLM m N -
      ∑ j : Fin m, c2vLM m N j * c2dLM m (V' j)) = 0 := hB1
  have hVb0 (j : Fin m) : c2bLM m (V' j) 0 = 0 := by
    have h := hB1' (V' j) (hV'S j)
    simp only [hV'v' j, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, sub_self, mul_zero, add_zero] at h
    exact h
  let Mb' := Mb₁ - ∑ j : Fin m, c2vLM m Mb₁ j • V' j
  have hMb'S : Mb' ∈ S₁ :=
    S₁.sub_mem hMb₁S (Submodule.sum_mem S₁ fun j _ => S₁.smul_mem _ (hV'S j))
  have hMb'v : c2vLM m Mb' = 0 := funext fun l => by
    simp only [Mb', map_sub, map_sum, map_smul, hV'v', Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, Pi.zero_apply]
  have hMb'b0 : c2bLM m Mb' 0 = 1 := by
    simp only [Mb', map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hVb0, mul_zero, Finset.sum_const_zero, sub_zero, hMb₁b0']
  have hMb'd : c2dLM m Mb' ≠ 0 := fun h0 => by
    have h := hB1' Mb' hMb'S; rw [hMb'b0, h0, hMb'v] at h; simp at h
  let V0' := V' 0 - (∑ j ∈ Finset.univ.erase (0 : Fin m), c2aLM m (V' 0) j • A' j) -
    c2fLM m (V' 0) • A' 0
  have hV0'S : V0' ∈ S₁ := S₁.sub_mem (S₁.sub_mem (hV'S 0)
    (Submodule.sum_mem S₁ fun j _ => S₁.smul_mem _ (hA'S j))) (S₁.smul_mem _ (hA'S 0))
  have hV0'a : c2aLM m V0' = 0 := funext fun i => by
    dsimp only [V0']; rw [map_sub, map_sub, map_sum, map_smul, hA'0a]
    by_cases hi : i = 0
    · subst hi
      simp only [Pi.sub_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero, sub_zero, ha0' _ (hV'S 0)]
      rw [Finset.sum_eq_zero fun j _ => by rw [ha0' _ (hA'S j), mul_zero], sub_self]
    · simp only [Pi.sub_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero, sub_zero]
      rw [Finset.sum_eq_single i (fun j hj hne => by
        rw [(hA'nz j (Finset.ne_of_mem_erase hj)).1, Pi.single_eq_of_ne (Ne.symm hne),
          mul_zero]) (fun h => absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) h),
        (hA'nz i hi).1, Pi.single_eq_same, mul_one, sub_self]
  have hV0'f : c2fLM m V0' = 0 := by
    dsimp only [V0']; rw [map_sub, map_sub, map_sum, map_smul, hA'0f]
    simp only [map_smul, smul_eq_mul, mul_one]
    rw [Finset.sum_eq_zero fun j hj => by
      rw [(hA'nz j (Finset.ne_of_mem_erase hj)).2, mul_zero], sub_zero, sub_self]
  have hV0'ct : c2ct1bLM r rf V0' = κ := by
    dsimp only [V0']; rw [map_sub, map_sub, map_sum, map_smul, hctA' 0, smul_zero, sub_zero]
    rw [Finset.sum_eq_zero fun j _ => by rw [map_smul, hctA' j, smul_zero], sub_zero,
      hct₁ _ (hV'S 0), hV'v 0]; simp
  let Z₁ := (∑ j ∈ Finset.univ.erase (0 : Fin m), A' j * V' j) + A' 0 * Mb' + V0' * V' 0
  have hZ1S : Z₁ ∈ (S₁ * S₁ : Submodule ℂ _) :=
    (S₁ * S₁).add_mem ((S₁ * S₁).add_mem
      (Submodule.sum_mem _ fun j _ => mul_mem_mul (hA'S j) (hV'S j))
      (mul_mem_mul (hA'S 0) hMb'S)) (mul_mem_mul hV0'S (hV'S 0))
  refine exists_isUnit_mem_sq_of_dim_ahat_m_minor (r := r) (rf := rf) hStd₁ hg0₁ ha0₁
    hMb₁S hMb₁b0 (hA'S 0) hA'0f hZ1S ?_
  let M₁ := ((L * Z₁).submatrix σ id).submatrix (idxE m).succAbove (idxW m).succAbove
  have hZ1_tl (i c : Fin m) (hi : i ≠ 0) :
      ((L * Z₁).submatrix σ id) (castM i) (castM c) = if i = c then 1 else 0 := by
    have hne1 : castM i ≠ castM (0 : Fin m) := fun h =>
      hi (Fin.ext (by simpa using Fin.val_eq_of_eq h))
    have hne2 : castM i ≠ idxE m := fun h => by
      have hv := Fin.val_eq_of_eq h; dsimp only [castM, idxE] at hv; omega
    simp only [Matrix.submatrix_apply, id_eq, show σ (castM i) = castM i from
      Equiv.swap_apply_of_ne_of_ne hne1 hne2, Z₁, Matrix.mul_add, Matrix.mul_sum,
      Matrix.add_apply, Matrix.sum_apply]
    have h2 : (L * (A' 0 * Mb')) (castM i) (castM c) = 0 := by
      have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S 0) hMb'S).1 i c
      rw [hA'0a] at h; simpa [L] using h
    have h3 : (L * (V0' * V' 0)) (castM i) (castM c) = 0 := by
      have h := (c2LeftRowOp_mul_prod hStd₁ r rf hV0'S (hV'S 0)).1 i c
      rw [hV0'a] at h; simpa [L] using h
    rw [h2, h3, add_zero, add_zero, Finset.sum_eq_single i (fun j hj hne => by
      have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S j) (hV'S j)).1 i c
      rw [(hA'nz j (Finset.ne_of_mem_erase hj)).1] at h
      simpa [L, Pi.single_eq_of_ne (Ne.symm hne)] using h)
      (fun h => absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) h)]
    have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S i) (hV'S i)).1 i c
    rw [(hA'nz i hi).1, hV'v i] at h; simpa [L, Pi.single_apply, eq_comm] using h
  have hZ1_row0_c (c : Fin m) : ((L * Z₁).submatrix σ id) (castM 0) (castM c) = 0 := by
    simp only [Matrix.submatrix_apply, id_eq, show σ (castM (0 : Fin m)) = idxE m from
      Equiv.swap_apply_left _ _, Z₁, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply,
      Matrix.sum_apply]
    rw [Finset.sum_eq_zero fun j hj => by
      have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S j) (hV'S j)).2.2.2.2.2.2.1 c
      rw [(hA'nz j (Finset.ne_of_mem_erase hj)).2] at h; simpa [L] using h]
    have h2 := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S 0) hMb'S).2.2.2.2.2.2.1 c
    have h3 := (c2LeftRowOp_mul_prod hStd₁ r rf hV0'S (hV'S 0)).2.2.2.2.2.2.1 c
    rw [hMb'v] at h2; rw [hV0'f] at h3
    simpa [L] using congrArg₂ (· + ·) h2 h3
  have hZ1_row0_e : ((L * Z₁).submatrix σ id) (castM 0) (idxE m) = c2dLM m Mb' := by
    simp only [Matrix.submatrix_apply, id_eq, show σ (castM (0 : Fin m)) = idxE m from
      Equiv.swap_apply_left _ _, Z₁, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply,
      Matrix.sum_apply]
    rw [Finset.sum_eq_zero fun j hj => by
      have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S j) (hV'S j)).2.2.2.2.2.2.2.2
      rw [(hA'nz j (Finset.ne_of_mem_erase hj)).2, hg0₁ _ (hA'S j)] at h; simpa [L] using h]
    have h2 := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S 0) hMb'S).2.2.2.2.2.2.2.2
    have h3 := (c2LeftRowOp_mul_prod hStd₁ r rf hV0'S (hV'S 0)).2.2.2.2.2.2.2.2
    rw [hA'0f, hg0₁ _ (hA'S 0)] at h2; rw [hV0'f, hg0₁ _ hV0'S] at h3
    simp only [show L = c2LeftRowOp r rf from rfl]
    rw [h2, h3]; simp [m]
  have hZ1_w0 : ((L * Z₁).submatrix σ id) (idxW m) (castM 0) = κ := by
    simp only [Matrix.submatrix_apply, id_eq, hσW, Z₁, Matrix.mul_add, Matrix.mul_sum,
      Matrix.add_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_zero fun j _ => by
      have h := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S j) (hV'S j)).2.2.2.1 0
      have hct := hctA' j; rw [c2ct1bLM_apply] at hct
      rw [show L = c2LeftRowOp r rf from rfl, h, hct, zero_mul]]
    have h2 := (c2LeftRowOp_mul_prod hStd₁ r rf (hA'S 0) hMb'S).2.2.2.1 0
    have hct0 := hctA' 0; rw [c2ct1bLM_apply] at hct0
    have h3 := (c2LeftRowOp_mul_prod hStd₁ r rf hV0'S (hV'S 0)).2.2.2.1 0
    rw [c2ct1bLM_apply] at hV0'ct
    simp only [show L = c2LeftRowOp r rf from rfl]
    rw [h2, hct0, h3, hV0'ct, hV'v 0]; simp
  change M₁.det ≠ 0
  refine det_ne_zero_of_single_col (Fin.last m) (0 : Fin m).castSucc (fun i hi => by
    refine Fin.lastCases (fun h => absurd rfl h) (fun r _ => ?_) i hi
    change ((L * Z₁).submatrix σ id) ((idxE m).succAbove r.castSucc)
      ((idxW m).succAbove (0 : Fin m).castSucc) = 0
    rw [succAbove_idxE_castSucc, succAbove_idxW_castSucc]
    by_cases hr : r = 0
    · subst hr; exact hZ1_row0_c 0
    · rw [hZ1_tl r 0 hr]; simp [hr]) (by
    change ((L * Z₁).submatrix σ id) ((idxE m).succAbove (Fin.last m))
      ((idxW m).succAbove (0 : Fin m).castSucc) ≠ 0
    rw [succAbove_idxE_last, succAbove_idxW_castSucc, hZ1_w0]; exact hKappa) ?_
  let M₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    M₁.submatrix (Fin.last m).succAbove (0 : Fin m).castSucc.succAbove
  change M₂.det ≠ 0
  have h0Succ (c : Fin (k + 1)) : (0 : Fin m).castSucc.succAbove c = c.succ := by
    rw [show (0 : Fin m).castSucc = (0 : Fin (k + 1 + 1)) from Fin.ext rfl,
      Fin.succAbove_zero]
  refine det_ne_zero_of_single_row (0 : Fin (k + 1)) (Fin.last k) (fun j hj => by
    have hjlt : (j : ℕ) < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
      (fun h => hj (Fin.ext h))
    have hEq : j.succ = (⟨j.val + 1, by omega⟩ : Fin m).castSucc := Fin.ext rfl
    change ((L * Z₁).submatrix σ id)
      ((idxE m).succAbove ((Fin.last m).succAbove (0 : Fin (k + 1))))
      ((idxW m).succAbove ((0 : Fin m).castSucc.succAbove j)) = 0
    rw [Fin.succAbove_last, h0Succ, hEq, succAbove_idxE_castSucc, succAbove_idxW_castSucc]
    exact hZ1_row0_c ⟨j.val + 1, by omega⟩) (by
    have hEq : (Fin.last k).succ = Fin.last m := Fin.ext rfl
    change ((L * Z₁).submatrix σ id)
      ((idxE m).succAbove ((Fin.last m).succAbove (0 : Fin (k + 1))))
      ((idxW m).succAbove ((0 : Fin m).castSucc.succAbove (Fin.last k))) ≠ 0
    rw [Fin.succAbove_last, h0Succ, hEq, succAbove_idxE_castSucc, succAbove_idxW_last, hZ1_row0_e];
      exact hMb'd) ?_
  have hId : M₂.submatrix (0 : Fin (k + 1)).succAbove (Fin.last k).succAbove =
      (1 : Matrix (Fin k) (Fin k) ℂ) := Matrix.ext fun i j => by
    have hEq : (Fin.last k).succAbove j = j.castSucc := by rw [Fin.succAbove_last]
    have hEq2 : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    change ((L * Z₁).submatrix σ id)
      ((idxE m).succAbove ((Fin.last m).succAbove ((0 : Fin (k + 1)).succAbove i)))
      ((idxW m).succAbove ((0 : Fin m).castSucc.succAbove ((Fin.last k).succAbove j))) = _
    rw [Fin.succAbove_zero, Fin.succAbove_last, h0Succ, hEq, hEq2, succAbove_idxE_castSucc,
      succAbove_idxW_castSucc,
      hZ1_tl i.succ j.succ (Fin.succ_ne_zero i), Matrix.one_apply]
    simp [Fin.succ_inj]
  rw [hId, Matrix.det_one]; exact one_ne_zero

/-- Subcase 1b-ii (`dim â(S) = m`, `g ≡ 0`, `m = k + 1`): `S^2` contains a unit. -/
theorem exists_isUnit_mem_sq_dim_ahat_m_g_zero {k : ℕ}
    {S : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)}
    (hStd : CodimTwoStd S) (hg0 : ∀ M ∈ S, c2gLM (k + 1) M = 0)
    (ha0 : ∀ M ∈ S, c2aLM (k + 1) M 0 = 0)
    {A : Fin (k + 1) → Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ}
    (hAS : ∀ j, A j ∈ S)
    (hAnz : ∀ j : Fin (k + 1), j ≠ 0 → c2aLM (k + 1) (A j) = Pi.single j 1 ∧
      c2fLM (k + 1) (A j) = 0)
    (hA0a : c2aLM (k + 1) (A 0) = 0) (hA0f : c2fLM (k + 1) (A 0) = 1) :
    ∃ Z ∈ (S * S : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)),
      IsUnit Z := by
  let m := k + 1
  obtain ⟨Mb, hMbS, hMbb0⟩ : ∃ Mb ∈ S, c2bLM m Mb 0 = 1 := hStd.exists_b_zero_eq_one ha0
  choose V hVS hVv using fun j : Fin m => hStd.v_surj (Pi.single j 1)
  let r : Fin m → ℂ := fun j => if j = 0 then 0 else c2cLM m (A j)
  let rf : ℂ := c2cLM m (A 0)
  let L := c2LeftRowOp r rf
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (castM (0 : Fin m)) (idxE m)
  have hσW : σ (idxW m) = idxW m :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  let Z₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ j : Fin m, A j * V j
  have hZ0S : Z₀ ∈ (S * S : Submodule ℂ _) :=
    Submodule.sum_mem _ fun j _ => mul_mem_mul (hAS j) (hVS j)
  obtain ⟨hctA, hZ0_tl, hZ0_w, _⟩ :
      (∀ j : Fin m, c2ct1bLM r rf (A j) = 0) ∧
      (∀ i c : Fin m,
        ((L * Z₀).submatrix σ id) (castM i) (castM c) = if i = c then 1 else 0) ∧
      (∀ c : Fin m, ((L * Z₀).submatrix σ id) (idxW m) (castM c) = 0) ∧
      (∀ c : Fin m, ((L * Z₀).submatrix σ id) (idxE m) (castM c) = 0) :=
    c2DimM_Z0_entries hStd ha0 hAS hAnz hA0a hA0f hVS hVv
  by_cases hCaseA :
      ∃ M₁ ∈ S, c2ct1bLM r rf M₁ = 0 ∧
        ∃ N₁ ∈ S, c2vLM m M₁ ⬝ᵥ c2bLM m N₁ ≠ 0
  · obtain ⟨M₁, hM1S, hM1ct, N₁, hN1S, hM1N1⟩ := hCaseA
    let e1 := finSumFinEquiv (m := m) (n := 1)
    let U₀ := ((L * Z₀).submatrix σ id).submatrix (idxE m).succAbove (idxW m).succAbove
    let U₁ :=
      ((L * (M₁ * N₁)).submatrix σ id).submatrix (idxE m).succAbove (idxW m).succAbove
    have hInl (i : Fin m) : e1 (Sum.inl i) = i.castSucc := Fin.ext rfl
    have hInr : e1 (Sum.inr (0 : Fin 1)) = Fin.last m := Fin.ext (by simp [e1])
    let I₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := 1
    have hU0_tl : ((I₁ * U₀).submatrix e1 e1).toBlocks₁₁ = 1 := Matrix.ext fun i j => by
      change (I₁ * U₀) (e1 (Sum.inl i)) (e1 (Sum.inl j)) = _
      rw [Matrix.one_mul, hInl, hInl]
      change ((L * Z₀).submatrix σ id) ((idxE m).succAbove i.castSucc)
        ((idxW m).succAbove j.castSucc) = _
      rw [succAbove_idxE_castSucc, succAbove_idxW_castSucc, hZ0_tl i j, Matrix.one_apply]
    have hU0_bl : ((I₁ * U₀).submatrix e1 e1).toBlocks₂₁ = 0 := Matrix.ext fun i j => by
      fin_cases i
      change (I₁ * U₀) (e1 (Sum.inr 0)) (e1 (Sum.inl j)) = 0
      rw [Matrix.one_mul, hInr, hInl]
      change ((L * Z₀).submatrix σ id) ((idxE m).succAbove (Fin.last m))
        ((idxW m).succAbove j.castSucc) = 0
      rw [succAbove_idxE_last, succAbove_idxW_castSucc, hZ0_w j]
    have hU1_bl : ((I₁ * U₁).submatrix e1 e1).toBlocks₂₁ = 0 := Matrix.ext fun i j => by
      fin_cases i
      change (I₁ * U₁) (e1 (Sum.inr 0)) (e1 (Sum.inl j)) = 0
      rw [Matrix.one_mul, hInr, hInl]
      change ((L * (M₁ * N₁)).submatrix σ id) ((idxE m).succAbove (Fin.last m))
        ((idxW m).succAbove j.castSucc) = 0
      rw [succAbove_idxE_last, succAbove_idxW_castSucc, Matrix.submatrix_apply, id_eq, hσW]
      have h := (c2LeftRowOp_mul_prod hStd r rf hM1S hN1S).2.2.2.1 j
      rw [c2ct1bLM_apply] at hM1ct; rw [show L = c2LeftRowOp r rf from rfl, h, hM1ct, zero_mul]
    have hU1_br : IsUnit ((I₁ * U₁).submatrix e1 e1).toBlocks₂₂ := by
      refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
      rw [Matrix.det_fin_one]
      change (I₁ * U₁) (e1 (Sum.inr 0)) (e1 (Sum.inr 0)) ≠ 0
      rw [Matrix.one_mul, hInr]
      change ((L * (M₁ * N₁)).submatrix σ id) ((idxE m).succAbove (Fin.last m))
        ((idxW m).succAbove (Fin.last m)) ≠ 0
      rw [succAbove_idxE_last, succAbove_idxW_last, Matrix.submatrix_apply, id_eq, hσW]
      have h := (c2LeftRowOp_mul_prod hStd r rf hM1S hN1S).2.2.2.2.2.1
      rw [c2ct1bLM_apply] at hM1ct
      rw [show L = c2LeftRowOp r rf from rfl, h, hM1ct, hg0 N₁ hN1S]; simpa using hM1N1
    obtain ⟨t, htU⟩ := exists_isUnit_smul_add_of_block_upper hU0_bl hU1_bl
      (by rw [hU0_tl]; exact isUnit_one) hU1_br
    refine exists_isUnit_mem_sq_of_dim_ahat_m_minor (r := r) (rf := rf) hStd hg0 ha0 hMbS hMbb0
      (hAS 0) hA0f ((S * S).add_mem ((S * S).smul_mem t hZ0S) (mul_mem_mul hM1S hN1S)) ?_
    have hEq : ((L * (t • Z₀ + M₁ * N₁)).submatrix σ id).submatrix
        (idxE m).succAbove (idxW m).succAbove = t • U₀ + U₁ := Matrix.ext fun i j => by
      simp only [U₀, U₁, Matrix.submatrix_apply, Matrix.mul_add, Matrix.mul_smul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hEq]; exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp htU)
  · push Not at hCaseA
    let κ := c2ct1bLM r rf (V 0)
    have hKappa : κ ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by
      have h := hCaseA (V 0) (hVS 0) h0 Mb hMbS
      rw [hVv 0, single_dotProduct, one_mul, hMbb0] at h; exact h)
    let b₀ : Fin m → ℂ := c2bLM m Mb
    have hb0_0 : b₀ 0 = 1 := hMbb0
    have hVb_rel (M N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) (hN : N ∈ S) :
        c2vLM m M ⬝ᵥ c2bLM m N = c2ct1bLM r rf M * κ⁻¹ * c2bLM m N 0 := by
      let M' := M - (c2ct1bLM r rf M * κ⁻¹) • V 0
      have hM'ct : c2ct1bLM r rf M' = 0 := by
        dsimp only [M']; rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hKappa,
          mul_one, sub_self]
      have h0 := hCaseA M' (S.sub_mem hM (S.smul_mem _ (hVS 0))) hM'ct N hN
      dsimp only [M'] at h0
      rw [map_sub, map_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, hVv 0,
        single_dotProduct, one_mul] at h0
      exact sub_eq_zero.mp h0
    have hbProp (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hN : N ∈ S) :
        c2bLM m N = c2bLM m N 0 • b₀ := funext fun j => by
      have h1 := hVb_rel (V j) N (hVS j) hN
      have h2 := hVb_rel (V j) Mb (hVS j) hMbS
      rw [hVv j, single_dotProduct, one_mul] at h1 h2
      rw [hMbb0, mul_one] at h2
      rw [h1, ← h2]; simp [b₀, mul_comm]
    have hctEq (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) :
        c2ct1bLM r rf M = κ * (c2vLM m M ⬝ᵥ b₀) := by
      have h := hVb_rel M Mb hM hMbS; rw [hMbb0, mul_one] at h
      calc c2ct1bLM r rf M = κ * (c2ct1bLM r rf M * κ⁻¹) := by field_simp [hKappa]
        _ = κ * (c2vLM m M ⬝ᵥ b₀) := by rw [← h]
    let T := (1 : Matrix (Fin m) (Fin m) ℂ) + c2Shear b₀
    let Tinv := (1 : Matrix (Fin m) (Fin m) ℂ) - c2Shear b₀
    have hTTi : T * Tinv = 1 := one_add_c2Shear_mul_one_sub b₀
    have hTiT : Tinv * T = 1 := one_sub_c2Shear_mul_one_add b₀
    have h1' : c2BlockDiagMat T * c2BlockDiagMat Tinv = 1 := by
      rw [c2BlockDiagMat_mul, hTTi, c2BlockDiagMat_one]
    have h2' : c2BlockDiagMat Tinv * c2BlockDiagMat T = 1 := by
      rw [c2BlockDiagMat_mul, hTiT, c2BlockDiagMat_one]
    let cT := conjByMat (c2BlockDiagMat T) (c2BlockDiagMat Tinv) h1' h2'
    let S₁ := S.map cT.toAlgHom.toLinearMap
    have hStd₁ := c2BlockDiagConj_codimTwoStd hStd hTTi hTiT
    have hTinv_apply (x : Fin m → ℂ) (i : Fin m) :
        (Tinv *ᵥ x) i = if i = 0 then x 0 else x i - b₀ i * x 0 := one_sub_c2Shear_mulVec b₀ x i
    have hTtr_zero (x : Fin m → ℂ) : (Tᵀ *ᵥ x) 0 = x ⬝ᵥ b₀ :=
      one_add_c2Shear_transpose_mulVec_zero hb0_0 x
    have hEntryS (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) :=
      c2BlockDiagConj_entry (T := T) (Tinv := Tinv) M
        (fun i j hi => hStd.zero_left_ne_W hM hi j)
    have hS1_a (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) :
        c2aLM m (cT M) = c2aLM m M := funext fun i => by
      change c2aLM m (c2BlockDiagMat Tinv * M * c2BlockDiagMat T) i = c2aLM m M i
      rw [(hEntryS M hM).2.1, hTinv_apply, ha0 M hM]
      by_cases hi : i = 0
      · subst hi; simp only [↓reduceIte]; exact (ha0 M hM).symm
      · simp [hi]
    have hS1_b (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) (i : Fin m) :
        c2bLM m (cT M) i = if i = 0 then c2bLM m M 0 else 0 := by
      change c2bLM m (c2BlockDiagMat Tinv * M * c2BlockDiagMat T) i = _
      rw [(hEntryS M hM).2.2.1, hTinv_apply, hbProp M hM]
      by_cases hi : i = 0
      · subst hi; simp [hb0_0]
      · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hb0_0, mul_one]; ring
    have hS1_v0 (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) :
        c2vLM m (cT M) 0 = c2vLM m M ⬝ᵥ b₀ := by
      change (c2vLM m (c2BlockDiagMat Tinv * M * c2BlockDiagMat T)) 0 = _
      rw [(hEntryS M hM).2.2.2.1, hTtr_zero]
    have hS1_c (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) :
        c2cLM m (cT M) = c2cLM m M := (hEntryS M hM).2.2.2.2.1
    have hS1_f (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) :
        c2fLM m (cT M) = c2fLM m M := (hEntryS M hM).2.2.2.2.2.2.1
    have hg0₁ : ∀ M ∈ S₁, c2gLM m M = 0 := by
      rintro _ ⟨M, hM, rfl⟩; exact (hEntryS M hM).2.2.2.2.2.2.2.trans (hg0 M hM)
    have ha0₁ : ∀ M ∈ S₁, c2aLM m M 0 = 0 := by
      rintro _ ⟨M, hM, rfl⟩
      change c2aLM m (cT M) 0 = 0; rw [hS1_a M hM]; exact ha0 M hM
    have hb0₁ : ∀ M ∈ S₁, ∀ i : Fin m, i ≠ 0 → c2bLM m M i = 0 := by
      rintro _ ⟨M, hM, rfl⟩ i hi
      change c2bLM m (cT M) i = 0; rw [hS1_b M hM i]; simp [hi]
    have hct₁ : ∀ M ∈ S₁, c2ct1bLM r rf M = κ * c2vLM m M 0 := by
      rintro _ ⟨M, hM, rfl⟩
      change c2ct1bLM r rf (cT M) = κ * c2vLM m (cT M) 0
      rw [c2ct1bLM_apply, hS1_a M hM, hS1_c M hM, hS1_f M hM, hS1_v0 M hM,
        ← c2ct1bLM_apply, hctEq M hM]
    let A' : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := fun j => cT (A j)
    have hA'S (j : Fin m) : A' j ∈ S₁ := mem_map_of_mem (hAS j)
    have hA'nz (j : Fin m) (hj : j ≠ 0) :
        c2aLM m (A' j) = Pi.single j 1 ∧ c2fLM m (A' j) = 0 :=
      ⟨(hS1_a _ (hAS j)).trans (hAnz j hj).1, (hS1_f _ (hAS j)).trans (hAnz j hj).2⟩
    have hA'0a : c2aLM m (A' 0) = 0 := (hS1_a _ (hAS 0)).trans hA0a
    have hA'0f : c2fLM m (A' 0) = 1 := (hS1_f _ (hAS 0)).trans hA0f
    have hA'c (j : Fin m) : c2cLM m (A' j) = c2cLM m (A j) := hS1_c _ (hAS j)
    let Mb₁ := cT Mb
    have hMb₁S : Mb₁ ∈ S₁ := mem_map_of_mem hMbS
    have hMb₁b0 : c2bLM m Mb₁ 0 = 1 := by
      dsimp only [Mb₁]; rw [hS1_b Mb hMbS 0]; simp [hMbb0]
    choose V' hV'S hV'v using fun j : Fin m => hStd₁.v_surj (Pi.single j 1)
    have hrEq : (fun j => if j = 0 then 0 else c2cLM m (A' j)) = r := funext fun j => by
      simp [r, hA'c]
    have hrfEq : c2cLM m (A' 0) = rf := hA'c 0
    suffices hRes₁ : ∃ Z ∈ (S₁ * S₁ : Submodule ℂ _), IsUnit Z by
      obtain ⟨Z, hZ, hZu⟩ := hRes₁
      obtain ⟨Z₀, hZ0, rfl⟩ := mem_map.mp ((Submodule.map_mul S S cT.toAlgHom).symm ▸ hZ)
      exact ⟨Z₀, hZ0, by simpa using hZu.map cT.symm.toAlgHom.toMonoidHom⟩
    rw [← hrEq, ← hrfEq] at hct₁
    by_cases hB1 : ∃ N ∈ S₁, c2bLM m N 0 +
        κ * (c2dLM m N - ∑ j : Fin m, c2vLM m N j * c2dLM m (V' j)) ≠ 0
    · obtain ⟨N, hNS, hPsi⟩ := hB1
      exact exists_isUnit_mem_sq_of_witness_ne_zero hStd₁ hg0₁ ha0₁ hb0₁ hA'S hA'nz hA'0a hA'0f
        hKappa hct₁ hMb₁S hMb₁b0 hV'S hV'v hNS hPsi
    · push Not at hB1
      exact exists_isUnit_mem_sq_of_witness_eq_zero hStd₁ hg0₁ ha0₁ hA'S hA'nz hA'0a hA'0f
        hKappa hct₁ hMb₁S hMb₁b0 hV'S hV'v hB1

/-- **`S^2` invertibility for `dim â(S) ≥ m` (`m ≥ 3`)**: any irreducible `S ≤ M_{m+2}(ℂ)`
with `CodimTwoStd S` and `m ≤ dim â(S)` has an invertible element in `S^2`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_mem_sq_of_codimTwoStd_dim_ahat_ge {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hIrred : ∀ U : Submodule ℂ (Fin (m + 2) → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hStd : CodimTwoStd S) (hGe : m ≤ finrank ℂ (S.map (c2ahatLM m))) :
    ∃ Z ∈ (S * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)), IsUnit Z := by
  have hLe : finrank ℂ (S.map (c2ahatLM m)) ≤ m + 1 := by
    calc finrank ℂ (S.map (c2ahatLM m)) ≤ finrank ℂ (Fin (m + 1) → ℂ) :=
          Submodule.finrank_le _
      _ = m + 1 := Module.finrank_fin_fun ℂ
  rcases (by omega : finrank ℂ (S.map (c2ahatLM m)) = m + 1 ∨
      finrank ℂ (S.map (c2ahatLM m)) = m) with hFull | hEqM
  · exact exists_isUnit_mem_sq_of_codimTwoStd_dim_ahat_full hm hIrred hStd hFull
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk : 2 ≤ k := by omega
    obtain ⟨P, Pinv, hPPi, hPiP, hStd', ha0', A, hAS, hAnz, hA0a, hA0f⟩ :=
      exists_conj_dim_ahat_eq_m_std hStd hEqM
    let c := conjByMat P Pinv hPPi hPiP
    let S' := S.map c.toAlgHom.toLinearMap
    suffices hRes : ∃ Z ∈ (S' * S' : Submodule ℂ _), IsUnit Z by
      obtain ⟨Z, hZ, hZu⟩ := hRes
      obtain ⟨Z₀, hZ0, rfl⟩ := mem_map.mp ((Submodule.map_mul S S c.toAlgHom).symm ▸ hZ)
      exact ⟨Z₀, hZ0, by simpa using hZu.map c.symm.toAlgHom.toMonoidHom⟩
    by_cases hNg : ∃ Ng ∈ S', c2fLM (k + 1) Ng = 0 ∧ c2gLM (k + 1) Ng = 1
    · obtain ⟨Ng, hNgS, hNgf, hNgg⟩ := hNg
      exact exists_isUnit_mem_sq_dim_ahat_m_fg_two hk hStd' ha0' hAS hAnz hA0a hA0f hNgS
        hNgf hNgg
    · have hgProp (M : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ) (hM : M ∈ S') :
          c2gLM (k + 1) M = c2gLM (k + 1) (A 0) * c2fLM (k + 1) M := by
        let N := M - c2fLM (k + 1) M • A 0
        have hNS : N ∈ S' := S'.sub_mem hM (S'.smul_mem _ (hAS 0))
        have hNf : c2fLM (k + 1) N = 0 := by
          dsimp only [N]; rw [map_sub, map_smul, hA0f]; simp
        have hNg0 : c2gLM (k + 1) N = 0 := by_contra fun hne =>
          hNg ⟨(c2gLM (k + 1) N)⁻¹ • N, S'.smul_mem _ hNS, by simp [hNf],
            inv_mul_cancel₀ hne⟩
        simp only [N, map_sub, map_smul, smul_eq_mul] at hNg0; linear_combination hNg0
      let u : Fin (k + 1 + 1) → ℂ := fun i =>
        if (i : ℕ) = k + 1 then -c2gLM (k + 1) (A 0) else 0
      have h1 := c2ShearMat_mul_neg u; have h2 := mul_eq_one_comm.mp h1
      let c₁ := conjByMat (c2ShearMat u) (c2ShearMat (-u)) h1 h2
      let S₁ := S'.map c₁.toAlgHom.toLinearMap
      have hStd₁ := c2ShearConj_codimTwoStd hStd' u
      have hEnt (M : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ) (hM : M ∈ S') :=
        c2ShearConj_entry u (fun r l hr => hStd'.zero_left_ne_W hM hr l)
      have hg0₁ : ∀ M ∈ S₁, c2gLM (k + 1) M = 0 := by
        rintro _ ⟨M, hM, rfl⟩
        change c2gLM (k + 1) (c2ShearMat (-u) * M * c2ShearMat u) = 0
        rw [(hEnt M hM).2.2.2.2.2.2, hgProp M hM]; simp [u]
      have hS1_a (M : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ) (hM : M ∈ S') :
          c2aLM (k + 1) (c₁ M) = c2aLM (k + 1) M := funext fun i => by
        change c2aLM (k + 1) (c2ShearMat (-u) * M * c2ShearMat u) i = c2aLM (k + 1) M i
        rw [(hEnt M hM).2.2.2.1 i]; simp [u, show (i : ℕ) ≠ k + 1 by omega]
      have ha0₁ : ∀ M ∈ S₁, c2aLM (k + 1) M 0 = 0 := by
        rintro _ ⟨M, hM, rfl⟩
        change c2aLM (k + 1) (c₁ M) 0 = 0; rw [hS1_a M hM]; exact ha0' M hM
      obtain ⟨Z, hZ, hZu⟩ := exists_isUnit_mem_sq_dim_ahat_m_g_zero hStd₁ hg0₁ ha0₁
        (fun j => mem_map_of_mem (hAS j))
        (fun j hj => ⟨(hS1_a _ (hAS j)).trans (hAnz j hj).1,
          (hEnt _ (hAS j)).2.2.1.trans (hAnz j hj).2⟩)
        ((hS1_a _ (hAS 0)).trans hA0a) ((hEnt _ (hAS 0)).2.2.1.trans hA0f)
      obtain ⟨Z₀, hZ0, rfl⟩ :=
        mem_map.mp ((Submodule.map_mul S' S' c₁.toAlgHom).symm ▸ hZ)
      exact ⟨Z₀, hZ0, by simpa using hZu.map c₁.symm.toAlgHom.toMonoidHom⟩

/-- **Word expansion for high-`â` codimension-2 compressed subspaces (`m ≥ 3`)**: every
irreducible `S ≤ M_{m+2}(ℂ)` in `CodimTwoStd` normal form with `m ≤ dim â(S)` satisfies
`HasWordExpansion S`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_codimTwoStd_dim_ahat_ge {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hIrred : ∀ U : Submodule ℂ (Fin (m + 2) → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hStd : CodimTwoStd S) (hGe : m ≤ finrank ℂ (S.map (c2ahatLM m))) :
    HasWordExpansion S := by
  obtain ⟨G, hG, hGu⟩ := exists_isUnit_mem_sq_of_codimTwoStd_dim_ahat_ge hm hIrred hStd hGe
  refine hasWordExpansion_of_unit_mem_pow (q := 2) (by omega) (by rwa [sq]) hGu ?_
  intro p hp hp2 K hKS
  rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
  · rw [wordExpand_one]
  · rw [wordExpand_two]
    exact finrank_le_mul_add_mul_of_codimTwoStd (by omega) hStd hKS

end Matrix
