/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedNormForm
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoHighAhatFullA
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.RingTheory.PiTensorProduct
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoDetPerturb
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularLowRank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Full-`â` (`dim â(S) = m + 1`) invertible-square theorem for `(m, 1)`-compressed subspaces

Completes the `dim â(S) = m + 1` (`m ≥ 3`, `d = m + 2 ≥ 5`) invertible-square branch for
irreducible `(m, 1)`-compressed subspaces in `CodimTwoStd` normal form, feeding
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.exists_isUnit_mem_sq_dim_ahat_full_d_zero`: `g ≡ 0, d ≡ 0`, `v(ker f) ⊥ b(S)`.
2. `Matrix.exists_isUnit_mem_sq_dim_ahat_full_b_prop_f`: `g ≡ 0, b = f • b(Af), d(Af) = 0`.
3. `Matrix.exists_isUnit_mem_sq_of_codimTwoStd_dim_ahat_full`: irreducible `S ≤ M_{m+2}(ℂ)`
   (`m ≥ 3`) with `CodimTwoStd S` and `dim â(S) = m + 1` satisfies `∃ Z ∈ S^2, IsUnit Z`.

**Scope restriction (full-`â` codimension-2 invertible-square theorem):** Supplies the
`dim â(S) = m + 1` invertible-square theorem (`m ≥ 3`, `d ≥ 5`); see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (mem_map mem_map_of_mem mul_mem_mul)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

namespace Matrix

private lemma succAbove_idxW_inl {m : ℕ} (i : Fin m) :
    (idxW m).succAbove (Fin.castAdd 1 i) = castM i := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (by exact i.isLt)]; rfl

private lemma succAbove_idxW_inr {m : ℕ} :
    (idxW m).succAbove (Fin.natAdd m (0 : Fin 1)) = idxE m := by
  rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
  exact Fin.ext (by simp)

private lemma succAbove_idxE_inl {m : ℕ} (j : Fin m) :
    (idxE m).succAbove (Fin.castAdd 1 j) = castM j := by
  rw [show idxE m = Fin.last (m + 1) from Fin.ext rfl, Fin.succAbove_last]; rfl

private lemma succAbove_idxE_inr {m : ℕ} :
    (idxE m).succAbove (Fin.natAdd m (0 : Fin 1)) = idxW m := by
  rw [show idxE m = Fin.last (m + 1) from Fin.ext rfl, Fin.succAbove_last]
  exact Fin.ext (by simp)

/-- The minor obtained by deleting row `idxW` and column `idxE`, written in blocks. -/
private lemma submatrix_succAbove_eq_fromBlocks {m : ℕ} (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    (Z.submatrix (idxW m).succAbove (idxE m).succAbove).submatrix
        (finSumFinEquiv (m := m) (n := 1)) (finSumFinEquiv (m := m) (n := 1)) =
      Matrix.fromBlocks (Matrix.of fun i j => Z (castM i) (castM j))
        (Matrix.of fun i _ => Z (castM i) (idxW m)) (Matrix.of fun _ j => Z (idxE m) (castM j))
        (Matrix.of fun _ _ => Z (idxE m) (idxW m)) := by
  ext (i | i) (j | j)
  · simp [succAbove_idxW_inl, succAbove_idxE_inl]
  · fin_cases j; simp [succAbove_idxW_inl, succAbove_idxE_inr]
  · fin_cases i; simp [succAbove_idxW_inr, succAbove_idxE_inl]
  · fin_cases i; fin_cases j; simp [succAbove_idxW_inr, succAbove_idxE_inr]

private lemma colE_zero_of_d_g_zero {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    {M N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hM : M ∈ S)
    (hNd : c2dLM m N = 0) (hNg : c2gLM m N = 0) {i : Fin (m + 2)} (hi : i ≠ idxW m) :
    (M * N) i (idxE m) = 0 := by
  rcases (by omega : (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1) with h1 | h2 | h3
  · have hTop (j : Fin m) : M i (castM j) = 0 := by
      have h := hStd.zero_topLeft M hM ⟨i.val, h1⟩ j
      rwa [show castM ⟨i.val, h1⟩ = i from Fin.ext rfl] at h
    rw [Matrix.mul_apply, sum_fin_add_two]
    simp [hTop, show N (idxW m) (idxE m) = 0 from hNd, show N (idxE m) (idxE m) = 0 from hNg]
  · exact absurd (Fin.ext h2) hi
  · rw [show i = idxE m from Fin.ext h3]
    simp [Matrix.mul_apply, sum_fin_add_two, hStd.zero_botLeft M hM,
      show N (idxW m) (idxE m) = 0 from hNd, show N (idxE m) (idxE m) = 0 from hNg]

/-- Determinant of the identity plus `e_{j₀} wᵀ`, bordered by a column `u`, the row `e_{i₀}ᵀ` with
`i₀ ≠ j₀`, and the corner `c`. -/
private lemma det_fromBlocks_one_add_single {m : ℕ} {i₀ j₀ : Fin m} (hij : i₀ ≠ j₀)
    (w u : Fin m → ℂ)
    (c : ℂ) :
    (Matrix.fromBlocks (1 + Matrix.of fun r j => (Pi.single j₀ (1 : ℂ) : Fin m → ℂ) r * w j)
      (Matrix.of fun i (_ : Fin 1) => u i)
      (Matrix.of fun (_ : Fin 1) j => (Pi.single i₀ (1 : ℂ) : Fin m → ℂ) j)
      (Matrix.of fun _ _ => c)).det = (1 + w j₀) * (c - u i₀) := by
  let A : Matrix (Fin m) (Fin m) ℂ :=
    1 + Matrix.of fun r j => (Pi.single j₀ (1 : ℂ) : Fin m → ℂ) r * w j
  let R : Matrix (Fin 1) (Fin m) ℂ := Matrix.of fun _ j => (Pi.single i₀ (1 : ℂ) : Fin m → ℂ) j
  let U : Matrix (Fin m) (Fin 1) ℂ := Matrix.of fun i _ => u i
  let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => c
  change (Matrix.fromBlocks A U R D).det = _
  have hRA : R * A = R := by
    rw [Matrix.mul_add, Matrix.mul_one, add_eq_left]
    ext i j
    simp [R, Matrix.mul_apply, Pi.single_apply, hij.symm]
  have hE : Matrix.fromBlocks 1 0 (-R) 1 * Matrix.fromBlocks A U R D =
      Matrix.fromBlocks A U 0 (D - R * U) := by
    rw [Matrix.fromBlocks_multiply]
    simp [hRA, sub_eq_neg_add]
  have hdet := congrArg Matrix.det hE
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul,
    one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one] at hdet
  have hA : A = 1 + (Matrix.of fun r (_ : Fin 1) => (Pi.single j₀ (1 : ℂ) : Fin m → ℂ) r) *
      Matrix.of fun (_ : Fin 1) j => w j := by
    ext r j; simp [A, Matrix.mul_apply]
  rw [hdet]
  congr 1
  · rw [hA, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
    simp [Matrix.mul_apply, Pi.single_apply]
  · simp [D, R, U, Matrix.mul_apply, Pi.single_apply]

/-- Entries of a product `M * N` of elements of `S` outside the row `idxW` and the last column. -/
private lemma mul_entries_of_codimTwoStd {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    {M N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hM : M ∈ S) (hN : N ∈ S) :
    (∀ r c : Fin m, (M * N) (castM r) (castM c) = c2aLM m M r * c2vLM m N c) ∧
    (∀ r : Fin m, (M * N) (castM r) (idxW m) =
      c2aLM m M r * c2cLM m N + c2bLM m M r * c2fLM m N) ∧
    (∀ c : Fin m, (M * N) (idxE m) (castM c) = c2fLM m M * c2vLM m N c) ∧
    (M * N) (idxE m) (idxW m) = c2fLM m M * c2cLM m N + c2gLM m M * c2fLM m N := by
  have h := c2LeftRowOp_mul_prod hStd 0 0 hM hN
  have hr (r : Fin m) : castM r ≠ idxW m := by simp [Fin.ext_iff]; omega
  have hE : idxE m ≠ idxW m := by simp [Fin.ext_iff]
  refine ⟨fun r c => ?_, fun r => ?_, fun c => ?_, ?_⟩
  · rw [← h.1, c2LeftRowOp_mul_apply, ite_eq_right (hr r)]
  · rw [← h.2.1, c2LeftRowOp_mul_apply, ite_eq_right (hr r)]
  · rw [← h.2.2.2.2.2.2.1, c2LeftRowOp_mul_apply, ite_eq_right hE]
  · rw [← h.2.2.2.2.2.2.2.1, c2LeftRowOp_mul_apply, ite_eq_right hE]

/-- For `g ≡ 0` and `d ≡ 0`, an element of `S^2` with invertible `(idxW, idxE)` minor can be changed
by a multiple of `Af * Mb` into a unit of `S^2`. -/
private lemma exists_isUnit_mem_sq_of_minor_ne_zero {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    (hg0 : ∀ M ∈ S, c2gLM m M = 0) (hd0 : ∀ M ∈ S, c2dLM m M = 0)
    {Af Mb : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hAfS : Af ∈ S) (hMbS : Mb ∈ S)
    (hMbb : c2bLM m Mb ≠ 0)
    (hVb0 : ∀ M ∈ S, ∀ N ∈ S,
      c2vLM m M ⬝ᵥ c2bLM m N = c2fLM m M * (c2vLM m Af ⬝ᵥ c2bLM m N))
    {Z₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hZ1S : Z₁ ∈ (S * S : Submodule ℂ _))
    (hMinor : (Z₁.submatrix (idxW m).succAbove (idxE m).succAbove).det ≠ 0) :
    ∃ Z ∈ (S * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)), IsUnit Z := by
  have hKappaNe : c2vLM m Af ⬝ᵥ c2bLM m Mb ≠ 0 := by
    intro h0
    obtain ⟨M, hMS, hMv⟩ := hStd.v_surj (fun i => star (c2bLM m Mb i))
    have h := hVb0 M hMS Mb hMbS; rw [h0, mul_zero, hMv] at h
    apply hMbb; ext i
    have hSum : ∑ j : Fin m, Complex.normSq (c2bLM m Mb j) = 0 := by
      have hr := congrArg Complex.re h
      simp only [dotProduct, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.zero_re] at hr
      simpa only [Complex.normSq_apply] using hr
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp
        hSum i (Finset.mem_univ i))
  have hColEZero (X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
      (hX : X ∈ (S * S : Submodule ℂ _)) (i : Fin (m + 2)) (hi : i ≠ idxW m) :
      X i (idxE m) = 0 := by
    refine Submodule.mul_induction_on hX (fun M hM N hN =>
      colE_zero_of_d_g_zero hStd hM (hd0 N hN) (hg0 N hN) hi) (fun A B hA hB => by simp [hA, hB])
  have hAfMb_we : (Af * Mb) (idxW m) (idxE m) = c2vLM m Af ⬝ᵥ c2bLM m Mb := by
    simp [Matrix.mul_apply, sum_fin_add_two, show Mb (idxW m) (idxE m) = 0 from hd0 Mb hMbS,
      show Mb (idxE m) (idxE m) = 0 from hg0 Mb hMbS, dotProduct]
  let pE := linPolyC (Z₁ (idxW m) (idxE m)) (c2vLM m Af ⬝ᵥ c2bLM m Mb)
  let pM := polyDetLinear ((Af * Mb).submatrix (idxW m).succAbove (idxE m).succAbove)
    (Z₁.submatrix (idxW m).succAbove (idxE m).succAbove)
  obtain ⟨s, hs⟩ := exists_forall_eval_ne_zero Finset.univ ![pE, pM] (fun i _ => by
    fin_cases i
    · exact linPolyC_ne_zero_right _ hKappaNe
    · exact polyDetLinear_ne_zero_of_isUnit_right _
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hMinor)))
  let Z := Z₁ + s • (Af * Mb)
  have hZS : Z ∈ (S * S : Submodule ℂ _) :=
    (S * S).add_mem hZ1S ((S * S).smul_mem s (mul_mem_mul hAfS hMbS))
  refine ⟨Z, hZS, (Matrix.isUnit_iff_isUnit_det Z).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  refine det_ne_zero_of_single_col (idxW m) (idxE m) (hColEZero Z hZS) ?_ ?_
  · have hEq : Z (idxW m) (idxE m) =
        Z₁ (idxW m) (idxE m) + c2vLM m Af ⬝ᵥ c2bLM m Mb * s := by
      simp [Z, hAfMb_we, mul_comm]
    rw [hEq]; simpa [pE] using hs 0 (Finset.mem_univ 0)
  · have hEq : Z.submatrix (idxW m).succAbove (idxE m).succAbove =
        s • (Af * Mb).submatrix (idxW m).succAbove (idxE m).succAbove +
        Z₁.submatrix (idxW m).succAbove (idxE m).succAbove := by
      rw [show Z = s • (Af * Mb) + Z₁ from add_comm _ _]; rfl
    rw [hEq]; simpa [pM, polyDetLinear_eval] using hs 1 (Finset.mem_univ 1)

/-- Branch C2 (`g ≡ 0, d ≡ 0`, `∃ Mb ∈ ker f, b Mb ≠ 0`, `v(ker f) ⊥ b(S)`). -/
theorem exists_isUnit_mem_sq_dim_ahat_full_d_zero {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    (hg0 : ∀ M ∈ S, c2gLM m M = 0) (hd0 : ∀ M ∈ S, c2dLM m M = 0)
    {A V : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hAS : ∀ j, A j ∈ S) (hAa : ∀ j, c2aLM m (A j) = Pi.single j 1)
    (hAf : ∀ j, c2fLM m (A j) = 0)
    (hVS : ∀ j, V j ∈ S) (hVv : ∀ j, c2vLM m (V j) = Pi.single j 1)
    {Af Mb : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hAfS : Af ∈ S) (hAfa : c2aLM m Af = 0) (hAff : c2fLM m Af = 1)
    (hMbS : Mb ∈ S) (hMbf : c2fLM m Mb = 0) (hMbb : c2bLM m Mb ≠ 0)
    (hVB0 : ∀ M ∈ S, c2fLM m M = 0 → ∀ N ∈ S, c2vLM m M ⬝ᵥ c2bLM m N = 0) :
    ∃ Z ∈ (S * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)), IsUnit Z := by
  let Z₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ j : Fin m, A j * V j
  have hZ0S : Z₀ ∈ (S * S : Submodule ℂ _) :=
    Submodule.sum_mem _ fun j _ => mul_mem_mul (hAS j) (hVS j)
  obtain ⟨hZ0_tl, hZ0_el, hZ0_ew⟩ :
      (∀ i j : Fin m, Z₀ (castM i) (castM j) = if i = j then 1 else 0) ∧
      (∀ j : Fin m, Z₀ (idxE m) (castM j) = 0) ∧
      ((∀ j : Fin m, c2gLM m (A j) = 0) → Z₀ (idxE m) (idxW m) = 0) :=
    c2ProdSum_entries hStd hAS hAa hAf hVS hVv
  have hVb0 (M N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) (hN : N ∈ S) :
      c2vLM m M ⬝ᵥ c2bLM m N = c2fLM m M * (c2vLM m Af ⬝ᵥ c2bLM m N) := by
    have h0 := hVB0 (M - c2fLM m M • Af) (S.sub_mem hM (S.smul_mem _ hAfS))
      (by rw [map_sub, map_smul, hAff]; simp) N hN
    simp only [map_sub, map_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul] at h0
    linear_combination h0
  have hFinish {Z₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hZ1S : Z₁ ∈ (S * S : Submodule ℂ _))
      (hMinor : (Z₁.submatrix (idxW m).succAbove (idxE m).succAbove).det ≠ 0) :
      ∃ Z ∈ (S * S : Submodule ℂ _), IsUnit Z :=
    exists_isUnit_mem_sq_of_minor_ne_zero hStd hg0 hd0 hAfS hMbS hMbb
      (fun M hM N hN => hVb0 M N hM hN) hZ1S hMinor
  let e1 := finSumFinEquiv (m := m) (n := 1)
  have hAfV_entries (i₀ : Fin m) :
      (∀ r c : Fin m, (Af * V i₀) (castM r) (castM c) = 0) ∧
      (∀ r : Fin m, (Af * V i₀) (castM r) (idxW m) = c2bLM m Af r * c2fLM m (V i₀)) ∧
      (∀ c : Fin m, (Af * V i₀) (idxE m) (castM c) =
        (Pi.single i₀ (1 : ℂ) : Fin m → ℂ) c) ∧
      (Af * V i₀) (idxE m) (idxW m) = c2cLM m (V i₀) := by
    have h := mul_entries_of_codimTwoStd hStd hAfS (hVS i₀)
    exact ⟨fun r c => by rw [h.1, hAfa, Pi.zero_apply, zero_mul],
      fun r => by rw [h.2.1, hAfa, Pi.zero_apply, zero_mul, zero_add],
      fun c => by rw [h.2.2.1, hAff, one_mul, hVv],
      by rw [h.2.2.2, hAff, one_mul, hg0 Af hAfS, zero_mul, add_zero]⟩
  have hMAf {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hM : M ∈ S) (hMf : c2fLM m M = 0) :
      (∀ r : Fin m, (M * Af) (castM r) (idxW m) = c2aLM m M r * c2cLM m Af + c2bLM m M r) ∧
      (∀ c : Fin m, (M * Af) (idxE m) (castM c) = 0) ∧ (M * Af) (idxE m) (idxW m) = 0 := by
    have h := mul_entries_of_codimTwoStd hStd hM hAfS
    exact ⟨fun r => by rw [h.2.1, hAff, mul_one], fun c => by rw [h.2.2.1, hMf, zero_mul],
      by rw [h.2.2.2, hMf, hg0 M hM, zero_mul, zero_mul, add_zero]⟩
  let M₀ := Mb - ∑ j : Fin m, c2aLM m Mb j • A j
  have hM0S : M₀ ∈ S := S.sub_mem hMbS (Submodule.sum_mem S fun j _ => S.smul_mem _ (hAS j))
  have hM0a : c2aLM m M₀ = 0 := funext fun i => by
    dsimp only [M₀]; rw [map_sub, map_sum]; simp [hAa, Pi.single_apply]
  have hM0f : c2fLM m M₀ = 0 := by
    dsimp only [M₀]; rw [map_sub, map_sum]; simp [hMbf, hAf]
  by_cases hM0b : c2bLM m M₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, c2bLM m M₀ i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hM0b (funext h)
    let q0 : Fin m → ℂ := fun i => (Z₀ + Af * V i₀) (castM i) (idxW m)
    let pS := linPolyC (c2cLM m (V i₀) - q0 i₀) (-c2bLM m M₀ i₀)
    obtain ⟨s, hs⟩ := exists_forall_eval_ne_zero Finset.univ ![pS]
      (fun i _ => by fin_cases i; exact linPolyC_ne_zero_right _ (neg_ne_zero.mpr hi₀))
    let Z₁ := Z₀ + Af * V i₀ + s • (M₀ * Af)
    refine hFinish (Z₁ := Z₁) ((S * S).add_mem ((S * S).add_mem hZ0S (mul_mem_mul hAfS (hVS i₀)))
      ((S * S).smul_mem s (mul_mem_mul hM0S hAfS))) ?_
    rw [← Matrix.det_submatrix_equiv_self e1]
    have hBlk : (Z₁.submatrix (idxW m).succAbove (idxE m).succAbove).submatrix e1 e1 =
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ)
          (Matrix.of fun i _ => q0 i + s * c2bLM m M₀ i)
          (Matrix.of fun _ j => (Pi.single i₀ (1 : ℂ) : Fin m → ℂ) j)
          (Matrix.of fun _ _ => c2cLM m (V i₀)) := by
      have hM0Af_tl (r c : Fin m) : (M₀ * Af) (castM r) (castM c) = 0 := by
        rw [(mul_entries_of_codimTwoStd hStd hM0S hAfS).1, hM0a, Pi.zero_apply, zero_mul]
      have hM0Af_tw (r : Fin m) : (M₀ * Af) (castM r) (idxW m) = c2bLM m M₀ r := by
        rw [(hMAf hM0S hM0f).1, hM0a, Pi.zero_apply, zero_mul, zero_add]
      have hM0Af_el := (hMAf hM0S hM0f).2.1
      have hM0Af_ew := (hMAf hM0S hM0f).2.2
      rw [submatrix_succAbove_eq_fromBlocks]
      congr 1 <;> ext i j
      · simp [Z₁, hZ0_tl, (hAfV_entries i₀).1, hM0Af_tl, Matrix.one_apply]
      · simp [Z₁, q0, hM0Af_tw]
      · simp [Z₁, hZ0_el, (hAfV_entries i₀).2.2.1, hM0Af_el]
      · simp [Z₁, hZ0_ew (fun l => hg0 _ (hAS l)), (hAfV_entries i₀).2.2.2, hM0Af_ew]
    rw [hBlk, Matrix.det_fromBlocks_one₁₁, Matrix.det_fin_one]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Pi.single_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hGoal : c2cLM m (V i₀) - (q0 i₀ + s * c2bLM m M₀ i₀) =
        (c2cLM m (V i₀) - q0 i₀) + -c2bLM m M₀ i₀ * s := by ring
    rw [hGoal]; simpa [pS] using hs 0 (Finset.mem_univ 0)
  · push Not at hM0b
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, c2bLM m (A j₀) ≠ 0 := by
      by_contra h; push Not at h
      have hEq : c2bLM m M₀ = c2bLM m Mb - ∑ j, c2aLM m Mb j • c2bLM m (A j) := by
        dsimp only [M₀]; rw [map_sub, map_sum]; simp
      rw [hM0b] at hEq; exact hMbb (by simpa [h] using hEq.symm)
    by_cases hOff : ∃ i₀ : Fin m, i₀ ≠ j₀ ∧ c2bLM m (A j₀) i₀ ≠ 0
    · obtain ⟨i₀, hi0ne, hi0b⟩ := hOff
      let q0 : Fin m → ℂ := fun i => (Z₀ + Af * V i₀) (castM i) (idxW m)
      let p1 := linPolyC 1 (c2vLM m Af j₀)
      let p2 := linPolyC (c2cLM m (V i₀) - q0 i₀) (-c2bLM m (A j₀) i₀)
      obtain ⟨s, hs⟩ := exists_forall_eval_ne_zero Finset.univ ![p1, p2] (fun i _ => by
        fin_cases i
        · exact linPolyC_ne_zero_left one_ne_zero _
        · exact linPolyC_ne_zero_right _ (neg_ne_zero.mpr hi0b))
      let Z₁ := Z₀ + Af * V i₀ + s • (A j₀ * Af)
      refine hFinish (Z₁ := Z₁) ((S * S).add_mem ((S * S).add_mem hZ0S (mul_mem_mul hAfS (hVS i₀)))
        ((S * S).smul_mem s (mul_mem_mul (hAS j₀) hAfS))) ?_
      rw [← Matrix.det_submatrix_equiv_self e1]
      have hAjAf_tl (r c : Fin m) : (A j₀ * Af) (castM r) (castM c) =
          (Pi.single j₀ (1 : ℂ) : Fin m → ℂ) r * c2vLM m Af c := by
        rw [(mul_entries_of_codimTwoStd hStd (hAS j₀) hAfS).1, hAa j₀]
      have hAjAf_tw : (A j₀ * Af) (castM i₀) (idxW m) = c2bLM m (A j₀) i₀ := by
        rw [(hMAf (hAS j₀) (hAf j₀)).1, hAa j₀, Pi.single_eq_of_ne hi0ne, zero_mul, zero_add]
      have hBlk : (Z₁.submatrix (idxW m).succAbove (idxE m).succAbove).submatrix e1 e1 =
          Matrix.fromBlocks
            (1 + Matrix.of fun r c =>
              (Pi.single j₀ (1 : ℂ) : Fin m → ℂ) r * (s * c2vLM m Af c))
            (Matrix.of fun i _ => q0 i + s * (A j₀ * Af) (castM i) (idxW m))
            (Matrix.of fun _ j => (Pi.single i₀ (1 : ℂ) : Fin m → ℂ) j)
            (Matrix.of fun _ _ => c2cLM m (V i₀)) := by
        rw [submatrix_succAbove_eq_fromBlocks]
        congr 1 <;> ext i j
        · simp only [Matrix.of_apply, Z₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZ0_tl,
            (hAfV_entries i₀).1, hAjAf_tl, Matrix.one_apply]
          ring
        · simp [Z₁, hZ0_el, (hAfV_entries i₀).2.2.1, (hMAf (hAS j₀) (hAf j₀)).2.1]
        · simp [Z₁, hZ0_ew (fun l => hg0 _ (hAS l)), (hAfV_entries i₀).2.2.2,
            (hMAf (hAS j₀) (hAf j₀)).2.2]
      rw [hBlk, det_fromBlocks_one_add_single hi0ne, hAjAf_tw]
      refine mul_ne_zero ?_ ?_
      · simpa [p1, mul_comm] using hs 0 (Finset.mem_univ 0)
      · have h2 : (c2cLM m (V i₀) - q0 i₀) + -c2bLM m (A j₀) i₀ * s ≠ 0 := by
          simpa [p2] using hs 1 (Finset.mem_univ 1)
        exact fun h0 => h2 (by linear_combination h0)
    · push Not at hOff
      have hbj0 : c2bLM m (A j₀) j₀ ≠ 0 := fun h0 => hj₀ (funext fun i => by
        by_cases hij : i = j₀
        · exact hij ▸ h0
        · exact hOff i hij)
      have hdot (x : Fin m → ℂ) : x ⬝ᵥ c2bLM m (A j₀) = x j₀ * c2bLM m (A j₀) j₀ := by
        rw [dotProduct, Finset.sum_eq_single j₀ (fun i _ hi => by rw [hOff i hi, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)]
      have hrel (j : Fin m) :
          (Pi.single j (1 : ℂ) : Fin m → ℂ) j₀ = c2fLM m (V j) * c2vLM m Af j₀ := by
        have h := hVb0 (V j) (A j₀) (hVS j) (hAS j₀)
        rw [hVv j, hdot, hdot, ← mul_assoc] at h
        exact mul_right_cancel₀ hbj0 h
      have hK'ne : c2vLM m Af j₀ ≠ 0 := fun h0 => by
        have h := hrel j₀
        rw [Pi.single_eq_same, h0, mul_zero] at h; exact one_ne_zero h
      have hfV (j : Fin m) : c2fLM m (V j) = if j = j₀ then (c2vLM m Af j₀)⁻¹ else 0 := by
        rw [(eq_mul_inv_iff_mul_eq₀ hK'ne).mpr (hrel j).symm]
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      have hq0_j0 : Z₀ (castM j₀) (idxW m) =
          c2cLM m (V j₀) + c2bLM m (A j₀) j₀ * (c2vLM m Af j₀)⁻¹ := by
        simp only [Z₀, Matrix.sum_apply]
        rw [Finset.sum_eq_single j₀ (fun l _ hl => by
          rw [(mul_entries_of_codimTwoStd hStd (hAS l) (hVS l)).2.1, hAa, hfV,
            Pi.single_eq_of_ne hl.symm, ite_eq_right hl, zero_mul, mul_zero, add_zero])
          (fun h => absurd (Finset.mem_univ _) h),
          (mul_entries_of_codimTwoStd hStd (hAS j₀) (hVS j₀)).2.1, hAa, hfV, Pi.single_eq_same,
          one_mul, ite_eq_left rfl]
      let pT := linPolyC (-c2bLM m Af j₀ * (c2vLM m Af j₀)⁻¹)
        (-c2bLM m (A j₀) j₀ * (c2vLM m Af j₀)⁻¹)
      obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero Finset.univ ![Polynomial.X, pT]
        (fun i _ => by
          fin_cases i
          · exact Polynomial.X_ne_zero
          · exact linPolyC_ne_zero_right _
              (mul_ne_zero (neg_ne_zero.mpr hbj0) (inv_ne_zero hK'ne)))
      have ht0 : t ≠ 0 := by simpa using ht 0 (Finset.mem_univ 0)
      let Z₁ := t • Z₀ + Af * V j₀
      refine hFinish (Z₁ := Z₁) ((S * S).add_mem ((S * S).smul_mem t hZ0S)
        (mul_mem_mul hAfS (hVS j₀))) ?_
      rw [← Matrix.det_submatrix_equiv_self e1]
      have hBlk : (Z₁.submatrix (idxW m).succAbove (idxE m).succAbove).submatrix e1 e1 =
          Matrix.fromBlocks (t • (1 : Matrix (Fin m) (Fin m) ℂ))
            (Matrix.of fun i _ => t * Z₀ (castM i) (idxW m) +
              c2bLM m Af i * c2fLM m (V j₀))
            (Matrix.of fun _ j => (Pi.single j₀ (1 : ℂ) : Fin m → ℂ) j)
            (Matrix.of fun _ _ => c2cLM m (V j₀)) := by
        rw [submatrix_succAbove_eq_fromBlocks]
        congr 1 <;> ext i j
        · simp [Z₁, hZ0_tl, (hAfV_entries j₀).1, Matrix.one_apply]
        · simp [Z₁, (hAfV_entries j₀).2.1]
        · simp [Z₁, hZ0_el, (hAfV_entries j₀).2.2.1]
        · simp [Z₁, hZ0_ew (fun l => hg0 _ (hAS l)), (hAfV_entries j₀).2.2.2]
      rw [hBlk, det_bordered_smul_one t ht0]
      refine mul_ne_zero (pow_ne_zero m ht0) ?_
      have hEq : c2cLM m (V j₀) - t⁻¹ * ((Pi.single j₀ (1 : ℂ) : Fin m → ℂ) ⬝ᵥ
          (fun i => t * Z₀ (castM i) (idxW m) + c2bLM m Af i * c2fLM m (V j₀))) =
          t⁻¹ * (pT.eval t) := by
        simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hq0_j0, hfV j₀, pT, linPolyC_eval]
        field_simp [ht0]; ring
      rw [hEq]; exact mul_ne_zero (inv_ne_zero ht0) (ht 1 (Finset.mem_univ 1))

/-- Branch B2 (`g ≡ 0`, `b(M) = f(M) • b(Af)` with `b(Af) ≠ 0`, `d(V j) = 0`, `d(Af) = 0`). -/
theorem exists_isUnit_mem_sq_dim_ahat_full_b_prop_f {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    (hg0 : ∀ M ∈ S, c2gLM m M = 0) (hbKerF : ∀ M ∈ S, c2fLM m M = 0 → c2bLM m M = 0)
    {A V : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hAS : ∀ j, A j ∈ S) (hAa : ∀ j, c2aLM m (A j) = Pi.single j 1)
    (hAf : ∀ j, c2fLM m (A j) = 0)
    (hVS : ∀ j, V j ∈ S) (hVv : ∀ j, c2vLM m (V j) = Pi.single j 1)
    (hVd : ∀ j, c2dLM m (V j) = 0)
    {Af : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hAfS : Af ∈ S) (hAfa : c2aLM m Af = 0)
    (hAff : c2fLM m Af = 1) (hbAfNe : c2bLM m Af ≠ 0) (hdAf : c2dLM m Af = 0) :
    ∃ Z ∈ (S * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)), IsUnit Z := by
  let Z₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ j : Fin m, A j * V j
  have hZ0S : Z₀ ∈ (S * S : Submodule ℂ _) :=
    Submodule.sum_mem _ fun j _ => mul_mem_mul (hAS j) (hVS j)
  obtain ⟨hZ0_tl, hZ0_el, hZ0_ew⟩ :
      (∀ i j : Fin m, Z₀ (castM i) (castM j) = if i = j then 1 else 0) ∧
      (∀ j : Fin m, Z₀ (idxE m) (castM j) = 0) ∧
      ((∀ j : Fin m, c2gLM m (A j) = 0) → Z₀ (idxE m) (idxW m) = 0) :=
    c2ProdSum_entries hStd hAS hAa hAf hVS hVv
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, c2bLM m Af i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hbAfNe (funext h)
  let e1 := finSumFinEquiv (m := m) (n := 1)
  have hZ0_tw (r : Fin m) : Z₀ (castM r) (idxW m) = c2cLM m (V r) := by
    simp only [Z₀, Matrix.sum_apply]
    rw [Finset.sum_eq_single r (fun l _ hl => by
      have h := (c2LeftRowOp_mul_prod hStd 0 0 (hAS l) (hVS l)).2.1 r
      rw [hAa l, hbKerF (A l) (hAS l) (hAf l), c2LeftRowOp_mul_apply] at h
      simpa [show castM r ≠ idxW m by simp [Fin.ext_iff]; omega,
        Pi.single_eq_of_ne (Ne.symm hl)] using h) (fun h => absurd (Finset.mem_univ _) h)]
    have h := (c2LeftRowOp_mul_prod hStd 0 0 (hAS r) (hVS r)).2.1 r
    rw [hAa r, hbKerF (A r) (hAS r) (hAf r), c2LeftRowOp_mul_apply] at h
    simpa [show castM r ≠ idxW m by simp [Fin.ext_iff]; omega] using h
  have hMinor_p (p : ℂ) (hp1 : c2fLM m (V i₀) + p ≠ 0)
      (hp2 : c2bLM m Af i₀ + p * (c2vLM m Af ⬝ᵥ c2bLM m Af) ≠ 0) :
      ∃ t : ℂ, ((t • Z₀ + Af * (V i₀ + p • Af)).submatrix
        (idxW m).succAbove (idxE m).succAbove).det ≠ 0 := by
    let q_c : Fin m → ℂ := fun i => c2cLM m (V i)
    let eI0 : Fin m → ℂ := Pi.single i₀ 1
    let r_p : Fin m → ℂ := fun j => eI0 j + p * c2vLM m Af j
    let α := c2cLM m (V i₀) + p * c2cLM m Af - r_p ⬝ᵥ q_c
    let β := -(c2fLM m (V i₀) + p) * (c2bLM m Af i₀ + p * (c2vLM m Af ⬝ᵥ c2bLM m Af))
    obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero Finset.univ
      ![Polynomial.X, linPolyC β α] (fun i _ => by
        fin_cases i
        · exact Polynomial.X_ne_zero
        · exact linPolyC_ne_zero_left (mul_ne_zero (neg_ne_zero.mpr hp1) hp2) _)
    have ht0 : t ≠ 0 := by simpa using ht 0 (Finset.mem_univ 0)
    refine ⟨t, ?_⟩
    rw [← Matrix.det_submatrix_equiv_self e1]
    have hNmem : V i₀ + p • Af ∈ S := S.add_mem (hVS i₀) (S.smul_mem p hAfS)
    have hBlk : ((t • Z₀ + Af * (V i₀ + p • Af)).submatrix
        (idxW m).succAbove (idxE m).succAbove).submatrix e1 e1 =
        Matrix.fromBlocks (t • (1 : Matrix (Fin m) (Fin m) ℂ))
          (Matrix.of fun i _ => t * q_c i + (c2fLM m (V i₀) + p) * c2bLM m Af i)
          (Matrix.of fun _ j => r_p j)
          (Matrix.of fun _ _ => c2cLM m (V i₀) + p * c2cLM m Af) := Matrix.ext fun i j => by
      cases i with
      | inl i => cases j with
        | inl j =>
          have h2 := (c2LeftRowOp_mul_prod hStd 0 0 hAfS hNmem).1 i j
          rw [hAfa, c2LeftRowOp_mul_apply] at h2
          simp only [show castM i ≠ idxW m by simp [Fin.ext_iff]; omega, ↓reduceIte,
            Pi.zero_apply, zero_mul] at h2
          simp [e1, succAbove_idxW_inl, succAbove_idxE_inl, hZ0_tl, h2, Matrix.one_apply]
        | inr j =>
          fin_cases j
          have h2 := (c2LeftRowOp_mul_prod hStd 0 0 hAfS hNmem).2.1 i
          rw [hAfa, c2LeftRowOp_mul_apply] at h2
          simp only [show castM i ≠ idxW m by simp [Fin.ext_iff]; omega, ↓reduceIte,
            Pi.zero_apply, zero_mul, zero_add, map_add, map_smul, hAff, smul_eq_mul, mul_one] at h2
          simp [e1, Fin.zero_eta, succAbove_idxW_inl, succAbove_idxE_inr, hZ0_tw, h2, q_c, mul_comm]
      | inr i => fin_cases i; cases j with
        | inl j =>
          have h2 := (c2LeftRowOp_mul_prod hStd 0 0 hAfS hNmem).2.2.2.2.2.2.1 j
          rw [hAff, c2LeftRowOp_mul_apply] at h2
          simp only [show idxE m ≠ idxW m by simp [Fin.ext_iff], ↓reduceIte, one_mul, map_add,
            map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVv i₀] at h2
          simp [e1, Fin.zero_eta, succAbove_idxW_inr, succAbove_idxE_inl, hZ0_el, h2, r_p, eI0]
        | inr j =>
          fin_cases j
          have h2 := (c2LeftRowOp_mul_prod hStd 0 0 hAfS hNmem).2.2.2.2.2.2.2.1
          rw [hAff, hg0 Af hAfS, c2LeftRowOp_mul_apply] at h2
          simp only [show idxE m ≠ idxW m by simp [Fin.ext_iff], ↓reduceIte, one_mul, zero_mul,
            add_zero, map_add, map_smul, smul_eq_mul] at h2
          simp [e1, Fin.zero_eta, succAbove_idxW_inr, succAbove_idxE_inr,
            hZ0_ew (fun l => hg0 _ (hAS l)), h2]
    rw [hBlk, det_bordered_smul_one t ht0]
    refine mul_ne_zero (pow_ne_zero m ht0) ?_
    have hEq : c2cLM m (V i₀) + p * c2cLM m Af - t⁻¹ * (r_p ⬝ᵥ
        (fun i => t * q_c i + (c2fLM m (V i₀) + p) * c2bLM m Af i)) = t⁻¹ * (β + α * t) := by
      have hrq : r_p ⬝ᵥ c2bLM m Af = c2bLM m Af i₀ + p * (c2vLM m Af ⬝ᵥ c2bLM m Af) := by
        simp only [dotProduct, r_p, eI0, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc,
          ← Finset.mul_sum]
      have hSum : r_p ⬝ᵥ (fun i => t * q_c i + (c2fLM m (V i₀) + p) * c2bLM m Af i) =
          t * (r_p ⬝ᵥ q_c) + (c2fLM m (V i₀) + p) *
            (c2bLM m Af i₀ + p * (c2vLM m Af ⬝ᵥ c2bLM m Af)) := by
        rw [← hrq]; simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
      rw [hSum]; dsimp only [α, β]; field_simp [ht0]; ring
    rw [hEq]; exact mul_ne_zero (inv_ne_zero ht0) (by simpa using ht 1 (Finset.mem_univ 1))
  obtain ⟨p, hp⟩ := exists_forall_eval_ne_zero Finset.univ
    ![linPolyC (c2fLM m (V i₀)) 1, linPolyC (c2bLM m Af i₀) (c2vLM m Af ⬝ᵥ c2bLM m Af)]
    (fun i _ => by
      fin_cases i
      · exact linPolyC_ne_zero_right _ one_ne_zero
      · exact linPolyC_ne_zero_left hi₀ _)
  have hp1 : c2fLM m (V i₀) + p ≠ 0 := by simpa using hp 0 (Finset.mem_univ 0)
  obtain ⟨t, ht⟩ := hMinor_p p hp1 (by simpa [mul_comm] using hp 1 (Finset.mem_univ 1))
  by_cases hM2Ex : ∃ M₂ ∈ S, c2fLM m M₂ = 0 ∧ c2vLM m M₂ ⬝ᵥ c2bLM m Af ≠ 0
  · obtain ⟨M₂, hM2S, _, hM2v⟩ := hM2Ex
    let Z₁ := t • Z₀ + Af * (V i₀ + p • Af)
    have hZ1S : Z₁ ∈ (S * S : Submodule ℂ _) :=
      (S * S).add_mem ((S * S).smul_mem t hZ0S)
        (mul_mem_mul hAfS (S.add_mem (hVS i₀) (S.smul_mem p hAfS)))
    have hM2Af_we : (M₂ * Af) (idxW m) (idxE m) = c2vLM m M₂ ⬝ᵥ c2bLM m Af := by
      simp [Matrix.mul_apply, sum_fin_add_two, show Af (idxW m) (idxE m) = 0 from hdAf,
        show Af (idxE m) (idxE m) = 0 from hg0 Af hAfS, dotProduct]
    let pE := linPolyC (Z₁ (idxW m) (idxE m)) (c2vLM m M₂ ⬝ᵥ c2bLM m Af)
    let pM := polyDetLinear ((M₂ * Af).submatrix (idxW m).succAbove (idxE m).succAbove)
      (Z₁.submatrix (idxW m).succAbove (idxE m).succAbove)
    obtain ⟨s, hs⟩ := exists_forall_eval_ne_zero Finset.univ ![pE, pM] (fun i _ => by
      fin_cases i
      · exact linPolyC_ne_zero_right _ hM2v
      · exact polyDetLinear_ne_zero_of_isUnit_right _
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)))
    let Z := Z₁ + s • (M₂ * Af)
    refine ⟨Z, (S * S).add_mem hZ1S ((S * S).smul_mem s (mul_mem_mul hM2S hAfS)),
      (Matrix.isUnit_iff_isUnit_det Z).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
    refine det_ne_zero_of_single_col (idxW m) (idxE m) (fun i hi => by
      simp only [Z, Z₁, Z₀, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun l _ => colE_zero_of_d_g_zero hStd (hAS l) (hVd l)
          (hg0 _ (hVS l)) hi,
        colE_zero_of_d_g_zero hStd hAfS (by rw [map_add, map_smul, hVd i₀, hdAf]; simp)
          (by rw [map_add, map_smul, hg0 _ (hVS i₀), hg0 Af hAfS]; simp) hi,
        colE_zero_of_d_g_zero hStd hM2S hdAf (hg0 Af hAfS) hi]; simp) ?_ ?_
    · have hEq : Z (idxW m) (idxE m) =
          Z₁ (idxW m) (idxE m) + c2vLM m M₂ ⬝ᵥ c2bLM m Af * s := by
        simp [Z, hM2Af_we, mul_comm]
      rw [hEq]; simpa [pE] using hs 0 (Finset.mem_univ 0)
    · have hEq : Z.submatrix (idxW m).succAbove (idxE m).succAbove =
          s • (M₂ * Af).submatrix (idxW m).succAbove (idxE m).succAbove +
          Z₁.submatrix (idxW m).succAbove (idxE m).succAbove := by
        rw [show Z = s • (M₂ * Af) + Z₁ from add_comm _ _]; rfl
      rw [hEq]; simpa [pM, polyDetLinear_eval] using hs 1 (Finset.mem_univ 1)
  · push Not at hM2Ex
    have hKappa : c2vLM m Af ⬝ᵥ c2bLM m Af ≠ 0 := by
      intro h0
      obtain ⟨M, hMS, hMv⟩ := hStd.v_surj (fun i => star (c2bLM m Af i))
      have h := hM2Ex (M - c2fLM m M • Af) (S.sub_mem hMS (S.smul_mem _ hAfS))
        (by rw [map_sub, map_smul, hAff]; simp)
      simp only [map_sub, map_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, h0, mul_zero,
        sub_zero, hMv] at h
      apply hbAfNe; ext i
      have hSum : ∑ j : Fin m, Complex.normSq (c2bLM m Af j) = 0 := by
        have hr := congrArg Complex.re h
        simp only [dotProduct, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.zero_re] at hr
        simpa only [Complex.normSq_apply] using hr
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp
          hSum i (Finset.mem_univ i))
    have hZ0_we : Z₀ (idxW m) (idxE m) = 0 := by
      simp only [Z₀, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hbVl : c2bLM m (V l) = c2fLM m (V l) • c2bLM m Af := by
        have hKer := hbKerF (V l - c2fLM m (V l) • Af)
          (S.sub_mem (hVS l) (S.smul_mem _ hAfS)) (by rw [map_sub, map_smul, hAff]; simp)
        rw [map_sub, map_smul] at hKer; exact sub_eq_zero.mp hKer
      have hvl0 : c2vLM m (A l) ⬝ᵥ c2bLM m (V l) = 0 := by
        rw [hbVl, dotProduct_smul, hM2Ex (A l) (hAS l) (hAf l), smul_zero]
      have h := (c2LeftRowOp_mul_prod hStd 0 0 (hAS l) (hVS l)).2.2.2.2.2.1
      rw [hvl0, hVd l, hg0 _ (hVS l), c2LeftRowOp_mul_apply] at h; simpa using h
    let Z := t • Z₀ + Af * (V i₀ + p • Af)
    have hNmem : V i₀ + p • Af ∈ S := S.add_mem (hVS i₀) (S.smul_mem p hAfS)
    have hNd0 : c2dLM m (V i₀ + p • Af) = 0 := by rw [map_add, map_smul, hVd i₀, hdAf]; simp
    have hNb : c2bLM m (V i₀ + p • Af) = (c2fLM m (V i₀) + p) • c2bLM m Af := by
      have hKer := hbKerF (V i₀ - c2fLM m (V i₀) • Af)
        (S.sub_mem (hVS i₀) (S.smul_mem _ hAfS)) (by rw [map_sub, map_smul, hAff]; simp)
      rw [map_sub, map_smul] at hKer
      rw [map_add, map_smul, sub_eq_zero.mp hKer, ← add_smul]
    refine ⟨Z, (S * S).add_mem ((S * S).smul_mem t hZ0S) (mul_mem_mul hAfS hNmem),
      (Matrix.isUnit_iff_isUnit_det Z).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
    refine det_ne_zero_of_single_col (idxW m) (idxE m) (fun i hi => by
      simp only [Z, Z₀, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun l _ => colE_zero_of_d_g_zero hStd (hAS l) (hVd l)
          (hg0 _ (hVS l)) hi,
        colE_zero_of_d_g_zero hStd hAfS hNd0 (hg0 _ hNmem) hi]; simp) ?_ ht
    have hWE : Z (idxW m) (idxE m) = (c2fLM m (V i₀) + p) * (c2vLM m Af ⬝ᵥ c2bLM m Af) := by
      simp only [Z, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZ0_we, mul_zero, zero_add]
      have h := (c2LeftRowOp_mul_prod hStd 0 0 hAfS hNmem).2.2.2.2.2.1
      rw [hNb, dotProduct_smul, hNd0, hg0 _ hNmem, c2LeftRowOp_mul_apply] at h; simpa using h
    rw [hWE]; exact mul_ne_zero hp1 hKappa

/-- **`S^2` invertibility for full `â` (`dim â(S) = m + 1`, `m ≥ 3`)**: every irreducible
`S ≤ M_{m+2}(ℂ)` in `CodimTwoStd` normal form with `dim â(S) = m + 1` has an invertible
element in `S^2`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_mem_sq_of_codimTwoStd_dim_ahat_full {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hIrred : ∀ U : Submodule ℂ (Fin (m + 2) → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hStd : CodimTwoStd S) (hFull : finrank ℂ (S.map (c2ahatLM m)) = m + 1) :
    ∃ Z ∈ (S * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)), IsUnit Z := by
  by_cases hNg : ∃ Ng ∈ S, c2fLM m Ng = 0 ∧ c2gLM m Ng = 1
  · exact exists_isUnit_mem_sq_dim_ahat_full_fg_two hm hStd hFull hNg
  · obtain ⟨Mf, hMfS, hMf1⟩ := hStd.f_ne_zero
    have hgProp (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) :
        c2gLM m M = c2gLM m Mf * c2fLM m M := by
      let N := M - c2fLM m M • Mf
      have hNS : N ∈ S := S.sub_mem hM (S.smul_mem _ hMfS)
      have hNf : c2fLM m N = 0 := by dsimp only [N]; rw [map_sub, map_smul, hMf1]; simp
      have hNg0 : c2gLM m N = 0 := by_contra fun hne =>
        hNg ⟨(c2gLM m N)⁻¹ • N, S.smul_mem _ hNS, by simp [hNf], inv_mul_cancel₀ hne⟩
      simp only [N, map_sub, map_smul, smul_eq_mul] at hNg0; linear_combination hNg0
    let u₁ : Fin (m + 1) → ℂ := fun i => if (i : ℕ) = m then -c2gLM m Mf else 0
    have h1 := c2ShearMat_mul_neg u₁; have h2 := mul_eq_one_comm.mp h1
    let c₁ := conjByMat (c2ShearMat u₁) (c2ShearMat (-u₁)) h1 h2
    let S₁ := S.map c₁.toAlgHom.toLinearMap
    have hIrred₁ := isIrreducible_map_conjByMat hIrred _ _ h1 h2
    have hStd₁ := c2ShearConj_codimTwoStd hStd u₁
    have hFull₁ : finrank ℂ (S₁.map (c2ahatLM m)) = m + 1 :=
      (c2ShearConj_finrank_ahat hStd u₁).trans hFull
    have hg0₁ : ∀ M ∈ S₁, c2gLM m M = 0 := by
      rintro _ ⟨M, hM, rfl⟩
      have he := (c2ShearConj_entry u₁ (fun r k hr => hStd.zero_left_ne_W hM hr k)).2.2.2.2.2.2
      change c2gLM m (c2ShearMat (-u₁) * M * c2ShearMat u₁) = 0
      rw [he, hgProp M hM]; simp [u₁]
    suffices hRes : ∃ Z ∈ (S₁ * S₁ : Submodule ℂ _), IsUnit Z by
      obtain ⟨Z, hZ, hZu⟩ := hRes
      obtain ⟨Z₀, hZ0, rfl⟩ := mem_map.mp ((Submodule.map_mul S S c₁.toAlgHom).symm ▸ hZ)
      exact ⟨Z₀, hZ0, by simpa using hZu.map c₁.symm.toAlgHom.toMonoidHom⟩
    by_cases hb0 : ∀ M ∈ S₁, c2bLM m M = 0
    · let V : Submodule ℂ (Fin (m + 2) → ℂ) :=
        ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 2) => ℂ) (idxW m))
      let W : Submodule ℂ (Fin (m + 2) → ℂ) := Submodule.span ℂ {Pi.single (idxW m) 1}
      have hVdim : finrank ℂ V = (m + 2) - 1 := by
        let pW := LinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 2) => ℂ) (idxW m)
        have hr := LinearMap.finrank_range_add_finrank_ker pW
        have hR : range pW = ⊤ :=
          eq_top_iff.mpr fun z _ => ⟨Pi.single (idxW m) z, by simp [pW]⟩
        rw [hR, finrank_top, Module.finrank_self ℂ, Module.finrank_fin_fun ℂ] at hr
        dsimp only [V, pW] at hr ⊢; omega
      have hWdim : finrank ℂ W = 1 :=
        finrank_span_singleton (fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
          (by simpa using congrFun h (idxW m)))
      have hComp : ∀ M ∈ S₁, ∀ v ∈ V, M *ᵥ v ∈ W := fun M hM v hv => by
        rw [Submodule.mem_span_singleton]
        refine ⟨(M *ᵥ v) (idxW m), funext fun i => ?_⟩
        have hvW : v (idxW m) = 0 := mem_ker.mp hv
        rcases (by omega : (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1) with h1 | h2 | h3
        · rw [show i = castM ⟨i.val, h1⟩ from Fin.ext rfl]
          have hne : castM ⟨i.val, h1⟩ ≠ idxW m := by simp [Fin.ext_iff]; omega
          simp only [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, Matrix.mulVec, dotProduct,
            sum_fin_add_two, hvW, mul_zero, add_zero, hStd₁.zero_topLeft M hM, zero_mul,
            Finset.sum_const_zero, zero_add]
          exact (mul_eq_zero.mpr (Or.inl (congrFun (hb0 M hM) ⟨i.val, h1⟩))).symm
        · rw [show i = idxW m from Fin.ext h2]; simp
        · rw [show i = idxE m from Fin.ext h3]
          have hne : idxE m ≠ idxW m := by simp [Fin.ext_iff]
          simp only [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, Matrix.mulVec, dotProduct,
            sum_fin_add_two, hvW, mul_zero, add_zero, hStd₁.zero_botLeft M hM, zero_mul,
            Finset.sum_const_zero, show M (idxE m) (idxE m) = 0 from hg0₁ M hM]
      exact exists_isUnit_mem_sq_of_compressed_pred_one (by omega) S₁ hIrred₁ V W hVdim hWdim
        hComp
    · push Not at hb0
      choose V hVS hVv using fun j : Fin m => hStd₁.v_surj (Pi.single j 1)
      let u₂ : Fin (m + 1) → ℂ := fun i =>
        if hi : (i : ℕ) < m then -c2dLM m (V ⟨i.val, hi⟩) else 0
      have h1' := c2ShearMat_mul_neg u₂; have h2' := mul_eq_one_comm.mp h1'
      let c₂ := conjByMat (c2ShearMat u₂) (c2ShearMat (-u₂)) h1' h2'
      let S₂ := S₁.map c₂.toAlgHom.toLinearMap
      have hStd₂ := c2ShearConj_codimTwoStd hStd₁ u₂
      have hFull₂ : finrank ℂ (S₂.map (c2ahatLM m)) = m + 1 :=
        (c2ShearConj_finrank_ahat hStd₁ u₂).trans hFull₁
      have hg0₂ : ∀ M ∈ S₂, c2gLM m M = 0 := by
        rintro _ ⟨M, hM, rfl⟩
        have he :=
          (c2ShearConj_entry u₂ (fun r k hr => hStd₁.zero_left_ne_W hM hr k)).2.2.2.2.2.2
        change c2gLM m (c2ShearMat (-u₂) * M * c2ShearMat u₂) = 0
        rw [he, hg0₁ M hM]; simp [u₂]
      have hbNe₂ : ∃ M ∈ S₂, c2bLM m M ≠ 0 := by
        obtain ⟨M, hM, hMb⟩ := hb0
        refine ⟨c₂ M, mem_map_of_mem hM, fun h0 => hMb (funext fun i => ?_)⟩
        have he :=
          (c2ShearConj_entry u₂ (fun r k hr => hStd₁.zero_left_ne_W hM hr k)).2.2.2.2.1 i
        have hi := congrFun h0 i
        change c2bLM m (c2ShearMat (-u₂) * M * c2ShearMat u₂) i = 0 at hi
        rw [he, hg0₁ M hM] at hi; simpa [u₂] using hi
      have hV'd (j : Fin m) : c2dLM m (c₂ (V j)) = 0 := by
        change (c2ShearMat (-u₂) * V j * c2ShearMat u₂) (idxW m) (idxE m) = 0
        rw [c2ShearConj_apply]
        have huW : c2ShearExt u₂ (idxW m) = 0 := by simp [c2ShearExt, u₂]
        have hMuW : (V j *ᵥ c2ShearExt u₂) (idxW m) = -c2dLM m (V j) := by
          simp only [Matrix.mulVec, dotProduct, sum_fin_add_two, huW, mul_zero, add_zero,
            show c2ShearExt u₂ (idxE m) = 0 by simp [c2ShearExt]]
          rw [Finset.sum_eq_single j (fun l _ hl => by
            have := congrFun (hVv j) l
            simp only [c2vLM_apply, Pi.single_eq_of_ne hl] at this; rw [this, zero_mul])
            (fun h => absurd (Finset.mem_univ _) h)]
          have hj := congrFun (hVv j) j; simp only [c2vLM_apply, Pi.single_eq_same] at hj
          simp [hj, c2ShearExt, u₂, j.isLt, show (j : ℕ) ≤ m by omega]
        simp [huW, hMuW]
      have hV'v (j : Fin m) : c2vLM m (c₂ (V j)) = Pi.single j 1 :=
        (c2ShearConj_entry u₂
          (fun r k hr => hStd₁.zero_left_ne_W (hVS j) hr k)).2.1.trans (hVv j)
      let V' : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := fun j => c₂ (V j)
      have hV'S (j : Fin m) : V' j ∈ S₂ := mem_map_of_mem (hVS j)
      obtain ⟨⟨A, hAS, hAa, hAf⟩, ⟨Af, hAfS, hAfa, hAff⟩⟩ :=
        exists_ahat_basis_full hFull₂
      obtain ⟨Mv, hMvS, hMvf, hMvct, k, hMvk⟩ := exists_v_ne_zero_in_ker_two hm hStd₂.v_surj
        (c2fLM m) (c2ctLM fun j => c2cLM m (A j))
      have hRes₂ : ∃ Z ∈ (S₂ * S₂ : Submodule ℂ _), IsUnit Z := by
        by_cases hMbKerF : ∃ Mb ∈ S₂, c2fLM m Mb = 0 ∧ c2bLM m Mb ≠ 0
        · obtain ⟨Mb, hMbS, hMbf, hMbb⟩ := hMbKerF
          by_cases hVBEx :
              ∃ M₂ ∈ S₂, c2fLM m M₂ = 0 ∧
                ∃ N₂ ∈ S₂, c2vLM m M₂ ⬝ᵥ c2bLM m N₂ ≠ 0
          · obtain ⟨M₂, hM2S, hM2f, N₂, hN2S, hM2N2⟩ := hVBEx
            exact exists_isUnit_mem_sq_dim_ahat_full_branchA hStd₂ hg0₂ hAS hAa hAf hV'S hV'v
              hAfS hAff hMvS hMvf hMvct hMvk hMbS hMbf hMbb hM2S hM2f hN2S hM2N2
          · push Not at hVBEx
            by_cases hdNe : ∃ N ∈ S₂, c2dLM m N ≠ 0
            · obtain ⟨N, hNS, hNd⟩ := hdNe
              let Nd := (c2dLM m N)⁻¹ • (N - ∑ j : Fin m, c2vLM m N j • V' j)
              have hNdS : Nd ∈ S₂ := S₂.smul_mem _ (S₂.sub_mem hNS
                (Submodule.sum_mem S₂ fun j _ => S₂.smul_mem _ (hV'S j)))
              have hNdv : c2vLM m Nd = 0 := funext fun l => by
                simp only [Nd, V', map_smul, map_sub, map_sum, hV'v, Pi.smul_apply,
                  Pi.sub_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite,
                  mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self,
                  mul_zero, Pi.zero_apply]
              have hNdd : c2dLM m Nd = 1 := by
                simp only [Nd, V', map_smul, map_sub, map_sum, hV'd, smul_eq_mul, mul_zero,
                  Finset.sum_const_zero, sub_zero, inv_mul_cancel₀ hNd]
              exact exists_isUnit_mem_sq_of_kerV_d_one_and_vb_zero hStd₂ hg0₂ hAS hAa hAf hV'S
                hV'v hAfS hAff hNdS hNdv hNdd hMvS hMvf hMvct hMvk
                (hVBEx Mv hMvS hMvf (A k) (hAS k))
            · push Not at hdNe
              exact exists_isUnit_mem_sq_dim_ahat_full_d_zero hStd₂ hg0₂ hdNe hAS hAa hAf hV'S
                hV'v hAfS hAfa hAff hMbS hMbf hMbb hVBEx
        · push Not at hMbKerF
          have hbAfNe : c2bLM m Af ≠ 0 := fun h0 => by
            obtain ⟨M, hMS, hMb⟩ := hbNe₂
            have hb0' := hMbKerF (M - c2fLM m M • Af) (S₂.sub_mem hMS (S₂.smul_mem _ hAfS))
              (by rw [map_sub, map_smul, hAff]; simp)
            rw [map_sub, map_smul, h0, smul_zero, sub_zero] at hb0'; exact hMb hb0'
          by_cases hdAf : c2dLM m Af ≠ 0
          · let Nd := (c2dLM m Af)⁻¹ • (Af - ∑ j : Fin m, c2vLM m Af j • V' j)
            have hNdS : Nd ∈ S₂ := S₂.smul_mem _ (S₂.sub_mem hAfS
              (Submodule.sum_mem S₂ fun j _ => S₂.smul_mem _ (hV'S j)))
            have hNdv : c2vLM m Nd = 0 := funext fun l => by
              simp only [Nd, V', map_smul, map_sub, map_sum, hV'v, Pi.smul_apply, Pi.sub_apply,
                Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, mul_zero, Pi.zero_apply]
            have hNdd : c2dLM m Nd = 1 := by
              simp only [Nd, V', map_smul, map_sub, map_sum, hV'd, smul_eq_mul, mul_zero,
                Finset.sum_const_zero, sub_zero, inv_mul_cancel₀ hdAf]
            exact exists_isUnit_mem_sq_of_kerV_d_one_and_vb_zero hStd₂ hg0₂ hAS hAa hAf hV'S
              hV'v hAfS hAff hNdS hNdv hNdd hMvS hMvf hMvct hMvk
              (by rw [hMbKerF (A k) (hAS k) (hAf k)]; simp)
          · push Not at hdAf
            exact exists_isUnit_mem_sq_dim_ahat_full_b_prop_f hStd₂ hg0₂ hMbKerF hAS hAa hAf
              hV'S hV'v hV'd hAfS hAfa hAff hbAfNe hdAf
      obtain ⟨Z, hZ, hZu⟩ := hRes₂
      obtain ⟨Z₀, hZ0, rfl⟩ :=
        mem_map.mp ((Submodule.map_mul S₁ S₁ c₂.toAlgHom).symm ▸ hZ)
      exact ⟨Z₀, hZ0, by simpa using hZu.map c₂.symm.toAlgHom.toMonoidHom⟩

end Matrix
