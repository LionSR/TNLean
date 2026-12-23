/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoDetPerturb

/-!
# Full-`â` basis, `dim range(f, g) = 2`, and generic `g ≡ 0` square invertibility (`m ≥ 3`)

Proves the auxiliary full-`â` (`dim â(S) = m + 1`) `S^2` invertibility branches for `(m, 1)`-
compressed subspaces `S ≤ M_{m+2}(ℂ)` (`m ≥ 3`) in `CodimTwoStd` normal form, feeding
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.exists_ahat_basis_full`: lifts `dim â(S) = m + 1` to basis elements `A_0, ..., A_{m-1}`
   with `a(A_j) = e_j, f(A_j) = 0` and `A_f` with `a(A_f) = 0, f(A_f) = 1`.
2. `Matrix.c2ProdSum_entries`: block entry identities for `Z₀ = ∑ j, A j * V j`.
3. `Matrix.exists_isUnit_mem_sq_dim_ahat_full_fg_two`: `S^2` invertibility when `dim â(S) = m + 1`
   and `dim range(f, g) = 2`.
4. `Matrix.exists_isUnit_mem_sq_of_kerV_d_one_and_vb_zero`: `S^2` invertibility when `g ≡ 0`,
   `∃ Nd ∈ S ∩ ker v` with `d(Nd) = 1`, and `v(Mv) ⬝ᵥ b(A_k) = 0`.
5. `Matrix.exists_isUnit_mem_sq_dim_ahat_full_branchA`: `S^2` invertibility when `g ≡ 0`,
   `∃ Mb ∈ ker f` with `b(Mb) ≠ 0`, and `∃ M₂ ∈ ker f, N₂ ∈ S` with `v(M₂) ⬝ᵥ b(N₂) ≠ 0`.

**Scope restriction (full-`â` auxiliary square-invertibility branches):** Supplies the `fg`-rank-2
and generic `g ≡ 0` branches for `dim â(S) = m + 1` (`m ≥ 3`, `d ≥ 5`); see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (mem_map mul_mem_mul)
open scoped Matrix BigOperators Polynomial

namespace Matrix

/-- Lifts `dim â(S) = m + 1` to matrices `A j ∈ S` with `a(A j) = e_j, f(A j) = 0` and `Af ∈ S`
with `a(Af) = 0, f(Af) = 1`. -/
lemma exists_ahat_basis_full {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hFull : finrank ℂ (S.map (c2ahatLM m)) = m + 1) :
    (∃ A : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ,
      (∀ j, A j ∈ S) ∧ (∀ j, c2aLM m (A j) = Pi.single j 1) ∧ (∀ j, c2fLM m (A j) = 0)) ∧
    (∃ Af ∈ S, c2aLM m Af = 0 ∧ c2fLM m Af = 1) := by
  have htop : S.map (c2ahatLM m) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by simpa [Module.finrank_fin_fun] using hFull)
  have hSurj (w : Fin (m + 1) → ℂ) : ∃ M ∈ S, c2ahatLM m M = w :=
    mem_map.mp (htop.symm ▸ Submodule.mem_top)
  constructor
  · have hEach (j : Fin m) : ∃ M ∈ S, c2aLM m M = Pi.single j 1 ∧ c2fLM m M = 0 := by
      obtain ⟨M, hM, hEq⟩ := hSurj (Pi.single ⟨j.val, by omega⟩ 1)
      refine ⟨M, hM, funext fun i => ?_, ?_⟩
      · have hi := congrFun hEq ⟨i.val, by omega⟩
        rw [c2ahatLM_apply_cast] at hi
        by_cases hij : i = j
        · subst hij; simpa using hi
        · have hne : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ ⟨j.val, by omega⟩ :=
            fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
          simpa [hij, hne] using hi
      · have hl := congrFun hEq ⟨m, by omega⟩
        rw [c2ahatLM_apply_last] at hl
        have hne : (⟨m, by omega⟩ : Fin (m + 1)) ≠ ⟨j.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simpa [hne] using hl
    choose A hAS hAa hAf using hEach
    exact ⟨A, hAS, hAa, hAf⟩
  · obtain ⟨Af, hAfS, hEq⟩ := hSurj (Pi.single ⟨m, by omega⟩ 1)
    refine ⟨Af, hAfS, funext fun i => ?_, ?_⟩
    · have hi := congrFun hEq ⟨i.val, by omega⟩
      rw [c2ahatLM_apply_cast] at hi
      have hne : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simpa [hne] using hi
    · have hl := congrFun hEq ⟨m, by omega⟩
      rw [c2ahatLM_apply_last] at hl; simpa using hl

/-- Block entries of the sum `Z₀ = ∑ j : Fin m, A j * V j` when `a(A j) = e_j`, `f(A j) = 0`, and
`v(V j) = e_j`. -/
lemma c2ProdSum_entries {m : ℕ} {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) {A V : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hAS : ∀ j, A j ∈ S) (hAa : ∀ j, c2aLM m (A j) = Pi.single j 1) (hAf : ∀ j, c2fLM m (A j) = 0)
    (hVS : ∀ j, V j ∈ S) (hVv : ∀ j, c2vLM m (V j) = Pi.single j 1) :
    let Z₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ j : Fin m, A j * V j
    (∀ i j : Fin m, Z₀ (castM i) (castM j) = if i = j then 1 else 0) ∧
    (∀ j : Fin m, Z₀ (idxE m) (castM j) = 0) ∧
    ((∀ j, c2gLM m (A j) = 0) → Z₀ (idxE m) (idxW m) = 0) := by
  intro Z₀
  refine ⟨fun i j => ?_, fun j => ?_, fun hg => ?_⟩
  · simp only [Z₀, Matrix.sum_apply]
    rw [Finset.sum_eq_single i (fun l _ hl => by
      have h := (c2LeftRowOp_mul_prod hStd 0 0 (hAS l) (hVS l)).1 i j
      rw [hAa l, c2LeftRowOp_mul_apply] at h
      simpa [show castM i ≠ idxW m by simp [Fin.ext_iff]; omega,
        Pi.single_eq_of_ne (Ne.symm hl)] using h) (fun h => absurd (Finset.mem_univ _) h)]
    have h := (c2LeftRowOp_mul_prod hStd 0 0 (hAS i) (hVS i)).1 i j
    rw [hAa i, hVv i, c2LeftRowOp_mul_apply] at h
    simpa [show castM i ≠ idxW m by simp [Fin.ext_iff]; omega, Pi.single_apply, eq_comm] using h
  · simp only [Z₀, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun l _ => by
      have h := (c2LeftRowOp_mul_prod hStd 0 0 (hAS l) (hVS l)).2.2.2.2.2.2.1 j
      rw [hAf l, c2LeftRowOp_mul_apply] at h
      simpa [show idxE m ≠ idxW m by simp [Fin.ext_iff]] using h
  · simp only [Z₀, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun l _ => by
      have h := (c2LeftRowOp_mul_prod hStd 0 0 (hAS l) (hVS l)).2.2.2.2.2.2.2.1
      rw [hAf l, hg l, c2LeftRowOp_mul_apply] at h
      simpa [show idxE m ≠ idxW m by simp [Fin.ext_iff]] using h

/-- Linear functional `M ↦ c(M) - r ⬝ᵥ a(M)` on `M_{m+2}(ℂ)`. -/
def c2ctLM {m : ℕ} (r : Fin m → ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ :=
  ⟨⟨fun M => c2cLM m M - r ⬝ᵥ c2aLM m M, fun A B => by simp [dotProduct_add]; ring⟩,
   fun c A => by simp [dotProduct_smul]; ring⟩

@[simp] lemma c2ctLM_apply {m : ℕ} (r : Fin m → ℂ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    c2ctLM r M = c2cLM m M - r ⬝ᵥ c2aLM m M := rfl

/-- The quadratic matrix polynomial `t² X₀ + t X₁ + X₂`, compressed to the first `m + 1` rows and
columns, has nonzero determinant when `X₀` is the identity on the first `m` indices, `X₀` and `X₁`
vanish on the first `m` entries of the row `W`, and `X₁` does not vanish at `(W, W)`. -/
private lemma det_quadratic_pencil_ne_zero {m : ℕ}
    {X₀ X₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (X₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (hX0_tl : ∀ i j : Fin m, X₀ (castM i) (castM j) = if i = j then 1 else 0)
    (hX0_wl : ∀ j : Fin m, X₀ (idxW m) (castM j) = 0)
    (hX1_wl : ∀ j : Fin m, X₁ (idxW m) (castM j) = 0) (hX1_ww : X₁ (idxW m) (idxW m) ≠ 0) :
    (Matrix.of fun i j : Fin (m + 1) =>
      Polynomial.C (X₀ i.castSucc j.castSucc) * Polynomial.X ^ 2 +
      Polynomial.C (X₁ i.castSucc j.castSucc) * Polynomial.X +
      Polynomial.C (X₂ i.castSucc j.castSucc)).det ≠ 0 := by
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ[X] := Matrix.of fun i j =>
    Polynomial.C (X₀ i.castSucc j.castSucc) * Polynomial.X ^ 2 +
    Polynomial.C (X₁ i.castSucc j.castSucc) * Polynomial.X +
    Polynomial.C (X₂ i.castSucc j.castSucc)
  have hDegLe1 (a b : ℂ) : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_mul_le).trans
      (by simp)) (by simp))
  have hDegLe2 (a b c : ℂ) :
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
        Polynomial.C c).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_mul_le).trans (by simp))
        ((Polynomial.natDegree_mul_le).trans (by simp)))) (by simp))
  exact det_poly_ne_zero_of_diag_deg_two P
    (fun i => by
      have h1 : P i.castSucc i.castSucc = Polynomial.X ^ 2 +
          (Polynomial.C (X₁ (castM i) (castM i)) * Polynomial.X +
            Polynomial.C (X₂ (castM i) (castM i))) := by
        simp only [P, Matrix.of_apply, show i.castSucc.castSucc = castM i from Fin.ext rfl,
          hX0_tl i i, ↓reduceIte, map_one, one_mul, add_assoc]
      rw [h1]
      have hlt : (Polynomial.C (X₁ (castM i) (castM i)) * Polynomial.X +
          Polynomial.C (X₂ (castM i) (castM i))).natDegree <
          (Polynomial.X ^ 2 : ℂ[X]).natDegree :=
        lt_of_le_of_lt (hDegLe1 _ _) (by simp)
      exact ⟨(Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hlt), by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]⟩)
    (fun i j hij => by
      simp only [P, Matrix.of_apply, show i.castSucc.castSucc = castM i from Fin.ext rfl,
        show j.castSucc.castSucc = castM j from Fin.ext rfl, hX0_tl i j, hij, ↓reduceIte,
        map_zero, zero_mul, zero_add]
      exact hDegLe1 _ _)
    (fun i => by simp only [P, Matrix.of_apply]; exact hDegLe2 _ _ _)
    (fun j => by
      simp only [P, Matrix.of_apply, show (Fin.last m).castSucc = idxW m from Fin.ext rfl,
        show j.castSucc.castSucc = castM j from Fin.ext rfl, hX0_wl j, hX1_wl j, map_zero,
        zero_mul, zero_add, Polynomial.natDegree_C])
    (by
      have hEq : P (Fin.last m) (Fin.last m) =
          Polynomial.C (X₀ (idxW m) (idxW m)) * Polynomial.X ^ 2 +
          Polynomial.C (X₁ (idxW m) (idxW m)) * Polynomial.X +
          Polynomial.C (X₂ (idxW m) (idxW m)) := by
        simp only [P, Matrix.of_apply, show (Fin.last m).castSucc = idxW m from Fin.ext rfl]
      have hC1 : (P (Fin.last m) (Fin.last m)).coeff 1 = X₁ (idxW m) (idxW m) := by
        rw [hEq]; simp
      exact ⟨fun h0 => hX1_ww (by rw [← hC1, h0]; simp),
        Polynomial.le_natDegree_of_ne_zero (hC1 ▸ hX1_ww)⟩)

/-- Subcase 1a-i: `S^2` invertibility when `dim â(S) = m + 1` and `dim range(f, g) = 2` (`m ≥ 3`).
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_mem_sq_dim_ahat_full_fg_two {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    (hFull : finrank ℂ (S.map (c2ahatLM m)) = m + 1)
    (hNg : ∃ Ng ∈ S, c2fLM m Ng = 0 ∧ c2gLM m Ng = 1) :
    ∃ Z ∈ (S * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)), IsUnit Z := by
  obtain ⟨⟨A, hAS, hAa, hAf⟩, _⟩ := exists_ahat_basis_full hFull
  choose V hVS hVv using fun j : Fin m => hStd.v_surj (Pi.single j 1)
  obtain ⟨Ng, hNgS, hNgf, hNgg⟩ := hNg
  let r : Fin m → ℂ := fun j => c2cLM m (A j)
  have hctA (j : Fin m) : c2ctLM r (A j) = 0 := by simp [c2ctLM_apply, hAa j, r]
  obtain ⟨Mv, hMvS, hMvf, hMvct, k, hMvk⟩ := exists_v_ne_zero_in_ker_two hm hStd.v_surj
    (c2fLM m) (c2ctLM r)
  let Z₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ j : Fin m, A j * V j
  have hZ0S : Z₀ ∈ (S * S : Submodule ℂ _) :=
    Submodule.sum_mem _ fun j _ => mul_mem_mul (hAS j) (hVS j)
  have hInl' (i : Fin m) : finSumFinEquiv (Sum.inl i) = castM i := Fin.ext rfl
  have hW' : finSumFinEquiv (Sum.inr (0 : Fin 2)) = idxW m := Fin.ext (by simp)
  have hE' : finSumFinEquiv (Sum.inr (1 : Fin 2)) = idxE m := Fin.ext (by simp)
  have hLZ0_11 :
      ((c2LeftRowOp r 0 * Z₀).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ = 1 :=
    Matrix.ext fun i j => by
      simp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
        c2LeftRowOp_mul_apply, show castM i ≠ idxW m by simp [Fin.ext_iff]; omega, ↓reduceIte,
        Matrix.one_apply]
      exact (c2ProdSum_entries hStd hAS hAa hAf hVS hVv).1 i j
  have hLZ0_21 :
      ((c2LeftRowOp r 0 * Z₀).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 :=
    Matrix.ext fun i j => by
      fin_cases i
      · simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
          Fin.zero_eta, hW', Z₀, Matrix.mul_sum, Matrix.sum_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [(c2LeftRowOp_mul_prod hStd r 0 (hAS l) (hVS l)).2.2.2.1]
        have := hctA l; rw [c2ctLM_apply] at this; rw [this]; simp
      · simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
          Fin.mk_one, hE', Z₀, Matrix.mul_sum, Matrix.sum_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [(c2LeftRowOp_mul_prod hStd r 0 (hAS l) (hVS l)).2.2.2.2.2.2.1, hAf l, zero_mul]
  have hLBot0 (M N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) (hN : N ∈ S)
      (hMf : c2fLM m M = 0) (hMct : c2ctLM r M = 0) :
      ((c2LeftRowOp r 0 * (M * N)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 :=
    Matrix.ext fun i j => by
      fin_cases i
      · simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
          Fin.zero_eta, hW', Matrix.zero_apply]
        rw [(c2LeftRowOp_mul_prod hStd r 0 hM hN).2.2.2.1]
        rw [c2ctLM_apply] at hMct; rw [hMct]; simp
      · simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
          Fin.mk_one, hE', Matrix.zero_apply]
        rw [(c2LeftRowOp_mul_prod hStd r 0 hM hN).2.2.2.2.2.2.1, hMf, zero_mul]
  by_cases hMgEx : ∃ Mg ∈ S, c2fLM m Mg = 0 ∧ c2ctLM r Mg = 0 ∧ c2gLM m Mg ≠ 0
  · obtain ⟨Mg, hMgS, hMgf, hMgct, hMgg⟩ := hMgEx
    let W₁ := ((c2LeftRowOp r 0 * (Mv * A k)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂
    let W₂ := ((c2LeftRowOp r 0 * (Mg * Ng)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂
    have hW1_10 : W₁ 1 0 = 0 := by
      simp only [W₁, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, hE', hW']
      rw [(c2LeftRowOp_mul_prod hStd r 0 hMvS (hAS k)).2.2.2.2.2.2.2.1, hMvf, hAf k]; simp
    have hW2_10 : W₂ 1 0 = 0 := by
      simp only [W₂, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, hE', hW']
      rw [(c2LeftRowOp_mul_prod hStd r 0 hMgS hNgS).2.2.2.2.2.2.2.1, hMgf, hNgf]; simp
    have hW1_00 : W₁ 0 0 ≠ 0 := by
      simp only [W₁, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, hW']
      rw [(c2LeftRowOp_mul_prod hStd r 0 hMvS (hAS k)).2.2.2.2.1, hAa k, hAf k]
      rw [c2ctLM_apply] at hMvct; rw [hMvct]
      simpa [dotProduct, Pi.single_apply] using hMvk
    have hW2_11 : W₂ 1 1 ≠ 0 := by
      simp only [W₂, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, hE']
      rw [(c2LeftRowOp_mul_prod hStd r 0 hMgS hNgS).2.2.2.2.2.2.2.2, hMgf, hNgg]
      simpa using hMgg
    obtain ⟨s, hs⟩ := exists_isUnit_two_by_two_upper hW1_10 hW2_10 hW1_00 hW2_11
    let Z₁ := s • (Mv * A k) + Mg * Ng
    have hZ1S : Z₁ ∈ (S * S : Submodule ℂ _) :=
      (S * S).add_mem ((S * S).smul_mem s (mul_mem_mul hMvS (hAS k))) (mul_mem_mul hMgS hNgS)
    have hLZ1_21 :
        ((c2LeftRowOp r 0 * Z₁).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 := by
      have hSub : ((c2LeftRowOp r 0 * Z₁).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ =
          s • ((c2LeftRowOp r 0 * (Mv * A k)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ +
          ((c2LeftRowOp r 0 * (Mg * Ng)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ := by
        ext i j; simp [-map_smul, Z₁, Matrix.mul_add, Matrix.toBlocks₂₁]
      rw [hSub, hLBot0 Mv (A k) hMvS (hAS k) hMvf hMvct, hLBot0 Mg Ng hMgS hNgS hMgf hMgct]; simp
    have hLZ1_22 :
        IsUnit ((c2LeftRowOp r 0 * Z₁).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ := by
      convert hs using 1; ext i j
      simp [-map_smul, Z₁, W₁, W₂, Matrix.mul_add, Matrix.toBlocks₂₂]
    obtain ⟨t, ht⟩ := exists_isUnit_smul_add_of_block_upper hLZ0_21 hLZ1_21
      (hLZ0_11 ▸ isUnit_one) hLZ1_22
    exact ⟨t • Z₀ + Z₁, (S * S).add_mem ((S * S).smul_mem t hZ0S) hZ1S, ht⟩
  · push Not at hMgEx
    let X₀ := c2LeftRowOp r 0 * Z₀
    let X₁ := c2LeftRowOp r 0 * (Mv * A k)
    let X₂ := c2LeftRowOp r 0 * (Ng * Ng)
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ[X] := Matrix.of fun i j =>
      Polynomial.C (X₀ i.castSucc j.castSucc) * Polynomial.X ^ 2 +
      Polynomial.C (X₁ i.castSucc j.castSucc) * Polynomial.X +
      Polynomial.C (X₂ i.castSucc j.castSucc)
    have hInl'' (i : Fin m) : Fin.castAdd 2 i = castM i := rfl
    have hW'' : Fin.natAdd m (0 : Fin 2) = idxW m := Fin.ext (by simp)
    have hX0_tl (i j : Fin m) : X₀ (castM i) (castM j) = if i = j then 1 else 0 := by
      have h := congrFun (congrFun hLZ0_11 i) j
      simpa [X₀, Matrix.toBlocks₁₁, hInl'', Matrix.one_apply] using h
    have hX0_wl (j : Fin m) : X₀ (idxW m) (castM j) = 0 := by
      have h := congrFun (congrFun hLZ0_21 0) j
      simpa [X₀, Matrix.toBlocks₂₁, hInl'', hW''] using h
    have hX1_wl (j : Fin m) : X₁ (idxW m) (castM j) = 0 := by
      have h := congrFun (congrFun (hLBot0 Mv (A k) hMvS (hAS k) hMvf hMvct) 0) j
      simpa [X₁, Matrix.toBlocks₂₁, hInl'', hW''] using h
    have hX1_ww : X₁ (idxW m) (idxW m) = c2vLM m Mv k := by
      dsimp only [X₁]
      rw [(c2LeftRowOp_mul_prod hStd r 0 hMvS (hAS k)).2.2.2.2.1, hAa k, hAf k]
      rw [c2ctLM_apply] at hMvct; rw [hMvct]; simp [dotProduct, Pi.single_apply]
    have hPne : P.det ≠ 0 :=
      det_quadratic_pencil_ne_zero X₂ hX0_tl hX0_wl hX1_wl (hX1_ww.symm ▸ hMvk)
    obtain ⟨u, hu⟩ := exists_forall_eval_ne_zero Finset.univ ![P.det]
      (fun i _ => by fin_cases i; exact hPne)
    let Z := u ^ 2 • Z₀ + u • (Mv * A k) + Ng * Ng
    have hZS : Z ∈ (S * S : Submodule ℂ _) :=
      (S * S).add_mem ((S * S).add_mem ((S * S).smul_mem (u ^ 2) hZ0S)
        ((S * S).smul_mem u (mul_mem_mul hMvS (hAS k)))) (mul_mem_mul hNgS hNgS)
    have hLZ_row (j : Fin (m + 2)) (hj : j ≠ idxE m) :
        (c2LeftRowOp r 0 * Z) (idxE m) j = 0 := by
      have hEq : (c2LeftRowOp r 0 * Z) (idxE m) j =
          u ^ 2 * X₀ (idxE m) j + u * X₁ (idxE m) j + X₂ (idxE m) j := by
        simp [Z, X₀, X₁, X₂, Matrix.mul_add]
      rw [hEq]
      have h0 : X₀ (idxE m) j = 0 := by
        simp only [X₀, Z₀, Matrix.mul_sum, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hgl : c2gLM m (A l) = 0 := hMgEx (A l) (hAS l) (hAf l) (hctA l)
        rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with h1 | h2 | h3
        · rw [show j = castM ⟨j.val, h1⟩ from Fin.ext rfl,
            (c2LeftRowOp_mul_prod hStd r 0 (hAS l) (hVS l)).2.2.2.2.2.2.1, hAf l, zero_mul]
        · rw [show j = idxW m from Fin.ext h2,
            (c2LeftRowOp_mul_prod hStd r 0 (hAS l) (hVS l)).2.2.2.2.2.2.2.1, hAf l, hgl]; simp
        · exact absurd (Fin.ext h3) hj
      have h1 : X₁ (idxE m) j = 0 := by
        have hgv : c2gLM m Mv = 0 := hMgEx Mv hMvS hMvf hMvct
        rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with h1 | h2 | h3
        · rw [show j = castM ⟨j.val, h1⟩ from Fin.ext rfl]
          dsimp only [X₁]
          rw [(c2LeftRowOp_mul_prod hStd r 0 hMvS (hAS k)).2.2.2.2.2.2.1, hMvf, zero_mul]
        · rw [show j = idxW m from Fin.ext h2]
          dsimp only [X₁]
          rw [(c2LeftRowOp_mul_prod hStd r 0 hMvS (hAS k)).2.2.2.2.2.2.2.1, hMvf, hgv]; simp
        · exact absurd (Fin.ext h3) hj
      have h2 : X₂ (idxE m) j = 0 := by
        rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with h1 | h2 | h3
        · rw [show j = castM ⟨j.val, h1⟩ from Fin.ext rfl]
          dsimp only [X₂]
          rw [(c2LeftRowOp_mul_prod hStd r 0 hNgS hNgS).2.2.2.2.2.2.1, hNgf, zero_mul]
        · rw [show j = idxW m from Fin.ext h2]
          dsimp only [X₂]
          rw [(c2LeftRowOp_mul_prod hStd r 0 hNgS hNgS).2.2.2.2.2.2.2.1, hNgf]; simp
        · exact absurd (Fin.ext h3) hj
      simp [h0, h1, h2]
    have hLZ_ee : (c2LeftRowOp r 0 * Z) (idxE m) (idxE m) = 1 := by
      have hEq : (c2LeftRowOp r 0 * Z) (idxE m) (idxE m) =
          u ^ 2 * X₀ (idxE m) (idxE m) + u * X₁ (idxE m) (idxE m) + X₂ (idxE m) (idxE m) := by
        simp [Z, X₀, X₁, X₂, Matrix.mul_add]
      rw [hEq]
      have h0 : X₀ (idxE m) (idxE m) = 0 := by
        simp only [X₀, Z₀, Matrix.mul_sum, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hgl : c2gLM m (A l) = 0 := hMgEx (A l) (hAS l) (hAf l) (hctA l)
        rw [(c2LeftRowOp_mul_prod hStd r 0 (hAS l) (hVS l)).2.2.2.2.2.2.2.2, hAf l, hgl]; simp
      have h1 : X₁ (idxE m) (idxE m) = 0 := by
        have hgv : c2gLM m Mv = 0 := hMgEx Mv hMvS hMvf hMvct
        dsimp only [X₁]
        rw [(c2LeftRowOp_mul_prod hStd r 0 hMvS (hAS k)).2.2.2.2.2.2.2.2, hMvf, hgv]; simp
      have h2 : X₂ (idxE m) (idxE m) = 1 := by
        dsimp only [X₂]
        rw [(c2LeftRowOp_mul_prod hStd r 0 hNgS hNgS).2.2.2.2.2.2.2.2, hNgf, hNgg]; simp
      simp [h0, h1, h2]
    have hSub :
        ((c2LeftRowOp r 0 * Z).submatrix (idxE m).succAbove (idxE m).succAbove).det ≠ 0 := by
      have hEv : (c2LeftRowOp r 0 * Z).submatrix (idxE m).succAbove (idxE m).succAbove =
          (Polynomial.evalRingHom u).mapMatrix P := Matrix.ext fun i j => by
        have hSucc (x : Fin (m + 1)) : (idxE m).succAbove x = x.castSucc := by
          rw [show idxE m = Fin.last (m + 1) from Fin.ext rfl, Fin.succAbove_last]
        simp [P, Z, X₀, X₁, X₂, hSucc, Matrix.mul_add, RingHom.mapMatrix_apply]; ring
      rw [hEv, ← RingHom.map_det]
      exact hu 0 (Finset.mem_univ 0)
    have hLZdet : (c2LeftRowOp r 0 * Z).det ≠ 0 :=
      det_ne_zero_of_single_row (idxE m) (idxE m) hLZ_row (hLZ_ee ▸ one_ne_zero) hSub
    exact ⟨Z, hZS, (Matrix.isUnit_iff_isUnit_det Z).mpr (isUnit_iff_ne_zero.mpr fun h0 =>
      hLZdet (by rw [Matrix.det_mul, h0, mul_zero]))⟩

/-- Shared `g ≡ 0` square-invertibility lemma when `Nd ∈ S ∩ ker v` has `d(Nd) = 1` and
`v(Mv) ⬝ᵥ b(A k) = 0`. -/
theorem exists_isUnit_mem_sq_of_kerV_d_one_and_vb_zero {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    (hg0 : ∀ M ∈ S, c2gLM m M = 0)
    {A V : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hAS : ∀ j, A j ∈ S) (hAa : ∀ j, c2aLM m (A j) = Pi.single j 1) (hAf : ∀ j, c2fLM m (A j) = 0)
    (hVS : ∀ j, V j ∈ S) (hVv : ∀ j, c2vLM m (V j) = Pi.single j 1)
    {Af Nd Mv : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hAfS : Af ∈ S) (hAff : c2fLM m Af = 1)
    (hNdS : Nd ∈ S) (hNdv : c2vLM m Nd = 0) (hNdd : c2dLM m Nd = 1)
    {k : Fin m} (hMvS : Mv ∈ S) (hMvf : c2fLM m Mv = 0)
    (hMvct : c2cLM m Mv - (fun j => c2cLM m (A j)) ⬝ᵥ c2aLM m Mv = 0)
    (hMvk : c2vLM m Mv k ≠ 0) (hMvb : c2vLM m Mv ⬝ᵥ c2bLM m (A k) = 0) :
    ∃ Z ∈ (S * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)), IsUnit Z := by
  let r : Fin m → ℂ := fun j => c2cLM m (A j)
  let rf : ℂ := c2cLM m Af
  let Z₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ j : Fin m, A j * V j
  have hZ0S : Z₀ ∈ (S * S : Submodule ℂ _) :=
    Submodule.sum_mem _ fun j _ => mul_mem_mul (hAS j) (hVS j)
  have hInl' (i : Fin m) : finSumFinEquiv (Sum.inl i) = castM i := Fin.ext rfl
  have hW' : finSumFinEquiv (Sum.inr (0 : Fin 2)) = idxW m := Fin.ext (by simp)
  have hE' : finSumFinEquiv (Sum.inr (1 : Fin 2)) = idxE m := Fin.ext (by simp)
  have hLZ0_11 :
      ((c2LeftRowOp r rf * Z₀).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ = 1 :=
    Matrix.ext fun i j => by
      simp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
        c2LeftRowOp_mul_apply, show castM i ≠ idxW m by simp [Fin.ext_iff]; omega, ↓reduceIte,
        Matrix.one_apply]
      exact (c2ProdSum_entries hStd hAS hAa hAf hVS hVv).1 i j
  have hLZ0_21 :
      ((c2LeftRowOp r rf * Z₀).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 :=
    Matrix.ext fun i j => by
      fin_cases i
      · simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
          Fin.zero_eta, hW', Z₀, Matrix.mul_sum, Matrix.sum_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [(c2LeftRowOp_mul_prod hStd r rf (hAS l) (hVS l)).2.2.2.1, hAa l, hAf l]; simp [r]
      · simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
          Fin.mk_one, hE', Z₀, Matrix.mul_sum, Matrix.sum_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [(c2LeftRowOp_mul_prod hStd r rf (hAS l) (hVS l)).2.2.2.2.2.2.1, hAf l, zero_mul]
  have hBotMv :
      ((c2LeftRowOp r rf * (Mv * A k)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 :=
    Matrix.ext fun i j => by
      fin_cases i
      · simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
          Fin.zero_eta, hW', Matrix.zero_apply]
        rw [(c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k)).2.2.2.1, hMvf]
        simpa [r] using Or.inl hMvct
      · simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
          Fin.mk_one, hE', Matrix.zero_apply]
        rw [(c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k)).2.2.2.2.2.2.1, hMvf, zero_mul]
  have hBotAf :
      ((c2LeftRowOp r rf * (Af * Nd)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 :=
    Matrix.ext fun i j => by
      fin_cases i
      · simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
          Fin.zero_eta, hW', Matrix.zero_apply]
        rw [(c2LeftRowOp_mul_prod hStd r rf hAfS hNdS).2.2.2.1, hNdv]; simp
      · simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl',
          Fin.mk_one, hE', Matrix.zero_apply]
        rw [(c2LeftRowOp_mul_prod hStd r rf hAfS hNdS).2.2.2.2.2.2.1, hNdv]; simp
  let W₁ := ((c2LeftRowOp r rf * (Mv * A k)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂
  let W₂ := ((c2LeftRowOp r rf * (Af * Nd)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂
  have hW1 : W₁ = ![![c2vLM m Mv k, 0], ![0, 0]] := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j
    · simp only [W₁, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, Fin.zero_eta, hW',
        Matrix.cons_val_zero]
      rw [(c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k)).2.2.2.2.1, hAa k, hAf k, hMvf]
      dsimp only [r]; rw [hMvct]; simp [dotProduct, Pi.single_apply]
    · simp only [W₁, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, Fin.zero_eta,
        Fin.mk_one, hW', hE', Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k)).2.2.2.2.2.1, hMvb, hg0 _ (hAS k), hMvf]
      dsimp only [r]; rw [hMvct]; simp
    · simp only [W₁, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, Fin.zero_eta,
        Fin.mk_one, hW', hE', Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k)).2.2.2.2.2.2.2.1, hMvf, hAf k]; simp
    · simp only [W₁, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, Fin.mk_one, hE',
        Matrix.cons_val_one]
      rw [(c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k)).2.2.2.2.2.2.2.2, hMvf, hg0 _ hMvS]; simp
  have hW2_11 : W₂ 1 1 = 1 := by
    simp only [W₂, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, hE']
    rw [(c2LeftRowOp_mul_prod hStd r rf hAfS hNdS).2.2.2.2.2.2.2.2, hAff, hNdd, hg0 _ hAfS]; simp
  let pDet := linPolyC W₂.det (c2vLM m Mv k)
  obtain ⟨s, hs⟩ := exists_forall_eval_ne_zero Finset.univ ![pDet]
    (fun i _ => by fin_cases i; exact linPolyC_ne_zero_right _ hMvk)
  have hBR1 : IsUnit ((c2LeftRowOp r rf * (s • (Mv * A k) + Af * Nd)).submatrix finSumFinEquiv
      finSumFinEquiv).toBlocks₂₂ := by
    have hEq : ((c2LeftRowOp r rf * (s • (Mv * A k) + Af * Nd)).submatrix finSumFinEquiv
        finSumFinEquiv).toBlocks₂₂ = s • W₁ + W₂ := by
      ext i j; simp [-map_smul, W₁, W₂, Matrix.mul_add, Matrix.toBlocks₂₂]
    rw [hEq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    have hGoal : (s • W₁ + W₂) 0 0 * (s • W₁ + W₂) 1 1 -
        (s • W₁ + W₂) 0 1 * (s • W₁ + W₂) 1 0 = W₂.det + c2vLM m Mv k * s := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two]
      rw [hW1, hW2_11]; simp; ring
    rw [hGoal]; simpa [pDet] using hs 0 (Finset.mem_univ 0)
  have hBot1 : ((c2LeftRowOp r rf * (s • (Mv * A k) + Af * Nd)).submatrix finSumFinEquiv
      finSumFinEquiv).toBlocks₂₁ = 0 := by
    have hEq : ((c2LeftRowOp r rf * (s • (Mv * A k) + Af * Nd)).submatrix finSumFinEquiv
        finSumFinEquiv).toBlocks₂₁ =
        s • ((c2LeftRowOp r rf * (Mv * A k)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ +
        ((c2LeftRowOp r rf * (Af * Nd)).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ := by
      ext i j; simp [-map_smul, Matrix.mul_add, Matrix.toBlocks₂₁]
    rw [hEq, hBotMv, hBotAf]; simp
  obtain ⟨t, ht⟩ := exists_isUnit_smul_add_of_block_upper hLZ0_21 hBot1
    (hLZ0_11 ▸ isUnit_one) hBR1
  exact ⟨t • Z₀ + (s • (Mv * A k) + Af * Nd),
    (S * S).add_mem ((S * S).smul_mem t hZ0S) ((S * S).add_mem
      ((S * S).smul_mem s (mul_mem_mul hMvS (hAS k))) (mul_mem_mul hAfS hNdS)), ht⟩

/-- For `r = c(A ·)` and `v(Mv) k ≠ 0`, some `t₀` makes the upper-left `(m + 1) × (m + 1)` corner of
`L (t₀ ∑ j, A j * V j + Mv * A k)` invertible, `L` being the row operation of `r`. -/
private lemma exists_isUnit_topLeft_smul_sum_add {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    {A V : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hAS : ∀ j, A j ∈ S) (hAa : ∀ j, c2aLM m (A j) = Pi.single j 1) (hAf : ∀ j, c2fLM m (A j) = 0)
    (hVS : ∀ j, V j ∈ S) (hVv : ∀ j, c2vLM m (V j) = Pi.single j 1)
    {r : Fin m → ℂ} (hr : ∀ j, r j = c2cLM m (A j))
    {Mv : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} {k : Fin m} (hMvS : Mv ∈ S)
    (hMvct : c2cLM m Mv - r ⬝ᵥ c2aLM m Mv = 0) (hMvk : c2vLM m Mv k ≠ 0) :
    ∃ t₀ : ℂ, IsUnit ((c2LeftRowOp r 0 * (t₀ • (∑ j : Fin m, A j * V j) + Mv * A k)).submatrix
      Fin.castSucc Fin.castSucc) := by
  let e := finSumFinEquiv (m := m) (n := 1)
  have hInl (i : Fin m) : (e (Sum.inl i)).castSucc = castM i := Fin.ext rfl
  have hInr : (e (Sum.inr (0 : Fin 1))).castSucc = idxW m := Fin.ext (by simp [e])
  let M₀ := (c2LeftRowOp r 0 * ∑ j : Fin m, A j * V j).submatrix Fin.castSucc Fin.castSucc
  let M₁ := (c2LeftRowOp r 0 * (Mv * A k)).submatrix Fin.castSucc Fin.castSucc
  have hB0_11 : (M₀.submatrix e e).toBlocks₁₁ = 1 := Matrix.ext fun i j => by
    simp only [M₀, Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, hInl,
      c2LeftRowOp_mul_apply, show castM i ≠ idxW m by simp [Fin.ext_iff]; omega, ↓reduceIte,
      Matrix.one_apply]
    exact (c2ProdSum_entries hStd hAS hAa hAf hVS hVv).1 i j
  have hB0_21 : (M₀.submatrix e e).toBlocks₂₁ = 0 := Matrix.ext fun i j => by
    fin_cases i
    simp only [M₀, Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl,
      Fin.zero_eta, hInr, Matrix.mul_sum, Matrix.sum_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [(c2LeftRowOp_mul_prod hStd r 0 (hAS l) (hVS l)).2.2.2.1, hAa l]; simp [hr]
  have hB1_21 : (M₁.submatrix e e).toBlocks₂₁ = 0 := Matrix.ext fun i j => by
    fin_cases i
    simp only [M₁, Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, hInl,
      Fin.zero_eta, hInr, Matrix.zero_apply]
    rw [(c2LeftRowOp_mul_prod hStd r 0 hMvS (hAS k)).2.2.2.1, hMvct]; simp
  have hB1_22 : IsUnit (M₁.submatrix e e).toBlocks₂₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
    simp only [M₁, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, hInr]
    rw [(c2LeftRowOp_mul_prod hStd r 0 hMvS (hAS k)).2.2.2.2.1, hAa k, hAf k, hMvct]
    simpa [dotProduct, Pi.single_apply] using hMvk
  obtain ⟨t₀, ht₀⟩ := exists_isUnit_smul_add_of_block_upper (L := 1)
    (by simpa [e] using hB0_21) (by simpa [e] using hB1_21)
    (by simp [e, hB0_11]) (by simpa [e] using hB1_22)
  refine ⟨t₀, ?_⟩; convert ht₀ using 1; ext i j; simp [M₀, M₁, Matrix.mul_add]

/-- Generic `g ≡ 0` full-`â` branch: `∃ Mb ∈ ker f, b Mb ≠ 0` and
`∃ M₂ ∈ ker f, N₂ ∈ S, v M₂ ⬝ᵥ b N₂ ≠ 0`. -/
theorem exists_isUnit_mem_sq_dim_ahat_full_branchA {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    (hg0 : ∀ M ∈ S, c2gLM m M = 0)
    {A V : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hAS : ∀ j, A j ∈ S) (hAa : ∀ j, c2aLM m (A j) = Pi.single j 1) (hAf : ∀ j, c2fLM m (A j) = 0)
    (hVS : ∀ j, V j ∈ S) (hVv : ∀ j, c2vLM m (V j) = Pi.single j 1)
    {Af Mv Mb M₂ N₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hAfS : Af ∈ S) (hAff : c2fLM m Af = 1)
    {k : Fin m} (hMvS : Mv ∈ S) (hMvf : c2fLM m Mv = 0)
    (hMvct : c2cLM m Mv - (fun j => c2cLM m (A j)) ⬝ᵥ c2aLM m Mv = 0) (hMvk : c2vLM m Mv k ≠ 0)
    (hMbS : Mb ∈ S) (hMbf : c2fLM m Mb = 0) (hMbb : c2bLM m Mb ≠ 0)
    (hM2S : M₂ ∈ S) (hM2f : c2fLM m M₂ = 0) (hN2S : N₂ ∈ S)
    (hM2N2 : c2vLM m M₂ ⬝ᵥ c2bLM m N₂ ≠ 0) :
    ∃ Z ∈ (S * S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)), IsUnit Z := by
  let r : Fin m → ℂ := fun j => c2cLM m (A j)
  let Z₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ j : Fin m, A j * V j
  have hZ0S : Z₀ ∈ (S * S : Submodule ℂ _) :=
    Submodule.sum_mem _ fun j _ => mul_mem_mul (hAS j) (hVS j)
  have hX1Ex : ∃ t₀ : ℂ,
      IsUnit ((c2LeftRowOp r 0 * (t₀ • Z₀ + Mv * A k)).submatrix Fin.castSucc Fin.castSucc) :=
    exists_isUnit_topLeft_smul_sum_add hStd hAS hAa hAf hVS hVv (fun _ => rfl) hMvS hMvct hMvk
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, c2bLM m Mb i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hMbb (funext h)
  obtain ⟨t₀, ht₀⟩ := hX1Ex
  let X₁ := t₀ • Z₀ + Mv * A k
  have hX1S : X₁ ∈ (S * S : Submodule ℂ _) :=
    (S * S).add_mem ((S * S).smul_mem t₀ hZ0S) (mul_mem_mul hMvS (hAS k))
  let b1 : ℂ := ∑ j : Fin m, (t₀ * c2fLM m (V j)) * c2bLM m (A j) i₀
  let p1 := polyDetLinear ((c2LeftRowOp r 0 * (Mb * Af)).submatrix Fin.castSucc Fin.castSucc)
    ((c2LeftRowOp r 0 * X₁).submatrix Fin.castSucc Fin.castSucc)
  let p2 := linPolyC b1 (c2bLM m Mb i₀)
  obtain ⟨s₂, hs₂⟩ := exists_forall_eval_ne_zero Finset.univ ![p1, p2] (fun i _ => by
    fin_cases i
    · exact polyDetLinear_ne_zero_of_isUnit_right _ ht₀
    · exact linPolyC_ne_zero_right _ hi₀)
  let X₂ := X₁ + s₂ • (Mb * Af)
  have hX2TL : IsUnit ((c2LeftRowOp r 0 * X₂).submatrix Fin.castSucc Fin.castSucc) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hEq : (c2LeftRowOp r 0 * X₂).submatrix Fin.castSucc Fin.castSucc =
        s₂ • ((c2LeftRowOp r 0 * (Mb * Af)).submatrix Fin.castSucc Fin.castSucc) +
        (c2LeftRowOp r 0 * X₁).submatrix Fin.castSucc Fin.castSucc := by
      rw [show X₂ = X₁ + s₂ • (Mb * Af) from rfl, Matrix.mul_add, Matrix.mul_smul]
      ext i j; exact add_comm _ _
    rw [hEq]; simpa [p1, polyDetLinear_eval] using hs₂ 0 (Finset.mem_univ 0)
  have hb2Ne : b1 + c2bLM m Mb i₀ * s₂ ≠ 0 := by simpa [p2] using hs₂ 1 (Finset.mem_univ 1)
  let vb2 : ℂ := (∑ j : Fin m, t₀ * (c2vLM m (A j) ⬝ᵥ c2bLM m (V j))) +
    c2vLM m Mv ⬝ᵥ c2bLM m (A k) + s₂ * (c2vLM m Mb ⬝ᵥ c2bLM m Af)
  let q1 := polyDetLinear ((c2LeftRowOp r 0 * (M₂ * N₂)).submatrix Fin.castSucc Fin.castSucc)
    ((c2LeftRowOp r 0 * X₂).submatrix Fin.castSucc Fin.castSucc)
  let q2 := linPolyC (b1 + c2bLM m Mb i₀ * s₂) (c2fLM m N₂ * c2bLM m M₂ i₀)
  let q3 := linPolyC vb2 (c2vLM m M₂ ⬝ᵥ c2bLM m N₂)
  obtain ⟨s₃, hs₃⟩ := exists_forall_eval_ne_zero Finset.univ ![q1, q2, q3] (fun i _ => by
    fin_cases i
    · exact polyDetLinear_ne_zero_of_isUnit_right _ hX2TL
    · exact linPolyC_ne_zero_left hb2Ne _
    · exact linPolyC_ne_zero_right _ hM2N2)
  let X₀ := X₂ + s₃ • (M₂ * N₂)
  have hX0S : X₀ ∈ (S * S : Submodule ℂ _) :=
    (S * S).add_mem ((S * S).add_mem hX1S ((S * S).smul_mem s₂ (mul_mem_mul hMbS hAfS)))
      ((S * S).smul_mem s₃ (mul_mem_mul hM2S hN2S))
  have hX0TL : IsUnit ((c2LeftRowOp r 0 * X₀).submatrix Fin.castSucc Fin.castSucc) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hEq : (c2LeftRowOp r 0 * X₀).submatrix Fin.castSucc Fin.castSucc =
        s₃ • ((c2LeftRowOp r 0 * (M₂ * N₂)).submatrix Fin.castSucc Fin.castSucc) +
        (c2LeftRowOp r 0 * X₂).submatrix Fin.castSucc Fin.castSucc := by
      rw [show X₀ = X₂ + s₃ • (M₂ * N₂) from rfl, Matrix.mul_add, Matrix.mul_smul]
      ext i j; exact add_comm _ _
    rw [hEq]; simpa [q1, polyDetLinear_eval] using hs₃ 0 (Finset.mem_univ 0)
  have hBot0 : ∀ j : Fin (m + 2), (c2LeftRowOp r 0 * X₀) (Fin.last (m + 1)) j = 0 := fun j => by
    have hZeroProd (M N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) (hN : N ∈ S)
        (hMf : c2fLM m M = 0) : (c2LeftRowOp r 0 * (M * N)) (idxE m) j = 0 := by
      rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with h1 | h2 | h3
      · rw [show j = castM ⟨j.val, h1⟩ from Fin.ext rfl,
          (c2LeftRowOp_mul_prod hStd r 0 hM hN).2.2.2.2.2.2.1, hMf, zero_mul]
      · rw [show j = idxW m from Fin.ext h2,
          (c2LeftRowOp_mul_prod hStd r 0 hM hN).2.2.2.2.2.2.2.1, hMf, hg0 M hM]; simp
      · rw [show j = idxE m from Fin.ext h3,
          (c2LeftRowOp_mul_prod hStd r 0 hM hN).2.2.2.2.2.2.2.2, hMf, hg0 M hM]; simp
    rw [show Fin.last (m + 1) = idxE m from Fin.ext rfl]
    simp only [X₀, X₂, X₁, Z₀, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_zero fun l _ => hZeroProd (A l) (V l) (hAS l) (hVS l) (hAf l),
      hZeroProd Mv (A k) hMvS (hAS k) hMvf, hZeroProd Mb Af hMbS hAfS hMbf,
      hZeroProd M₂ N₂ hM2S hN2S hM2f]; simp
  obtain ⟨⟨TL', TLinv, hTL1, _⟩, hTLeq⟩ := id hX0TL
  let colLast : Fin (m + 1) → ℂ := fun i => (c2LeftRowOp r 0 * X₀) i.castSucc (idxE m)
  let x₀ : Fin (m + 2) → ℂ := Fin.lastCases (1 : ℂ) (fun i => -(TLinv *ᵥ colLast) i)
  have hx0Last : x₀ (Fin.last (m + 1)) = 1 := Fin.lastCases_last
  have hx0_LX0 : (c2LeftRowOp r 0 * X₀) *ᵥ x₀ = 0 := funext fun i => by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [Matrix.mulVec, dotProduct, hBot0]
    · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Fin.sum_univ_castSucc, hx0Last, mul_one]
      have hStep : ∑ j : Fin (m + 1),
          (c2LeftRowOp r 0 * X₀) i'.castSucc j.castSucc * x₀ j.castSucc = -(colLast i') := by
        have h1 : (TL' *ᵥ (-(TLinv *ᵥ colLast))) i' = -(colLast i') := by
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hTL1, Matrix.one_mulVec, Pi.neg_apply]
        have h2 : ∑ j : Fin (m + 1), TL' i' j * (-(TLinv *ᵥ colLast) j) = -(colLast i') := h1
        have hTL' : ∀ j : Fin (m + 1), TL' i' j = (c2LeftRowOp r 0 * X₀) i'.castSucc j.castSucc :=
          fun j => by simpa using congrFun (congrFun hTLeq i') j
        simpa [x₀, hTL'] using h2
      rw [hStep]; simp [colLast, show Fin.last (m + 1) = idxE m from Fin.ext rfl]
  have hx0_X0 : X₀ *ᵥ x₀ = 0 := by
    obtain ⟨⟨L', Linv, _, hL2⟩, hLeq⟩ := c2LeftRowOp_isUnit r 0
    have h := congrArg (Linv *ᵥ ·) hx0_LX0
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hLeq, hL2, Matrix.one_mul,
      Matrix.mulVec_zero] at h; exact h
  obtain ⟨N, hNS, hNx⟩ : ∃ N ∈ S, (N *ᵥ x₀) (idxW m) ≠ 0 := by
    by_contra hAll; push Not at hAll
    have hProdTop (M N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) (hN : N ∈ S) :
        ((M * N) *ᵥ x₀) (castM i₀) = x₀ (idxW m) * c2fLM m N * c2bLM m M i₀ := by
      rw [← Matrix.mulVec_mulVec]
      have hNE : (N *ᵥ x₀) (idxE m) = x₀ (idxW m) * c2fLM m N := by
        simp only [Matrix.mulVec, dotProduct, sum_fin_add_two, hStd.zero_botLeft N hN,
          zero_mul, Finset.sum_const_zero, zero_add, show N (idxE m) (idxE m) = 0 from hg0 N hN,
          add_zero, c2fLM_apply]; ring
      change ∑ k : Fin (m + 2), M (castM i₀) k * (N *ᵥ x₀) k = _
      rw [sum_fin_add_two, Finset.sum_eq_zero fun j _ => by rw [hStd.zero_topLeft M hM i₀ j,
        zero_mul], zero_add, hAll N hN, mul_zero, zero_add, hNE]; simp [c2bLM_apply]; ring
    have hTop0 : x₀ (idxW m) * (b1 + c2bLM m Mb i₀ * s₂ +
        c2fLM m N₂ * c2bLM m M₂ i₀ * s₃) = 0 := by
      have h := congrFun hx0_X0 (castM i₀)
      simp only [X₀, X₂, X₁, Z₀, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
        Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [Finset.sum_congr rfl fun j _ => hProdTop (A j) (V j) (hAS j) (hVS j),
        hProdTop Mv (A k) hMvS (hAS k), hProdTop Mb Af hMbS hAfS,
        hProdTop M₂ N₂ hM2S hN2S, hAf k, hAff] at h
      have hSum : t₀ * ∑ j : Fin m, x₀ (idxW m) * c2fLM m (V j) * c2bLM m (A j) i₀ =
          x₀ (idxW m) * b1 := by
        simp only [b1, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      linear_combination h - hSum
    have hq2Ne : b1 + c2bLM m Mb i₀ * s₂ + c2fLM m N₂ * c2bLM m M₂ i₀ * s₃ ≠ 0 := by
      simpa [q2] using hs₃ 1 (Finset.mem_univ 1)
    have hSigma0 : x₀ (idxW m) = 0 := (mul_eq_zero.mp hTop0).resolve_right hq2Ne
    have hProdW (M N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S) (hN : N ∈ S) :
        ((M * N) *ᵥ x₀) (idxW m) = c2vLM m M ⬝ᵥ c2bLM m N := by
      rw [← Matrix.mulVec_mulVec]
      have hNT (j : Fin m) : (N *ᵥ x₀) (castM j) = c2bLM m N j := by
        simp only [Matrix.mulVec, dotProduct, sum_fin_add_two, hStd.zero_topLeft N hN j,
          zero_mul, Finset.sum_const_zero, zero_add, hSigma0, mul_zero,
          show idxE m = Fin.last (m + 1) from Fin.ext rfl, hx0Last, mul_one, c2bLM_apply]
      have hNE : (N *ᵥ x₀) (idxE m) = 0 := by
        simp only [Matrix.mulVec, dotProduct, sum_fin_add_two, hStd.zero_botLeft N hN,
          zero_mul, Finset.sum_const_zero, hSigma0, mul_zero,
          show N (idxE m) (idxE m) = 0 from hg0 N hN, add_zero]
      change ∑ k : Fin (m + 2), M (idxW m) k * (N *ᵥ x₀) k = _
      rw [sum_fin_add_two, hAll N hN, mul_zero, add_zero, hNE, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [hNT j]; rfl
    have hW0 : vb2 + c2vLM m M₂ ⬝ᵥ c2bLM m N₂ * s₃ = 0 := by
      have h := congrFun hx0_X0 (idxW m)
      simp only [X₀, X₂, X₁, Z₀, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
        Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [Finset.sum_congr rfl fun j _ => hProdW (A j) (V j) (hAS j) (hVS j),
        hProdW Mv (A k) hMvS (hAS k), hProdW Mb Af hMbS hAfS,
        hProdW M₂ N₂ hM2S hN2S] at h
      have hSum : ∑ j : Fin m, t₀ * (c2vLM m (A j) ⬝ᵥ c2bLM m (V j)) =
          t₀ * ∑ j : Fin m, c2vLM m (A j) ⬝ᵥ c2bLM m (V j) := (Finset.mul_sum ..).symm
      dsimp only [vb2]; linear_combination h + hSum
    have hq3Ne : vb2 + c2vLM m M₂ ⬝ᵥ c2bLM m N₂ * s₃ ≠ 0 := by
      simpa [q3] using hs₃ 2 (Finset.mem_univ 2)
    exact hq3Ne hW0
  have hPair : ((c2LeftRowOp r 0 * (Af * N)) *ᵥ x₀) (Fin.last (m + 1)) ≠ 0 := by
    rw [show Fin.last (m + 1) = idxE m from Fin.ext rfl]
    have hEq : ((c2LeftRowOp r 0 * (Af * N)) *ᵥ x₀) (idxE m) = (N *ᵥ x₀) (idxW m) := by
      simp only [Matrix.mulVec, dotProduct, sum_fin_add_two]
      rw [Finset.sum_congr rfl fun j _ => by
            rw [(c2LeftRowOp_mul_prod hStd r 0 hAfS hNS).2.2.2.2.2.2.1, hAff, one_mul],
        (c2LeftRowOp_mul_prod hStd r 0 hAfS hNS).2.2.2.2.2.2.2.1,
        (c2LeftRowOp_mul_prod hStd r 0 hAfS hNS).2.2.2.2.2.2.2.2,
        hAff, hg0 Af hAfS]; simp
    rw [hEq]; exact hNx
  obtain ⟨t, ht⟩ := exists_isUnit_smul_add_of_topLeft_unit_botRow_zero hBot0 hX0TL
    hx0_LX0 hx0Last hPair
  refine ⟨t • X₀ + Af * N, (S * S).add_mem ((S * S).smul_mem t hX0S)
    (mul_mem_mul hAfS hNS), (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 =>
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ht)) ?_)⟩
  rw [show t • (c2LeftRowOp r 0 * X₀) + c2LeftRowOp r 0 * (Af * N) =
    c2LeftRowOp r 0 * (t • X₀ + Af * N) by rw [← Matrix.mul_smul, ← Matrix.mul_add],
    Matrix.det_mul, h0, mul_zero]

end Matrix
