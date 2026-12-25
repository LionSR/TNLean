/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.RowBorderedSkewRect
public import TNLean.MPS.FundamentalTheorem.Refinement.RectRankThreeCompression
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankThreeSkewBranch
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankTwoCompression
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic.LinearCombination

/-!
# Classification of `4 × n` (`n ≥ 5`) Kernel-Free Rank-`≤ 3` Matrix Subspaces

This module proves `Matrix.rank_le_three_four_by_ge_five_classification`: every kernel-free
complex linear subspace `L ≤ M_{4 × n}(ℂ)` (`n ≥ 5`) of dimension at least `5` whose elements all
have rank at most `3` is `(n - 1, 1)`-compressed, `(n - 2, 1)`-compressed, `(n - 1, 2)`-compressed,
or satisfies `Matrix.IsRowBorderedSkewThreeRect L`.

## Main result

- `Matrix.rank_le_three_four_by_ge_five_classification`: the four-branch classification. When the
  last rows of a normalized space are multiples of one vector,
  `Matrix.exists_compressed_of_hyperplane` gives a compression directly.

## Source reference

- `arXiv:1708.00029`, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module Submodule LinearMap

namespace Matrix

/-- **Classification of `4 × n` (`n ≥ 5`) kernel-free rank-`≤ 3` subspaces of dim `≥ 5`.**
Every kernel-free complex linear subspace `L ≤ M_{4 × n}(ℂ)` (`n ≥ 5`) with
`5 ≤ finrank ℂ L` whose elements all have rank at most `3` is `(n - 1, 1)`-compressed,
`(n - 2, 1)`-compressed, `(n - 1, 2)`-compressed, or satisfies `IsRowBorderedSkewThreeRect L`.
Source context: arXiv:1708.00029, Theorem 4.1. -/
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
      map_lrMap_kernel_rank_finrank hPPi hPiP hQQi hQiQ hNoR hNoL hRank
    have hDim' : 5 ≤ finrank ℂ (L.map (lrMap P Q)) := hDimEq'.symm ▸ hDim
    have pbAll {L₀ : Submodule ℂ (Matrix (Fin 4) (Fin n) ℂ)}
        {P₀ P₀i : Matrix (Fin 4) (Fin 4) ℂ} {Q₀ Q₀i : Matrix (Fin n) (Fin n) ℂ}
        (h1 : P₀ * P₀i = 1) (h2 : P₀i * P₀ = 1)
        (h3 : Q₀ * Q₀i = 1) (h4 : Q₀i * Q₀ = 1)
        (hOut : IsRectCompressed (L₀.map (lrMap P₀ Q₀)) (n - 1) 1 ∨
          IsRectCompressed (L₀.map (lrMap P₀ Q₀)) (n - 2) 1 ∨
          IsRectCompressed (L₀.map (lrMap P₀ Q₀)) (n - 1) 2 ∨
          IsRowBorderedSkewThreeRect (L₀.map (lrMap P₀ Q₀))) :
        IsRectCompressed L₀ (n - 1) 1 ∨ IsRectCompressed L₀ (n - 2) 1 ∨
          IsRectCompressed L₀ (n - 1) 2 ∨ IsRowBorderedSkewThreeRect L₀ := by
      rcases hOut with c | c | c | c
      · exact Or.inl (isRectCompressed_of_map_lrMap h1 h2 h4 c)
      · exact Or.inr (Or.inl (isRectCompressed_of_map_lrMap h1 h2 h4 c))
      · exact Or.inr (Or.inr (Or.inl (isRectCompressed_of_map_lrMap h1 h2 h4 c)))
      · exact Or.inr (Or.inr (Or.inr (c.of_mul_left_right ⟨⟨P₀, P₀i, h1, h2⟩, rfl⟩
          ⟨⟨Q₀, Q₀i, h3, h4⟩, rfl⟩ fun _ => Submodule.mem_map)))
    refine pbAll hPPi hPiP hQQi hQiQ ?_
    let L' := L.map (lrMap P Q)
    have hE₃ : diag3Mat 4 n ∈ L' := ⟨A, hAL, hPAQ⟩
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
    have h4 : 3 ≤ 4 := by decide
    have hn3 : 3 ≤ n := by omega
    rcases (by omega : finrank ℂ (range vLM) = 1 ∨ finrank ℂ (range vLM) = 2 ∨
        finrank ℂ (range vLM) = 3) with hv1 | hv2 | hv3
    · -- The last rows are multiples of one vector `a`; restrict to the hyperplane orthogonal to it.
      obtain ⟨a, haV, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := range vLM)
        fun hbot => by rw [hbot, finrank_bot] at hv1; omega
      have hVeq : ℂ ∙ a = range vLM := Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haV))
        (by rw [finrank_span_singleton ha0, hv1])
      obtain ⟨⟨M₀, hM₀⟩, hM₀a⟩ := haV
      have hrow {M : Matrix (Fin 4) (Fin n) ℂ} (hM : M ∈ L') :
          ∃ c : ℂ, ∀ x, (M *ᵥ x) 3 = c * (M₀ *ᵥ x) 3 := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (show vLM ⟨M, hM⟩ ∈ ℂ ∙ a from hVeq ▸ ⟨⟨M, hM⟩, rfl⟩)
        refine ⟨c, fun x => ?_⟩
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) < 3
        · have := congrFun hc ⟨j, hj⟩
          rw [← hM₀a] at this
          change c * M₀ 3 j = M 3 j at this
          rw [← this, mul_assoc]
        · rw [(diag3_block_identities_four_rect (by omega) hE₃ hRank' hM (by omega)).1,
            (diag3_block_identities_four_rect (by omega) hE₃ hRank' hM₀ (by omega)).1]
          simp
      let ψ : (Fin n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 3 ∘ₗ M₀.mulVecLin
      have hψ : ψ ≠ 0 := fun h => ha0 <| funext fun j => by
        have := LinearMap.congr_fun h (Pi.single ⟨j, by omega⟩ 1)
        rw [← hM₀a]
        change M₀ 3 ⟨j, by omega⟩ = 0
        simpa [ψ, Matrix.mulVec_single_one] using this
      have hker : finrank ℂ (ker ψ) + 1 = finrank ℂ (Fin n → ℂ) := by
        have := ψ.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hψ), finrank_top,
          Module.finrank_self] at this
        omega
      rcases exists_compressed_of_hyperplane (S := L'.map (Matrix.toLin' (R := ℂ)).toLinearMap)
          (by rintro _ ⟨M, hM, rfl⟩; exact hRank' M hM) (by simpa using hn)
          (fun x hx => hNoR' x fun M hM => hx _ (mem_map_of_mem hM)) hker
          (I := ker (LinearMap.proj 3 : (Fin 4 → ℂ) →ₗ[ℂ] ℂ))
          (by
            rintro _ ⟨M, hM, rfl⟩ x hx
            obtain ⟨c, hc⟩ := hrow hM
            exact (hc x).trans (by rw [show (M₀ *ᵥ x) 3 = 0 from hx, mul_zero]))
          (mem_map_of_mem hM₀) (fun hle => hψ (LinearMap.ext fun x => hle ⟨x, rfl⟩))
        with ⟨W, hW, h⟩ | ⟨V, W, hV, hW, h⟩
      · obtain ⟨W', hWW', -, hW'⟩ := Submodule.exists_le_le_finrank_eq (le_top : W ≤ ⊤) hW
          (by rw [finrank_top, Module.finrank_fin_fun]; norm_num)
        rw [Module.finrank_fin_fun] at hker
        exact Or.inr (Or.inr (Or.inl ⟨ker ψ, W', by omega, hW',
          fun M hM v hv => hWW' (h _ (mem_map_of_mem hM) v hv)⟩))
      · rw [Module.finrank_fin_fun] at hV
        exact Or.inr (Or.inl ⟨V, W, by omega, hW, fun M hM => h _ (mem_map_of_mem hM)⟩)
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
      obtain ⟨T, Tinv, hTTi, hTiT, hTia⟩ := exists_unit_fin_three_map_zero ha0
      have hTe0 : T *ᵥ Pi.single 0 1 = a := by
        rw [← hTia, Matrix.mulVec_mulVec, hTTi, Matrix.one_mulVec]
      have h1 := blockDiag3Id_mul_inv h4 hTiT
      have h2 := blockDiag3Id_mul_inv h4 hTTi
      have h3 := blockDiag3Id_mul_inv hn3 hTTi
      have h4' := blockDiag3Id_mul_inv hn3 hTiT
      obtain ⟨hNoR₁, _, hRank₁, _⟩ :=
        map_lrMap_kernel_rank_finrank h1 h2 h3 h4' hNoR' hNoL' hRank'
      refine pbAll h1 h2 h3 h4' ?_
      let L₁ := L'.map (lrMap (blockDiag3Id h4 Tinv) (blockDiag3Id hn3 T))
      have hDot0 (y : Fin 3 → ℂ) (hy : y ∈ range vLM) : (Tᵀ *ᵥ y) 0 = 0 := by
        have h : (Tᵀ *ᵥ y) 0 = y ⬝ᵥ (T *ᵥ Pi.single 0 1) := by
          rw [Matrix.mulVec_single_one]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply, mul_comm]
        rw [h, hTe0]; exact haAnn y hy
      have hV0₁ (M : Matrix (Fin 4) (Fin n) ℂ) (hM : M ∈ L₁) :
          M 3 ⟨0, by omega⟩ = 0 := by
        obtain ⟨B, hB, rfl⟩ := hM
        rw [show lrMap _ _ B 3 ⟨0, by omega⟩ = _ from
          blockDiag3Id_conj_ge_lt h4 hn3 Tinv T B (le_refl 3) (by norm_num)]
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
              refine ⟨⟨lrMap (blockDiag3Id h4 Tinv) (blockDiag3Id hn3 T) B,
                mem_map_of_mem hB⟩, funext fun i => ?_⟩
              have hr1 :=
                blockDiag3Id_conj_ge_lt h4 hn3 Tinv T B (i := 3) (le_refl 3)
                  (j := ⟨1, by omega⟩) (by norm_num)
              have hr2 :=
                blockDiag3Id_conj_ge_lt h4 hn3 Tinv T B (i := 3) (le_refl 3)
                  (j := ⟨2, by omega⟩) (by norm_num)
              fin_cases i <;> simpa [v12, lrMap, ← hBy, vLM] using ‹_›⟩,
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
          ⟨_, hE₃, blockDiag3Id_conj_diag3 h4 hn3 hTiT⟩ hNoR₁ hRank₁ hV0₁ M1.property M2.property
          ⟨congrFun hM1 0, congrFun hM1 1⟩ ⟨congrFun hM2 0, congrFun hM2 1⟩ with c2 | c4
      · exact Or.inr (Or.inl c2)
      · exact Or.inr (Or.inr (Or.inr c4))
    · exact (rank_le_three_four_by_ge_five_dim_v_three_false hn L' hE₃ hNoR' hRank' hDim'
        (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun, hv3]))).elim

end Matrix
