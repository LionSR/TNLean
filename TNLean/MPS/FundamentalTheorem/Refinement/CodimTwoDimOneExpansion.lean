/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedNormForm
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoDimOneStepThree
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoDetPerturb
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedStepTwo
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankTwoCompression
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Dimension-1 `â` (`dim â(S) = 1`) cubic expansion for `(m, 1)`-compressed subspaces

Proves `S^3` invertibility and `HasWordExpansion` for every irreducible `(m, 1)`-compressed
subspace `S ≤ M_{m+2}(ℂ)` (`m ≥ 3`, `d ≥ 5`) in `CodimTwoStd` normal form with `dim â(S) = 1`.
Source context: de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1,
lines 715--818.

1. `Matrix.exists_isUnit_mem_cube_of_codimTwoStd_a_zero`: produces an invertible element in `S^3`
   for `a ≡ 0`, `m ≥ 3`, and `5 ≤ dim S`.
2. `Matrix.exists_isUnit_mem_cube_of_codimTwoStd_dim_ahat_one`: conjugates the `a ≡ 0` cubic
   invertibility result back to arbitrary `CodimTwoStd` subspaces with `dim â(S) = 1` and
   `5 ≤ dim S`.
3. `Matrix.hasWordExpansion_of_codimTwoStd_dim_ahat_one`: `HasWordExpansion S` for every
   irreducible `S ≤ M_{m+2}(ℂ)` (`m ≥ 3`) with `CodimTwoStd S` and `dim â(S) = 1`.

**Scope restriction (dimension-1 `â` codimension-2 expansion):** Covers irreducible
`(m, 1)`-compressed subspaces with `m ≥ 3` (`d ≥ 5`) and `dim â(S) = 1`; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (mem_map mem_map_of_mem mul_mem_mul)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace Matrix
/-- A matrix of an `a ≡ 0` codimension-2 standard subspace whose coordinates
`(b, v, c, d, f, g)` all vanish is zero. -/
private lemma c2_eq_zero_of_coords {m : ℕ} {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM m M = 0)
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hM : M ∈ S)
    (hb : c2bLM m M = 0) (hv : c2vLM m M = 0) (hc : c2cLM m M = 0) (hd : c2dLM m M = 0)
    (hf : c2fLM m M = 0) (hg : c2gLM m M = 0) : M = 0 := Matrix.ext fun i j => by
    rcases (by omega : (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1) with hi | hi | hi <;>
    rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with hj | hj | hj
    · rw [show i = castM ⟨i.val, hi⟩ from Fin.ext rfl, show j = castM ⟨j.val, hj⟩ from Fin.ext rfl]
      exact hStd.zero_topLeft M hM _ _
    · rw [show i = castM ⟨i.val, hi⟩ from Fin.ext rfl, show j = idxW m from Fin.ext hj]
      exact congrFun (ha0 M hM) _
    · rw [show i = castM ⟨i.val, hi⟩ from Fin.ext rfl, show j = idxE m from Fin.ext hj]
      exact congrFun hb _
    · rw [show i = idxW m from Fin.ext hi, show j = castM ⟨j.val, hj⟩ from Fin.ext rfl]
      exact congrFun hv _
    · rw [show i = idxW m from Fin.ext hi, show j = idxW m from Fin.ext hj]; exact hc
    · rw [show i = idxW m from Fin.ext hi, show j = idxE m from Fin.ext hj]; exact hd
    · rw [show i = idxE m from Fin.ext hi, show j = castM ⟨j.val, hj⟩ from Fin.ext rfl]
      exact hStd.zero_botLeft M hM _
    · rw [show i = idxE m from Fin.ext hi, show j = idxW m from Fin.ext hj]; exact hf
    · rw [show i = idxE m from Fin.ext hi, show j = idxE m from Fin.ext hj]; exact hg

/-- Common-left-kernel case of the `S^3` invertibility argument for `a ≡ 0` codimension-2
subspaces: it is contradictory. -/
private lemma c2cube_false_of_left_ker {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM m M = 0)
    (hbSurj : ∀ y : Fin m → ℂ, ∃ M ∈ S, c2bLM m M = y)
    {A₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hA0S : A₀ ∈ S) (hA0f : c2fLM m A₀ = 1)
    (hA0c : c2cLM m A₀ = 0)
    (dr gr : Fin m → ℂ) {dtLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ}
    (hdt_apply : ∀ M, dtLM M = c2dLM m M - dr ⬝ᵥ c2bLM m M)
    {U : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    {brLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hFam1 : ∀ M₁ M₂ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ, M₁ ∈ S → M₂ ∈ S → c2cLM m M₂ = 0 →
      c2fLM m M₂ = 0 → M₃ ∈ S → M₁ * M₂ * M₃ ∈ U)
    (hBrEntries : ∀ Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ,
      brLM Z 0 0 = (c2DimOneLeftOp dr gr * Z) (idxW m) (idxW m) ∧
      brLM Z 0 1 = (c2DimOneLeftOp dr gr * Z) (idxW m) (idxE m) ∧
      brLM Z 1 0 = (c2DimOneLeftOp dr gr * Z) (idxE m) (idxW m) ∧
      brLM Z 1 1 = (c2DimOneLeftOp dr gr * Z) (idxE m) (idxE m))
    {u : Fin 2 → ℂ} (hune : u ≠ 0)
    (hCol : ∀ W ∈ U.map brLM, range W.mulVecLin ≤ ℂ ∙ u) : False := by
  have hScf : ∃ M₂₀ ∈ S, c2cLM m M₂₀ = 0 ∧ c2fLM m M₂₀ = 0 ∧ ∃ k : Fin m, c2vLM m M₂₀ k ≠ 0 :=
    exists_v_ne_zero_in_ker_two hm hStd.v_surj (c2cLM m) (c2fLM m)
  let η : Fin 2 → ℂ := ![-u 1, u 0]
  have hηne : η ≠ 0 := fun h0 => hune (funext fun i => by
    fin_cases i
    · simpa [η] using congrFun h0 1
    · simpa [η] using congrFun h0 0)
  have hLker (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hZU : Z ∈ U) (j : Fin 2) :
      η 0 * brLM Z 0 j + η 1 * brLM Z 1 j = 0 := by
    have hMem : (brLM Z).mulVecLin (Pi.single j 1) ∈ Submodule.span ℂ {u} :=
      hCol (brLM Z) (mem_map_of_mem hZU) ⟨Pi.single j 1, rfl⟩
    obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp hMem
    have h0 : w * u 0 = brLM Z 0 j := by simpa [Matrix.mulVec_single] using congrFun hw 0
    have h1 : w * u 1 = brLM Z 1 j := by simpa [Matrix.mulVec_single] using congrFun hw 1
    rw [← h0, ← h1]; simp [η]; ring
  obtain ⟨M₂₀, hM20S, hM20c, hM20f, k₀, hM20vk⟩ := hScf
  obtain ⟨M₃₀, hM30S, hM30b⟩ := hbSurj (Pi.single k₀ 1)
  have hv20b30 : c2vLM m M₂₀ ⬝ᵥ c2bLM m M₃₀ = c2vLM m M₂₀ k₀ := by
    rw [hM30b]; simp [dotProduct, Pi.single_apply]
  have hη1 : η 1 = 0 := by
    have h0 := hLker _ (hFam1 A₀ M₂₀ A₀ hA0S hM20S hM20c hM20f hA0S) 0
    have h1 := hLker _ (hFam1 A₀ M₂₀ M₃₀ hA0S hM20S hM20c hM20f hM30S) 1
    have hE0 := hBrEntries (A₀ * M₂₀ * A₀)
    have hE1 := hBrEntries (A₀ * M₂₀ * M₃₀)
    rw [hE0.1, hE0.2.2.1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr hA0S hM20S hA0S).2.2.2.1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr hA0S hM20S hA0S).2.2.2.2.2.1,
      hA0c, hA0f, hM20c, hM20f] at h0
    rw [hE1.2.1, hE1.2.2.2,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr hA0S hM20S hM30S).2.2.2.2.1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr hA0S hM20S hM30S).2.2.2.2.2.2,
      hA0c, hA0f, hM20c, hM20f, hv20b30] at h1
    have hProd : η 1 * c2vLM m M₂₀ k₀ = 0 := by linear_combination h1 - c2gLM m M₃₀ * h0
    exact (mul_eq_zero.mp hProd).resolve_right hM20vk
  have hη0 : η 0 ≠ 0 := fun h0 => hηne (funext fun i => by fin_cases i <;> assumption)
  have hRow0 (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hZU : Z ∈ U) (j : Fin 2) :
      brLM Z 0 j = 0 := by
    have h := hLker Z hZU j; rw [hη1, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hη0
  have hc0 : ∀ M₁ ∈ S, c2cLM m M₁ = 0 := fun M₁ hM1S => by
    have h0 := hRow0 _ (hFam1 M₁ M₂₀ A₀ hM1S hM20S hM20c hM20f hA0S) 0
    have h1 := hRow0 _ (hFam1 M₁ M₂₀ M₃₀ hM1S hM20S hM20c hM20f hM30S) 1
    rw [(hBrEntries _).1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr hM1S hM20S hA0S).2.2.2.1,
      hA0f, hM20c, hM20f] at h0
    rw [(hBrEntries _).2.1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr hM1S hM20S hM30S).2.2.2.2.1,
      hM20c, hM20f, hv20b30] at h1
    have hProd : c2cLM m M₁ * c2vLM m M₂₀ k₀ = 0 := by linear_combination h1 - c2gLM m M₃₀ * h0
    exact (mul_eq_zero.mp hProd).resolve_right hM20vk
  have hOrth : ∀ u ∈ (S ⊓ ker dtLM).map (c2vLM m),
      ∀ w ∈ (S ⊓ ker (c2fLM m)).map (c2bLM m), u ⬝ᵥ w = 0 := by
    rintro _ ⟨M₁, ⟨hM1S, hM1dt⟩, rfl⟩ _ ⟨M₂, ⟨hM2S, hM2f⟩, rfl⟩
    have h0 := hRow0 _ (hFam1 M₁ M₂ A₀ hM1S hM2S (hc0 M₂ hM2S) (mem_ker.mp hM2f) hA0S) 0
    rw [(hBrEntries _).1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr hM1S hM2S hA0S).2.2.2.1,
      hA0f, hc0 M₁ hM1S, hc0 M₂ hM2S, mem_ker.mp hM2f,
      (hdt_apply M₁).symm.trans (mem_ker.mp hM1dt)] at h0
    simpa using h0
  have hSumLe := finrank_add_le_of_dotProduct_zero hOrth
  have hVge : m - 1 ≤ finrank ℂ ((S ⊓ ker dtLM).map (c2vLM m)) := by
    have h1 := finrank_map_le_inf_ker_add_one S (c2vLM m) dtLM
    have hTop : finrank ℂ (S.map (c2vLM m)) = m := by
      have hEq : S.map (c2vLM m) = ⊤ := eq_top_iff.mpr fun y _ => by
        obtain ⟨M, hM, rfl⟩ := hStd.v_surj y; exact mem_map_of_mem hM
      rw [hEq, finrank_top, Module.finrank_fin_fun ℂ]
    omega
  have hBge : m - 1 ≤ finrank ℂ ((S ⊓ ker (c2fLM m)).map (c2bLM m)) := by
    have h1 := finrank_map_le_inf_ker_add_one S (c2bLM m) (c2fLM m)
    have hTop : finrank ℂ (S.map (c2bLM m)) = m := by
      have hEq : S.map (c2bLM m) = ⊤ := eq_top_iff.mpr fun y _ => by
        obtain ⟨M, hM, rfl⟩ := hbSurj y; exact mem_map_of_mem hM
      rw [hEq, finrank_top, Module.finrank_fin_fun ℂ]
    omega
  omega

/-- Common-right-kernel case `ξ 1 = 0` of the `S^3` invertibility argument for `a ≡ 0`
codimension-2 subspaces: it is contradictory. -/
private lemma c2cube_false_of_right_ker_zero {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM m M = 0)
    (hbSurj : ∀ y : Fin m → ℂ, ∃ M ∈ S, c2bLM m M = y)
    {A₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hA0S : A₀ ∈ S) (hA0f : c2fLM m A₀ = 1)
    (hA0c : c2cLM m A₀ = 0) (hDim5 : 5 ≤ finrank ℂ S)
    {B : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hBS : ∀ i, B i ∈ S)
    (hBv : ∀ i, c2vLM m (B i) = Pi.single i 1)
    (dr gr : Fin m → ℂ) {dtLM gtLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ}
    (hdt_apply : ∀ M, dtLM M = c2dLM m M - dr ⬝ᵥ c2bLM m M)
    (hgt_apply : ∀ M, gtLM M = c2gLM m M - gr ⬝ᵥ c2bLM m M)
    {U : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    {brLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hFam1 : ∀ M₁ M₂ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ, M₁ ∈ S → M₂ ∈ S → c2cLM m M₂ = 0 →
      c2fLM m M₂ = 0 → M₃ ∈ S → M₁ * M₂ * M₃ ∈ U)
    (hFam2 : ∀ M₁ M₂ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ, M₁ ∈ S → M₂ ∈ S → M₃ ∈ S →
      c2vLM m M₃ = 0 → M₁ * M₂ * M₃ ∈ U)
    (hBrEntries : ∀ Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ,
      brLM Z 0 0 = (c2DimOneLeftOp dr gr * Z) (idxW m) (idxW m) ∧
      brLM Z 0 1 = (c2DimOneLeftOp dr gr * Z) (idxW m) (idxE m) ∧
      brLM Z 1 0 = (c2DimOneLeftOp dr gr * Z) (idxE m) (idxW m) ∧
      brLM Z 1 1 = (c2DimOneLeftOp dr gr * Z) (idxE m) (idxE m))
    {ξ : Fin 2 → ℂ}
    (hRk : ∀ Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ, Z ∈ U → ∀ i : Fin 2,
      brLM Z i 0 * ξ 0 + brLM Z i 1 * ξ 1 = 0) (hξne : ξ ≠ 0) (hξ1 : ξ 1 = 0) : False := by
  have hDimBcf : m - 2 ≤ finrank ℂ ((S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m)).map (c2bLM m)) := by
    have h1 := finrank_map_le_inf_ker_add_one S (c2bLM m) (c2cLM m)
    have h2 := finrank_map_le_inf_ker_add_one (S ⊓ ker (c2cLM m)) (c2bLM m) (c2fLM m)
    have hTop : finrank ℂ (S.map (c2bLM m)) = m := by
      have hEq : S.map (c2bLM m) = ⊤ := eq_top_iff.mpr fun y _ => by
        obtain ⟨M, hM, rfl⟩ := hbSurj y; exact mem_map_of_mem hM
      rw [hEq, finrank_top, Module.finrank_fin_fun ℂ]
    omega
  have hξ0 : ξ 0 ≠ 0 := fun h0 => hξne (funext fun i => by fin_cases i <;> assumption)
  have hCol0 (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hZU : Z ∈ U) (i : Fin 2) :
      brLM Z i 0 = 0 := by
    have h := hRk Z hZU i; rw [hξ1, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hξ0
  have hE1 (M₁ M₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (h1 : M₁ ∈ S) (h2 : M₂ ∈ S)
      (h2c : c2cLM m M₂ = 0) (h2f : c2fLM m M₂ = 0) :
      c2vLM m M₁ ⬝ᵥ c2bLM m M₂ + c2cLM m M₁ * c2dLM m M₂ + dtLM M₁ * c2gLM m M₂ = 0 := by
    have h := hCol0 _ (hFam1 M₁ M₂ A₀ h1 h2 h2c h2f hA0S) 0
    rw [(hBrEntries _).1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr h1 h2 hA0S).2.2.2.1,
      hA0f, h2c, h2f] at h
    rw [hdt_apply]; linear_combination h
  have hE2 (M₁ M₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (h1 : M₁ ∈ S) (h2 : M₂ ∈ S)
      (h2c : c2cLM m M₂ = 0) (h2f : c2fLM m M₂ = 0) :
      c2fLM m M₁ * c2dLM m M₂ + gtLM M₁ * c2gLM m M₂ = 0 := by
    have h := hCol0 _ (hFam1 M₁ M₂ A₀ h1 h2 h2c h2f hA0S) 1
    rw [(hBrEntries _).2.2.1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr h1 h2 hA0S).2.2.2.2.2.1,
      hA0f, h2c, h2f] at h
    rw [hgt_apply]; linear_combination h
  by_cases hgZero : ∀ M₂ ∈ S, c2cLM m M₂ = 0 → c2fLM m M₂ = 0 → c2gLM m M₂ = 0
  · have hbZero : ∀ M₂ ∈ S, c2cLM m M₂ = 0 → c2fLM m M₂ = 0 → c2bLM m M₂ = 0 :=
      fun M₂ h2 h2c h2f => funext fun j => by
        have hg2 := hgZero M₂ h2 h2c h2f
        have hd2 : c2dLM m M₂ = 0 := by
          have h := hE2 A₀ M₂ hA0S h2 h2c h2f; rw [hA0f, hg2] at h; simpa using h
        have h := hE1 (B j) M₂ (hBS j) h2 h2c h2f
        rw [hBv j, single_dotProduct, one_mul, hd2, hg2] at h; simpa using h
    have hBot : (S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m)).map (c2bLM m) = ⊥ :=
      eq_bot_iff.mpr (by
        rintro _ ⟨M₂, ⟨⟨h2, h2c⟩, h2f⟩, rfl⟩
        exact hbZero M₂ h2 (mem_ker.mp h2c) (mem_ker.mp h2f))
    rw [hBot, finrank_bot] at hDimBcf; omega
  · push Not at hgZero
    obtain ⟨M₂₀, hM20S, hM20c, hM20f, hM20g⟩ := hgZero
    have hdRel (M₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (h2 : M₂ ∈ S)
        (h2c : c2cLM m M₂ = 0) (h2f : c2fLM m M₂ = 0) :
        c2dLM m M₂ = -gtLM A₀ * c2gLM m M₂ := by
      have h := hE2 A₀ M₂ hA0S h2 h2c h2f; rw [hA0f, one_mul] at h; linear_combination h
    have hdtRel (M₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (h1 : M₁ ∈ S) :
        dtLM M₁ - gtLM A₀ * c2cLM m M₁ = -(c2gLM m M₂₀)⁻¹ * (c2vLM m M₁ ⬝ᵥ c2bLM m M₂₀) := by
      have h := hE1 M₁ M₂₀ h1 hM20S hM20c hM20f
      rw [hdRel M₂₀ hM20S hM20c hM20f] at h
      have hMul : (dtLM M₁ - gtLM A₀ * c2cLM m M₁) * c2gLM m M₂₀ =
          -(c2vLM m M₁ ⬝ᵥ c2bLM m M₂₀) := by linear_combination h
      calc dtLM M₁ - gtLM A₀ * c2cLM m M₁
          = ((dtLM M₁ - gtLM A₀ * c2cLM m M₁) * c2gLM m M₂₀) * (c2gLM m M₂₀)⁻¹ := by
            field_simp [hM20g]
        _ = -(c2gLM m M₂₀)⁻¹ * (c2vLM m M₁ ⬝ᵥ c2bLM m M₂₀) := by rw [hMul]; ring
    have hbRel (M₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (h2 : M₂ ∈ S)
        (h2c : c2cLM m M₂ = 0) (h2f : c2fLM m M₂ = 0) :
        c2bLM m M₂ = ((c2gLM m M₂₀)⁻¹ * c2gLM m M₂) • c2bLM m M₂₀ := funext fun j => by
      have h := hE1 (B j) M₂ (hBS j) h2 h2c h2f
      rw [hdRel M₂ h2 h2c h2f] at h
      have hdt := hdtRel (B j) (hBS j)
      rw [hBv j, single_dotProduct, one_mul] at h hdt
      have hSub : c2bLM m M₂ j + (dtLM (B j) - gtLM A₀ * c2cLM m (B j)) * c2gLM m M₂ = 0 := by
        linear_combination h
      rw [hdt] at hSub; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination hSub
    have hb20Ne : c2bLM m M₂₀ ≠ 0 := fun h0 => by
      have hBot : (S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m)).map (c2bLM m) = ⊥ :=
        eq_bot_iff.mpr (by
          rintro _ ⟨M₂, ⟨⟨h2, h2c⟩, h2f⟩, rfl⟩
          rw [hbRel M₂ h2 (mem_ker.mp h2c) (mem_ker.mp h2f), h0, smul_zero]
          exact Submodule.zero_mem _)
      rw [hBot, finrank_bot] at hDimBcf; omega
    have hBcfLe1 : finrank ℂ ((S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m)).map (c2bLM m)) ≤ 1 := by
      have hLe : (S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m)).map (c2bLM m) ≤
          Submodule.span ℂ {c2bLM m M₂₀} := by
        rintro _ ⟨M₂, ⟨⟨h2, h2c⟩, h2f⟩, rfl⟩
        rw [Submodule.mem_span_singleton]
        exact ⟨(c2gLM m M₂₀)⁻¹ * c2gLM m M₂,
          (hbRel M₂ h2 (mem_ker.mp h2c) (mem_ker.mp h2f)).symm⟩
      exact (Submodule.finrank_mono hLe).trans (by rw [finrank_span_singleton hb20Ne])
    have hm3 : m = 3 := by omega
    have hKerVge2 : 2 ≤ finrank ℂ (S ⊓ ker (c2vLM m) : Submodule ℂ _) := by
      have hrn := Submodule.finrank_map_add_finrank_inf_ker (c2vLM m) S
      have hMapLe : finrank ℂ (S.map (c2vLM m)) ≤ m :=
        (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℂ).le
      omega
    by_cases hExC : ∃ N ∈ S, c2vLM m N = 0 ∧ c2fLM m N = 0 ∧ c2cLM m N ≠ 0
    · obtain ⟨N, hNS, hNv, hNf, hNc⟩ := hExC
      have hgt0 : gtLM A₀ = 0 := by
        have h := hCol0 _ (hFam2 A₀ A₀ N hA0S hA0S hNS hNv) 1
        rw [(hBrEntries _).2.2.1,
          (c2DimOneLeftOp_mul_three hStd ha0 dr gr hA0S hA0S hNS).2.2.2.2.2.1,
          hA0c, hA0f, hNf, ← hgt_apply] at h
        exact (mul_eq_zero.mp (by linear_combination h)).resolve_right hNc
      have hdt0 (M₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (h1 : M₁ ∈ S) : dtLM M₁ = 0 := by
        have h := hCol0 _ (hFam2 M₁ A₀ N h1 hA0S hNS hNv) 0
        rw [(hBrEntries _).1,
          (c2DimOneLeftOp_mul_three hStd ha0 dr gr h1 hA0S hNS).2.2.2.1,
          hA0c, hA0f, hNf, ← hdt_apply] at h
        exact (mul_eq_zero.mp (by linear_combination h)).resolve_right hNc
      apply hb20Ne; ext j
      have h := hdtRel (B j) (hBS j)
      rw [hdt0 _ (hBS j), hgt0, hBv j, single_dotProduct, one_mul] at h
      have h0 : -(c2gLM m M₂₀)⁻¹ * c2bLM m M₂₀ j = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (inv_ne_zero hM20g))
    · push Not at hExC
      have hKvfLe1 : finrank ℂ (S ⊓ ker (c2vLM m) ⊓ ker (c2fLM m) : Submodule ℂ _) ≤ 1 := by
        have hKer : (S ⊓ ker (c2vLM m) ⊓ ker (c2fLM m)) ⊓ ker (c2gLM m) = ⊥ :=
          eq_bot_iff.mpr fun N ⟨⟨⟨hNS, hNv⟩, hNf⟩, hNg⟩ => by
            have hNc := hExC N hNS (mem_ker.mp hNv) (mem_ker.mp hNf)
            have hNg0 : c2gLM m N = 0 := mem_ker.mp hNg
            have hNb := hbRel N hNS hNc (mem_ker.mp hNf)
            rw [hNg0, mul_zero, zero_smul] at hNb
            have hNd := hdRel N hNS hNc (mem_ker.mp hNf); rw [hNg0, mul_zero] at hNd
            exact c2_eq_zero_of_coords hStd ha0 N hNS hNb (mem_ker.mp hNv) hNc hNd
              (mem_ker.mp hNf) hNg0
        have hrn := Submodule.finrank_map_add_finrank_inf_ker (c2gLM m)
          (S ⊓ ker (c2vLM m) ⊓ ker (c2fLM m))
        rw [hKer, finrank_bot, add_zero] at hrn
        calc finrank ℂ (S ⊓ ker (c2vLM m) ⊓ ker (c2fLM m) : Submodule ℂ _)
            = finrank ℂ ((S ⊓ ker (c2vLM m) ⊓ ker (c2fLM m)).map (c2gLM m)) := hrn.symm
          _ ≤ finrank ℂ ℂ := Submodule.finrank_le _
          _ = 1 := Module.finrank_self ℂ
      obtain ⟨Nf, hNfS, hNfv, hNff⟩ : ∃ Nf ∈ S, c2vLM m Nf = 0 ∧ c2fLM m Nf = 1 := by
        have hNe : ∃ N ∈ S ⊓ ker (c2vLM m), c2fLM m N ≠ 0 := by
          by_contra h; push Not at h
          have hEq : (S ⊓ ker (c2vLM m) ⊓ ker (c2fLM m) : Submodule ℂ _) =
              S ⊓ ker (c2vLM m) := inf_eq_left.mpr fun N hN => mem_ker.mpr (h N hN)
          rw [hEq] at hKvfLe1; omega
        obtain ⟨N, ⟨hNS, hNv⟩, hNf⟩ := hNe
        exact ⟨(c2fLM m N)⁻¹ • N, S.smul_mem _ hNS,
          by rw [map_smul, mem_ker.mp hNv, smul_zero],
          by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hNf]⟩
      have h10 := hCol0 _ (hFam2 A₀ A₀ Nf hA0S hA0S hNfS hNfv) 1
      rw [(hBrEntries _).2.2.1,
        (c2DimOneLeftOp_mul_three hStd ha0 dr gr hA0S hA0S hNfS).2.2.2.2.2.1,
        hA0c, hA0f, hNff, ← hgt_apply] at h10
      have hbA0 : c2bLM m A₀ =
          ((c2gLM m M₂₀)⁻¹ * (c2cLM m Nf + c2gLM m A₀)) • c2bLM m M₂₀ :=
        funext fun j => by
          have h00 := hCol0 _ (hFam2 (B j) A₀ Nf (hBS j) hA0S hNfS hNfv) 0
          rw [(hBrEntries _).1,
            (c2DimOneLeftOp_mul_three hStd ha0 dr gr (hBS j) hA0S hNfS).2.2.2.1,
            hA0c, hA0f, hNff, ← hdt_apply, hBv j, single_dotProduct, one_mul] at h00
          have hdt := hdtRel (B j) (hBS j)
          rw [hBv j, single_dotProduct, one_mul] at hdt
          simp only [Pi.smul_apply, smul_eq_mul]
          linear_combination h00 - c2cLM m (B j) * h10 - (c2cLM m Nf + c2gLM m A₀) * hdt
      have hBfTop : (S ⊓ ker (c2fLM m)).map (c2bLM m) = ⊤ := eq_top_iff.mpr fun y _ => by
        obtain ⟨M, hMS, rfl⟩ := hbSurj y
        let M' := M - c2fLM m M • A₀ +
          (c2fLM m M * (c2gLM m M₂₀)⁻¹ * (c2cLM m Nf + c2gLM m A₀)) • M₂₀
        refine ⟨M', ⟨S.add_mem (S.sub_mem hMS (S.smul_mem _ hA0S)) (S.smul_mem _ hM20S),
          mem_ker.mpr ?_⟩, ?_⟩
        · dsimp only [M']
          rw [map_add, map_sub, map_smul, map_smul, hA0f, hM20f]; simp
        · dsimp only [M']; rw [map_add, map_sub, map_smul, map_smul, hbA0]
          ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hDimBcf2 : 2 ≤ finrank ℂ ((S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m)).map (c2bLM m)) := by
        have hEq : (S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m) : Submodule ℂ _) =
            S ⊓ ker (c2fLM m) ⊓ ker (c2cLM m) := by ac_rfl
        rw [hEq]
        have h1 := finrank_map_le_inf_ker_add_one (S ⊓ ker (c2fLM m)) (c2bLM m) (c2cLM m)
        rw [hBfTop, finrank_top, Module.finrank_fin_fun ℂ] at h1; omega
      omega

/-- Common-right-kernel case `ξ 1 ≠ 0` of the `S^3` invertibility argument for `a ≡ 0`
codimension-2 subspaces: it is contradictory. -/
private lemma c2cube_false_of_right_ker_ne_zero {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM m M = 0)
    (hbSurj : ∀ y : Fin m → ℂ, ∃ M ∈ S, c2bLM m M = y)
    {A₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hA0S : A₀ ∈ S) (hA0f : c2fLM m A₀ = 1)
    (hDim5 : 5 ≤ finrank ℂ S)
    {B : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hBS : ∀ i, B i ∈ S)
    (hBv : ∀ i, c2vLM m (B i) = Pi.single i 1)
    (dr gr : Fin m → ℂ) {gtLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ}
    (hgt_apply : ∀ M, gtLM M = c2gLM m M - gr ⬝ᵥ c2bLM m M)
    {U : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    {brLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hFam1 : ∀ M₁ M₂ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ, M₁ ∈ S → M₂ ∈ S → c2cLM m M₂ = 0 →
      c2fLM m M₂ = 0 → M₃ ∈ S → M₁ * M₂ * M₃ ∈ U)
    (hBrEntries : ∀ Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ,
      brLM Z 0 0 = (c2DimOneLeftOp dr gr * Z) (idxW m) (idxW m) ∧
      brLM Z 0 1 = (c2DimOneLeftOp dr gr * Z) (idxW m) (idxE m) ∧
      brLM Z 1 0 = (c2DimOneLeftOp dr gr * Z) (idxE m) (idxW m) ∧
      brLM Z 1 1 = (c2DimOneLeftOp dr gr * Z) (idxE m) (idxE m))
    {ξ : Fin 2 → ℂ}
    (hRk : ∀ Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ, Z ∈ U → ∀ i : Fin 2,
      brLM Z i 0 * ξ 0 + brLM Z i 1 * ξ 1 = 0) (hξ1 : ¬ξ 1 = 0) : False := by
  have hDimVcf : m - 2 ≤ finrank ℂ ((S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m)).map (c2vLM m)) := by
    have h1 := finrank_map_le_inf_ker_add_one S (c2vLM m) (c2cLM m)
    have h2 := finrank_map_le_inf_ker_add_one (S ⊓ ker (c2cLM m)) (c2vLM m) (c2fLM m)
    have hTop : finrank ℂ (S.map (c2vLM m)) = m := by
      have hEq : S.map (c2vLM m) = ⊤ := eq_top_iff.mpr fun y _ => by
        obtain ⟨M, hM, rfl⟩ := hStd.v_surj y; exact mem_map_of_mem hM
      rw [hEq, finrank_top, Module.finrank_fin_fun ℂ]
    omega
  let lam := ξ 0 * (ξ 1)⁻¹
  let φ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ := lam • c2fLM m + c2gLM m
  have hComb (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hZU : Z ∈ U) (i : Fin 2) :
      lam * brLM Z i 0 + brLM Z i 1 = 0 := by
    have h := hRk Z hZU i
    calc lam * brLM Z i 0 + brLM Z i 1
        = (brLM Z i 0 * ξ 0 + brLM Z i 1 * ξ 1) * (ξ 1)⁻¹ := by
          dsimp only [lam]; field_simp [hξ1]
      _ = 0 := by rw [h, zero_mul]
  have hRow1 (M₂ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (h2 : M₂ ∈ S)
      (h2c : c2cLM m M₂ = 0) (h2f : c2fLM m M₂ = 0) (h3 : M₃ ∈ S) :
      (c2dLM m M₂ + gtLM A₀ * c2gLM m M₂) * φ M₃ + c2vLM m M₂ ⬝ᵥ c2bLM m M₃ = 0 := by
    have h := hComb _ (hFam1 A₀ M₂ M₃ hA0S h2 h2c h2f h3) 1
    have hE := hBrEntries (A₀ * M₂ * M₃)
    rw [hE.2.2.1, hE.2.2.2,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr hA0S h2 h3).2.2.2.2.2.1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr hA0S h2 h3).2.2.2.2.2.2,
      hA0f, h2c, h2f, ← hgt_apply] at h
    simp only [φ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination h
  have hOrth : ∀ u ∈ (S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m)).map (c2vLM m),
      ∀ w ∈ (S ⊓ ker φ).map (c2bLM m), u ⬝ᵥ w = 0 := by
    rintro _ ⟨M₂, ⟨⟨h2, h2c⟩, h2f⟩, rfl⟩ _ ⟨M₃, ⟨h3, h3φ⟩, rfl⟩
    have h := hRow1 M₂ M₃ h2 (mem_ker.mp h2c) (mem_ker.mp h2f) h3
    rw [mem_ker.mp h3φ, mul_zero, zero_add] at h; exact h
  have hSumLe := finrank_add_le_of_dotProduct_zero hOrth
  have hBφge : m - 1 ≤ finrank ℂ ((S ⊓ ker φ).map (c2bLM m)) := by
    have h1 := finrank_map_le_inf_ker_add_one S (c2bLM m) φ
    have hTop : finrank ℂ (S.map (c2bLM m)) = m := by
      have hEq : S.map (c2bLM m) = ⊤ := eq_top_iff.mpr fun y _ => by
        obtain ⟨M, hM, rfl⟩ := hbSurj y; exact mem_map_of_mem hM
      rw [hEq, finrank_top, Module.finrank_fin_fun ℂ]
    omega
  have hVcfLe1 : finrank ℂ ((S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m)).map (c2vLM m)) ≤ 1 := by omega
  have hM3φ : ∃ M₃ ∈ S, φ M₃ ≠ 0 := by
    by_contra h; push Not at h
    have hEq : (S ⊓ ker φ : Submodule ℂ _) = S :=
      inf_eq_left.mpr fun M hM => mem_ker.mpr (h M hM)
    have hBtop : finrank ℂ ((S ⊓ ker φ).map (c2bLM m)) = m := by
      rw [hEq]
      have hT : S.map (c2bLM m) = ⊤ := eq_top_iff.mpr fun y _ => by
        obtain ⟨M, hM, rfl⟩ := hbSurj y; exact mem_map_of_mem hM
      rw [hT, finrank_top, Module.finrank_fin_fun ℂ]
    omega
  obtain ⟨M₃, hM3S, hM3φne⟩ := hM3φ
  have hScfGe3 : 3 ≤ finrank ℂ (S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m) : Submodule ℂ _) := by
    have h1 := finrank_le_inf_ker_add_one S (c2cLM m)
    have h2 := finrank_le_inf_ker_add_one (S ⊓ ker (c2cLM m)) (c2fLM m)
    omega
  let K0 : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :=
    S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m) ⊓ ker (c2vLM m)
  have hK0ge2 : 2 ≤ finrank ℂ K0 := by
    have hrn := Submodule.finrank_map_add_finrank_inf_ker (c2vLM m)
      (S ⊓ ker (c2cLM m) ⊓ ker (c2fLM m))
    dsimp only [K0]; omega
  have hK0gGe1 : 1 ≤ finrank ℂ (K0 ⊓ ker (c2gLM m) : Submodule ℂ _) := by
    have h1 := finrank_le_inf_ker_add_one K0 (c2gLM m); omega
  obtain ⟨M₂, ⟨⟨⟨⟨h2S, h2c⟩, h2f⟩, h2v⟩, h2g⟩, h2ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (p := K0 ⊓ ker (c2gLM m))
      (fun hb => by rw [hb, finrank_bot] at hK0gGe1; omega)
  have h2d : c2dLM m M₂ = 0 := by
    have h := hRow1 M₂ M₃ h2S (mem_ker.mp h2c) (mem_ker.mp h2f) hM3S
    rw [mem_ker.mp h2v, zero_dotProduct, add_zero, mem_ker.mp h2g, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hM3φne
  have h2b : c2bLM m M₂ = 0 := funext fun j => by
    have h := hComb _ (hFam1 (B j) M₂ M₃ (hBS j) h2S (mem_ker.mp h2c) (mem_ker.mp h2f) hM3S) 0
    have hE := hBrEntries (B j * M₂ * M₃)
    rw [hE.1, hE.2.1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr (hBS j) h2S hM3S).2.2.2.1,
      (c2DimOneLeftOp_mul_three hStd ha0 dr gr (hBS j) h2S hM3S).2.2.2.2.1,
      mem_ker.mp h2c, mem_ker.mp h2f, mem_ker.mp h2v, mem_ker.mp h2g, h2d, hBv j,
      single_dotProduct, one_mul, zero_dotProduct] at h
    have hProd : c2bLM m M₂ j * φ M₃ = 0 := by
      simp only [φ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination h
    exact (mul_eq_zero.mp hProd).resolve_right hM3φne
  exact h2ne (c2_eq_zero_of_coords hStd ha0 M₂ h2S h2b (mem_ker.mp h2v) (mem_ker.mp h2c) h2d
    (mem_ker.mp h2f)
    (mem_ker.mp h2g))


/-- **`S^3` invertibility for `a ≡ 0` codimension-2 subspaces (`m ≥ 3`, `dim S ≥ 5`)**:
produces an invertible element in `S^3`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_mem_cube_of_codimTwoStd_a_zero {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM m M = 0)
    (hbSurj : ∀ y : Fin m → ℂ, ∃ M ∈ S, c2bLM m M = y)
    {A₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hA0S : A₀ ∈ S) (hA0f : c2fLM m A₀ = 1) (hA0c : c2cLM m A₀ = 0)
    (hDim5 : 5 ≤ finrank ℂ S) :
    ∃ G ∈ (S ^ 3 : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)), IsUnit G := by
  choose A hAS hAb using fun i : Fin m => hbSurj (Pi.single i 1)
  choose B hBS hBv using fun i : Fin m => hStd.v_surj (Pi.single i 1)
  let dr : Fin m → ℂ := fun i => c2dLM m (A i)
  let gr : Fin m → ℂ := fun i => c2gLM m (A i)
  let L := c2DimOneLeftOp dr gr
  let dtLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ :=
    c2dLM m - ∑ j : Fin m, dr j • (LinearMap.proj j ∘ₗ c2bLM m)
  let gtLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ :=
    c2gLM m - ∑ j : Fin m, gr j • (LinearMap.proj j ∘ₗ c2bLM m)
  have hdt_apply (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
      dtLM M = c2dLM m M - dr ⬝ᵥ c2bLM m M := by simp [dtLM, dotProduct]
  have hgt_apply (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
      gtLM M = c2gLM m M - gr ⬝ᵥ c2bLM m M := by simp [gtLM, dotProduct]
  have hdtA (i : Fin m) : dtLM (A i) = 0 := by
    rw [hdt_apply, hAb i]; simp [dr, dotProduct, Pi.single_apply]
  have hgtA (i : Fin m) : gtLM (A i) = 0 := by
    rw [hgt_apply, hAb i]; simp [gr, dotProduct, Pi.single_apply]
  have hS3eq : (S ^ 3 : Submodule ℂ _) = S * S * S := by rw [pow_succ, sq]
  let Y₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ i : Fin m, A i * A₀ * B i
  have hY1S3 : Y₁ ∈ (S ^ 3 : Submodule ℂ _) := by
    rw [hS3eq]; exact Submodule.sum_mem _ fun i _ => mul_mem_mul (mul_mem_mul (hAS i) hA0S) (hBS i)
  let e := finSumFinEquiv (m := m) (n := 2)
  have hInl (i : Fin m) : e (Sum.inl i) = castM i := Fin.ext rfl
  have hW : e (Sum.inr (0 : Fin 2)) = idxW m := Fin.ext (by simp [e])
  have hE : e (Sum.inr (1 : Fin 2)) = idxE m := Fin.ext (by simp [e])
  have hY1_tl : ((L * Y₁).submatrix e e).toBlocks₁₁ = 1 := Matrix.ext fun r c => by
    change (L * Y₁) (e (Sum.inl r)) (e (Sum.inl c)) = _
    rw [hInl, hInl, Matrix.one_apply]
    simp only [Y₁, Matrix.mul_sum, Matrix.sum_apply]
    rw [Finset.sum_eq_single r (fun i _ hi => by
      rw [(c2DimOneLeftOp_mul_three hStd ha0 dr gr (hAS i) hA0S (hBS i)).1 r c, hAb i,
        Pi.single_eq_of_ne (Ne.symm hi)]; simp) (fun h => absurd (Finset.mem_univ _) h)]
    rw [(c2DimOneLeftOp_mul_three hStd ha0 dr gr (hAS r) hA0S (hBS r)).1 r c, hAb r, hA0f, hBv r]
    simp [Pi.single_apply, eq_comm]
  have hY1_bl : ((L * Y₁).submatrix e e).toBlocks₂₁ = 0 := Matrix.ext fun i c => by
    fin_cases i
    · change (L * Y₁) (e (Sum.inr 0)) (e (Sum.inl c)) = 0
      rw [hW, hInl]; simp only [Y₁, Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [(c2DimOneLeftOp_mul_three hStd ha0 dr gr (hAS l) hA0S (hBS l)).2.1 c, hA0c]
      have hd0 : c2dLM m (A l) - dr ⬝ᵥ c2bLM m (A l) = 0 := (hdt_apply _).symm.trans (hdtA l)
      rw [hd0]; simp
    · change (L * Y₁) (e (Sum.inr 1)) (e (Sum.inl c)) = 0
      rw [hE, hInl]; simp only [Y₁, Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [(c2DimOneLeftOp_mul_three hStd ha0 dr gr (hAS l) hA0S (hBS l)).2.2.1 c, hA0c]
      have hg0 : c2gLM m (A l) - gr ⬝ᵥ c2bLM m (A l) = 0 := (hgt_apply _).symm.trans (hgtA l)
      rw [hg0]; simp
  let brLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun Z => ((L * Z).submatrix e e).toBlocks₂₂
      map_add' := fun X Y => by ext i j; simp [Matrix.mul_add, Matrix.toBlocks₂₂]
      map_smul' := fun c X => by ext i j; simp [Matrix.toBlocks₂₂] }
  let blLM : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin m) ℂ :=
    { toFun := fun Z => ((L * Z).submatrix e e).toBlocks₂₁
      map_add' := fun X Y => by ext i j; simp [Matrix.mul_add, Matrix.toBlocks₂₁]
      map_smul' := fun c X => by ext i j; simp [Matrix.toBlocks₂₁] }
  let U : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) := (S ^ 3) ⊓ ker blLM
  let Bsub : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) := U.map brLM
  suffices hExUnit : ∃ W ∈ Bsub, IsUnit W by
    obtain ⟨W, hWB, hWu⟩ := hExUnit
    obtain ⟨Z₂, ⟨hZ2S3, hZ2bl⟩, rfl⟩ := mem_map.mp hWB
    obtain ⟨t, htU⟩ := exists_isUnit_smul_add_of_block_upper hY1_bl (mem_ker.mp hZ2bl)
      (by rw [hY1_tl]; exact isUnit_one) hWu
    exact ⟨t • Y₁ + Z₂, (S ^ 3).add_mem ((S ^ 3).smul_mem t hY1S3) hZ2S3, htU⟩
  by_contra hAllSing; push Not at hAllSing
  have hRank1 : ∀ W ∈ Bsub, finrank ℂ (range W.mulVecLin) ≤ 1 := fun W hW => by
    have hSing : W.det = 0 := by
      by_contra hne
      exact hAllSing W hW ((Matrix.isUnit_iff_isUnit_det W).mpr (isUnit_iff_ne_zero.mpr hne))
    obtain ⟨v, hvNe, hvZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hSing
    have hKer1 : 1 ≤ finrank ℂ (ker W.mulVecLin) := by
      rw [← finrank_span_singleton (K := ℂ) hvNe]
      exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (mem_ker.mpr hvZero))
    have hrn := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
    rw [Module.finrank_fin_fun ℂ] at hrn; omega
  have hFam1 (M₁ M₂ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (h1 : M₁ ∈ S) (h2 : M₂ ∈ S)
      (h2c : c2cLM m M₂ = 0) (h2f : c2fLM m M₂ = 0) (h3 : M₃ ∈ S) :
      M₁ * M₂ * M₃ ∈ U := by
    refine ⟨hS3eq ▸ mul_mem_mul (mul_mem_mul h1 h2) h3, mem_ker.mpr (Matrix.ext fun i c => ?_)⟩
    fin_cases i
    · change (L * (M₁ * M₂ * M₃)) (e (Sum.inr 0)) (e (Sum.inl c)) = 0
      rw [hW, hInl, (c2DimOneLeftOp_mul_three hStd ha0 dr gr h1 h2 h3).2.1 c, h2c, h2f]; simp
    · change (L * (M₁ * M₂ * M₃)) (e (Sum.inr 1)) (e (Sum.inl c)) = 0
      rw [hE, hInl, (c2DimOneLeftOp_mul_three hStd ha0 dr gr h1 h2 h3).2.2.1 c, h2c, h2f]; simp
  have hFam2 (M₁ M₂ M₃ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (h1 : M₁ ∈ S) (h2 : M₂ ∈ S)
      (h3 : M₃ ∈ S) (h3v : c2vLM m M₃ = 0) : M₁ * M₂ * M₃ ∈ U := by
    refine ⟨hS3eq ▸ mul_mem_mul (mul_mem_mul h1 h2) h3, mem_ker.mpr (Matrix.ext fun i c => ?_)⟩
    fin_cases i
    · change (L * (M₁ * M₂ * M₃)) (e (Sum.inr 0)) (e (Sum.inl c)) = 0
      rw [hW, hInl, (c2DimOneLeftOp_mul_three hStd ha0 dr gr h1 h2 h3).2.1 c, h3v]; simp
    · change (L * (M₁ * M₂ * M₃)) (e (Sum.inr 1)) (e (Sum.inl c)) = 0
      rw [hE, hInl, (c2DimOneLeftOp_mul_three hStd ha0 dr gr h1 h2 h3).2.2.1 c, h3v]; simp
  have hBrEntries (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
      brLM Z 0 0 = (L * Z) (idxW m) (idxW m) ∧ brLM Z 0 1 = (L * Z) (idxW m) (idxE m) ∧
      brLM Z 1 0 = (L * Z) (idxE m) (idxW m) ∧ brLM Z 1 1 = (L * Z) (idxE m) (idxE m) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [brLM, Matrix.toBlocks₂₂, hW]
    · simp [brLM, Matrix.toBlocks₂₂, hW, hE]
    · simp [brLM, Matrix.toBlocks₂₂, hW, hE]
    · simp [brLM, Matrix.toBlocks₂₂, hE]
  rcases rank_le_one_dichotomy_rect Bsub hRank1 with
    ⟨u, hune, hCol⟩ | ⟨ξSub, hξdim, hRker⟩
  · exact c2cube_false_of_left_ker hm hStd ha0 hbSurj hA0S hA0f hA0c dr gr hdt_apply hFam1
      hBrEntries hune hCol
  · -- Common right kernel: `W *ᵥ ξ = 0` for all `W ∈ Bsub`.
    obtain ⟨ξ, hξMem, hξne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ξSub)
      (fun hb => by rw [hb, finrank_bot] at hξdim; omega)
    have hRk (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hZU : Z ∈ U) (i : Fin 2) :
        brLM Z i 0 * ξ 0 + brLM Z i 1 * ξ 1 = 0 := by
      have h := congrFun (hRker (brLM Z) (mem_map_of_mem hZU) ξ hξMem) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    by_cases hξ1 : ξ 1 = 0
    · exact c2cube_false_of_right_ker_zero hm hStd ha0 hbSurj hA0S hA0f hA0c hDim5 hBS hBv dr gr
        hdt_apply hgt_apply hFam1 hFam2 hBrEntries hRk hξne hξ1
    · exact c2cube_false_of_right_ker_ne_zero hm hStd ha0 hbSurj hA0S hA0f hDim5 hBS hBv dr gr
        hgt_apply hFam1 hBrEntries hRk hξ1

/-- **`S^3` invertibility for `dim â(S) = 1` codimension-2 subspaces (`m ≥ 3`, `dim S ≥ 5`)**:
produces an invertible element in `S^3`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_mem_cube_of_codimTwoStd_dim_ahat_one {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hStd : CodimTwoStd S) (hDim1 : finrank ℂ (S.map (c2ahatLM m)) = 1)
    (hDim5 : 5 ≤ finrank ℂ S) :
    ∃ G ∈ (S ^ 3 : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)), IsUnit G := by
  obtain ⟨u, hStd', ha0', hbSurj', A₀, hA0S, hA0f, hA0c⟩ :=
    exists_conj_dim_ahat_one_std hStd hDim1
  have h1 := c2ShearMat_mul_neg u; have h2 := mul_eq_one_comm.mp h1
  let c := conjByMat (c2ShearMat u) (c2ShearMat (-u)) h1 h2
  let S' := S.map c.toAlgHom.toLinearMap
  have hDim5' : 5 ≤ finrank ℂ S' := by
    have hEq : finrank ℂ S = finrank ℂ S' :=
      (Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective S).finrank_eq
    omega
  obtain ⟨G', hG'S3, hG'u⟩ :=
    exists_isUnit_mem_cube_of_codimTwoStd_a_zero hm hStd' ha0' hbSurj' hA0S hA0f hA0c hDim5'
  have hPowMap : (S' ^ 3 : Submodule ℂ _) = (S ^ 3).map c.toAlgHom.toLinearMap := by
    rw [pow_succ, sq, pow_succ, sq, ← Submodule.map_mul _ _ c.toAlgHom,
      ← Submodule.map_mul _ _ c.toAlgHom]
  obtain ⟨G, hGS3, rfl⟩ := mem_map.mp (hPowMap ▸ hG'S3)
  exact ⟨G, hGS3, by simpa using hG'u.map c.symm.toRingHom⟩

/-- **Word expansion for dimension-1 `â` codimension-2 subspaces (`m ≥ 3`)**: every irreducible
`S ≤ M_{m+2}(ℂ)` in `CodimTwoStd` normal form with `dim â(S) = 1` satisfies `HasWordExpansion S`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_codimTwoStd_dim_ahat_one {m : ℕ} (hm : 3 ≤ m)
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (hIrred : ∀ U : Submodule ℂ (Fin (m + 2) → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hStd : CodimTwoStd S) (hDim1 : finrank ℂ (S.map (c2ahatLM m)) = 1) :
    HasWordExpansion S := by
  by_cases hLe4 : finrank ℂ S ≤ 4
  · exact hasWordExpansion_of_irreducible_finrank_le_four S hIrred hLe4
  · push Not at hLe4
    obtain ⟨u, hStd', ha0', hbSurj', A₀, hA0S, hA0f, hA0c⟩ :=
      exists_conj_dim_ahat_one_std hStd hDim1
    have h1 := c2ShearMat_mul_neg u; have h2 := mul_eq_one_comm.mp h1
    let c := conjByMat (c2ShearMat u) (c2ShearMat (-u)) h1 h2
    let S' := S.map c.toAlgHom.toLinearMap
    have hIrred' := isIrreducible_map_conjByMat hIrred _ _ h1 h2
    have hDim5' : 5 ≤ finrank ℂ S' := by
      have hEq : finrank ℂ S = finrank ℂ S' :=
        (Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective S).finrank_eq
      omega
    have hExp' : HasWordExpansion S' := by
      obtain ⟨G, hG, hGu⟩ :=
        exists_isUnit_mem_cube_of_codimTwoStd_a_zero hm hStd' ha0' hbSurj' hA0S hA0f hA0c hDim5'
      refine hasWordExpansion_of_unit_mem_pow (q := 3) (by omega) hG hGu ?_
      intro p hp hp3 K hKS
      rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl
      · rw [wordExpand_one]
      · rw [wordExpand_two]
        exact finrank_le_mul_add_mul_of_codimTwoStd (by omega) hStd' hKS
      · exact finrank_le_wordExpand_three_of_codimTwoStd_a_zero hm hIrred' hStd' ha0' hbSurj' hKS
    exact hasWordExpansion_of_algEquiv c hExp'

end Matrix
