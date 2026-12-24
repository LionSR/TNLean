/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankTwoCompression
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Transpose Power Compatibility and Compression Elimination at Dimension Five

Proves transpose compatibility of matrix subspace powers, the rank-`≤ 3` bounds on left and right
multiplication at a minimal counterexample (`dim(S ^ q) ≥ 5`, `dim(S ^ (q + 1)) = 4`), and the
elimination of the `(n - 1, 1)`, `(n - 2, 1)`, and `(n - 1, 2)` compression branches.

## Main results

- `Matrix.pow_map_transpose`: `(Sᵀ) ^ k = (S ^ k)ᵀ` on subspaces of `M_d(ℂ)`.
- `Matrix.finrank_mulLeft_le_three_of_pow_four`: left multiplication `S ^ q → S ^ (q + 1)` by
  `X ∈ S` has rank at most `3`.
- `Matrix.finrank_mulRight_le_three_of_pow_four`: right multiplication `S ^ q → S ^ (q + 1)` by
  `X ∈ S` has rank at most `3`.
- `Matrix.elim_comp_one_of_pow_four`: elimination of `(n - 1, 1)`- and `(n - 2, 1)`-compression.
- `Matrix.elim_comp_pred_two_of_pow_four`: elimination of `(n - 1, 2)`-compression.

## Source reference

- `arXiv:1708.00029`, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mul_mem_mul)

namespace Matrix

/-! ## Section 1: Transpose compatibility of subspace powers and rank-`≤ 3` multiplication bounds -/

/-- Powers of a matrix subspace `S ≤ M_d(ℂ)` commute with matrix transpose:
`(Sᵀ) ^ k = (S ^ k)ᵀ`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem pow_map_transpose {d : ℕ} (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    ∀ k : ℕ, (S.map (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap) ^ k =
      (S ^ k).map (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap
  | 0 => by rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.map_span]; simp
  | k + 1 => by
      let e := (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap
      change (S.map e) ^ (k + 1) = (S ^ (k + 1)).map e
      rw [pow_succ, pow_succ', pow_map_transpose S k]
      refine le_antisymm (Submodule.mul_le.mpr ?_) ?_
      · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
        exact ⟨B * A, mul_mem_mul hB hA, by simp [e, Matrix.transpose_mul]⟩
      · rintro _ ⟨Z, hZ, rfl⟩
        have hSub : S * S ^ k ≤ ((S ^ k).map e * S.map e).comap e :=
          Submodule.mul_le.mpr fun B hB A hA => by
            change (B * A)ᵀ ∈ (S ^ k).map e * S.map e
            rw [Matrix.transpose_mul]
            exact mul_mem_mul ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact hSub hZ

/-- At a minimal dimension-five counterexample (`dim(S ^ q) ≥ 5`, `dim(S ^ (q + 1)) = 4`), left
multiplication `S ^ q → S ^ (q + 1)` by any element `X ∈ S` has rank at most `3`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_mulLeft_le_three_of_pow_four {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hd : 2 ≤ d)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ S) :
    finrank ℂ ((S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
      (LinearMap.mulLeft ℂ X)) ≤ 3 := by
  by_contra hgt; push Not at hgt
  have hMapLe : (S ^ q).map (LinearMap.mulLeft ℂ X) ≤ S ^ (q + 1) := by
    rintro _ ⟨Y, hYM, rfl⟩; exact (pow_succ' S q).symm ▸ mul_mem_mul hX hYM
  have hMapEq : (S ^ q).map (LinearMap.mulLeft ℂ X) = S ^ (q + 1) :=
    Submodule.eq_of_le_of_finrank_eq hMapLe (by have := finrank_mono hMapLe; omega)
  obtain ⟨Y₀, ⟨hY₀M, hXY₀⟩, hY₀ne⟩ :
      ∃ Y₀ ∈ S ^ q ⊓ LinearMap.ker (LinearMap.mulLeft ℂ X), Y₀ ≠ 0 := by
    by_contra hbot; push Not at hbot
    have hInf : S ^ q ⊓ LinearMap.ker (LinearMap.mulLeft ℂ X) = ⊥ := eq_bot_iff.mpr hbot
    have hr := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulLeft ℂ X) (S ^ q)
    rw [hMapEq, hT4, hInf, finrank_bot, add_zero] at hr; omega
  change X * Y₀ = 0 at hXY₀
  obtain ⟨W, hWS, hY₀Wne⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1 hY₀ne
  rw [pow_one] at hWS
  have hPowLe : S ^ (q + 2) ≤ (S ^ (q + 1)).map (LinearMap.mulLeft ℂ X) := by
    rw [show q + 2 = (q + 1) + 1 by omega, pow_succ]
    refine Submodule.mul_le.mpr fun t ht Z hZ => ?_
    obtain ⟨Y, hYM, hXY⟩ := Submodule.mem_map.mp (hMapEq.symm ▸ ht)
    exact ⟨Y * Z, (pow_succ S q).symm ▸ mul_mem_mul hYM hZ, by
      change X * (Y * Z) = t * Z; rw [← Matrix.mul_assoc]; exact congrArg (· * Z) hXY⟩
  have hKer1 : 1 ≤ finrank ℂ ((S ^ (q + 1) ⊓ LinearMap.ker (LinearMap.mulLeft ℂ X) :
      Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) :=
    (finrank_span_singleton (K := ℂ) hY₀Wne).symm.trans_le
      (finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ⟨(pow_succ S q).symm ▸ mul_mem_mul hY₀M hWS, LinearMap.mem_ker.mpr (by
          change X * (Y₀ * W) = 0; rw [← Matrix.mul_assoc, hXY₀, Matrix.zero_mul])⟩)))
  have hrn := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulLeft ℂ X) (S ^ (q + 1))
  have hge4 := four_le_finrank_pow_of_irreducible S hIrr (by omega) (p := q + 2) (Nat.succ_pos _)
  have hle3 := finrank_mono hPowLe; omega

/-- At a minimal dimension-five counterexample (`dim(S ^ q) ≥ 5`, `dim(S ^ (q + 1)) = 4`), right
multiplication `S ^ q → S ^ (q + 1)` by any element `X ∈ S` has rank at most `3`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_mulRight_le_three_of_pow_four {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hd : 2 ≤ d)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ S) :
    finrank ℂ ((S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
      (LinearMap.mulRight ℂ X)) ≤ 3 := by
  let e := Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ
  have hDim (K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
      finrank ℂ (K.map e.toLinearMap) = finrank ℂ K :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective K).symm.finrank_eq
  have hLe : ((S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
      (LinearMap.mulRight ℂ X)).map e.toLinearMap ≤
      ((S.map e.toLinearMap) ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map
        (LinearMap.mulLeft ℂ Xᵀ) := by
    rintro _ ⟨_, ⟨Y, hYM, rfl⟩, rfl⟩
    exact ⟨Yᵀ, by rw [pow_map_transpose]; exact ⟨Y, hYM, rfl⟩,
      by change Xᵀ * Yᵀ = (Y * X)ᵀ; rw [Matrix.transpose_mul]⟩
  rw [← hDim]
  exact (finrank_mono hLe).trans <| finrank_mulLeft_le_three_of_pow_four hd
    ((isIrreducible_iff_transpose S).mp hIrr) (by rw [hDim]; exact hS5)
    (by rw [pow_map_transpose, hDim]; exact hM5) (by rw [pow_map_transpose, hDim]; exact hT4)
    ⟨X, hX, rfl⟩

/-! ## Section 2: Elimination of `(n - 1, 1)`, `(n - 2, 1)`, and `(n - 1, 2)` compression -/

/-- Elimination of rank-one target compression at a minimal dimension-five counterexample: no
subspace `V ≤ S ^ q` of dimension at least `3` can be mapped by `S` into a `1`-dimensional line
`ℂ ∙ C`. In particular, neither `(n - 1, 1)`- nor `(n - 2, 1)`-compression can occur.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem elim_comp_one_of_pow_four {d q : ℕ} {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hd : 2 ≤ d)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4)
    {V : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hVM : V ≤ S ^ q)
    (hV3 : 3 ≤ finrank ℂ V) {C : Matrix (Fin d) (Fin d) ℂ} (hCne : C ≠ 0)
    (hSV : ∀ X ∈ S, ∀ Y ∈ V, X * Y ∈ ℂ ∙ C) : False := by
  have hInjOnV {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ S) (hCX : C * X ≠ 0) :
      V ⊓ LinearMap.ker (LinearMap.mulRight ℂ X) = ⊥ :=
    eq_bot_iff.mpr fun Y ⟨hYV, hYX⟩ => by
    change Y * X = 0 at hYX; by_contra hYne
    obtain ⟨Z, hZS, hZYne⟩ := pow_mul_ne_zero_of_irreducible hd hIrr 1 hYne
    rw [pow_one] at hZS
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSV Z hZS Y hYV)
    have hc0 : c ≠ 0 := fun h0 => hZYne (by rw [← hc, h0, zero_smul])
    exact hCX ((smul_eq_zero.mp (show c • (C * X) = 0 by
      rw [← Matrix.smul_mul, hc, Matrix.mul_assoc, hYX, Matrix.mul_zero])).resolve_left hc0)
  obtain ⟨X₀, hX₀S, hCX₀⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1 hCne
  rw [pow_one] at hX₀S
  have hVX₀le : V.map (LinearMap.mulRight ℂ X₀) ≤ S ^ (q + 1) := by
    rintro _ ⟨Y, hYV, rfl⟩; exact (pow_succ S q).symm ▸ mul_mem_mul (hVM hYV) hX₀S
  have hVX₀dim : finrank ℂ (V.map (LinearMap.mulRight ℂ X₀)) = finrank ℂ V := by
    have hr := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulRight ℂ X₀) V
    rw [hInjOnV hX₀S hCX₀, finrank_bot, add_zero] at hr; exact hr
  by_cases hV4 : 4 ≤ finrank ℂ V
  · have hVeqT : V.map (LinearMap.mulRight ℂ X₀) = S ^ (q + 1) :=
      Submodule.eq_of_le_of_finrank_eq hVX₀le (by have := finrank_mono hVX₀le; omega)
    have hPowLe : S ^ (q + 2) ≤ ℂ ∙ (C * X₀) := by
      rw [show q + 2 = (q + 1) + 1 by omega, pow_succ']
      refine Submodule.mul_le.mpr fun Z hZS t ht => ?_
      obtain ⟨Y, hYV, hYX₀⟩ := Submodule.mem_map.mp (hVeqT.symm ▸ ht)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSV Z hZS Y hYV)
      exact Submodule.mem_span_singleton.mpr ⟨c, by
        rw [← Matrix.smul_mul, hc, Matrix.mul_assoc]; exact congrArg (Z * ·) hYX₀⟩
    have hge4 := four_le_finrank_pow_of_irreducible S hIrr (by omega) (p := q + 2) (Nat.succ_pos _)
    have hle1 := (finrank_mono hPowLe).trans_eq (finrank_span_singleton hCX₀); omega
  · have hVeq3 : finrank ℂ V = 3 := by omega
    let U : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := V * S
    have hUT : U ≤ S ^ (q + 1) := (pow_succ S q).symm ▸
      Submodule.mul_le.mpr fun Y hYV Z hZS => mul_mem_mul (hVM hYV) hZS
    have hUge3 : 3 ≤ finrank ℂ U := by
      rw [← hVeq3, ← hVX₀dim]
      exact finrank_mono (by rintro _ ⟨Y, hYV, rfl⟩; exact mul_mem_mul hYV hX₀S)
    have hUle4 : finrank ℂ U ≤ 4 := (finrank_mono hUT).trans_eq hT4
    rcases (by omega : finrank ℂ U = 4 ∨ finrank ℂ U = 3) with hU4 | hU3
    · have hUeqT : U = S ^ (q + 1) := Submodule.eq_of_le_of_finrank_eq hUT (by rw [hU4, hT4])
      obtain ⟨i₀, j₀, hCij⟩ : ∃ i₀ j₀ : Fin d, C i₀ j₀ ≠ 0 :=
        by_contra fun hn => hCne (Matrix.ext (by push Not at hn; exact hn))
      let η : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
        ⟨⟨fun Z => Z i₀ j₀ / C i₀ j₀, fun _ _ => by simp [add_div]⟩,
          fun _ _ => by simp [mul_div_assoc]⟩
      let bV := Module.finBasisOfFinrankEq ℂ V hVeq3
      let ev : S →ₗ[ℂ] (Fin 3 → ℂ) :=
        ⟨⟨fun X i => η (X.val * (bV i).val), fun _ _ => funext fun i => by simp [Matrix.add_mul]⟩,
          fun _ _ => funext fun i => by simp⟩
      obtain ⟨X₁, hX₁ker, hX₁ne⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker ev) fun hbot => by
          have hr := LinearMap.finrank_range_add_finrank_ker ev
          have hle3 : finrank ℂ (LinearMap.range ev) ≤ 3 := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range ev)
          rw [hbot, finrank_bot, add_zero] at hr; omega
      have hX₁V : ∀ Y ∈ V, X₁.val * Y = 0 := fun Y hYV => by
        have hYsum : Y = ∑ i : Fin 3, bV.repr ⟨Y, hYV⟩ i • (bV i).val := by
          have h1 := congrArg Subtype.val (bV.sum_repr ⟨Y, hYV⟩).symm
          rwa [Submodule.coe_sum] at h1
        rw [hYsum, Matrix.mul_sum]; refine Finset.sum_eq_zero fun i _ => ?_
        obtain ⟨c, hc⟩ :=
          Submodule.mem_span_singleton.mp (hSV X₁.val X₁.property (bV i).val (bV i).property)
        have h0 : η (X₁.val * (bV i).val) = 0 := congrFun (LinearMap.mem_ker.mp hX₁ker) i
        have hc0 : c = 0 := by rw [← hc, map_smul, show η C = 1 by simp [η, div_self hCij],
          smul_eq_mul, mul_one] at h0; exact h0
        rw [Matrix.mul_smul, ← hc, hc0, zero_smul, smul_zero]
      have hX₁T : S ^ (q + 1) ≤ LinearMap.ker (LinearMap.mulLeft ℂ X₁.val) :=
        hUeqT ▸ Submodule.mul_le.mpr fun Y hYV Z _ => LinearMap.mem_ker.mpr <| by
          change X₁.val * (Y * Z) = 0; rw [← Matrix.mul_assoc, hX₁V Y hYV, Matrix.zero_mul]
      obtain ⟨t, htT, htne⟩ := mul_pow_ne_zero_of_irreducible hd hIrr (q + 1)
        (show X₁.val ≠ 0 from fun h0 => hX₁ne (Subtype.ext h0))
      exact htne (LinearMap.mem_ker.mp (hX₁T htT))
    · have hMXU {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ S) (hCX : C * X ≠ 0) :
          (S ^ q).map (LinearMap.mulRight ℂ X) = U := by
        have hVXU : V.map (LinearMap.mulRight ℂ X) ≤ U := by
          rintro _ ⟨Y, hYV, rfl⟩; exact mul_mem_mul hYV hX
        have hVXdim : finrank ℂ (V.map (LinearMap.mulRight ℂ X)) = 3 := by
          have hr := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulRight ℂ X) V
          rw [hInjOnV hX hCX, finrank_bot, add_zero, hVeq3] at hr; exact hr
        have hUMX : U ≤ (S ^ q).map (LinearMap.mulRight ℂ X) :=
          (Submodule.eq_of_le_of_finrank_eq hVXU (by rw [hVXdim, hU3])) ▸ Submodule.map_mono hVM
        exact (Submodule.eq_of_le_of_finrank_eq hUMX (by
          have hle := finrank_mulRight_le_three_of_pow_four hd hIrr hS5 hM5 hT4 hX
          have hge := finrank_mono hUMX; omega)).symm
      have hTleU : S ^ (q + 1) ≤ U :=
        (pow_succ S q).symm ▸ Submodule.mul_le.mpr fun Y hYM X hXS => by
          by_cases hCX : C * X ≠ 0
          · exact hMXU hXS hCX ▸ ⟨Y, hYM, rfl⟩
          · push Not at hCX
            have hCX' : C * (X₀ + X) ≠ 0 := by rwa [Matrix.mul_add, hCX, add_zero]
            have h1 : Y * (X₀ + X) ∈ U := hMXU (S.add_mem hX₀S hXS) hCX' ▸ ⟨Y, hYM, rfl⟩
            have h2 : Y * X₀ ∈ U := hMXU hX₀S hCX₀ ▸ ⟨Y, hYM, rfl⟩
            simpa [Matrix.mul_add] using U.sub_mem h1 h2
      have h4le3 := finrank_mono hTleU; rw [hT4, hU3] at h4le3; omega

/-- Elimination of `(n - 1, 2)`-compression at a minimal dimension-five counterexample: no
codimension-`1` subspace `V ≤ S ^ q` can be mapped by `S` into a `2`-dimensional subspace
`W ≤ S ^ (q + 1)`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem elim_comp_pred_two_of_pow_four {d q : ℕ} {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4)
    {V W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hVM : V ≤ S ^ q)
    (hVdim : finrank ℂ V = finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) - 1)
    (hWdim : finrank ℂ W = 2) (hSVW : ∀ X ∈ S, ∀ Y ∈ V, X * Y ∈ W) : False := by
  let ΦR : S →ₗ[ℂ] (W →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
    ⟨⟨fun X => ⟨⟨fun w => w.val * X.val, fun _ _ => Matrix.add_mul _ _ _⟩,
        fun _ _ => Matrix.smul_mul _ _ _⟩,
      fun _ _ => LinearMap.ext fun _ => by simp [Matrix.mul_add]⟩,
      fun _ _ => LinearMap.ext fun _ => by simp⟩
  have hRank1 (X : S) : finrank ℂ (LinearMap.range (ΦR X)) ≤ 1 := by
    obtain ⟨Y₀, ⟨hY₀V, hY₀X⟩, hY₀ne⟩ :
        ∃ Y₀ ∈ V ⊓ LinearMap.ker (LinearMap.mulRight ℂ X.val), Y₀ ≠ 0 := by
      by_contra hbot; push Not at hbot
      have hInf : V ⊓ LinearMap.ker (LinearMap.mulRight ℂ X.val) = ⊥ :=
        eq_bot_iff.mpr fun y hy => hbot y hy
      have hr := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulRight ℂ X.val) V
      rw [hInf, finrank_bot, add_zero] at hr
      have hVXT : V.map (LinearMap.mulRight ℂ X.val) ≤ S ^ (q + 1) := by
        rintro _ ⟨Y, hYV, rfl⟩; exact (pow_succ S q).symm ▸ mul_mem_mul (hVM hYV) X.property
      have hle4 := (finrank_mono hVXT).trans_eq hT4
      have hVeqT : V.map (LinearMap.mulRight ℂ X.val) = S ^ (q + 1) :=
        Submodule.eq_of_le_of_finrank_eq hVXT (by omega)
      have hPowLe : S ^ (q + 2) ≤ W.map (LinearMap.mulRight ℂ X.val) := by
        rw [show q + 2 = (q + 1) + 1 by omega, pow_succ']
        refine Submodule.mul_le.mpr fun Z hZS t ht => ?_
        obtain ⟨Y, hYV, hYX⟩ := Submodule.mem_map.mp (hVeqT.symm ▸ ht)
        change Y * X.val = t at hYX
        exact ⟨Z * Y, hSVW Z hZS Y hYV, by
          change (Z * Y) * X.val = Z * t; rw [Matrix.mul_assoc, hYX]⟩
      have hge4 := four_le_finrank_pow_of_irreducible S hIrr (by omega) (p := q + 2)
        (Nat.succ_pos _)
      have hle2 := (finrank_mono hPowLe).trans ((Submodule.finrank_map_le _ _).trans_eq hWdim)
      omega
    change Y₀ * X.val = 0 at hY₀X
    obtain ⟨Z, hZS, hZY₀ne⟩ := pow_mul_ne_zero_of_irreducible hd hIrr 1 hY₀ne
    rw [pow_one] at hZS
    let w₀ : W := ⟨Z * Y₀, hSVW Z hZS Y₀ hY₀V⟩
    have hKer1 : 1 ≤ finrank ℂ (LinearMap.ker (ΦR X)) := by
      rw [← finrank_span_singleton (K := ℂ)
        (show w₀ ≠ 0 from fun h0 => hZY₀ne (congrArg (·.val) h0))]
      exact finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (LinearMap.mem_ker.mpr <| by
          change (Z * Y₀) * X.val = 0; rw [Matrix.mul_assoc, hY₀X, Matrix.mul_zero])))
    have hr := LinearMap.finrank_range_add_finrank_ker (ΦR X); omega
  obtain ⟨D, hDne, hWD⟩ :
      ∃ D : Matrix (Fin d) (Fin d) ℂ,
        D ≠ 0 ∧ ∀ X ∈ S, ∀ w ∈ W, w * X ∈ ℂ ∙ D := by
    rcases rank_le_one_dichotomy_linearMap (LinearMap.range ΦR)
        (by rintro _ ⟨X, rfl⟩; exact hRank1 X) with ⟨D, hDne, hImg⟩ | ⟨K, hK, hKer⟩
    · exact ⟨D, hDne, fun X hX w hw =>
        hImg (ΦR ⟨X, hX⟩) ⟨⟨X, hX⟩, rfl⟩ ⟨⟨w, hw⟩, rfl⟩⟩
    · exfalso
      obtain ⟨w, hwK, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := K)
        fun hbot => by rw [hbot, finrank_bot] at hK; omega
      obtain ⟨X, hXS, hwX⟩ := mul_pow_ne_zero_of_irreducible hd hIrr 1
        (show w.val ≠ 0 from fun h0 => hwne (Subtype.ext h0))
      rw [pow_one] at hXS; exact hwX (hKer (ΦR ⟨X, hXS⟩) ⟨⟨X, hXS⟩, rfl⟩ w hwK)
  obtain ⟨i₀, j₀, hDij⟩ : ∃ i₀ j₀ : Fin d, D i₀ j₀ ≠ 0 :=
    by_contra fun hn => hDne (Matrix.ext (by push Not at hn; exact hn))
  let η : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
    ⟨⟨fun Z => Z i₀ j₀ / D i₀ j₀, fun _ _ => by simp [add_div]⟩,
      fun _ _ => by simp [mul_div_assoc]⟩
  let bW := Module.finBasisOfFinrankEq ℂ W hWdim
  let evW : S →ₗ[ℂ] (Fin 2 → ℂ) :=
    ⟨⟨fun X i => η ((bW i).val * X.val), fun _ _ => funext fun i => by simp [Matrix.mul_add]⟩,
      fun _ _ => funext fun i => by simp⟩
  let S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := (LinearMap.ker evW).map S.subtype
  have hS₀S : S₀ ≤ S := by rintro _ ⟨X, _, rfl⟩; exact X.property
  have hS₀dim : 3 ≤ finrank ℂ S₀ := by
    have hEq : finrank ℂ S₀ = finrank ℂ (LinearMap.ker evW) :=
      (Submodule.equivMapOfInjective S.subtype Subtype.val_injective
        (LinearMap.ker evW)).symm.finrank_eq
    have hr := LinearMap.finrank_range_add_finrank_ker evW
    have hle2 : finrank ℂ (LinearMap.range evW) ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range evW)
    omega
  have hWS₀ : ∀ w ∈ W, ∀ X ∈ S₀, w * X = 0 := fun w hw X hXS₀ => by
    obtain ⟨X', hX'ker, rfl⟩ := Submodule.mem_map.mp hXS₀
    have hwSum : w = ∑ i : Fin 2, bW.repr ⟨w, hw⟩ i • (bW i).val := by
      have h1 := congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩).symm
      rwa [Submodule.coe_sum] at h1
    rw [hwSum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (hWD X'.val X'.property (bW i).val (bW i).property)
    have h0 : η ((bW i).val * X'.val) = 0 := congrFun (LinearMap.mem_ker.mp hX'ker) i
    have hc0 : c = 0 := by rw [← hc, map_smul, show η D = 1 by simp [η, div_self hDij],
      smul_eq_mul, mul_one] at h0; exact h0
    change (bW.repr ⟨w, hw⟩ i • (bW i).val) * X'.val = 0
    rw [Matrix.smul_mul, ← hc, hc0, zero_smul, smul_zero]
  have hVS₀ : ∀ Y ∈ V, ∀ X ∈ S₀, Y * X = 0 :=
    fun Y hYV X hXS₀ => by_contra fun hne => by
    obtain ⟨Z, hZS, hZYX⟩ := pow_mul_ne_zero_of_irreducible hd hIrr 1 hne
    rw [pow_one] at hZS
    exact hZYX (by rw [← Matrix.mul_assoc]; exact hWS₀ (Z * Y) (hSVW Z hZS Y hYV) X hXS₀)
  have hSupM {Y : Matrix (Fin d) (Fin d) ℂ} (hYM : Y ∈ S ^ q) (hYV : Y ∉ V) :
      V ⊔ ℂ ∙ Y = S ^ q := by
    have hle : V ⊔ ℂ ∙ Y ≤ S ^ q :=
      sup_le hVM (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hYM))
    have hInf : V ⊓ ℂ ∙ Y = ⊥ := eq_bot_iff.mpr fun z ⟨hzV, hzY⟩ => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzY
      by_cases hc : c = 0; · simp [hc]
      · exfalso; exact hYV (by simpa [hc] using V.smul_mem c⁻¹ hzV)
    have hY0 : Y ≠ 0 := fun h0 => hYV (h0 ▸ V.zero_mem)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq V (ℂ ∙ Y)
    rw [hInf, finrank_bot, add_zero, finrank_span_singleton hY0, hVdim] at hdim
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hq1 : (q - 1) + 1 = q := by omega
  have hSpM : S * S ^ (q - 1) = S ^ q := by rw [← pow_succ', hq1]
  have hMpS : S ^ (q - 1) * S = S ^ q := by rw [← pow_succ, hq1]
  by_cases hSub : S ^ (q - 1) * S₀ ≤ V
  · obtain ⟨Y₁, hY₁M, hY₁V⟩ : ∃ Y₁ ∈ S ^ q, Y₁ ∉ V := by
      by_contra hn; push Not at hn
      have hEq : V = S ^ q := le_antisymm hVM hn; rw [hEq] at hVdim; omega
    have hInj : S₀ ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Y₁) = ⊥ :=
      eq_bot_iff.mpr fun X ⟨hXS₀, hY₁X⟩ => by
        change Y₁ * X = 0 at hY₁X; by_contra hXne
        obtain ⟨Y, hYM, hYXne⟩ := pow_mul_ne_zero_of_irreducible hd hIrr q hXne
        rw [← hSupM hY₁M hY₁V] at hYM
        obtain ⟨v, hvV, z, hzY₁, rfl⟩ := Submodule.mem_sup.mp hYM
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzY₁
        exact hYXne (by
          rw [Matrix.add_mul, hVS₀ v hvV X hXS₀, zero_add, Matrix.smul_mul, hY₁X, smul_zero])
    have hMapLe : S₀.map (LinearMap.mulLeft ℂ Y₁) ≤ W := by
      rintro _ ⟨X, hXS₀, rfl⟩
      have hMem : Y₁ * X ∈ S * (S ^ (q - 1) * S₀) := by
        rw [← mul_assoc, hSpM]; exact mul_mem_mul hY₁M hXS₀
      exact (Submodule.mul_le.mpr hSVW)
        (Submodule.mul_le.mpr (fun a ha b hb => mul_mem_mul ha (hSub hb)) hMem)
    have hr := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulLeft ℂ Y₁) S₀
    rw [hInj, finrank_bot, add_zero] at hr
    have hle2 := (finrank_mono hMapLe).trans_eq hWdim; omega
  · obtain ⟨B, hBq, X₀, hX₀S₀, hBX₀V⟩ :
        ∃ B ∈ S ^ (q - 1), ∃ X₀ ∈ S₀, B * X₀ ∉ V := by
      by_contra hn; push Not at hn; exact hSub (Submodule.mul_le.mpr hn)
    let Ys := B * X₀
    have hYsM : Ys ∈ S ^ q := hMpS ▸ mul_mem_mul hBq (hS₀S hX₀S₀)
    have hTle : S ^ (q + 1) ≤ W ⊔ ℂ ∙ (Ys * X₀) :=
      (pow_succ' S q).symm ▸ Submodule.mul_le.mpr fun Z hZS Y hYM => by
        rw [← hSupM hYsM hBX₀V] at hYM
        obtain ⟨v, hvV, z, hzYs, rfl⟩ := Submodule.mem_sup.mp hYM
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzYs
        have hZB : Z * B ∈ S ^ q := hSpM ▸ mul_mem_mul hZS hBq
        rw [← hSupM hYsM hBX₀V] at hZB
        obtain ⟨v', hv'V, z', hz'Ys, hZBeq⟩ := Submodule.mem_sup.mp hZB
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hz'Ys
        have hZYs : Z * Ys = c' • (Ys * X₀) := by
          change Z * (B * X₀) = c' • (Ys * X₀)
          rw [← Matrix.mul_assoc, ← hZBeq, Matrix.add_mul,
            hVS₀ v' hv'V X₀ hX₀S₀, zero_add, Matrix.smul_mul]
        rw [Matrix.mul_add, Matrix.mul_smul, hZYs, smul_smul]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hSVW Z hZS v hvV))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c * c', rfl⟩))
    have hle3 :
        finrank ℂ (W ⊔ ℂ ∙ (Ys * X₀) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) ≤ 3 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (ℂ ∙ (Ys * X₀))
      have h2 : finrank ℂ (ℂ ∙ (Ys * X₀)) ≤ 1 := by
        by_cases h0 : Ys * X₀ = 0
        · rw [h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton h0]
      omega
    have h4le3 := (finrank_mono hTle).trans hle3; rw [hT4] at h4le3; omega

end Matrix
