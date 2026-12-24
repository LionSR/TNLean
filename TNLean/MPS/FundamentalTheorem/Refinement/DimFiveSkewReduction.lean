/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.RowBorderedSkewRect
import TNLean.MPS.FundamentalTheorem.Refinement.DimFiveCompElim
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankThreeFourByGeFive
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Row-Bordered `Skew_3(ℂ)` Reduction at Dimension Five

Reduces the left-multiplication map `S × S ^ q → S ^ (q + 1)` at a minimal dimension-five
counterexample (`dim(S ^ q) ≥ 5`, `dim(S ^ (q + 1)) = 4`) to `Matrix.IsRowBorderedSkewThreeRect`
and extracts the two structural consequences (left rank-one subspace and right skew-column
projection) needed to complete `Matrix.five_le_finrank_pow_of_irreducible`.

## Main results

- `Matrix.isRowBorderedSkewThreeRect_leftMult_of_pow_four`: any basis representation of left
  multiplication `S × S ^ q → S ^ (q + 1)` at a minimal dimension-five counterexample satisfies
  `Matrix.IsRowBorderedSkewThreeRect`.
- `Matrix.exists_rank_one_left_subspace_of_pow_four`: extraction of a `2`-dimensional subspace
  `S₁ ≤ S` mapping `S ^ q` into a `1`-dimensional line `ℂ ∙ C₀`.
- `Matrix.exists_skew_three_col_proj_of_pow_four`: extraction of the surjective border map
  `projR : S → ℂ³` and target projection `π : S ^ (q + 1) → ℂ³` realizing all three
  `Skew_3(ℂ)` columns on `S ^ q * Z`.

## Source reference

- `arXiv:1708.00029`, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mul_mem_mul)

namespace Matrix

/-! ## Section 1: Left-multiplication matrix representation and `IsRowBorderedSkewThreeRect` -/

private noncomputable def leftMultOfBasis {d q n : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (bM : Module.Basis (Fin n) ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (bT : Module.Basis (Fin 4) ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) :
    S →ₗ[ℂ] Matrix (Fin 4) (Fin n) ℂ :=
  ⟨⟨fun X => Matrix.of fun i j =>
      bT.equivFun ⟨X.val * (bM j).val,
        (pow_succ' S q).symm ▸ mul_mem_mul X.property (bM j).property⟩ i,
    fun X Y => Matrix.ext fun i j => by
      change bT.equivFun _ i = bT.equivFun _ i + bT.equivFun _ i
      have hEq : (⟨(X + Y).val * (bM j).val,
            (pow_succ' S q).symm ▸ mul_mem_mul (X + Y).property (bM j).property⟩ :
          (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
          ⟨X.val * (bM j).val, (pow_succ' S q).symm ▸ mul_mem_mul X.property (bM j).property⟩ +
          ⟨Y.val * (bM j).val, (pow_succ' S q).symm ▸ mul_mem_mul Y.property (bM j).property⟩ :=
        Subtype.ext (Matrix.add_mul X.val Y.val (bM j).val)
      rw [hEq, LinearEquiv.map_add]; rfl⟩,
    fun c X => Matrix.ext fun i j => by
      change bT.equivFun _ i = c * bT.equivFun _ i
      have hEq : (⟨(c • X).val * (bM j).val,
            (pow_succ' S q).symm ▸ mul_mem_mul (c • X).property (bM j).property⟩ :
          (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
          c • ⟨X.val * (bM j).val, (pow_succ' S q).symm ▸ mul_mem_mul X.property (bM j).property⟩ :=
        Subtype.ext (Matrix.smul_mul c X.val (bM j).val)
      rw [hEq, LinearEquiv.map_smul]; rfl⟩

private lemma leftMultOfBasis_mulVec {d q n : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (bM : Module.Basis (Fin n) ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (bT : Module.Basis (Fin 4) ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (X : S) (v : Fin n → ℂ) :
    leftMultOfBasis bM bT X *ᵥ v =
      bT.equivFun ⟨X.val * (bM.equivFun.symm v).val,
        (pow_succ' S q).symm ▸ mul_mem_mul X.property (bM.equivFun.symm v).property⟩ := by
  have hEq : (⟨X.val * (bM.equivFun.symm v).val,
        (pow_succ' S q).symm ▸ mul_mem_mul X.property (bM.equivFun.symm v).property⟩ :
        (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
      ∑ j, v j • (⟨X.val * (bM j).val,
          (pow_succ' S q).symm ▸ mul_mem_mul X.property (bM j).property⟩ :
        (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) := by
    apply Subtype.ext; change X.val * (bM.equivFun.symm v).val = _
    rw [show (bM.equivFun.symm v).val = ∑ j, v j • (bM j).val from by
      rw [bM.equivFun_symm_apply v, Submodule.coe_sum]; rfl, Matrix.mul_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  have hsum := map_sum bT.equivFun.toLinearMap (fun j ↦ v j •
    (⟨X.val * (bM j).val, (pow_succ' S q).symm ▸ mul_mem_mul X.property (bM j).property⟩ :
      (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))) Finset.univ
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.map_smul] at hsum
  rw [hEq, hsum]; ext i
  simp [Matrix.mulVec, dotProduct, leftMultOfBasis, Finset.sum_apply, mul_comm]

/-- At a minimal dimension-five counterexample (`dim(S ^ q) = n ≥ 5`, `dim(S ^ (q + 1)) = 4`),
any matrix representation `Φ : S → M_{4 × n}(ℂ)` of left multiplication `S × S ^ q → S ^ (q + 1)`
in bases `bM` of `S ^ q` and `bT` of `S ^ (q + 1)` satisfies `IsRowBorderedSkewThreeRect`.
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isRowBorderedSkewThreeRect_leftMult_of_pow_four {d q n : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (bM : Module.Basis (Fin n) ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (bT : Module.Basis (Fin 4) ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hn : 5 ≤ n) (Φ : S →ₗ[ℂ] Matrix (Fin 4) (Fin n) ℂ)
    (hΦ : ∀ (X : S) (v : Fin n → ℂ), Φ X *ᵥ v =
      bT.equivFun ⟨X.val * (bM.equivFun.symm v).val,
        (pow_succ' S q).symm ▸ mul_mem_mul X.property (bM.equivFun.symm v).property⟩) :
    IsRowBorderedSkewThreeRect (LinearMap.range Φ) := by
  have hMdim : finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = n := by
    simpa using Module.finrank_eq_card_basis bM
  have hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4 := by
    simpa using Module.finrank_eq_card_basis bT
  have hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by omega
  have hInj : Function.Injective Φ :=
    LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun X hX => by
      have h0 : Φ X = 0 := LinearMap.mem_ker.mp hX
      apply Subtype.ext; by_contra hXne
      obtain ⟨Y, hYM, hXYne⟩ := mul_pow_ne_zero_of_irreducible hd hIrr q hXne
      have hv := hΦ X (bM.equivFun ⟨Y, hYM⟩)
      rw [h0, Matrix.zero_mulVec, bM.equivFun.symm_apply_apply] at hv
      exact hXYne (congrArg Subtype.val
        (bT.equivFun.injective (hv.symm.trans bT.equivFun.map_zero.symm)))
  have hNoR : ∀ v, (∀ A ∈ LinearMap.range Φ, A *ᵥ v = 0) → v = 0 := fun v hv => by
    have hY0 : (bM.equivFun.symm v).val = 0 := by_contra fun hne => by
      obtain ⟨X, hXS, hXY⟩ := pow_mul_ne_zero_of_irreducible hd hIrr 1 hne
      rw [pow_one] at hXS
      have h0 := hv (Φ ⟨X, hXS⟩) ⟨⟨X, hXS⟩, rfl⟩; rw [hΦ] at h0
      exact hXY (congrArg Subtype.val (bT.equivFun.injective (h0.trans bT.equivFun.map_zero.symm)))
    rw [← bM.equivFun.apply_symm_apply v, show bM.equivFun.symm v = 0 from Subtype.ext hY0,
      LinearEquiv.map_zero]
  have hNoL : ∀ y, (∀ A ∈ LinearMap.range Φ, Aᵀ *ᵥ y = 0) → y = 0 := fun y hy => by
    let φ : (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) →ₗ[ℂ] ℂ :=
      ⟨⟨fun t => y ⬝ᵥ bT.equivFun t, fun _ _ => by rw [LinearEquiv.map_add, dotProduct_add]⟩,
        fun c t => by
          change y ⬝ᵥ bT.equivFun (c • t) = c • (y ⬝ᵥ bT.equivFun t)
          rw [LinearEquiv.map_smul, dotProduct_smul]⟩
    have hLe : S * S ^ q ≤ (LinearMap.ker φ).map (S ^ (q + 1)).subtype :=
      Submodule.mul_le.mpr fun X hX Y hY =>
        ⟨⟨X * Y, (pow_succ' S q).symm ▸ mul_mem_mul hX hY⟩, LinearMap.mem_ker.mpr <| by
          have hdot : y ⬝ᵥ (Φ ⟨X, hX⟩ *ᵥ bM.equivFun ⟨Y, hY⟩) = 0 := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy _ ⟨⟨X, hX⟩, rfl⟩,
              zero_dotProduct]
          rwa [hΦ, bM.equivFun.symm_apply_apply] at hdot, rfl⟩
    ext i
    obtain ⟨t', ht'ker, ht'eq⟩ :=
      hLe (show (bT i).val ∈ S * S ^ q by rw [← pow_succ']; exact (bT i).property)
    have hi : y ⬝ᵥ bT.equivFun (bT i) = 0 :=
      (show t' = bT i from Subtype.ext ht'eq) ▸ LinearMap.mem_ker.mp ht'ker
    simpa [bT.equivFun_self, dotProduct] using hi
  have hRank : ∀ A ∈ LinearMap.range Φ, finrank ℂ (LinearMap.range A.mulVecLin) ≤ 3 := by
    rintro _ ⟨X, rfl⟩
    let fT := (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).subtype.comp
      bT.equivFun.symm.toLinearMap
    have hLe : (LinearMap.range (Φ X).mulVecLin).map fT ≤
        (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).map (LinearMap.mulLeft ℂ X.val) := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨(bM.equivFun.symm v).val, (bM.equivFun.symm v).property, ?_⟩
      change X.val * (bM.equivFun.symm v).val = (bT.equivFun.symm (Φ X *ᵥ v)).val
      rw [hΦ X v, bT.equivFun.symm_apply_apply]
    have hEq := (Submodule.equivMapOfInjective fT
      (Subtype.val_injective.comp bT.equivFun.symm.injective)
      (LinearMap.range (Φ X).mulVecLin)).symm.finrank_eq
    rw [← hEq]
    exact (finrank_mono hLe).trans
      (finrank_mulLeft_le_three_of_pow_four hd hIrr hS5 hM5 hT4 X.property)
  have hDim5 : 5 ≤ finrank ℂ (LinearMap.range Φ) := by
    rw [(LinearEquiv.ofInjective Φ hInj).symm.finrank_eq]; exact hS5
  have liftComp {a b : ℕ}
      (hC : ∃ (V' : Submodule ℂ (Fin n → ℂ)) (W' : Submodule ℂ (Fin 4 → ℂ)),
        finrank ℂ V' = a ∧ finrank ℂ W' = b ∧ ∀ A ∈ LinearMap.range Φ, ∀ v ∈ V', A *ᵥ v ∈ W') :
      ∃ (V W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)),
        V ≤ S ^ q ∧ W ≤ S ^ (q + 1) ∧ finrank ℂ V = a ∧ finrank ℂ W = b ∧
        ∀ X ∈ S, ∀ Y ∈ V, X * Y ∈ W := by
    obtain ⟨V', W', hV', hW', hM⟩ := hC
    let fM := (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).subtype.comp
      bM.equivFun.symm.toLinearMap
    let fT := (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)).subtype.comp
      bT.equivFun.symm.toLinearMap
    refine ⟨V'.map fM, W'.map fT, by rintro _ ⟨v, _, rfl⟩; exact (bM.equivFun.symm v).property,
      by rintro _ ⟨w, _, rfl⟩; exact (bT.equivFun.symm w).property,
      (Submodule.equivMapOfInjective fM (Subtype.val_injective.comp bM.equivFun.symm.injective)
        V').symm.finrank_eq.trans hV',
      (Submodule.equivMapOfInjective fT (Subtype.val_injective.comp bT.equivFun.symm.injective)
        W').symm.finrank_eq.trans hW', ?_⟩
    rintro X hX _ ⟨v, hvV', rfl⟩
    refine ⟨Φ ⟨X, hX⟩ *ᵥ v, hM _ ⟨⟨X, hX⟩, rfl⟩ v hvV', ?_⟩
    change (bT.equivFun.symm (Φ ⟨X, hX⟩ *ᵥ v)).val = X * (bM.equivFun.symm v).val
    rw [hΦ ⟨X, hX⟩ v, bT.equivFun.symm_apply_apply]
  rcases rank_le_three_four_by_ge_five_classification hn (LinearMap.range Φ)
      hNoR hNoL hRank hDim5 with h1 | h2 | h3 | h4
  · exfalso; obtain ⟨V, W, hVM, _, hV, hW, hSVW⟩ := liftComp h1
    obtain ⟨C, hCW, hCne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W)
      fun hbot => by rw [hbot, finrank_bot] at hW; omega
    have hWeq : ℂ ∙ C = W := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hCW))
      (by rw [finrank_span_singleton hCne, hW])
    exact elim_comp_one_of_pow_four hd hIrr hS5 hM5 hT4 hVM (by omega) hCne
      fun X hX Y hY => hWeq.symm ▸ hSVW X hX Y hY
  · exfalso; obtain ⟨V, W, hVM, _, hV, hW, hSVW⟩ := liftComp h2
    obtain ⟨C, hCW, hCne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W)
      fun hbot => by rw [hbot, finrank_bot] at hW; omega
    have hWeq : ℂ ∙ C = W := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hCW))
      (by rw [finrank_span_singleton hCne, hW])
    exact elim_comp_one_of_pow_four hd hIrr hS5 hM5 hT4 hVM (by omega) hCne
      fun X hX Y hY => hWeq.symm ▸ hSVW X hX Y hY
  · exfalso; obtain ⟨V, W, hVM, _, hV, hW, hSVW⟩ := liftComp h3
    exact elim_comp_pred_two_of_pow_four hd hq hIrr hS5 hM5 hT4 hVM (by omega) hW hSVW
  · exact h4

/-! ## Section 2: Left rank-one subspace and right skew-column projection -/

private def borderProj {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (hn : 3 ≤ n)
    (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (Ψ : V →ₗ[ℂ] Matrix (Fin 4) (Fin n) ℂ) : V →ₗ[ℂ] (Fin 3 → ℂ) :=
  ⟨⟨fun X => ![(P * Ψ X * Q) 3 ⟨1, by omega⟩, (P * Ψ X * Q) 3 ⟨2, by omega⟩,
      (P * Ψ X * Q) 1 ⟨1, by omega⟩],
    fun X Y => by
      have h : P * Ψ (X + Y) * Q = P * Ψ X * Q + P * Ψ Y * Q := by
        rw [LinearMap.map_add, Matrix.mul_add, Matrix.add_mul]
      exact funext fun
        | 0 => congrFun (congrFun h 3) ⟨1, by omega⟩
        | 1 => congrFun (congrFun h 3) ⟨2, by omega⟩
        | 2 => congrFun (congrFun h 1) ⟨1, by omega⟩⟩,
    fun c X => by
      have h : P * Ψ (c • X) * Q = c • (P * Ψ X * Q) := by
        rw [LinearMap.map_smul, Matrix.mul_smul, Matrix.smul_mul]
      exact funext fun
        | 0 => congrFun (congrFun h 3) ⟨1, by omega⟩
        | 1 => congrFun (congrFun h 3) ⟨2, by omega⟩
        | 2 => congrFun (congrFun h 1) ⟨1, by omega⟩⟩

/-- At a minimal dimension-five counterexample (`dim(S ^ q) ≥ 5`, `dim(S ^ (q + 1)) = 4`), the
left-multiplication reduction to `IsRowBorderedSkewThreeRect` yields a subspace `S₁ ≤ S` of
dimension at least `2` and a nonzero matrix `C₀` such that `X * Y ∈ ℂ ∙ C₀` for all `X ∈ S₁`
and `Y ∈ S ^ q`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_rank_one_left_subspace_of_pow_four {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4) :
    ∃ (S₁ : Submodule ℂ S) (C₀ : Matrix (Fin d) (Fin d) ℂ),
      2 ≤ finrank ℂ S₁ ∧ C₀ ≠ 0 ∧
      ∀ X ∈ S₁, ∀ Y ∈ S ^ q, X.val * Y ∈ ℂ ∙ C₀ := by
  let bM := Module.finBasisOfFinrankEq ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl
  let bT := Module.finBasisOfFinrankEq ℂ
    (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) hT4
  let Φ := leftMultOfBasis bM bT
  obtain ⟨hn3, PL, QL, ⟨⟨PL, PLi, hPLi, hPiL⟩, rfl⟩,
    ⟨⟨QL, QLi, hQLi, hQiL⟩, rfl⟩, hFormL, _⟩ :=
    isRowBorderedSkewThreeRect_leftMult_of_pow_four hd hq hIrr hS5 bM bT hM5 Φ
      (leftMultOfBasis_mulVec bM bT)
  let projL : S →ₗ[ℂ] (Fin 3 → ℂ) := borderProj hn3 PL QL Φ
  let C₀ : Matrix (Fin d) (Fin d) ℂ := (bT.equivFun.symm (PLi *ᵥ Pi.single 0 1)).val
  refine ⟨LinearMap.ker projL, C₀, ?_, fun h0 => ?_, fun X hXS₁ Y hYM => ?_⟩
  · have hr := LinearMap.finrank_range_add_finrank_ker projL
    have hle3 : finrank ℂ (LinearMap.range projL) ≤ 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range projL)
    omega
  · have hv : PLi *ᵥ (Pi.single 0 1 : Fin 4 → ℂ) = 0 := by
      rw [← bT.equivFun.apply_symm_apply (PLi *ᵥ Pi.single 0 1),
        show bT.equivFun.symm (PLi *ᵥ Pi.single 0 1) = 0 from Subtype.ext h0,
        LinearEquiv.map_zero]
    have h1 := congrFun (congrArg (PL *ᵥ ·) hv) 0
    rw [Matrix.mulVec_mulVec, hPLi, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simp at h1)
  · have hpk := congrFun (LinearMap.mem_ker.mp hXS₁)
    have h31 : (PL * Φ X * QL) 3 ⟨1, by omega⟩ = 0 := hpk 0
    have h32 : (PL * Φ X * QL) 3 ⟨2, by omega⟩ = 0 := hpk 1
    have h11 : (PL * Φ X * QL) 1 ⟨1, by omega⟩ = 0 := hpk 2
    obtain ⟨hZ, h10, h20, h22, h12, h21, h30⟩ := hFormL (Φ X) ⟨X, rfl⟩
    have hRowGe1 (i : Fin 4) (hi : 1 ≤ (i : ℕ)) (j : Fin (finrank ℂ (S ^ q :
        Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))) : (PL * Φ X * QL) i j = 0 := by
      by_cases hj : 3 ≤ (j : ℕ); · exact hZ i j hi hj
      · rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2) with hj' | hj' | hj'
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj']
          match i with
          | 0 => simp at hi
          | 1 => rw [h10, h32]
          | 2 => rw [h20, h31, neg_zero]
          | 3 => exact h30
        · rw [show j = ⟨1, by omega⟩ from Fin.ext hj']
          match i with
          | 0 => simp at hi
          | 1 => exact h11
          | 2 => exact h21
          | 3 => exact h31
        · rw [show j = ⟨2, by omega⟩ from Fin.ext hj']
          match i with
          | 0 => simp at hi
          | 1 => exact h12
          | 2 => rw [← h22, h11]
          | 3 => exact h32
    let u := QLi *ᵥ bM.equivFun ⟨Y, hYM⟩
    let c := ((PL * Φ X * QL) *ᵥ u) 0
    have hEqVec : (PL * Φ X * QL) *ᵥ u = c • Pi.single 0 1 := funext fun i => by
      by_cases hi : i = 0
      · subst hi; simp [c]
      · simp only [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ => by
          rw [hRowGe1 i (by have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega) j, zero_mul]
    have hΦY : Φ X *ᵥ bM.equivFun ⟨Y, hYM⟩ = c • (PLi *ᵥ Pi.single 0 1) := by
      have h1 := congrArg (PLi *ᵥ ·) hEqVec
      simpa [u, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc PLi PL, hPiL, hQLi,
        Matrix.mulVec_smul] using h1
    rw [leftMultOfBasis_mulVec bM bT X (bM.equivFun ⟨Y, hYM⟩), bM.equivFun.symm_apply_apply] at hΦY
    have hEqC := congrArg (fun v => (bT.equivFun.symm v).val) hΦY
    rw [bT.equivFun.symm_apply_apply, LinearEquiv.map_smul] at hEqC
    exact Submodule.mem_span_singleton.mpr ⟨c, hEqC.symm⟩

/-- At a minimal dimension-five counterexample (`dim(S ^ q) ≥ 5`, `dim(S ^ (q + 1)) = 4`),
applying the `IsRowBorderedSkewThreeRect` reduction to `Sᵀ` yields a surjective map
`projR : S → ℂ³` and a projection `π : S ^ (q + 1) → ℂ³` such that for every `Z ∈ S`, all three
columns `![projR Z 1, -projR Z 0, 0]`, `![projR Z 2, 0, projR Z 0]`, `![0, projR Z 2, projR Z 1]`
are realized as `π (Y * Z)` for elements `Y ∈ S ^ q`. Source context: arXiv:1708.00029,
Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_skew_three_col_proj_of_pow_four {d q : ℕ}
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ X ∈ S, ∀ v ∈ W, X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hS5 : 5 ≤ finrank ℂ S)
    (hM5 : 5 ≤ finrank ℂ (S ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))
    (hT4 : finrank ℂ (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4) :
    ∃ (projR : S →ₗ[ℂ] (Fin 3 → ℂ))
      (π : (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) →ₗ[ℂ] (Fin 3 → ℂ)),
      LinearMap.range projR = ⊤ ∧
      ∀ Z : S,
        (∃ (Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y ∈ S ^ q),
          π ⟨Y * Z.val, (pow_succ S q).symm ▸ mul_mem_mul hY Z.property⟩ =
            ![projR Z 1, -projR Z 0, 0]) ∧
        (∃ (Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y ∈ S ^ q),
          π ⟨Y * Z.val, (pow_succ S q).symm ▸ mul_mem_mul hY Z.property⟩ =
            ![projR Z 2, 0, projR Z 0]) ∧
        (∃ (Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y ∈ S ^ q),
          π ⟨Y * Z.val, (pow_succ S q).symm ▸ mul_mem_mul hY Z.property⟩ =
            ![0, projR Z 2, projR Z 1]) := by
  let e := Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ
  have hDim (K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
      finrank ℂ (K.map e.toLinearMap) = finrank ℂ K :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective K).symm.finrank_eq
  let St := S.map e.toLinearMap
  have hSt5 : 5 ≤ finrank ℂ St := by rw [hDim]; exact hS5
  have hMt5 : 5 ≤ finrank ℂ (St ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
    rw [pow_map_transpose, hDim]; exact hM5
  have hTt4 : finrank ℂ (St ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) = 4 := by
    rw [pow_map_transpose, hDim]; exact hT4
  let bMt := Module.finBasisOfFinrankEq ℂ (St ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) rfl
  let bTt := Module.finBasisOfFinrankEq ℂ
    (St ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) hTt4
  let Φt := leftMultOfBasis bMt bTt
  obtain ⟨hn3', PR, QR, ⟨⟨PR, PRi, _, _⟩, rfl⟩,
    ⟨⟨QR, QRi, _, _⟩, rfl⟩, hFormR, hSurjR⟩ :=
    isRowBorderedSkewThreeRect_leftMult_of_pow_four hd hq ((isIrreducible_iff_transpose S).mp hIrr)
      hSt5 bMt bTt hMt5 Φt (leftMultOfBasis_mulVec bMt bTt)
  let liftT : S →ₗ[ℂ] St :=
    ⟨⟨fun Z => ⟨Z.valᵀ, ⟨Z.val, Z.property, rfl⟩⟩,
        fun _ _ => Subtype.ext (Matrix.transpose_add _ _)⟩,
      fun _ _ => Subtype.ext (Matrix.transpose_smul _ _)⟩
  let ΦR := Φt.comp liftT
  let projR : S →ₗ[ℂ] (Fin 3 → ℂ) := borderProj hn3' PR QR ΦR
  let π : (S ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) →ₗ[ℂ] (Fin 3 → ℂ) :=
    ⟨⟨fun t k => (PR *ᵥ bTt.equivFun ⟨t.valᵀ, by
          rw [pow_map_transpose]; exact ⟨t.val, t.property, rfl⟩⟩) k.succ,
      fun x y => funext fun k => by
        have hEq : (⟨(x + y).valᵀ,
              by rw [pow_map_transpose]; exact ⟨_, (x + y).property, rfl⟩⟩ :
            (St ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
            ⟨x.valᵀ, by rw [pow_map_transpose]; exact ⟨x.val, x.property, rfl⟩⟩ +
            ⟨y.valᵀ, by rw [pow_map_transpose]; exact ⟨y.val, y.property, rfl⟩⟩ :=
          Subtype.ext (Matrix.transpose_add _ _)
        rw [hEq, LinearEquiv.map_add, Matrix.mulVec_add]; rfl⟩,
      fun c x => funext fun k => by
        have hEq : (⟨(c • x).valᵀ,
              by rw [pow_map_transpose]; exact ⟨_, (c • x).property, rfl⟩⟩ :
            (St ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
            c • ⟨x.valᵀ, by rw [pow_map_transpose]; exact ⟨x.val, x.property, rfl⟩⟩ :=
          Subtype.ext (Matrix.transpose_smul _ _)
        change (PR *ᵥ bTt.equivFun ⟨(c • x).valᵀ, _⟩) k.succ =
          c * (PR *ᵥ bTt.equivFun ⟨x.valᵀ, _⟩) k.succ
        rw [hEq, LinearEquiv.map_smul, Matrix.mulVec_smul]; rfl⟩
  refine ⟨projR, π, eq_top_iff.mpr fun v _ => ?_, fun Z => ?_⟩
  · obtain ⟨_, ⟨Zt, rfl⟩, h1, h2, h3⟩ := hSurjR (v 0) (v 1) (v 2)
    obtain ⟨Z, hZS, hZeq⟩ := Submodule.mem_map.mp Zt.property
    have hZtEq : Zt = liftT ⟨Z, hZS⟩ := Subtype.ext hZeq.symm
    rw [hZtEq] at h1 h2 h3
    refine ⟨⟨Z, hZS⟩, funext fun
      | 0 => h1
      | 1 => h2
      | 2 => h3⟩
  · obtain ⟨_, h10, h20, h22, h12, h21, h30⟩ := hFormR (ΦR Z) ⟨liftT Z, rfl⟩
    have hCol (c : Fin (finrank ℂ (St ^ q : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)))) :
        ∃ (Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y ∈ S ^ q),
          π ⟨Y * Z.val, (pow_succ S q).symm ▸ mul_mem_mul hY Z.property⟩ =
            fun k : Fin 3 => (PR * ΦR Z * QR) k.succ c := by
      let Yt := bMt.equivFun.symm (QR *ᵥ Pi.single c 1)
      have hYM : Yt.valᵀ ∈ S ^ q := by
        have hmem : Yt.val ∈ (S ^ q).map e.toLinearMap := pow_map_transpose S q ▸ Yt.property
        obtain ⟨Y, hYM, hYeq⟩ := hmem
        change Yᵀ = Yt.val at hYeq; rw [← hYeq, Matrix.transpose_transpose]; exact hYM
      refine ⟨Yt.valᵀ, hYM, funext fun k => ?_⟩
      change (PR *ᵥ bTt.equivFun ⟨(Yt.valᵀ * Z.val)ᵀ, _⟩) k.succ = (PR * ΦR Z * QR) k.succ c
      have hTr : (⟨(Yt.valᵀ * Z.val)ᵀ, by
            rw [pow_map_transpose]
            exact ⟨_, (pow_succ S q).symm ▸ mul_mem_mul hYM Z.property, rfl⟩⟩ :
            (St ^ (q + 1) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))) =
          ⟨(liftT Z).val * Yt.val,
            (pow_succ' St q).symm ▸ mul_mem_mul (liftT Z).property Yt.property⟩ :=
        Subtype.ext (by simp [liftT, Matrix.transpose_mul])
      rw [hTr, ← leftMultOfBasis_mulVec bMt bTt (liftT Z) (QR *ᵥ Pi.single c 1)]
      change (PR *ᵥ (ΦR Z *ᵥ (QR *ᵥ Pi.single c 1))) k.succ = _
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨Y, hY, hEq⟩ := hCol ⟨0, by omega⟩
      exact ⟨Y, hY, hEq.trans (funext fun | 0 => h10 | 1 => h20 | 2 => h30)⟩
    · obtain ⟨Y, hY, hEq⟩ := hCol ⟨1, by omega⟩
      exact ⟨Y, hY, hEq.trans (funext fun | 0 => rfl | 1 => h21 | 2 => rfl)⟩
    · obtain ⟨Y, hY, hEq⟩ := hCol ⟨2, by omega⟩
      exact ⟨Y, hY, hEq.trans (funext fun | 0 => h12 | 1 => h22.symm | 2 => rfl)⟩

end Matrix
