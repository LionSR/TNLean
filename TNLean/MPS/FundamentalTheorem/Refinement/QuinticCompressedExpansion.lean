/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuinticDimTwoStepThree
import TNLean.MPS.FundamentalTheorem.Refinement.QuinticDimTwoLeftComp
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedHighAhat
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoDimOneExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.QutritRootRank
import TNLean.MPS.FundamentalTheorem.Refinement.RectRankThreeCompression
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoCompressedStepTwo
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoDetPerturb
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoDimOneStepThree
import TNLean.MPS.FundamentalTheorem.Refinement.LowDimWordExpansion
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Quintic `(3, 1)`- and `(4, 2)`-compressed word expansion

Completes the `d = 5` codimension-2 compressed expansion by eliminating the `Skew_3(ℂ)` branch of
`allSingular_classification_fin_three` to prove `S^3` invertibility for `QuinticDimTwoStd`
subspaces (`dim S ≥ 5`), then assembles full `HasWordExpansion` for every irreducible
`(3, 1)`-compressed or `(4, 2)`-compressed subspace of `M_5(ℂ)`. Source context:
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818.

1. `Matrix.exists_isUnit_mem_cube_of_quinticDimTwoStd`: produces an invertible element in `S^3`
   for any `QuinticDimTwoStd` subspace `S ≤ M_5(ℂ)` with `5 ≤ dim S`.
2. `Matrix.hasWordExpansion_of_codimTwoStd_dim_ahat_two_fin_five`: `HasWordExpansion S` for any
   irreducible `CodimTwoStd` subspace `S ≤ M_5(ℂ)` with `dim â(S) = 2`.
3. `Matrix.hasWordExpansion_of_compressed_three_one`: `HasWordExpansion S` for any irreducible
   `(3, 1)`-compressed subspace `S ≤ M_5(ℂ)`.
4. `Matrix.hasWordExpansion_of_compressed_four_two`: `HasWordExpansion S` for any irreducible
   `(4, 2)`-compressed subspace `S ≤ M_5(ℂ)` (by transpose duality).

**Scope restriction (quintic `(3, 1)`- and `(4, 2)`-compressed expansion):** Covers irreducible
`(3, 1)`- and `(4, 2)`-compressed subspaces of `M_5(ℂ)`; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (mem_map mem_map_of_mem mul_mem_mul)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

namespace Matrix

/-- A nonzero member of a subspace equivalent to `Skew_3(ℂ)` has rank at least two. -/
private lemma q23_skew_rank_one {B : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    {P Q : Matrix (Fin 3) (Fin 3) ℂ} (hP : IsUnit P) (hQ : IsUnit Q)
    (hSkew : ∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᵀ = -K ↔ ∃ W ∈ B, P * W * Q = K) :
    ∀ W ∈ B, finrank ℂ (range W.mulVecLin) ≤ 1 → W = 0 := by
  obtain ⟨⟨P', Pinv, hPPi, hPiP⟩, rfl⟩ := hP
  obtain ⟨⟨Q', Qinv, hQQi, hQiQ⟩, rfl⟩ := hQ
  have hSkewOf (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W ∈ B) :
      (P' * W * Q')ᵀ = -(P' * W * Q') := (hSkew (P' * W * Q')).mpr ⟨W, hW, rfl⟩
  have hZeroOf (W : Matrix (Fin 3) (Fin 3) ℂ) (h0 : P' * W * Q' = 0) : W = 0 := by
    calc W = Pinv * (P' * W * Q') * Qinv := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPiP, Matrix.one_mul, Matrix.mul_assoc, hQQi,
            Matrix.mul_one]
      _ = 0 := by rw [h0]; simp
  intro W hW hRk1
  apply hZeroOf W
  set K := P' * W * Q'
  have hKsk : Kᵀ = -K := hSkewOf W hW
  have hKdiag (i : Fin 3) : K i i = 0 := by
    have h := congrFun (congrFun hKsk i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    exact CharZero.eq_neg_self_iff.mp h
  have hKrk1 : finrank ℂ (range K.mulVecLin) ≤ 1 := by
    have hLe : range K.mulVecLin ≤ (range W.mulVecLin).map P'.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      refine ⟨W *ᵥ (Q' *ᵥ v), ⟨Q' *ᵥ v, rfl⟩, ?_⟩
      change P' *ᵥ (W *ᵥ (Q' *ᵥ v)) = (P' * W * Q') *ᵥ v
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    exact (Submodule.finrank_mono hLe).trans ((Submodule.finrank_map_le _ _).trans hRk1)
  by_contra hKne
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, K i j ≠ 0 := by
    by_contra h; push Not at h; exact hKne (Matrix.ext h)
  have hne : i ≠ j := fun h => hij (h ▸ hKdiag i)
  have hji : K j i = -K i j := by
    have h := congrFun (congrFun hKsk i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hLI : LinearIndependent ℂ ![K *ᵥ Pi.single i 1, K *ᵥ Pi.single j 1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hi := congrFun hc i; have hj := congrFun hc j
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec_single_one, Matrix.col_apply,
      hKdiag i, hKdiag j, mul_zero, zero_add, add_zero, hji] at hi hj
    intro k; fin_cases k
    · exact (mul_eq_zero.mp hj).resolve_right (neg_ne_zero.mpr hij)
    · exact (mul_eq_zero.mp hi).resolve_right hij
  have hGe2 : 2 ≤ finrank ℂ (range K.mulVecLin) := by
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = finrank ℂ (Submodule.span ℂ (Set.range ![K *ᵥ Pi.single i 1, K *ᵥ Pi.single j 1])) :=
          (finrank_span_eq_card hLI).symm
      _ ≤ finrank ℂ (range K.mulVecLin) := Submodule.finrank_mono (Submodule.span_le.mpr (by
        rintro _ ⟨k, rfl⟩; fin_cases k
        · exact ⟨Pi.single i 1, rfl⟩
        · exact ⟨Pi.single j 1, rfl⟩))
  omega

/-- In a subspace equivalent to `Skew_3(ℂ)`, the members annihilating a nonzero vector form a
subspace of dimension at most one. -/
private lemma q23_skew_ker {B : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    {P Q : Matrix (Fin 3) (Fin 3) ℂ} (hP : IsUnit P) (hQ : IsUnit Q)
    (hSkew : ∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᵀ = -K ↔ ∃ W ∈ B, P * W * Q = K) :
    ∀ ξ₀ : Fin 3 → ℂ, ξ₀ ≠ 0 →
      finrank ℂ (B ⊓ ker (LinearMap.lsmul ℂ _ (1 : ℂ) ∘ₗ
        { toFun := fun W : Matrix (Fin 3) (Fin 3) ℂ => W *ᵥ ξ₀
          map_add' := fun X Y => Matrix.add_mulVec X Y ξ₀
          map_smul' := fun c X => Matrix.smul_mulVec c X ξ₀ }) : Submodule ℂ _) ≤ 1 := by
  obtain ⟨⟨P', Pinv, hPPi, hPiP⟩, rfl⟩ := hP
  obtain ⟨⟨Q', Qinv, hQQi, hQiQ⟩, rfl⟩ := hQ
  have hSkewOf (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W ∈ B) :
      (P' * W * Q')ᵀ = -(P' * W * Q') := (hSkew (P' * W * Q')).mpr ⟨W, hW, rfl⟩
  have hZeroOf (W : Matrix (Fin 3) (Fin 3) ℂ) (h0 : P' * W * Q' = 0) : W = 0 := by
    calc W = Pinv * (P' * W * Q') * Qinv := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPiP, Matrix.one_mul, Matrix.mul_assoc, hQQi,
            Matrix.mul_one]
      _ = 0 := by rw [h0]; simp
  intro ξ₀ hξne
  let a : Fin 3 → ℂ := Qinv *ᵥ ξ₀
  have haNe : a ≠ 0 := fun h0 => hξne (by
    have := congrArg (Q' *ᵥ ·) h0
    simpa [a, Matrix.mulVec_mulVec, hQQi] using this)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, a k₀ ≠ 0 := by
    by_contra h; push Not at h; exact haNe (funext h)
  let evalLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun W => (P' * W * Q') i j
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  let S0 : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
    B ⊓ ker (LinearMap.lsmul ℂ _ (1 : ℂ) ∘ₗ
      { toFun := fun W : Matrix (Fin 3) (Fin 3) ℂ => W *ᵥ ξ₀
        map_add' := fun X Y => Matrix.add_mulVec X Y ξ₀
        map_smul' := fun c X => Matrix.smul_mulVec c X ξ₀ })
  have hInjPair (p q : Fin 3) (hpq : p ≠ q) (hpk : p ≠ k₀) (hqk : q ≠ k₀) :
      ∀ W ∈ S0, evalLM p q W = 0 → W = 0 := fun W hW hpq0 => by
    obtain ⟨hWB, hWk⟩ := Submodule.mem_inf.mp hW
    apply hZeroOf W
    set K := P' * W * Q'
    have hKsk : Kᵀ = -K := hSkewOf W hWB
    have hKdiag (i : Fin 3) : K i i = 0 := CharZero.eq_neg_self_iff.mp (by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hKsk i) i)
    have hKanti (i j : Fin 3) : K j i = -K i j := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hKsk i) j
    have hKa : K *ᵥ a = 0 := by
      have hW0 : W *ᵥ ξ₀ = 0 := by simpa using mem_ker.mp hWk
      change (P' * W * Q') *ᵥ (Qinv *ᵥ ξ₀) = 0
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQQi, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hW0, Matrix.mulVec_zero]
    have hSum3 (f : Fin 3 → ℂ) : ∑ j : Fin 3, f j = f p + f q + f k₀ := by
      fin_cases p <;> fin_cases q <;> fin_cases k₀ <;>
        first | exact absurd rfl hpq | exact absurd rfl hpk | exact absurd rfl hqk
              | simp [Fin.sum_univ_three]
      all_goals ring
    have hkp : K p k₀ = 0 := by
      have hp := congrFun hKa p
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hp
      rw [hSum3, hKdiag p, zero_mul, zero_add, show K p q = 0 from hpq0, zero_mul, zero_add] at hp
      exact (mul_eq_zero.mp hp).resolve_right hk₀
    have hkq : K q k₀ = 0 := by
      have hq := congrFun hKa q
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hq
      rw [hSum3, hKanti p q, show K p q = 0 from hpq0, neg_zero, zero_mul, zero_add, hKdiag q,
        zero_mul, zero_add] at hq
      exact (mul_eq_zero.mp hq).resolve_right hk₀
    have h0 : K p q = 0 := hpq0
    -- Keep `K` opaque so that the case analysis below does not unfold the matrix product.
    clear_value K
    ext i j
    have h1 : K q p = 0 := by rw [hKanti p q, h0, neg_zero]
    have h2 : K k₀ p = 0 := by rw [hKanti p k₀, hkp, neg_zero]
    have h3 : K k₀ q = 0 := by rw [hKanti q k₀, hkq, neg_zero]
    have hCases (u : Fin 3) : u = p ∨ u = q ∨ u = k₀ := by
      fin_cases p <;> fin_cases q <;> fin_cases k₀ <;>
        first | exact absurd rfl hpq | exact absurd rfl hpk | exact absurd rfl hqk
              | (fin_cases u <;> simp)
    rcases hCases i with rfl | rfl | rfl <;> rcases hCases j with rfl | rfl | rfl <;>
      first | exact hKdiag _ | exact h0 | exact h1 | exact hkp | exact hkq | exact h2 | exact h3
  have hBound (p q : Fin 3) (hpq : p ≠ q) (hpk : p ≠ k₀) (hqk : q ≠ k₀) : finrank ℂ S0 ≤ 1 := by
    have hKer : S0 ⊓ ker (evalLM p q) = ⊥ := eq_bot_iff.mpr fun W ⟨h1, h2⟩ =>
      hInjPair p q hpq hpk hqk W h1 (mem_ker.mp h2)
    have hrn := Submodule.finrank_map_add_finrank_inf_ker (evalLM p q) S0
    rw [hKer, finrank_bot, add_zero] at hrn
    calc finrank ℂ S0 = finrank ℂ (S0.map (evalLM p q)) := hrn.symm
      _ ≤ finrank ℂ ℂ := Submodule.finrank_le _
      _ = 1 := Module.finrank_self ℂ
  fin_cases k₀
  · exact hBound 1 2 (by decide) (by decide) (by decide)
  · exact hBound 0 2 (by decide) (by decide) (by decide)
  · exact hBound 0 1 (by decide) (by decide) (by decide)


private lemma q23_skew_facts {B : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    {P Q : Matrix (Fin 3) (Fin 3) ℂ} (hP : IsUnit P) (hQ : IsUnit Q)
    (hSkew : ∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᵀ = -K ↔ ∃ W ∈ B, P * W * Q = K) :
    (∀ W ∈ B, finrank ℂ (range W.mulVecLin) ≤ 1 → W = 0) ∧
    (∀ ξ₀ : Fin 3 → ℂ, ξ₀ ≠ 0 →
      finrank ℂ (B ⊓ ker (LinearMap.lsmul ℂ _ (1 : ℂ) ∘ₗ
        { toFun := fun W : Matrix (Fin 3) (Fin 3) ℂ => W *ᵥ ξ₀
          map_add' := fun X Y => Matrix.add_mulVec X Y ξ₀
          map_smul' := fun c X => Matrix.smul_mulVec c X ξ₀ }) : Submodule ℂ _) ≤ 1) :=
  ⟨q23_skew_rank_one hP hQ hSkew, q23_skew_ker hP hQ hSkew⟩

/-- Columns `0` and `1` of the bordered block of `X * M₃` when the `a`- and `f`-entries of `M₃`
vanish. -/
private lemma q23_col01 {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)} (hQ : QuinticDimTwoStd S)
    (r0 r3 r4 : Fin 2 → ℂ) {M₃ : Matrix (Fin 5) (Fin 5) ℂ} (h3S : M₃ ∈ S) (ha3 : M₃ 0 3 = 0)
    (hf3 : M₃ 4 3 = 0) (X : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 3) :
    q23BrLM r0 r3 r4 (X * M₃) i 0 =
        M₃ 3 0 * (q23LeftOp r0 r3 r4 * X) (q23Perm (Sum.inr i)) 3 ∧
      q23BrLM r0 r3 r4 (X * M₃) i 1 =
        M₃ 3 3 * (q23LeftOp r0 r3 r4 * X) (q23Perm (Sum.inr i)) 3 := by
  let L := q23LeftOp r0 r3 r4
  have hM3c0 : M₃ *ᵥ Pi.single 0 1 = M₃ 3 0 • Pi.single 3 1 := funext fun r => by
    fin_cases r <;> simp [
      hQ.zero_TL h3S (i := 0) (j := 0) (by decide) (by decide),
      hQ.zero_TL h3S (i := 1) (j := 0) (by decide) (by decide),
      hQ.zero_TL h3S (i := 2) (j := 0) (by decide) (by decide),
      hQ.zero_BL h3S (j := 0) (by decide)]
  have hM3c3 : M₃ *ᵥ Pi.single 3 1 = M₃ 3 3 • Pi.single 3 1 := funext fun r => by
    fin_cases r <;> simp [ha3, hQ.a1_zero M₃ h3S, hQ.a2_zero M₃ h3S, hf3]
  refine ⟨?_, ?_⟩
  · calc q23BrLM r0 r3 r4 (X * M₃) i 0
          = ((L * (X * M₃)) *ᵥ Pi.single 0 1) (q23Perm (Sum.inr i)) := by
            rw [q23BrLM_entry, q23Perm_inr0, Matrix.mulVec_single_one, Matrix.col_apply]
      _ = ((L * X) *ᵥ (M₃ *ᵥ Pi.single 0 1)) (q23Perm (Sum.inr i)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = M₃ 3 0 * (L * X) (q23Perm (Sum.inr i)) 3 := by
          rw [hM3c0, Matrix.mulVec_smul]; simp
  · calc q23BrLM r0 r3 r4 (X * M₃) i 1
          = ((L * (X * M₃)) *ᵥ Pi.single 3 1) (q23Perm (Sum.inr i)) := by
            rw [q23BrLM_entry, q23Perm_inr1, Matrix.mulVec_single_one, Matrix.col_apply]
      _ = ((L * X) *ᵥ (M₃ *ᵥ Pi.single 3 1)) (q23Perm (Sum.inr i)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = M₃ 3 3 * (L * X) (q23Perm (Sum.inr i)) 3 := by
          rw [hM3c3, Matrix.mulVec_smul]; simp

/-- The `M₃ 3 0 = M₃ 3 3 = 0` case of `q23_elim_skew`. -/
private lemma q23_elim_skew_of_vc_zero {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (r0 r3 r4 : Fin 2 → ℂ)
    {Bsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hKv12 : ∀ X ∈ (S ^ 2 : Submodule ℂ _), ∀ M₃ ∈ S, M₃ 3 1 = 0 → M₃ 3 2 = 0 →
      q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    (hNoRk1 : ∀ W ∈ Bsub, finrank ℂ (range W.mulVecLin) ≤ 1 → W = 0)
    {M₃ : Matrix (Fin 5) (Fin 5) ℂ} (h3S : M₃ ∈ S) (h3Ne : M₃ ≠ 0) (hv1 : M₃ 3 1 = 0)
    (hv2 : M₃ 3 2 = 0) (ha3 : M₃ 0 3 = 0) (hf3 : M₃ 4 3 = 0)
    (hvc : M₃ 3 0 = 0 ∧ M₃ 3 3 = 0) : False := by
  let L := q23LeftOp r0 r3 r4
  obtain ⟨_, _, hNoSq⟩ := q23_no_sq_into_E2 hQ r0 r3 r4
  have hCol01 (X : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 3) :
      q23BrLM r0 r3 r4 (X * M₃) i 0 = M₃ 3 0 * (L * X) (q23Perm (Sum.inr i)) 3 ∧
      q23BrLM r0 r3 r4 (X * M₃) i 1 = M₃ 3 3 * (L * X) (q23Perm (Sum.inr i)) 3 :=
    q23_col01 hQ r0 r3 r4 h3S ha3 hf3 X i
  have hKill4 : M₃ *ᵥ Pi.single 4 1 = 0 := by
    apply hNoSq; intro M₁ h1 M₂ h2
    let W := q23BrLM r0 r3 r4 (M₁ * M₂ * M₃)
    have hWB : W ∈ Bsub := hKv12 (M₁ * M₂) (sq S ▸ mul_mem_mul h1 h2) M₃ h3S hv1 hv2
    have hW01 (i : Fin 3) : W i 0 = 0 ∧ W i 1 = 0 := by
      have h := hCol01 (M₁ * M₂) i; rw [hvc.1, hvc.2] at h; simpa [W] using h
    have hRk1 : finrank ℂ (range W.mulVecLin) ≤ 1 := by
      have hLe : range W.mulVecLin ≤ Submodule.span ℂ {W *ᵥ Pi.single 2 1} := by
        rintro _ ⟨v, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨v 2, funext fun i => ?_⟩
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, (hW01 i).1, (hW01 i).2, mul_comm]
      exact (Submodule.finrank_mono hLe).trans (by
        by_cases h0 : W *ᵥ Pi.single 2 1 = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton h0])
    have hW0 : W = 0 := hNoRk1 W hWB hRk1
    have h2 := congrArg (· *ᵥ Pi.single 2 1) hW0
    rw [Matrix.zero_mulVec] at h2
    have hEq : W *ᵥ Pi.single 2 1 = q23Pi3 ((L * (M₁ * M₂)) *ᵥ (M₃ *ᵥ Pi.single 4 1)) := by
      rw [show W = q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) from rfl, q23BrLM_mulVec]
      have hi : q23Iota3 (Pi.single 2 1) = Pi.single 4 1 := funext fun r => by
        fin_cases r <;> simp [q23Iota3]
      rw [hi, ← Matrix.mul_assoc L, Matrix.mulVec_mulVec]
    exact hEq.symm.trans h2
  exact h3Ne (hQ.zero_of_coords h3S ha3
    (by simpa using congrFun hKill4 0)
    (by simpa using congrFun hKill4 1)
    (by simpa using congrFun hKill4 2)
    hvc.1 hv1 hv2 hvc.2
    (by simpa using congrFun hKill4 3) hf3
    (by simpa using congrFun hKill4 4))

/-- The case of `q23_elim_skew` where `((M₂ * M₃) e₄) 3` vanishes for every `M₂ ∈ S`. -/
private lemma q23_elim_skew_of_forall_entry_zero {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (r0 r3 r4 : Fin 2 → ℂ)
    {Bsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hKv12 : ∀ X ∈ (S ^ 2 : Submodule ℂ _), ∀ M₃ ∈ S, M₃ 3 1 = 0 → M₃ 3 2 = 0 →
      q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    (hNoRk1 : ∀ W ∈ Bsub, finrank ℂ (range W.mulVecLin) ≤ 1 → W = 0)
    {M₃ : Matrix (Fin 5) (Fin 5) ℂ} (h3S : M₃ ∈ S) (hv1 : M₃ 3 1 = 0) (hv2 : M₃ 3 2 = 0)
    (ha3 : M₃ 0 3 = 0) (hf3 : M₃ 4 3 = 0) (hv30Ne : M₃ 3 0 ≠ 0)
    {B₀ Ma : Matrix (Fin 5) (Fin 5) ℂ} (hB0S : B₀ ∈ S) (hB0v0 : B₀ 3 0 = 1) (hMaS : Ma ∈ S)
    (hMa0 : Ma 0 3 = 1) (hMaf : Ma 4 3 = 0) (hcMa : Ma 3 3 = 0)
    (hW0_prop : ∀ M₁ M₂ : Matrix (Fin 5) (Fin 5) ℂ, M₁ ∈ S → M₂ ∈ S →
      ((q23LeftOp r0 r3 r4 * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) 0 = 0 ∧
        ((q23LeftOp r0 r3 r4 * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) 4 = 0)
    (hbt0 : ∀ M₁ ∈ S, M₁ 0 4 - r0 0 * M₁ 1 4 - r0 1 * M₁ 2 4 = 0)
    (hgt0 : ∀ M₁ ∈ S, M₁ 4 4 - r4 0 * M₁ 1 4 - r4 1 * M₁ 2 4 = 0)
    (hc0 : ∀ M₂ ∈ S, M₂ 3 3 = 0)
    (hEx : ∀ M₂ ∈ S, ((M₂ * M₃) *ᵥ Pi.single 4 1) 3 = 0) : False := by
  let L := q23LeftOp r0 r3 r4
  have hCol01 (X : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 3) :
      q23BrLM r0 r3 r4 (X * M₃) i 0 = M₃ 3 0 * (L * X) (q23Perm (Sum.inr i)) 3 ∧
      q23BrLM r0 r3 r4 (X * M₃) i 1 = M₃ 3 3 * (L * X) (q23Perm (Sum.inr i)) 3 :=
    q23_col01 hQ r0 r3 r4 h3S ha3 hf3 X i
  let W := q23BrLM r0 r3 r4 (B₀ * Ma * M₃)
  have hWB : W ∈ Bsub := hKv12 (B₀ * Ma) (sq S ▸ mul_mem_mul hB0S hMaS) M₃ h3S hv1 hv2
  have hRow02 (j : Fin 3) : W 0 j = 0 ∧ W 2 j = 0 := by
    fin_cases j
    · change W 0 0 = 0 ∧ W 2 0 = 0
      exact ⟨by
        dsimp only [W]; rw [(hCol01 (B₀ * Ma) 0).1, q23Perm_inr0,
        show (L * (B₀ * Ma)) 0 3 = ((L * B₀) *ᵥ (Ma *ᵥ Pi.single 3 1)) 0 from by
          rw [mulVec_mulVec, mulVec_single_one, col_apply]; simp only [Matrix.mul_assoc],
        (hW0_prop B₀ Ma hB0S hMaS).1, mul_zero],
        by
          dsimp only [W]; rw [(hCol01 (B₀ * Ma) 2).1, q23Perm_inr2,
          show (L * (B₀ * Ma)) 4 3 = ((L * B₀) *ᵥ (Ma *ᵥ Pi.single 3 1)) 4 from by
            rw [mulVec_mulVec, mulVec_single_one, col_apply]; simp only [Matrix.mul_assoc],
          (hW0_prop B₀ Ma hB0S hMaS).2, mul_zero]⟩
    · change W 0 1 = 0 ∧ W 2 1 = 0
      exact ⟨by dsimp only [W]; rw [(hCol01 (B₀ * Ma) 0).2, hc0 M₃ h3S, zero_mul],
        by dsimp only [W]; rw [(hCol01 (B₀ * Ma) 2).2, hc0 M₃ h3S, zero_mul]⟩
    · change W 0 2 = 0 ∧ W 2 2 = 0
      have hm := q23_LM_mulVec hQ r0 r3 r4 hB0S ((Ma * M₃) *ᵥ Pi.single 4 1)
      have hEq0 : W 0 2 = ((L * B₀) *ᵥ ((Ma * M₃) *ᵥ Pi.single 4 1)) 0 := by
        rw [show W = q23BrLM r0 r3 r4 (B₀ * Ma * M₃) from rfl, q23BrLM_entry, q23Perm_inr0,
          q23Perm_inr2]
        rw [mulVec_mulVec, mulVec_single_one, col_apply]; simp only [Matrix.mul_assoc, L]
      have hEq2 : W 2 2 = ((L * B₀) *ᵥ ((Ma * M₃) *ᵥ Pi.single 4 1)) 4 := by
        rw [show W = q23BrLM r0 r3 r4 (B₀ * Ma * M₃) from rfl, q23BrLM_entry, q23Perm_inr2]
        rw [mulVec_mulVec, mulVec_single_one, col_apply]; simp only [Matrix.mul_assoc, L]
      rw [hEq0, hEq2, hm.1, hm.2.2, hEx Ma hMaS, hbt0 B₀ hB0S, hgt0 B₀ hB0S]; simp
  have hRk1 : finrank ℂ (range W.mulVecLin) ≤ 1 := by
    have hLe : range W.mulVecLin ≤ Submodule.span ℂ {(Pi.single 1 1 : Fin 3 → ℂ)} := by
      rintro _ ⟨v, rfl⟩; rw [Submodule.mem_span_singleton]
      refine ⟨(W *ᵥ v) 1, funext fun i => ?_⟩
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, (hRow02 0).1, (hRow02 1).1,
          (hRow02 2).1]
      · simp
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, (hRow02 0).2, (hRow02 1).2,
          (hRow02 2).2]
    have he1Ne : (Pi.single 1 1 : Fin 3 → ℂ) ≠ 0 :=
      fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 1)
    exact (Submodule.finrank_mono hLe).trans (by rw [finrank_span_singleton he1Ne])
  have hW0 : W = 0 := hNoRk1 W hWB hRk1
  have h10 : W 1 0 = M₃ 3 0 := by
    dsimp only [W]; rw [(hCol01 (B₀ * Ma) 1).1, q23Perm_inr1]
    have hm := (q23_LM_mulVec hQ r0 r3 r4 hB0S (Ma *ᵥ Pi.single 3 1)).2.1
    have hEq : (L * (B₀ * Ma)) 3 3 = ((L * B₀) *ᵥ (Ma *ᵥ Pi.single 3 1)) 3 := by
      rw [mulVec_mulVec, mulVec_single_one, col_apply]; simp only [Matrix.mul_assoc]
    rw [hEq, hm]; simp [hB0v0, hMa0, hQ.a1_zero Ma hMaS, hQ.a2_zero Ma hMaS, hcMa, hMaf]
  exact hv30Ne (h10.symm.trans (by simpa using congrFun (congrFun hW0 1) 0))

/-- Eliminates the `Skew_3(ℂ)` branch of `allSingular_classification_fin_three` on `Bsub`. -/
private lemma q23_elim_skew {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (hDim5 : 5 ≤ finrank ℂ S) (r0 r3 r4 : Fin 2 → ℂ)
    {Bsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hKv12 : ∀ X ∈ (S ^ 2 : Submodule ℂ _), ∀ M₃ ∈ S, M₃ 3 1 = 0 → M₃ 3 2 = 0 →
      q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    {P Q : Matrix (Fin 3) (Fin 3) ℂ} (hP : IsUnit P) (hQu : IsUnit Q)
    (hSkew : ∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᵀ = -K ↔ ∃ W ∈ Bsub, P * W * Q = K) : False := by
  let L := q23LeftOp r0 r3 r4
  obtain ⟨hNoRk1, hRkDim1⟩ := q23_skew_facts hP hQu hSkew
  obtain ⟨_, _, hNoSq⟩ := q23_no_sq_into_E2 hQ r0 r3 r4
  obtain ⟨Mf, hMfS, hMf0, hMfc, hMff⟩ := hQ.exists_Mf
  obtain ⟨Ma, hMaS, hMa0, hMaf⟩ := hQ.exists_Ma
  obtain ⟨B₀, hB0S, hB0v0, _, _⟩ := hQ.v_surj_fin5 ![1, 0, 0]
  simp only [Matrix.cons_val_zero] at hB0v0
  let a0LM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M 0 3, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let v1LM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M 3 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let v2LM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M 3 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let K4 : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) :=
    S ⊓ ker v1LM ⊓ ker v2LM ⊓ ker a0LM ⊓ ker (c2fLM 3)
  have hK4ge1 : 1 ≤ finrank ℂ K4 := by
    have h1 := finrank_le_inf_ker_add_one S v1LM
    have h2 := finrank_le_inf_ker_add_one (S ⊓ ker v1LM) v2LM
    have h3 := finrank_le_inf_ker_add_one (S ⊓ ker v1LM ⊓ ker v2LM) a0LM
    have h4 := finrank_le_inf_ker_add_one (S ⊓ ker v1LM ⊓ ker v2LM ⊓ ker a0LM) (c2fLM 3)
    dsimp only [K4]; omega
  obtain ⟨M₃, ⟨⟨⟨⟨h3S, h3v1⟩, h3v2⟩, h3a⟩, h3f⟩, h3Ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := K4) (fun hb => by rw [hb, finrank_bot] at hK4ge1; omega)
  have hv1 : M₃ 3 1 = 0 := mem_ker.mp h3v1
  have hv2 : M₃ 3 2 = 0 := mem_ker.mp h3v2
  have ha3 : M₃ 0 3 = 0 := mem_ker.mp h3a
  have hf3 : M₃ 4 3 = 0 := mem_ker.mp h3f
  have hCol01 (X : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 3) :
      q23BrLM r0 r3 r4 (X * M₃) i 0 = M₃ 3 0 * (L * X) (q23Perm (Sum.inr i)) 3 ∧
      q23BrLM r0 r3 r4 (X * M₃) i 1 = M₃ 3 3 * (L * X) (q23Perm (Sum.inr i)) 3 :=
    q23_col01 hQ r0 r3 r4 h3S ha3 hf3 X i
  by_cases hvc : M₃ 3 0 = 0 ∧ M₃ 3 3 = 0
  · exact q23_elim_skew_of_vc_zero hQ r0 r3 r4 hKv12 hNoRk1 h3S h3Ne hv1 hv2 ha3 hf3 hvc
  · let ξ₀ : Fin 3 → ℂ := ![M₃ 3 3, -M₃ 3 0, 0]
    have hξ0Ne : ξ₀ ≠ 0 := fun h0 => hvc ⟨by
      have h := congrFun h0 1; simpa [ξ₀] using h, by simpa [ξ₀] using congrFun h0 0⟩
    let S0 : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
      Bsub ⊓ ker (LinearMap.lsmul ℂ _ (1 : ℂ) ∘ₗ
        { toFun := fun W : Matrix (Fin 3) (Fin 3) ℂ => W *ᵥ ξ₀
          map_add' := fun X Y => Matrix.add_mulVec X Y ξ₀
          map_smul' := fun c X => Matrix.smul_mulVec c X ξ₀ })
    have hDim1 : finrank ℂ S0 ≤ 1 := hRkDim1 ξ₀ hξ0Ne
    have hInS0 (M₁ M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) (h2 : M₂ ∈ S) :
        q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) ∈ S0 := by
      refine ⟨hKv12 (M₁ * M₂) (sq S ▸ mul_mem_mul h1 h2) M₃ h3S hv1 hv2, mem_ker.mpr ?_⟩
      change (1 : ℂ) • (q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) *ᵥ ξ₀) = 0
      rw [one_smul]; ext i
      have h := hCol01 (M₁ * M₂) i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ξ₀, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h.1, h.2,
        mul_zero, add_zero, Pi.zero_apply]
      ring
    have hNotLI (W₁ W₂ : Matrix (Fin 3) (Fin 3) ℂ) (h1 : W₁ ∈ S0) (h2 : W₂ ∈ S0)
        (hLI : LinearIndependent ℂ ![W₁, W₂]) : False := by
      have hGe2 : 2 ≤ finrank ℂ S0 := by
        calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
          _ = finrank ℂ (Submodule.span ℂ (Set.range ![W₁, W₂])) := (finrank_span_eq_card hLI).symm
          _ ≤ finrank ℂ S0 := Submodule.finrank_mono (Submodule.span_le.mpr (by
            rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption))
      omega
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 2, (if j0 = 0 then M₃ 3 0 else M₃ 3 3) ≠ 0 := by
      by_cases h0 : M₃ 3 0 = 0
      · exact ⟨1, by simpa using fun hc => hvc ⟨h0, hc⟩⟩
      · exact ⟨0, by simpa using h0⟩
    let colJ0 : Fin 3 := if j0 = 0 then 0 else 1
    let cJ0 : ℂ := if j0 = 0 then M₃ 3 0 else M₃ 3 3
    have hColJ0 (M₁ M₂ : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 3) :
        q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) i colJ0 =
        cJ0 * ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) (q23Perm (Sum.inr i)) := by
      have hEq : (L * (M₁ * M₂)) (q23Perm (Sum.inr i)) 3 =
          ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) (q23Perm (Sum.inr i)) := by
        rw [mulVec_mulVec, mulVec_single_one, col_apply]; simp only [Matrix.mul_assoc]
      fin_cases j0
      · simpa [colJ0, cJ0, hEq] using (hCol01 (M₁ * M₂) i).1
      · simpa [colJ0, cJ0, hEq] using (hCol01 (M₁ * M₂) i).2
    have hcMa : Ma 3 3 = 0 := by
      by_contra hne
      let W₁ := q23BrLM r0 r3 r4 (Mf * Ma * M₃)
      let W₂ := q23BrLM r0 r3 r4 (Ma * Ma * M₃)
      have hm1 := q23_LM_mulVec hQ r0 r3 r4 hMfS (Ma *ᵥ Pi.single 3 1)
      have hm2 := q23_LM_mulVec hQ r0 r3 r4 hMaS (Ma *ᵥ Pi.single 3 1)
      have h10 : W₁ 0 colJ0 = 0 := by
        dsimp only [W₁]; rw [hColJ0]; change cJ0 * ((L * Mf) *ᵥ _) 0 = 0
        rw [hm1.1]; simp [hMf0, hMaf]
      have h12 : W₁ 2 colJ0 = cJ0 * Ma 3 3 := by
        dsimp only [W₁]; rw [hColJ0]; change cJ0 * ((L * Mf) *ᵥ _) 4 = _
        rw [hm1.2.2]; simp [hMff, hMaf]
      have h20 : W₂ 0 colJ0 = cJ0 * Ma 3 3 := by
        dsimp only [W₂]; rw [hColJ0]; change cJ0 * ((L * Ma) *ᵥ _) 0 = _
        rw [hm2.1]; simp [hMa0, hMaf]
      have h22 : W₂ 2 colJ0 = 0 := by
        dsimp only [W₂]; rw [hColJ0]; change cJ0 * ((L * Ma) *ᵥ _) 4 = 0
        rw [hm2.2.2]; simp [hMaf]
      exact hNotLI W₁ W₂ (hInS0 Mf Ma hMfS hMaS) (hInS0 Ma Ma hMaS hMaS) (by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have e0 := congrFun (congrFun hc 0) colJ0; have e2 := congrFun (congrFun hc 2) colJ0
        simp only [Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          h10, h12, h20, h22, mul_zero, zero_add, add_zero] at e0 e2
        intro k; fin_cases k
        · exact (mul_eq_zero.mp e2).resolve_right (mul_ne_zero hj0 hne)
        · exact (mul_eq_zero.mp e0).resolve_right (mul_ne_zero hj0 hne))
    have hW0_prop (M₁ M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) (h2 : M₂ ∈ S) :
        ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) 0 = 0 ∧ ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) 4 = 0 := by
      let W₀ := q23BrLM r0 r3 r4 (B₀ * Ma * M₃)
      let W := q23BrLM r0 r3 r4 (M₁ * M₂ * M₃)
      have hm0 := q23_LM_mulVec hQ r0 r3 r4 hB0S (Ma *ᵥ Pi.single 3 1)
      have h00 : W₀ 0 colJ0 = 0 := by
        dsimp only [W₀]; rw [hColJ0]; change cJ0 * ((L * B₀) *ᵥ _) 0 = 0
        rw [hm0.1]; simp [hcMa, hMaf]
      have h01 : W₀ 1 colJ0 = cJ0 := by
        dsimp only [W₀]; rw [hColJ0]; change cJ0 * ((L * B₀) *ᵥ _) 3 = cJ0
        rw [hm0.2.1]; simp [hB0v0, hMa0, hQ.a1_zero Ma hMaS, hQ.a2_zero Ma hMaS, hcMa, hMaf]
      have h02 : W₀ 2 colJ0 = 0 := by
        dsimp only [W₀]; rw [hColJ0]; change cJ0 * ((L * B₀) *ᵥ _) 4 = 0
        rw [hm0.2.2]; simp [hcMa, hMaf]
      have hW0ne : W₀ ≠ 0 := fun h => hj0 (by simpa [h01] using congrFun (congrFun h 1) colJ0)
      have hS0sp : S0 = Submodule.span ℂ {W₀} :=
        (Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr (hInS0 B₀ Ma hB0S hMaS))
          (le_antisymm
            (Submodule.finrank_mono
              ((Submodule.span_singleton_le_iff_mem _ _).mpr (hInS0 B₀ Ma hB0S hMaS)))
            (by rw [finrank_span_singleton hW0ne]; exact hDim1))).symm
      obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp (hS0sp ▸ hInS0 M₁ M₂ h1 h2)
      have hW0e : W 0 colJ0 = 0 := by
        have h := congrFun (congrFun hlam 0) colJ0
        change lam * W₀ 0 colJ0 = W 0 colJ0 at h
        rw [h00, mul_zero] at h; exact h.symm
      have hW2e : W 2 colJ0 = 0 := by
        have h := congrFun (congrFun hlam 2) colJ0
        change lam * W₀ 2 colJ0 = W 2 colJ0 at h
        rw [h02, mul_zero] at h; exact h.symm
      dsimp only [W] at hW0e hW2e; rw [hColJ0] at hW0e hW2e
      exact ⟨(mul_eq_zero.mp hW0e).resolve_left hj0, (mul_eq_zero.mp hW2e).resolve_left hj0⟩
    have hbt0 (M₁ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) :
        M₁ 0 4 - r0 0 * M₁ 1 4 - r0 1 * M₁ 2 4 = 0 := by
      have h := (hW0_prop M₁ Mf h1 hMfS).1
      rw [(q23_LM_mulVec hQ r0 r3 r4 h1 (Mf *ᵥ Pi.single 3 1)).1] at h
      simpa [hMfc, hMff] using h
    have hgt0 (M₁ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) :
        M₁ 4 4 - r4 0 * M₁ 1 4 - r4 1 * M₁ 2 4 = 0 := by
      have h := (hW0_prop M₁ Mf h1 hMfS).2
      rw [(q23_LM_mulVec hQ r0 r3 r4 h1 (Mf *ᵥ Pi.single 3 1)).2.2] at h
      simpa [hMfc, hMff] using h
    have hc0 (M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h2 : M₂ ∈ S) : M₂ 3 3 = 0 := by
      have h := (hW0_prop Ma M₂ hMaS h2).1
      rw [(q23_LM_mulVec hQ r0 r3 r4 hMaS (M₂ *ᵥ Pi.single 3 1)).1] at h
      simpa [hMa0, hbt0 Ma hMaS] using h
    have hv30Ne : M₃ 3 0 ≠ 0 := fun h0 => hvc ⟨h0, hc0 M₃ h3S⟩
    by_cases hEx : ∃ M₂ ∈ S, ((M₂ * M₃) *ᵥ Pi.single 4 1) 3 ≠ 0
    · obtain ⟨M₂, h2, hα⟩ := hEx
      let W₁ := q23BrLM r0 r3 r4 (Ma * M₂ * M₃)
      let W₂ := q23BrLM r0 r3 r4 (Mf * M₂ * M₃)
      have hEnt (M₁ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) :
          q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) 0 2 = M₁ 0 3 * ((M₂ * M₃) *ᵥ Pi.single 4 1) 3 ∧
          q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) 2 2 = M₁ 4 3 * ((M₂ * M₃) *ᵥ Pi.single 4 1) 3 := by
        have hm := q23_LM_mulVec hQ r0 r3 r4 h1 ((M₂ * M₃) *ᵥ Pi.single 4 1)
        have hEq0 : q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) 0 2 =
            ((L * M₁) *ᵥ ((M₂ * M₃) *ᵥ Pi.single 4 1)) 0 := by
          rw [q23BrLM_entry, q23Perm_inr0, q23Perm_inr2]
          rw [mulVec_mulVec, mulVec_single_one, col_apply]; simp only [Matrix.mul_assoc, L]
        have hEq2 : q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) 2 2 =
            ((L * M₁) *ᵥ ((M₂ * M₃) *ᵥ Pi.single 4 1)) 4 := by
          rw [q23BrLM_entry, q23Perm_inr2]
          rw [mulVec_mulVec, mulVec_single_one, col_apply]; simp only [Matrix.mul_assoc, L]
        rw [hEq0, hEq2, hm.1, hm.2.2, hbt0 M₁ h1, hgt0 M₁ h1]; simp
      have h1e := hEnt Ma hMaS; rw [hMa0, hMaf] at h1e
      have h2e := hEnt Mf hMfS; rw [hMf0, hMff] at h2e
      exact hNotLI W₁ W₂ (hInS0 Ma M₂ hMaS h2) (hInS0 Mf M₂ hMfS h2) (by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have e0 := congrFun (congrFun hc 0) 2; have e2 := congrFun (congrFun hc 2) 2
        dsimp only [W₁, W₂] at e0 e2
        simp only [Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          h1e.1, h1e.2, h2e.1, h2e.2, one_mul, zero_mul, mul_zero, add_zero, zero_add] at e0 e2
        intro k; fin_cases k
        · exact (mul_eq_zero.mp e0).resolve_right hα
        · exact (mul_eq_zero.mp e2).resolve_right hα)
    · push Not at hEx
      exact q23_elim_skew_of_forall_entry_zero hQ r0 r3 r4 hKv12 hNoRk1 h3S hv1 hv2 ha3 hf3
        hv30Ne hB0S hB0v0 hMaS hMa0 hMaf hcMa hW0_prop hbt0 hgt0 hc0 hEx

/-- **`S^3` invertibility for quintic `QuinticDimTwoStd` subspaces (`dim S ≥ 5`)**: produces an
invertible element in `S^3`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_mem_cube_of_quinticDimTwoStd
    {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (hDim5 : 5 ≤ finrank ℂ S) :
    ∃ G ∈ (S ^ 3 : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)), IsUnit G := by
  obtain ⟨Mf, hMfS, hMf0, hMfc, hMff⟩ := hQ.exists_Mf
  obtain ⟨A₁, hA1S, hA1b1, hA1b2⟩ := hQ.b12_surj ![1, 0]
  obtain ⟨A₂, hA2S, hA2b1, hA2b2⟩ := hQ.b12_surj ![0, 1]
  obtain ⟨B₁, hB1S, hB1v0, hB1v1, hB1v2⟩ := hQ.v_surj_fin5 ![0, 1, 0]
  obtain ⟨B₂, hB2S, hB2v0, hB2v1, hB2v2⟩ := hQ.v_surj_fin5 ![0, 0, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hA1b1 hA1b2 hA2b1 hA2b2 hB1v0 hB1v1 hB1v2 hB2v0 hB2v1 hB2v2
  let r0 : Fin 2 → ℂ := ![A₁ 0 4, A₂ 0 4]
  let r3 : Fin 2 → ℂ := ![A₁ 3 4, A₂ 3 4]
  let r4 : Fin 2 → ℂ := ![A₁ 4 4, A₂ 4 4]
  let L := q23LeftOp r0 r3 r4
  have hS3eq : (S ^ 3 : Submodule ℂ _) = S * S * S := by rw [pow_succ, sq]
  let Y₁ : Matrix (Fin 5) (Fin 5) ℂ := A₁ * Mf * B₁ + A₂ * Mf * B₂
  have hY1S3 : Y₁ ∈ (S ^ 3 : Submodule ℂ _) := by
    rw [hS3eq]; exact Submodule.add_mem _ (mul_mem_mul (mul_mem_mul hA1S hMfS) hB1S)
      (mul_mem_mul (mul_mem_mul hA2S hMfS) hB2S)
  have hProdCol (A B : Matrix (Fin 5) (Fin 5) ℂ) (hB : B ∈ S) (r c : Fin 5) (hc : c.val < 3) :
      (A * Mf * B) r c = A r 4 * B 3 c := by
    have hMf3 : Mf *ᵥ Pi.single 3 1 = Pi.single 4 1 := funext fun k => by
      fin_cases k <;> simp [hMf0, hQ.a1_zero Mf hMfS, hQ.a2_zero Mf hMfS, hMfc, hMff]
    have hBc : B *ᵥ Pi.single c 1 = B 3 c • Pi.single 3 1 := funext fun k => by
      fin_cases k <;> simp [
        hQ.zero_TL hB (i := 0) (by decide) hc,
        hQ.zero_TL hB (i := 1) (by decide) hc,
        hQ.zero_TL hB (i := 2) (by decide) hc,
        hQ.zero_BL hB hc]
    calc (A * Mf * B) r c = ((A * Mf * B) *ᵥ Pi.single c 1) r := by simp
      _ = (A *ᵥ (Mf *ᵥ (B *ᵥ Pi.single c 1))) r := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = A r 4 * B 3 c := by
          rw [hBc, Matrix.mulVec_smul, hMf3, Matrix.mulVec_smul]
          simp [mul_comm]
  have hY1_tl : ((L * Y₁).submatrix q23Perm q23Perm).toBlocks₁₁ = 1 := Matrix.ext fun i j => by
    have hL := q23LeftOp_mul_apply r0 r3 r4 Y₁
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.toBlocks₁₁, q23Perm, L, (hL _).1, (hL _).2.1, Y₁,
        hProdCol A₁ B₁ hB1S _ 1 (by decide), hProdCol A₂ B₂ hB2S _ 1 (by decide),
        hProdCol A₁ B₁ hB1S _ 2 (by decide), hProdCol A₂ B₂ hB2S _ 2 (by decide),
        hA1b1, hA1b2, hA2b1, hA2b2, hB1v1, hB1v2, hB2v1, hB2v2]
  have hY1_bl : ((L * Y₁).submatrix q23Perm q23Perm).toBlocks₂₁ = 0 := Matrix.ext fun i j => by
    have hL := q23LeftOp_mul_apply r0 r3 r4 Y₁
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.toBlocks₂₁, q23Perm, L, (hL _).2.2.1, (hL _).2.2.2.1, (hL _).2.2.2.2,
        r0, r3, r4, Y₁, hProdCol A₁ B₁ hB1S _ 1 (by decide), hProdCol A₂ B₂ hB2S _ 1 (by decide),
        hProdCol A₁ B₁ hB1S _ 2 (by decide), hProdCol A₂ B₂ hB2S _ 2 (by decide),
        hA1b1, hA1b2, hA2b1, hA2b2, hB1v1, hB1v2, hB2v1, hB2v2]
  let blLM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 2) ℂ :=
    { toFun := fun Z => ((L * Z).submatrix q23Perm q23Perm).toBlocks₂₁
      map_add' := fun X Y => by ext i j; simp [Matrix.mul_add, Matrix.toBlocks₂₁]
      map_smul' := fun c X => by ext i j; simp [Matrix.toBlocks₂₁] }
  let U : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) := (S ^ 3) ⊓ ker blLM
  let Bsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := U.map (q23BrLM r0 r3 r4)
  suffices hExUnit : ∃ W ∈ Bsub, IsUnit W by
    obtain ⟨W, hWB, hWu⟩ := hExUnit
    obtain ⟨Z₂, ⟨hZ2S3, hZ2bl⟩, rfl⟩ := mem_map.mp hWB
    obtain ⟨t, htU⟩ := exists_isUnit_smul_add_of_block_upper_equiv q23Perm hY1_bl
      (mem_ker.mp hZ2bl) (by rw [hY1_tl]; exact isUnit_one) hWu
    exact ⟨t • Y₁ + Z₂, (S ^ 3).add_mem ((S ^ 3).smul_mem t hY1S3) hZ2S3, htU⟩
  by_contra hAllSing; push Not at hAllSing
  have hDet : ∀ W ∈ Bsub, W.det = 0 := fun W hW => by
    by_contra hne
    exact hAllSing W hW ((Matrix.isUnit_iff_isUnit_det W).mpr (isUnit_iff_ne_zero.mpr hne))
  have hKv12 : ∀ X ∈ (S ^ 2 : Submodule ℂ _), ∀ M₃ ∈ S, M₃ 3 1 = 0 → M₃ 3 2 = 0 →
      q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub := fun X hX M₃ h3 hv1 hv2 =>
    mem_map_of_mem ⟨by rw [pow_succ]; exact mul_mem_mul hX h3, mem_ker.mpr (Matrix.ext fun i j => by
      change (L * (X * M₃)) (q23Perm (Sum.inr i)) (q23Perm (Sum.inl j)) = 0
      rw [← Matrix.mul_assoc, Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
        fin_cases j
        · fin_cases k <;> simp [q23Perm,
            hQ.zero_TL h3 (i := 0) (j := 1) (by decide) (by decide),
            hQ.zero_TL h3 (i := 1) (j := 1) (by decide) (by decide),
            hQ.zero_TL h3 (i := 2) (j := 1) (by decide) (by decide),
            hv1, hQ.zero_BL h3 (j := 1) (by decide)]
        · fin_cases k <;> simp [q23Perm,
            hQ.zero_TL h3 (i := 0) (j := 2) (by decide) (by decide),
            hQ.zero_TL h3 (i := 1) (j := 2) (by decide) (by decide),
            hQ.zero_TL h3 (i := 2) (j := 2) (by decide) (by decide),
            hv2, hQ.zero_BL h3 (j := 2) (by decide)])⟩
  have hU0 : ∀ X ∈ (S ^ 2 : Submodule ℂ _),
      (∀ i : Fin 3, (L * X) (q23Perm (Sum.inr i)) 3 = 0) →
      ∀ M₃ ∈ S, q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub := fun X hX hu0 M₃ h3 =>
    mem_map_of_mem ⟨by rw [pow_succ]; exact mul_mem_mul hX h3, mem_ker.mpr (Matrix.ext fun i j => by
      change (L * (X * M₃)) (q23Perm (Sum.inr i)) (q23Perm (Sum.inl j)) = 0
      rw [← Matrix.mul_assoc, Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
        fin_cases j
        · change (L * X) (q23Perm (Sum.inr i)) k * M₃ k 1 = 0
          fin_cases k <;> simp [
            hQ.zero_TL h3 (i := 0) (j := 1) (by decide) (by decide),
            hQ.zero_TL h3 (i := 1) (j := 1) (by decide) (by decide),
            hQ.zero_TL h3 (i := 2) (j := 1) (by decide) (by decide),
            hu0 i, hQ.zero_BL h3 (j := 1) (by decide)]
        · change (L * X) (q23Perm (Sum.inr i)) k * M₃ k 2 = 0
          fin_cases k <;> simp [
            hQ.zero_TL h3 (i := 0) (j := 2) (by decide) (by decide),
            hQ.zero_TL h3 (i := 1) (j := 2) (by decide) (by decide),
            hQ.zero_TL h3 (i := 2) (j := 2) (by decide) (by decide),
            hu0 i, hQ.zero_BL h3 (j := 2) (by decide)])⟩
  rcases allSingular_classification_fin_three Bsub hDet with
    ⟨x, hxNe, hRk⟩ | ⟨η, hηNe, hLk⟩ | ⟨V₂, W₁, hV2, hW1, hComp⟩ | ⟨P, Q, hP, hQu, hSkew⟩
  · exact q23_elim_right_ker hQ hDim5 r0 r3 r4 hKv12 hU0 hxNe hRk
  · exact q23_elim_left_ker hQ r0 r3 r4 hKv12 hU0 hηNe hLk
  · exact q23_elim_21_comp hQ hDim5 r0 r3 r4 hKv12 hU0 hV2 hW1 hComp
  · exact q23_elim_skew hQ hDim5 r0 r3 r4 hKv12 hP hQu hSkew

/-- **Word expansion for quintic dimension-2 `â` subspaces**: every irreducible `S ≤ M_5(ℂ)` in
`CodimTwoStd` normal form with `dim â(S) = 2` satisfies `HasWordExpansion S`. Source context:
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_codimTwoStd_dim_ahat_two_fin_five
    {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hIrred : ∀ U : Submodule ℂ (Fin 5 → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hStd : CodimTwoStd (m := 3) S) (hDim2 : finrank ℂ (S.map (c2ahatLM 3)) = 2) :
    HasWordExpansion S := by
  by_cases hLe4 : finrank ℂ S ≤ 4
  · exact hasWordExpansion_of_irreducible_finrank_le_four S hIrred hLe4
  · push Not at hLe4
    obtain ⟨P, Pinv, h1, h2, hQ⟩ := exists_conj_quintic_dim_ahat_two_std hStd hDim2
    let c := conjByMat P Pinv h1 h2
    let S' := S.map c.toAlgHom.toLinearMap
    have hIrred' := isIrreducible_map_conjByMat hIrred P Pinv h1 h2
    have hDim5' : 5 ≤ finrank ℂ S' := by
      have hEq : finrank ℂ S = finrank ℂ S' :=
        (Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective S).finrank_eq
      omega
    obtain ⟨G, hG, hGu⟩ := exists_isUnit_mem_cube_of_quinticDimTwoStd hQ hDim5'
    refine hasWordExpansion_of_algEquiv c
      (hasWordExpansion_of_unit_mem_pow (q := 3) (by omega) hG hGu ?_)
    intro p hp hp3 K hKS
    rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl
    · rw [wordExpand_one]
    · rw [wordExpand_two]
      exact finrank_le_mul_add_mul_of_codimTwoStd (m := 3) (by omega) hQ.std hKS
    · exact finrank_le_wordExpand_three_of_quinticDimTwoStd hIrred' hQ hKS

/-- **Word expansion for `(3, 1)`-compressed irreducible subspaces of `M_5(ℂ)`**: combines the
`dim â(S) = 1`, `dim â(S) = 2`, and `dim â(S) ∈ {3, 4}` branches. Source context:
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_compressed_three_one
    (S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ))
    (hIrred : ∀ U : Submodule ℂ (Fin 5 → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    {V W : Submodule ℂ (Fin 5 → ℂ)} (hV : finrank ℂ V = 3) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) :
    HasWordExpansion S := by
  obtain ⟨P, Pinv, h1, h2, hIrred', hStd'⟩ :=
    exists_conj_codimTwoStd_of_compressed (m := 3) (by omega) S hIrred hV hW hComp
  let c := conjByMat P Pinv h1 h2
  let S' := S.map c.toAlgHom.toLinearMap
  have hLe4 : finrank ℂ (S'.map (c2ahatLM 3)) ≤ 4 :=
    (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℂ).le
  have hGe1 : 1 ≤ finrank ℂ (S'.map (c2ahatLM 3)) := by
    obtain ⟨M, hMS, hMf⟩ := hStd'.f_ne_zero
    have hNe : c2ahatLM 3 M ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by
      have h := congrFun h0 ⟨3, by omega⟩; rw [c2ahatLM_apply_last] at h
      have hF : M (idxE 3) (idxW 3) = 1 := hMf; simp [hF] at h)
    calc 1 = finrank ℂ (Submodule.span ℂ {c2ahatLM 3 M}) := (finrank_span_singleton hNe).symm
      _ ≤ finrank ℂ (S'.map (c2ahatLM 3)) := Submodule.finrank_mono
          ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_map_of_mem hMS))
  refine hasWordExpansion_of_algEquiv c ?_
  rcases (by omega : finrank ℂ (S'.map (c2ahatLM 3)) = 1 ∨
      finrank ℂ (S'.map (c2ahatLM 3)) = 2 ∨ 3 ≤ finrank ℂ (S'.map (c2ahatLM 3))) with
    h1d | h2d | h34
  · exact hasWordExpansion_of_codimTwoStd_dim_ahat_one (m := 3) (by omega) hIrred' hStd' h1d
  · exact hasWordExpansion_of_codimTwoStd_dim_ahat_two_fin_five hIrred' hStd' h2d
  · exact hasWordExpansion_of_codimTwoStd_dim_ahat_ge (m := 3) (by omega) hIrred' hStd' h34

/-- **Word expansion for `(4, 2)`-compressed irreducible subspaces of `M_5(ℂ)`**: follows from
`hasWordExpansion_of_compressed_three_one` via transpose duality (`compressed_transpose_rect`).
Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem hasWordExpansion_of_compressed_four_two
    (S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ))
    (hIrred : ∀ U : Submodule ℂ (Fin 5 → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    {V W : Submodule ℂ (Fin 5 → ℂ)} (hV : finrank ℂ V = 4) (hW : finrank ℂ W = 2)
    (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) :
    HasWordExpansion S := by
  let ST := S.map (Matrix.transposeLinearEquiv (Fin 5) (Fin 5) ℂ ℂ).toLinearMap
  have hIrredT : ∀ U : Submodule ℂ (Fin 5 → ℂ),
      (∀ M ∈ ST, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤ := (isIrreducible_iff_transpose S).mp hIrred
  obtain ⟨V', W', hV', hW', hComp'⟩ := compressed_transpose_rect hV hW hComp
  have hExpT : HasWordExpansion ST :=
    hasWordExpansion_of_compressed_three_one ST hIrredT (by omega) (by omega) (by
      rintro _ ⟨M, hM, rfl⟩ y hy; exact hComp' M hM y hy)
  exact (hasWordExpansion_iff_transpose S).mpr hExpT

end Matrix
