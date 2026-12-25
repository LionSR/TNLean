/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QuinticDimTwoStepThree
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Quintic dimension-2 `â` block algebra and right-kernel elimination

Develops the `(2 + 3)` bottom-right projection `q23BrLM`, the `W_{E2}` square-avoidance criterion
`q23_no_sq_into_E2`, and right-kernel elimination `q23_elim_right_ker` for the `d = 5`,
`dim â(S) = 2` cubic invertibility proof. Source context:
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818.

1. `Matrix.q23Pi3`, `Matrix.q23Iota3`, `Matrix.q23BrLM`, and `Matrix.q23_LM_mulVec`: coordinate
   projections and left-gauged row action in the `(e_1, e_2 | e_0, e_3, e_4)` split.
2. `Matrix.q23_no_sq_into_E2`: shows `dim W_{E2} ≤ 1` and that no nonzero `u ∈ ℂ⁵` satisfies
   `(L M₁ M₂ u)_{0,3,4} = 0` for all `M₁, M₂ ∈ S`.
3. `Matrix.q23_elim_right_ker`: rules out a nonzero common right kernel of the bottom-right `3 × 3`
   block subspace `Bsub`.

**Scope restriction (quintic dimension-2 `â` right-kernel elimination):** Component of the `d = 5`,
`dim â(S) = 2` cubic invertibility proof; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (mem_map mul_mem_mul)
open LinearMap (ker mem_ker)
open scoped Matrix

namespace Matrix

private lemma q23_linear_factor {M : Type*} [AddCommGroup M] [Module ℂ M]
    {S : Submodule ℂ M} (φ ψ : M →ₗ[ℂ] ℂ)
    (hKer : ∀ x ∈ S, φ x = 0 → ψ x = 0) {x₀ : M} (hx₀ : x₀ ∈ S) (hφ0 : φ x₀ ≠ 0) :
    ∃ μ : ℂ, ∀ x ∈ S, ψ x = μ * φ x := by
  refine ⟨ψ x₀ * (φ x₀)⁻¹, fun x hx => ?_⟩
  have hInKer : φ (x - (φ x * (φ x₀)⁻¹) • x₀) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφ0, mul_one, sub_self]
  have hψ := hKer _ (S.sub_mem hx (S.smul_mem _ hx₀)) hInKer
  rw [map_sub, map_smul, smul_eq_mul] at hψ
  linear_combination hψ

/-- Coordinate extraction from `M ∈ ker (c2vLM 3)` on `M_5(ℂ)`. -/
lemma q23_ker_v {M : Matrix (Fin 5) (Fin 5) ℂ} (h : M ∈ ker (c2vLM 3)) :
    M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 := by
  have hv := mem_ker.mp h
  exact ⟨congrFun hv 0, congrFun hv 1, congrFun hv 2⟩

/-- Projection `(w 0, w 3, w 4)` from `ℂ⁵` to `ℂ³`. -/
def q23Pi3 (w : Fin 5 → ℂ) : Fin 3 → ℂ := ![w 0, w 3, w 4]

@[simp] lemma q23Pi3_0 (w : Fin 5 → ℂ) : q23Pi3 w 0 = w 0 := rfl
@[simp] lemma q23Pi3_1 (w : Fin 5 → ℂ) : q23Pi3 w 1 = w 3 := rfl
@[simp] lemma q23Pi3_2 (w : Fin 5 → ℂ) : q23Pi3 w 2 = w 4 := rfl

lemma q23Pi3_add (u v : Fin 5 → ℂ) : q23Pi3 (u + v) = q23Pi3 u + q23Pi3 v := funext fun i => by
  fin_cases i <;> rfl

lemma q23Pi3_smul (c : ℂ) (u : Fin 5 → ℂ) : q23Pi3 (c • u) = c • q23Pi3 u := funext fun i => by
  fin_cases i <;> rfl

lemma q23Pi3_zero : q23Pi3 0 = 0 := funext fun i => by fin_cases i <;> rfl

/-- Inclusion `(x 0, 0, 0, x 1, x 2)` from `ℂ³` to `ℂ⁵`. -/
def q23Iota3 (x : Fin 3 → ℂ) : Fin 5 → ℂ := ![x 0, 0, 0, x 1, x 2]

@[simp] lemma q23Iota3_0 (x : Fin 3 → ℂ) : q23Iota3 x 0 = x 0 := rfl
@[simp] lemma q23Iota3_1 (x : Fin 3 → ℂ) : q23Iota3 x 1 = 0 := rfl
@[simp] lemma q23Iota3_2 (x : Fin 3 → ℂ) : q23Iota3 x 2 = 0 := rfl
@[simp] lemma q23Iota3_3 (x : Fin 3 → ℂ) : q23Iota3 x 3 = x 1 := rfl
@[simp] lemma q23Iota3_4 (x : Fin 3 → ℂ) : q23Iota3 x 4 = x 2 := rfl

/-- Bottom-right `3 × 3` projection `Z ↦ ((L * Z).submatrix q23Perm q23Perm).toBlocks₂₂`. -/
noncomputable def q23BrLM (r0 r3 r4 : Fin 2 → ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun Z := ((q23LeftOp r0 r3 r4 * Z).submatrix q23Perm q23Perm).toBlocks₂₂
  map_add' X Y := by ext i j; simp [Matrix.mul_add, Matrix.toBlocks₂₂]
  map_smul' c X := by ext i j; simp [Matrix.toBlocks₂₂]

lemma q23BrLM_mulVec (r0 r3 r4 : Fin 2 → ℂ) (Z : Matrix (Fin 5) (Fin 5) ℂ)
    (x : Fin 3 → ℂ) :
    q23BrLM r0 r3 r4 Z *ᵥ x = q23Pi3 ((q23LeftOp r0 r3 r4 * Z) *ᵥ q23Iota3 x) := funext fun i => by
  fin_cases i <;>
    simp [q23BrLM, q23Perm, Matrix.toBlocks₂₂, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_five]

lemma q23BrLM_entry (r0 r3 r4 : Fin 2 → ℂ) (Z : Matrix (Fin 5) (Fin 5) ℂ) (i j : Fin 3) :
    q23BrLM r0 r3 r4 Z i j =
      (q23LeftOp r0 r3 r4 * Z) (q23Perm (Sum.inr i)) (q23Perm (Sum.inr j)) := rfl

/-- Entry formulas for `L * M` where `L = q23LeftOp r0 r3 r4` and `M ∈ S` (`QuinticDimTwoStd`). -/
lemma q23_LM_mulVec {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (r0 r3 r4 : Fin 2 → ℂ) {M : Matrix (Fin 5) (Fin 5) ℂ} (hM : M ∈ S)
    (w : Fin 5 → ℂ) :
    let L := q23LeftOp r0 r3 r4
    ((L * M) *ᵥ w) 0 = M 0 3 * w 3 + (M 0 4 - r0 0 * M 1 4 - r0 1 * M 2 4) * w 4 ∧
    ((L * M) *ᵥ w) 3 = M 3 0 * w 0 + M 3 1 * w 1 + M 3 2 * w 2 + M 3 3 * w 3 +
      (M 3 4 - r3 0 * M 1 4 - r3 1 * M 2 4) * w 4 ∧
    ((L * M) *ᵥ w) 4 = M 4 3 * w 3 + (M 4 4 - r4 0 * M 1 4 - r4 1 * M 2 4) * w 4 := by
  intro L
  have h1 := q23LeftOp_mul_apply r0 r3 r4 M
  refine ⟨?_, ?_, ?_⟩
  · simp only [L, Matrix.mulVec, dotProduct, Fin.sum_univ_five, (h1 _).2.2.1,
      hQ.zero_TL hM (i := 0) (j := 0) (by decide) (by decide),
      hQ.zero_TL hM (i := 0) (j := 1) (by decide) (by decide),
      hQ.zero_TL hM (i := 0) (j := 2) (by decide) (by decide),
      hQ.zero_TL hM (i := 1) (j := 0) (by decide) (by decide),
      hQ.zero_TL hM (i := 1) (j := 1) (by decide) (by decide),
      hQ.zero_TL hM (i := 1) (j := 2) (by decide) (by decide),
      hQ.zero_TL hM (i := 2) (j := 0) (by decide) (by decide),
      hQ.zero_TL hM (i := 2) (j := 1) (by decide) (by decide),
      hQ.zero_TL hM (i := 2) (j := 2) (by decide) (by decide),
      hQ.a1_zero M hM, hQ.a2_zero M hM]; ring
  · simp only [L, Matrix.mulVec, dotProduct, Fin.sum_univ_five, (h1 _).2.2.2.1,
      hQ.zero_TL hM (i := 1) (j := 0) (by decide) (by decide),
      hQ.zero_TL hM (i := 1) (j := 1) (by decide) (by decide),
      hQ.zero_TL hM (i := 1) (j := 2) (by decide) (by decide),
      hQ.zero_TL hM (i := 2) (j := 0) (by decide) (by decide),
      hQ.zero_TL hM (i := 2) (j := 1) (by decide) (by decide),
      hQ.zero_TL hM (i := 2) (j := 2) (by decide) (by decide),
      hQ.a1_zero M hM, hQ.a2_zero M hM]; ring
  · simp only [L, Matrix.mulVec, dotProduct, Fin.sum_univ_five, (h1 _).2.2.2.2,
      hQ.zero_BL hM (j := 0) (by decide), hQ.zero_BL hM (j := 1) (by decide),
      hQ.zero_BL hM (j := 2) (by decide),
      hQ.zero_TL hM (i := 1) (j := 0) (by decide) (by decide),
      hQ.zero_TL hM (i := 1) (j := 1) (by decide) (by decide),
      hQ.zero_TL hM (i := 1) (j := 2) (by decide) (by decide),
      hQ.zero_TL hM (i := 2) (j := 0) (by decide) (by decide),
      hQ.zero_TL hM (i := 2) (j := 1) (by decide) (by decide),
      hQ.zero_TL hM (i := 2) (j := 2) (by decide) (by decide),
      hQ.a1_zero M hM, hQ.a2_zero M hM]; ring

/-- For any `r0, r3, r4`, the subspace `W_{E2} = {w ∈ ℂ⁵ : ∀ M ∈ S, q23Pi3 (L M w) = 0}` has
`w 4 = 0 → w = 0` (hence `dim W_{E2} ≤ 1`), and no nonzero `u ∈ ℂ⁵` satisfies
`q23Pi3 (L M₁ M₂ u) = 0` for all `M₁, M₂ ∈ S`. -/
lemma q23_no_sq_into_E2 {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (r0 r3 r4 : Fin 2 → ℂ) :
    let L := q23LeftOp r0 r3 r4
    let WE2 : Submodule ℂ (Fin 5 → ℂ) :=
      { carrier := {w | ∀ M ∈ S, q23Pi3 ((L * M) *ᵥ w) = 0}
        add_mem' := fun ha hb M hM => by
          rw [Matrix.mulVec_add, q23Pi3_add, ha M hM, hb M hM, add_zero]
        zero_mem' := fun M _ => by rw [Matrix.mulVec_zero, q23Pi3_zero]
        smul_mem' := fun c _ hx M hM => by
          rw [Matrix.mulVec_smul, q23Pi3_smul, hx M hM, smul_zero] }
    (∀ w ∈ WE2, w 4 = 0 → w = 0) ∧ finrank ℂ WE2 ≤ 1 ∧
    (∀ u : Fin 5 → ℂ, (∀ M₁ ∈ S, ∀ M₂ ∈ S, q23Pi3 ((L * (M₁ * M₂)) *ᵥ u) = 0) → u = 0) := by
  intro L WE2
  obtain ⟨Mf, hMfS, _, _, hMff⟩ := hQ.exists_Mf
  obtain ⟨Ma, hMaS, hMa0, hMaf⟩ := hQ.exists_Ma
  have hW4 : ∀ w ∈ WE2, w 4 = 0 → w = 0 := fun w hw hw4 => by
    have hw3 : w 3 = 0 := by
      have h : ((L * Mf) *ᵥ w) 4 = 0 := congrFun (hw Mf hMfS) 2
      rw [(q23_LM_mulVec hQ r0 r3 r4 hMfS w).2.2, hMff, hw4] at h; simpa using h
    have hv012 (k : Fin 3) : w (castM k) = 0 := by
      obtain ⟨B, hBS, hb0, hb1, hb2⟩ := hQ.v_surj_fin5 (Pi.single k 1)
      have h : ((L * B) *ᵥ w) 3 = 0 := congrFun (hw B hBS) 1
      rw [(q23_LM_mulVec hQ r0 r3 r4 hBS w).2.1, hw3, hw4] at h
      fin_cases k
      · change w 0 = 0; simpa [hb0, hb1, hb2] using h
      · change w 1 = 0; simpa [hb0, hb1, hb2] using h
      · change w 2 = 0; simpa [hb0, hb1, hb2] using h
    funext i; fin_cases i
    · exact hv012 0
    · exact hv012 1
    · exact hv012 2
    · exact hw3
    · exact hw4
  have hWE2le1 : finrank ℂ WE2 ≤ 1 := by
    let p4 : (Fin 5 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 4
    have hKer : WE2 ⊓ ker p4 = ⊥ := eq_bot_iff.mpr fun w ⟨h1, h2⟩ => hW4 w h1 (mem_ker.mp h2)
    have hrn := Submodule.finrank_map_add_finrank_inf_ker p4 WE2
    rw [hKer, finrank_bot, add_zero] at hrn
    calc finrank ℂ WE2 = finrank ℂ (WE2.map p4) := hrn.symm
      _ ≤ finrank ℂ ℂ := Submodule.finrank_le _
      _ = 1 := Module.finrank_self ℂ
  refine ⟨hW4, hWE2le1, fun u hu => ?_⟩
  have hMuWE2 (M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h2 : M₂ ∈ S) : M₂ *ᵥ u ∈ WE2 := fun M₁ h1 => by
    have hEq : (L * M₁) *ᵥ (M₂ *ᵥ u) = (L * (M₁ * M₂)) *ᵥ u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hEq]; exact hu M₁ h1 M₂ h2
  have hu4 : u 4 = 0 := by
    by_contra hne
    obtain ⟨A₁, hA1S, hA1b1, hA1b2⟩ := hQ.b12_surj ![1, 0]
    obtain ⟨A₂, hA2S, hA2b1, hA2b2⟩ := hQ.b12_surj ![0, 1]
    have hv1 : (A₁ *ᵥ u) 1 = u 4 ∧ (A₁ *ᵥ u) 2 = 0 := ⟨by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hA1S (i := 1) (j := 0) (by decide) (by decide),
        hQ.zero_TL hA1S (i := 1) (j := 1) (by decide) (by decide),
        hQ.zero_TL hA1S (i := 1) (j := 2) (by decide) (by decide), hQ.a1_zero A₁ hA1S, hA1b1], by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hA1S (i := 2) (j := 0) (by decide) (by decide),
        hQ.zero_TL hA1S (i := 2) (j := 1) (by decide) (by decide),
        hQ.zero_TL hA1S (i := 2) (j := 2) (by decide) (by decide), hQ.a2_zero A₁ hA1S, hA1b2]⟩
    have hv2 : (A₂ *ᵥ u) 1 = 0 ∧ (A₂ *ᵥ u) 2 = u 4 := ⟨by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hA2S (i := 1) (j := 0) (by decide) (by decide),
        hQ.zero_TL hA2S (i := 1) (j := 1) (by decide) (by decide),
        hQ.zero_TL hA2S (i := 1) (j := 2) (by decide) (by decide), hQ.a1_zero A₂ hA2S, hA2b1], by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hA2S (i := 2) (j := 0) (by decide) (by decide),
        hQ.zero_TL hA2S (i := 2) (j := 1) (by decide) (by decide),
        hQ.zero_TL hA2S (i := 2) (j := 2) (by decide) (by decide), hQ.a2_zero A₂ hA2S, hA2b2]⟩
    have hLI : LinearIndependent ℂ ![A₁ *ᵥ u, A₂ *ᵥ u] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h1 : c 0 * u 4 = 0 := by simpa [Fin.sum_univ_two, hv1.1, hv2.1] using congrFun hc 1
      have h2 : c 1 * u 4 = 0 := by simpa [Fin.sum_univ_two, hv1.2, hv2.2] using congrFun hc 2
      intro i; fin_cases i
      · exact (mul_eq_zero.mp h1).resolve_right hne
      · exact (mul_eq_zero.mp h2).resolve_right hne
    have hGe2 : 2 ≤ finrank ℂ WE2 := by
      calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
        _ = finrank ℂ (Submodule.span ℂ (Set.range ![A₁ *ᵥ u, A₂ *ᵥ u])) :=
            (finrank_span_eq_card hLI).symm
        _ ≤ finrank ℂ WE2 := Submodule.finrank_mono (Submodule.span_le.mpr (by
          rintro _ ⟨i, rfl⟩; fin_cases i
          · exact hMuWE2 A₁ hA1S
          · exact hMuWE2 A₂ hA2S))
    omega
  have hu3 : u 3 = 0 := by
    have h4 : (Ma *ᵥ u) 4 = 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_BL hMaS (j := 0) (by decide), hQ.zero_BL hMaS (j := 1) (by decide),
        hQ.zero_BL hMaS (j := 2) (by decide), hMaf, hu4]
    have h0 := congrFun (hW4 _ (hMuWE2 Ma hMaS) h4) 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hQ.zero_TL hMaS (i := 0) (j := 0) (by decide) (by decide),
      hQ.zero_TL hMaS (i := 0) (j := 1) (by decide) (by decide),
      hQ.zero_TL hMaS (i := 0) (j := 2) (by decide) (by decide), hMa0, hu4] using h0
  have hu012 (k : Fin 3) : u (castM k) = 0 := by
    obtain ⟨B, hBS, hb0, hb1, hb2⟩ := hQ.v_surj_fin5 (Pi.single k 1)
    have h4 : (B *ᵥ u) 4 = 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_BL hBS (j := 0) (by decide), hQ.zero_BL hBS (j := 1) (by decide),
        hQ.zero_BL hBS (j := 2) (by decide), hu3, hu4]
    have h3 := congrFun (hW4 _ (hMuWE2 B hBS) h4) 3
    fin_cases k
    · change u 0 = 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hb0, hb1, hb2, hu3, hu4] using h3
    · change u 1 = 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hb0, hb1, hb2, hu3, hu4] using h3
    · change u 2 = 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hb0, hb1, hb2, hu3, hu4] using h3
  funext i; fin_cases i
  · exact hu012 0
  · exact hu012 1
  · exact hu012 2
  · exact hu3
  · exact hu4

/-- Case `x 2 = 0`, `x 1 ≠ 0` of `q23_elim_right_ker`: every `M₂ ∈ Kv` has `a0 = c = f = 0`, so
`M₂ ↦ M₂ e_4` embeds `Kv` into `W_{E2}`, contradicting `dim W_{E2} ≤ 1`. -/
private lemma q23_elim_right_ker_of_x2_eq_zero {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (r0 r3 r4 : Fin 2 → ℂ)
    {Bsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hU0 : ∀ X ∈ (S ^ 2 : Submodule ℂ _),
      (∀ i : Fin 3, (q23LeftOp r0 r3 r4 * X) (q23Perm (Sum.inr i)) 3 = 0) →
      ∀ M₃ ∈ S, q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    {x : Fin 3 → ℂ} (hRk : ∀ W ∈ Bsub, W *ᵥ x = 0) (hx2 : x 2 = 0) (hx1 : x 1 ≠ 0)
    (hKillKv12 : ∀ M₃ ∈ S, M₃ 3 1 = 0 → M₃ 3 2 = 0 → M₃ *ᵥ q23Iota3 x = 0)
    (hKvGe2 : 2 ≤ finrank ℂ (S ⊓ ker (c2vLM 3) : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ))) :
    False := by
  let L := q23LeftOp r0 r3 r4
  obtain ⟨-, hWE2le1, -⟩ := q23_no_sq_into_E2 hQ r0 r3 r4
  obtain ⟨Mf, hMfS, -, -, hMff⟩ := hQ.exists_Mf
  have hKvAcf (M : Matrix (Fin 5) (Fin 5) ℂ) (hM : M ∈ S ⊓ ker (c2vLM 3)) :
      M 0 3 = 0 ∧ M 3 3 = 0 ∧ M 4 3 = 0 := by
    obtain ⟨hv0, hv1, hv2⟩ := q23_ker_v hM.2
    have hK := hKillKv12 M hM.1 hv1 hv2
    refine ⟨?_, ?_, ?_⟩
    · have h := congrFun hK 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, q23Iota3_0, q23Iota3_1,
        q23Iota3_2, q23Iota3_3, q23Iota3_4,
        hQ.zero_TL hM.1 (i := 0) (j := 0) (by decide) (by decide), hx2, mul_zero,
        zero_mul, add_zero, zero_add, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right hx1
    · have h := congrFun hK 3
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, q23Iota3_0, q23Iota3_1,
        q23Iota3_2, q23Iota3_3, q23Iota3_4, hv0, hx2, mul_zero, zero_mul, add_zero,
        zero_add, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right hx1
    · have h := congrFun hK 4
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, q23Iota3_0, q23Iota3_1,
        q23Iota3_2, q23Iota3_3, q23Iota3_4, hQ.zero_BL hM.1 (j := 0) (by decide), hx2,
        mul_zero, zero_mul, add_zero, zero_add, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right hx1
  let col4 : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun M => M *ᵥ Pi.single 4 1
      map_add' := fun M N => Matrix.add_mulVec M N _
      map_smul' := fun c M => Matrix.smul_mulVec c M _ }
  have hCol4Inj : (S ⊓ ker (c2vLM 3)) ⊓ ker col4 = ⊥ := eq_bot_iff.mpr fun M ⟨hM, hMc⟩ => by
    obtain ⟨hv0, hv1, hv2⟩ := q23_ker_v hM.2
    have hc4 : M *ᵥ Pi.single 4 1 = 0 := mem_ker.mp hMc
    have hacf := hKvAcf M hM
    exact hQ.zero_of_coords hM.1 hacf.1
      (by simpa [Matrix.mulVec_single_one] using congrFun hc4 0)
      (by simpa [Matrix.mulVec_single_one] using congrFun hc4 1)
      (by simpa [Matrix.mulVec_single_one] using congrFun hc4 2)
      hv0 hv1 hv2 hacf.2.1
      (by simpa [Matrix.mulVec_single_one] using congrFun hc4 3) hacf.2.2
      (by simpa [Matrix.mulVec_single_one] using congrFun hc4 4)
  have hCol4InWE2 : (S ⊓ ker (c2vLM 3)).map col4 ≤
      { carrier := {w | ∀ M ∈ S, q23Pi3 ((L * M) *ᵥ w) = 0}
        add_mem' := fun ha hb M hM => by
          rw [Matrix.mulVec_add, q23Pi3_add, ha M hM, hb M hM, add_zero]
        zero_mem' := fun M _ => by rw [Matrix.mulVec_zero, q23Pi3_zero]
        smul_mem' := fun c _ hx M hM => by
          rw [Matrix.mulVec_smul, q23Pi3_smul, hx M hM, smul_zero] } := by
    rintro _ ⟨M₂, hM2, rfl⟩ M₁ h1
    have hM2c3 (k : Fin 5) : M₂ k 3 = 0 := by
      have hacf := hKvAcf M₂ hM2
      fin_cases k
      · exact hacf.1
      · exact hQ.a1_zero M₂ hM2.1
      · exact hQ.a2_zero M₂ hM2.1
      · exact hacf.2.1
      · exact hacf.2.2
    have hu0 (i : Fin 3) : (L * (M₁ * M₂)) (q23Perm (Sum.inr i)) 3 = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
        rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ => by rw [hM2c3 l, mul_zero], mul_zero]
    have hMem := hU0 (M₁ * M₂) (sq S ▸ mul_mem_mul h1 hM2.1) hu0 Mf hMfS
    have h0 := hRk _ hMem
    rw [q23BrLM_mulVec] at h0
    have hM2Mf : (M₂ * Mf) *ᵥ q23Iota3 x = x 1 • (M₂ *ᵥ Pi.single 4 1) := funext fun r => by
      obtain ⟨hv0, hv1, hv2⟩ := q23_ker_v hM2.2
      have hM2c (j : Fin 5) (hj : j ≠ 4) : M₂ r j = 0 := by
        fin_cases j
        · fin_cases r
          · exact hQ.zero_TL hM2.1 (by decide) (by decide)
          · exact hQ.zero_TL hM2.1 (by decide) (by decide)
          · exact hQ.zero_TL hM2.1 (by decide) (by decide)
          · exact hv0
          · exact hQ.zero_BL hM2.1 (by decide)
        · fin_cases r
          · exact hQ.zero_TL hM2.1 (by decide) (by decide)
          · exact hQ.zero_TL hM2.1 (by decide) (by decide)
          · exact hQ.zero_TL hM2.1 (by decide) (by decide)
          · exact hv1
          · exact hQ.zero_BL hM2.1 (by decide)
        · fin_cases r
          · exact hQ.zero_TL hM2.1 (by decide) (by decide)
          · exact hQ.zero_TL hM2.1 (by decide) (by decide)
          · exact hQ.zero_TL hM2.1 (by decide) (by decide)
          · exact hv2
          · exact hQ.zero_BL hM2.1 (by decide)
        · exact hM2c3 r
        · exact absurd rfl hj
      have hMf4 : (Mf *ᵥ q23Iota3 x) 4 = x 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          hQ.zero_BL hMfS (j := 0) (by decide), hMff, hx2]
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single (4 : Fin 5) (fun j _ hj => by rw [hM2c j hj, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), hMf4]
      simp [mul_comm]
    have hEq : (L * (M₁ * M₂ * Mf)) *ᵥ q23Iota3 x = x 1 • ((L * M₁) *ᵥ col4 M₂) := by
      calc (L * (M₁ * M₂ * Mf)) *ᵥ q23Iota3 x
          = (L * M₁) *ᵥ ((M₂ * Mf) *ᵥ q23Iota3 x) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = x 1 • ((L * M₁) *ᵥ col4 M₂) := by rw [hM2Mf, Matrix.mulVec_smul]; rfl
    rw [hEq, q23Pi3_smul] at h0
    ext i; exact (mul_eq_zero.mp (by simpa using congrFun h0 i)).resolve_left hx1
  have hrn := Submodule.finrank_map_add_finrank_inf_ker col4 (S ⊓ ker (c2vLM 3))
  rw [hCol4Inj, finrank_bot, add_zero] at hrn
  have hLe : finrank ℂ ((S ⊓ ker (c2vLM 3)).map col4) ≤ 1 :=
    (Submodule.finrank_mono hCol4InWE2).trans hWE2le1
  omega

/-- Coordinates of `Kv = S ∩ ker v` forced by a common right kernel `x'` with `x' 2 = 1`. -/
private lemma q23_kv_struct {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) {x' : Fin 3 → ℂ} (hx'2 : x' 2 = 1)
    (hKillKv12' : ∀ M₃ ∈ S, M₃ 3 1 = 0 → M₃ 3 2 = 0 → M₃ *ᵥ q23Iota3 x' = 0)
    (M : Matrix (Fin 5) (Fin 5) ℂ) (hM : M ∈ S ⊓ ker (c2vLM 3)) :
    M 1 4 = 0 ∧ M 2 4 = 0 ∧ M 0 4 = -x' 1 * M 0 3 ∧ M 3 4 = -x' 1 * M 3 3 ∧
      M 4 4 = -x' 1 * M 4 3 := by
  obtain ⟨hv0, hv1, hv2⟩ := q23_ker_v hM.2
  have hK := hKillKv12' M hM.1 hv1 hv2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hQ.zero_TL hM.1 (i := 1) (j := 0) (by decide) (by decide), hQ.a1_zero M hM.1, hx'2]
      using congrFun hK 1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hQ.zero_TL hM.1 (i := 2) (j := 0) (by decide) (by decide), hQ.a2_zero M hM.1, hx'2]
      using congrFun hK 2
  · have h0 := congrFun hK 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, q23Iota3_0, q23Iota3_1,
      q23Iota3_2, q23Iota3_3, q23Iota3_4,
      hQ.zero_TL hM.1 (i := 0) (j := 0) (by decide) (by decide), hx'2, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, Pi.zero_apply] at h0
    linear_combination h0
  · have h3 := congrFun hK 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, q23Iota3_0, q23Iota3_1,
      q23Iota3_2, q23Iota3_3, q23Iota3_4, hv0, hx'2, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, Pi.zero_apply] at h3
    linear_combination h3
  · have h4 := congrFun hK 4
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, q23Iota3_0, q23Iota3_1,
      q23Iota3_2, q23Iota3_3, q23Iota3_4, hQ.zero_BL hM.1 (j := 0) (by decide), hx'2,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, Pi.zero_apply] at h4
    linear_combination h4

/-- Kernel inclusion used in `q23_elim_right_ker`: for `y = At x'` with `y 4 = 0`, the functional
`M ↦ y 0 M₃₀ + y 1 M₃₁ + y 2 M₃₂` vanishes on `S ∩ ker (M ↦ M₃₃ - x' 1 M₄₃)`. -/
private lemma q23_kerLe {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (r0 r3 r4 : Fin 2 → ℂ)
    {Bsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hU0 : ∀ X ∈ (S ^ 2 : Submodule ℂ _),
      (∀ i : Fin 3, (q23LeftOp r0 r3 r4 * X) (q23Perm (Sum.inr i)) 3 = 0) →
      ∀ M₃ ∈ S, q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    {x' : Fin 3 → ℂ} (hRk' : ∀ W ∈ Bsub, W *ᵥ x' = 0)
    (hKvGe2 : 2 ≤ finrank ℂ (S ⊓ ker (c2vLM 3) : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)))
    (hKvStruct : ∀ M ∈ S ⊓ ker (c2vLM 3), M 1 4 = 0 ∧ M 2 4 = 0 ∧ M 0 4 = -x' 1 * M 0 3 ∧
      M 3 4 = -x' 1 * M 3 3 ∧ M 4 4 = -x' 1 * M 4 3)
    {At : Matrix (Fin 5) (Fin 5) ℂ} (hAtS : At ∈ S) {y : Fin 5 → ℂ}
    (hy : y = At *ᵥ q23Iota3 x') (hy4 : y 4 = 0) (M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h2 : M₂ ∈ S)
    (h2φ : M₂ 3 3 - x' 1 * M₂ 4 3 = 0) :
    y 0 * M₂ 3 0 + y 1 * M₂ 3 1 + y 2 * M₂ 3 2 = 0 := by
  let L := q23LeftOp r0 r3 r4
  obtain ⟨w, hw⟩ : ∃ w, w = y 0 * M₂ 3 0 + y 1 * M₂ 3 1 + y 2 * M₂ 3 2 := ⟨_, rfl⟩
  rw [← hw]
  obtain ⟨M₁, hM1, hM1ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := S ⊓ ker (c2vLM 3))
    (fun hb => by rw [hb, finrank_bot] at hKvGe2; omega)
  have hs1 := hKvStruct M₁ hM1
  obtain ⟨hv10, hv11, hv12⟩ := q23_ker_v hM1.2
  have hM1L (w : Fin 5 → ℂ) :
      ((L * M₁) *ᵥ w) 0 = M₁ 0 3 * (w 3 - x' 1 * w 4) ∧
      ((L * M₁) *ᵥ w) 3 = M₁ 3 3 * (w 3 - x' 1 * w 4) ∧
      ((L * M₁) *ᵥ w) 4 = M₁ 4 3 * (w 3 - x' 1 * w 4) := by
    have h := q23_LM_mulVec hQ r0 r3 r4 hM1.1 w
    rw [hv10, hv11, hv12, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2] at h
    exact ⟨by linear_combination h.1, by linear_combination h.2.1, by linear_combination h.2.2⟩
  have hu0 (i : Fin 3) : (L * (M₁ * M₂)) (q23Perm (Sum.inr i)) 3 = 0 := by
    have hEq : (L * (M₁ * M₂)) (q23Perm (Sum.inr i)) 3 =
        ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) (q23Perm (Sum.inr i)) := by
      have h1 : ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) = (L * (M₁ * M₂)) *ᵥ Pi.single 3 1 := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      simpa [Matrix.mulVec_single_one] using (congrFun h1 (q23Perm (Sum.inr i))).symm
    rw [hEq]
    have h := hM1L (M₂ *ᵥ Pi.single 3 1)
    have h34 : (M₂ *ᵥ Pi.single 3 1) 3 - x' 1 * (M₂ *ᵥ Pi.single 3 1) 4 = 0 := by
      simpa using h2φ
    fin_cases i
    · change ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) 0 = 0; rw [h.1, h34, mul_zero]
    · change ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) 3 = 0; rw [h.2.1, h34, mul_zero]
    · change ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) 4 = 0; rw [h.2.2, h34, mul_zero]
  have h0 := hRk' _ (hU0 (M₁ * M₂) (sq S ▸ mul_mem_mul hM1.1 h2) hu0 At hAtS)
  rw [q23BrLM_mulVec] at h0
  have hEq : (L * (M₁ * M₂ * At)) *ᵥ q23Iota3 x' = (L * M₁) *ᵥ (M₂ *ᵥ y) := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [hEq] at h0
  have hM2y : (M₂ *ᵥ y) 3 - x' 1 * (M₂ *ᵥ y) 4 = w := by
    have h3 : (M₂ *ᵥ y) 3 = y 0 * M₂ 3 0 + y 1 * M₂ 3 1 + y 2 * M₂ 3 2 + M₂ 3 3 * y 3 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hy4]; ring
    have h4 : (M₂ *ᵥ y) 4 = M₂ 4 3 * y 3 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_BL h2 (j := 0) (by decide), hQ.zero_BL h2 (j := 1) (by decide),
        hQ.zero_BL h2 (j := 2) (by decide), hy4]
    have h2φ' : M₂ 3 3 - x' 1 * M₂ 4 3 = 0 := h2φ
    rw [h3, h4, hw]
    linear_combination y 3 * h2φ'
  have hTri := hM1L (M₂ *ᵥ y)
  rw [hM2y] at hTri
  have h00 : M₁ 0 3 * w = 0 := by rw [← hTri.1]; exact congrFun h0 0
  have h03 : M₁ 3 3 * w = 0 := by rw [← hTri.2.1]; exact congrFun h0 1
  have h04 : M₁ 4 3 * w = 0 := by rw [← hTri.2.2]; exact congrFun h0 2
  by_contra hωNe
  have ha0 := (mul_eq_zero.mp h00).resolve_right hωNe
  have hc0 := (mul_eq_zero.mp h03).resolve_right hωNe
  have hf0 := (mul_eq_zero.mp h04).resolve_right hωNe
  exact hM1ne (hQ.zero_of_coords hM1.1 ha0 (by rw [hs1.2.2.1, ha0, mul_zero]) hs1.1 hs1.2.1
    hv10 hv11 hv12 hc0 (by rw [hs1.2.2.2.1, hc0, mul_zero]) hf0
    (by rw [hs1.2.2.2.2, hf0, mul_zero]))

/-- Action on `y` (with `y 4 = 0`) of a matrix of `S` whose `(0, 3)` and `(4, 3)` entries vanish
and whose row-`3` pairing with `y` is `1`. -/
private lemma q23_mulVec_y_of_pair_eq_one {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) {M : Matrix (Fin 5) (Fin 5) ℂ} (hMS : M ∈ S) (hMa0 : M 0 3 = 0)
    (hMf0' : M 4 3 = 0) {y : Fin 5 → ℂ} (hy4 : y 4 = 0)
    (hω : y 0 * M 3 0 + y 1 * M 3 1 + y 2 * M 3 2 = 1) :
    M *ᵥ y = (1 + M 3 3 * y 3) • Pi.single 3 1 := funext fun r => by
    fin_cases r
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hMS (i := 0) (j := 0) (by decide) (by decide),
        hQ.zero_TL hMS (i := 0) (j := 1) (by decide) (by decide),
        hQ.zero_TL hMS (i := 0) (j := 2) (by decide) (by decide), hMa0, hy4]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hMS (i := 1) (j := 0) (by decide) (by decide),
        hQ.zero_TL hMS (i := 1) (j := 1) (by decide) (by decide),
        hQ.zero_TL hMS (i := 1) (j := 2) (by decide) (by decide), hQ.a1_zero M hMS, hy4]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hMS (i := 2) (j := 0) (by decide) (by decide),
        hQ.zero_TL hMS (i := 2) (j := 1) (by decide) (by decide),
        hQ.zero_TL hMS (i := 2) (j := 2) (by decide) (by decide), hQ.a2_zero M hMS, hy4]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hy4]
      linear_combination hω
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_BL hMS (j := 0) (by decide), hQ.zero_BL hMS (j := 1) (by decide),
        hQ.zero_BL hMS (j := 2) (by decide), hMf0', hy4]

/-- Action on `y` (with `y 4 = 0`) of a matrix of `S ∩ ker v` with `a = e_0` and `c = f = 0`. -/
private lemma q23_mulVec_y_of_unit_a {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) {Ea : Matrix (Fin 5) (Fin 5) ℂ} (hE : Ea ∈ S) (hEa0 : Ea 0 3 = 1)
    (hEaV0 : Ea 3 0 = 0) (hEaV1 : Ea 3 1 = 0) (hEaV2 : Ea 3 2 = 0) (hEa_c : Ea 3 3 = 0)
    (hEa4 : Ea 4 3 = 0) {y : Fin 5 → ℂ} (hy4 : y 4 = 0) :
    Ea *ᵥ y = y 3 • Pi.single 0 1 := funext fun r => by
    fin_cases r
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hE (i := 0) (j := 0) (by decide) (by decide),
        hQ.zero_TL hE (i := 0) (j := 1) (by decide) (by decide),
        hQ.zero_TL hE (i := 0) (j := 2) (by decide) (by decide), hEa0, hy4]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hE (i := 1) (j := 0) (by decide) (by decide),
        hQ.zero_TL hE (i := 1) (j := 1) (by decide) (by decide),
        hQ.zero_TL hE (i := 1) (j := 2) (by decide) (by decide), hQ.a1_zero Ea hE, hy4]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hE (i := 2) (j := 0) (by decide) (by decide),
        hQ.zero_TL hE (i := 2) (j := 1) (by decide) (by decide),
        hQ.zero_TL hE (i := 2) (j := 2) (by decide) (by decide), hQ.a2_zero Ea hE, hy4]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hEaV0, hEaV1, hEaV2, hEa_c, hy4]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_BL hE (j := 0) (by decide), hQ.zero_BL hE (j := 1) (by decide),
        hQ.zero_BL hE (j := 2) (by decide), hEa4, hy4]

/-- Eliminates a nonzero common right kernel `x` of `Bsub`. -/
lemma q23_elim_right_ker {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (hDim5 : 5 ≤ finrank ℂ S) (r0 r3 r4 : Fin 2 → ℂ)
    {Bsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hKv12 : ∀ X ∈ (S ^ 2 : Submodule ℂ _), ∀ M₃ ∈ S, M₃ 3 1 = 0 → M₃ 3 2 = 0 →
      q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    (hU0 : ∀ X ∈ (S ^ 2 : Submodule ℂ _),
      (∀ i : Fin 3, (q23LeftOp r0 r3 r4 * X) (q23Perm (Sum.inr i)) 3 = 0) →
      ∀ M₃ ∈ S, q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    {x : Fin 3 → ℂ} (hxNe : x ≠ 0) (hRk : ∀ W ∈ Bsub, W *ᵥ x = 0) : False := by
  let L := q23LeftOp r0 r3 r4
  obtain ⟨hW4, hWE2le1, hNoSq⟩ := q23_no_sq_into_E2 hQ r0 r3 r4
  obtain ⟨Mf, hMfS, hMf0, hMfc, hMff⟩ := hQ.exists_Mf
  obtain ⟨B₀, hB0S, hB0v0, hB0v1, hB0v2⟩ := hQ.v_surj_fin5 ![1, 0, 0]
  have hKillKv12 (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) (hv1 : M₃ 3 1 = 0)
      (hv2 : M₃ 3 2 = 0) : M₃ *ᵥ q23Iota3 x = 0 := by
    apply hNoSq; intro M₁ h1 M₂ h2
    have hMem := hKv12 (M₁ * M₂) (sq S ▸ mul_mem_mul h1 h2) M₃ h3 hv1 hv2
    have h0 := hRk _ hMem
    rw [q23BrLM_mulVec] at h0
    have hEq : (L * (M₁ * M₂ * M₃)) *ᵥ q23Iota3 x = (L * (M₁ * M₂)) *ᵥ (M₃ *ᵥ q23Iota3 x) := by
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    exact hEq ▸ h0
  have hKvGe2 : 2 ≤ finrank ℂ (S ⊓ ker (c2vLM 3) : Submodule ℂ _) := by
    have hrn : finrank ℂ (S.map (c2vLM 3)) +
        finrank ℂ (S ⊓ ker (c2vLM 3) : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)) =
        finrank ℂ S := Submodule.finrank_map_add_finrank_inf_ker (c2vLM 3) S
    have hMapLe : finrank ℂ (S.map (c2vLM 3)) ≤ 3 :=
      (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℂ).le
    omega
  by_cases hx2 : x 2 = 0
  · by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 => hxNe (funext fun i => by fin_cases i <;> assumption)
      have h3 := congrFun (hKillKv12 B₀ hB0S hB0v1 hB0v2) 3
      exact hx0 (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hB0v0, hx1, hx2] using h3)
    · exact q23_elim_right_ker_of_x2_eq_zero hQ r0 r3 r4 hU0 hRk hx2 hx1 hKillKv12 hKvGe2
  · -- `x 2 ≠ 0`: rescale to `x' = (x 2)⁻¹ • x` so `x' 2 = 1`, set `x₃ = x' 1`.
    let x' : Fin 3 → ℂ := (x 2)⁻¹ • x
    have hx'2 : x' 2 = 1 := by simp [x', inv_mul_cancel₀ hx2]
    let x₃ : ℂ := x' 1
    have hRk' (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W ∈ Bsub) : W *ᵥ x' = 0 := by
      rw [show x' = (x 2)⁻¹ • x from rfl, Matrix.mulVec_smul, hRk W hW, smul_zero]
    have hKillKv12' (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) (hv1 : M₃ 3 1 = 0)
        (hv2 : M₃ 3 2 = 0) : M₃ *ᵥ q23Iota3 x' = 0 := by
      have hEq : q23Iota3 x' = (x 2)⁻¹ • q23Iota3 x :=
        funext fun i => by fin_cases i <;> simp [q23Iota3, x']
      rw [hEq, Matrix.mulVec_smul, hKillKv12 M₃ h3 hv1 hv2, smul_zero]
    have hKvStruct : ∀ M ∈ S ⊓ ker (c2vLM 3), M 1 4 = 0 ∧ M 2 4 = 0 ∧ M 0 4 = -x₃ * M 0 3 ∧
        M 3 4 = -x₃ * M 3 3 ∧ M 4 4 = -x₃ * M 4 3 := q23_kv_struct hQ hx'2 hKillKv12'
    obtain ⟨A₁, hA1S, hA1b1, hA1b2⟩ := hQ.b12_surj ![1, 0]
    obtain ⟨A₂, hA2S, hA2b1, hA2b2⟩ := hQ.b12_surj ![0, 1]
    let g1 := (A₁ *ᵥ q23Iota3 x') 4
    let g2 := (A₂ *ᵥ q23Iota3 x') 4
    obtain ⟨t1, t2, htNe, ht4⟩ : ∃ t1 t2 : ℂ, (t1 ≠ 0 ∨ t2 ≠ 0) ∧ t1 * g1 + t2 * g2 = 0 := by
      by_cases hg1 : g1 = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hg1]⟩
      · exact ⟨g2, -g1, Or.inr (neg_ne_zero.mpr hg1), by ring⟩
    let At := t1 • A₁ + t2 • A₂
    have hAtS : At ∈ S := S.add_mem (S.smul_mem _ hA1S) (S.smul_mem _ hA2S)
    let y : Fin 5 → ℂ := At *ᵥ q23Iota3 x'
    have hy1 : y 1 = t1 := by
      simp [y, At, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five, hQ.zero_TL hA1S (i := 1) (j := 0) (by decide) (by decide),
        hQ.zero_TL hA2S (i := 1) (j := 0) (by decide) (by decide), hQ.a1_zero A₁ hA1S,
        hQ.a1_zero A₂ hA2S, hA1b1, hA2b1, hx'2]
    have hy2 : y 2 = t2 := by
      simp [y, At, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five, hQ.zero_TL hA1S (i := 2) (j := 0) (by decide) (by decide),
        hQ.zero_TL hA2S (i := 2) (j := 0) (by decide) (by decide), hQ.a2_zero A₁ hA1S,
        hQ.a2_zero A₂ hA2S, hA1b2, hA2b2, hx'2]
    have hy4 : y 4 = 0 := by
      simpa [y, At, g1, g2, Matrix.add_mulVec, Matrix.smul_mulVec] using ht4
    let φ : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => M 3 3 - x₃ * M 4 3
        map_add' := fun _ _ => by simp; ring
        map_smul' := fun _ _ => by simp; ring }
    let ω : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => y 0 * M 3 0 + t1 * M 3 1 + t2 * M 3 2
        map_add' := fun _ _ => by simp; ring
        map_smul' := fun _ _ => by simp; ring }
    have hKerLe : ∀ M₂ ∈ S, φ M₂ = 0 → ω M₂ = 0 := fun M₂ h2 h2φ => by
      have h := q23_kerLe hQ r0 r3 r4 hU0 hRk' hKvGe2 hKvStruct hAtS rfl hy4 M₂ h2 h2φ
      change y 0 * M₂ 3 0 + t1 * M₂ 3 1 + t2 * M₂ 3 2 = 0
      rw [← hy1, ← hy2]; exact h
    obtain ⟨Mω, hMωS, hMω1⟩ : ∃ Mω ∈ S, ω Mω = 1 := by
      rcases htNe with ht1 | ht2
      · obtain ⟨M, hMS, hv0, hv1, hv2⟩ := hQ.v_surj_fin5 ![0, t1⁻¹, 0]
        exact ⟨M, hMS, by simp [ω, hv0, hv1, hv2, mul_inv_cancel₀ ht1]⟩
      · obtain ⟨M, hMS, hv0, hv1, hv2⟩ := hQ.v_surj_fin5 ![0, 0, t2⁻¹]
        exact ⟨M, hMS, by simp [ω, hv0, hv1, hv2, mul_inv_cancel₀ ht2]⟩
    have hφMω : φ Mω ≠ 0 := fun h0 => one_ne_zero (hMω1 ▸ hKerLe Mω hMωS h0)
    obtain ⟨ν, hν⟩ := q23_linear_factor φ ω hKerLe hMωS hφMω
    have hνNe : ν ≠ 0 := fun h0 => one_ne_zero (by rw [← hMω1, hν Mω hMωS, h0, zero_mul])
    have hφEq (M : Matrix (Fin 5) (Fin 5) ℂ) (hM : M ∈ S) : φ M = ν⁻¹ * ω M := by
      rw [hν M hM, ← mul_assoc, inv_mul_cancel₀ hνNe, one_mul]
    have hKvAfTop : (S ⊓ ker (c2vLM 3)).map
        ({ toFun := fun M => (M 0 3, M 4 3)
           map_add' := fun _ _ => by simp
           map_smul' := fun _ _ => by simp } : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ × ℂ) = ⊤ := by
      let afLM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ × ℂ :=
        { toFun := fun M => (M 0 3, M 4 3)
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      have hKer : (S ⊓ ker (c2vLM 3)) ⊓ ker afLM = ⊥ := eq_bot_iff.mpr fun M ⟨hM, hMaf⟩ => by
        obtain ⟨hv0, hv1, hv2⟩ := q23_ker_v hM.2
        have hMaf' : (M 0 3, M 4 3) = ((0 : ℂ), (0 : ℂ)) := mem_ker.mp hMaf
        have ha0 : M 0 3 = 0 := congrArg Prod.fst hMaf'
        have hf0 : M 4 3 = 0 := congrArg Prod.snd hMaf'
        have hω0 : ω M = 0 := by simp [ω, hv0, hv1, hv2]
        have hc0 : M 3 3 = 0 := by
          have h := hφEq M hM.1; rw [hω0, mul_zero] at h; simpa [φ, hf0] using h
        have hs := hKvStruct M hM
        exact hQ.zero_of_coords hM.1 ha0 (by rw [hs.2.2.1, ha0, mul_zero]) hs.1 hs.2.1
          hv0 hv1 hv2 hc0 (by rw [hs.2.2.2.1, hc0, mul_zero])
          hf0 (by rw [hs.2.2.2.2, hf0, mul_zero])
      apply Submodule.eq_top_of_finrank_eq
      have hrn := Submodule.finrank_map_add_finrank_inf_ker afLM (S ⊓ ker (c2vLM 3))
      rw [hKer, finrank_bot, add_zero] at hrn
      have hLe : finrank ℂ ((S ⊓ ker (c2vLM 3)).map afLM) ≤ 2 := by
        calc finrank ℂ ((S ⊓ ker (c2vLM 3)).map afLM) ≤ finrank ℂ (ℂ × ℂ) := Submodule.finrank_le _
          _ = 2 := by simp [Module.finrank_prod]
      have hTop : finrank ℂ (ℂ × ℂ) = 2 := by simp [Module.finrank_prod]
      have hGe2 : 2 ≤ finrank ℂ ((S ⊓ ker (c2vLM 3)).map afLM) := hrn.symm ▸ hKvGe2
      exact (le_antisymm hLe hGe2).trans hTop.symm
    obtain ⟨Ea, hEaKv, hEaAf⟩ := mem_map.mp (hKvAfTop.symm ▸ Submodule.mem_top :
      ((1 : ℂ), (0 : ℂ)) ∈ _)
    obtain ⟨Ef, hEfKv, hEfAf⟩ := mem_map.mp (hKvAfTop.symm ▸ Submodule.mem_top :
      ((0 : ℂ), (1 : ℂ)) ∈ _)
    have hEa0 : Ea 0 3 = 1 := congrArg Prod.fst hEaAf
    have hEa4 : Ea 4 3 = 0 := congrArg Prod.snd hEaAf
    have hEf0 : Ef 0 3 = 0 := congrArg Prod.fst hEfAf
    have hEf4 : Ef 4 3 = 1 := congrArg Prod.snd hEfAf
    obtain ⟨hEaV0, hEaV1, hEaV2⟩ := q23_ker_v hEaKv.2
    obtain ⟨hEfV0, hEfV1, hEfV2⟩ := q23_ker_v hEfKv.2
    have hEa_c : Ea 3 3 = 0 := by
      have h := hφEq Ea hEaKv.1
      simpa [φ, ω, hEaV0, hEaV1, hEaV2, hEa4] using h
    let M := Mω - Mω 0 3 • Ea - Mω 4 3 • Ef
    have hMS : M ∈ S :=
      S.sub_mem (S.sub_mem hMωS (S.smul_mem _ hEaKv.1)) (S.smul_mem _ hEfKv.1)
    have hMa0 : M 0 3 = 0 := by simp [M, hEa0, hEf0]
    have hMf0' : M 4 3 = 0 := by simp [M, hEa4, hEf4]
    have hMωEq : ω M = 1 := by
      have hMω' : y 0 * Mω 3 0 + t1 * Mω 3 1 + t2 * Mω 3 2 = 1 := hMω1
      simp [M, ω, hEaV0, hEaV1, hEaV2, hEfV0, hEfV1, hEfV2, hMω']
    have hMc : M 3 3 = ν⁻¹ := by
      have h := hφEq M hMS; rw [hMωEq, mul_one] at h; simpa [φ, hMf0'] using h
    let X₀ : Matrix (Fin 5) (Fin 5) ℂ := M * M - (M 3 3 * M 3 3) • (B₀ * Ea)
    have hX0S2 : X₀ ∈ (S ^ 2 : Submodule ℂ _) := by
      rw [sq]; exact Submodule.sub_mem _ (mul_mem_mul hMS hMS)
        (Submodule.smul_mem _ _ (mul_mem_mul hB0S hEaKv.1))
    have hMe3 : M *ᵥ Pi.single 3 1 = M 3 3 • Pi.single 3 1 := funext fun r => by
      fin_cases r <;> simp [hMa0, hQ.a1_zero M hMS, hQ.a2_zero M hMS, hMf0']
    have hEae3 : Ea *ᵥ Pi.single 3 1 = Pi.single 0 1 := funext fun r => by
      fin_cases r <;> simp [hEa0, hQ.a1_zero Ea hEaKv.1, hQ.a2_zero Ea hEaKv.1, hEa_c, hEa4]
    have hB0e0 : B₀ *ᵥ Pi.single 0 1 = Pi.single 3 1 := funext fun r => by
      fin_cases r <;> simp [hQ.zero_TL hB0S (i := 0) (j := 0) (by decide) (by decide),
        hQ.zero_TL hB0S (i := 1) (j := 0) (by decide) (by decide),
        hQ.zero_TL hB0S (i := 2) (j := 0) (by decide) (by decide),
        hB0v0, hQ.zero_BL hB0S (j := 0) (by decide)]
    have hLe3 : L *ᵥ Pi.single 3 1 = Pi.single 3 1 := funext fun r => by
      have h := q23LeftOp_mul_apply r0 r3 r4 1 3
      fin_cases r
      · simpa [L] using h.2.2.1
      · simpa [L] using h.1
      · simpa [L] using h.2.1
      · simpa [L] using h.2.2.2.1
      · simpa [L] using h.2.2.2.2
    have hu0 (i : Fin 3) : (L * X₀) (q23Perm (Sum.inr i)) 3 = 0 := by
      have hVec : (L * X₀) *ᵥ Pi.single 3 1 = 0 := by
        dsimp only [X₀]
        rw [Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mul_smul, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMe3, Matrix.mulVec_smul, hMe3,
          Matrix.mulVec_smul, Matrix.mulVec_smul, hLe3, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hEae3, hB0e0, hLe3, smul_smul, sub_self]
      simpa using congrFun hVec (q23Perm (Sum.inr i))
    have h0 := congrFun (hRk' _ (hU0 X₀ hX0S2 hu0 At hAtS)) 1
    rw [q23BrLM_mulVec] at h0
    have hMy : M *ᵥ y = (1 + M 3 3 * y 3) • Pi.single 3 1 :=
      q23_mulVec_y_of_pair_eq_one hQ hMS hMa0 hMf0' hy4 (by rw [hy1, hy2]; exact hMωEq)
    have hEay : Ea *ᵥ y = y 3 • Pi.single 0 1 :=
      q23_mulVec_y_of_unit_a hQ hEaKv.1 hEa0 hEaV0 hEaV1 hEaV2 hEa_c hEa4 hy4
    have hX0y : (L * (X₀ * At)) *ᵥ q23Iota3 x' = M 3 3 • Pi.single 3 1 := by
      have hStep : (L * (X₀ * At)) *ᵥ q23Iota3 x' = L *ᵥ (X₀ *ᵥ y) := by
        simp only [y, Matrix.mulVec_mulVec]
      rw [hStep]
      dsimp only [X₀]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec, hMy, Matrix.mulVec_smul, hMe3, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hLe3, ← Matrix.mulVec_mulVec, hEay, Matrix.mulVec_smul, hB0e0,
        Matrix.mulVec_smul, hLe3, smul_smul, smul_smul, ← sub_smul]
      refine congrArg (fun c : ℂ => c • (Pi.single 3 1 : Fin 5 → ℂ)) ?_
      ring
    rw [hX0y] at h0
    have hM33zero : M 3 3 = 0 := by simpa using h0
    exact inv_ne_zero hνNe (hMc.symm.trans hM33zero)

end Matrix
