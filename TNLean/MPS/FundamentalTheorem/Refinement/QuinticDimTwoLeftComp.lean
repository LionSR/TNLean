/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuinticDimTwoRightKer

/-!
# Quintic dimension-2 `â` left-kernel and `(2, 1)`-compression elimination

Rules out a nonzero common left kernel and a `(2, 1)`-compression for the bottom-right `3 × 3`
block subspace `Bsub` in the `d = 5`, `dim â(S) = 2` cubic invertibility proof. Source context:
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818.

1. `Matrix.q23_elim_left_ker`: eliminates a nonzero common left kernel `η` of `Bsub`.
2. `Matrix.q23_elim_21_comp_e0_mem`: eliminates a `(2, 1)`-compression `(V₂, W₁)` with `e₀ ∈ V₂`.
3. `Matrix.q23_elim_21_comp`: eliminates any `(2, 1)`-compression `(V₂, W₁)` of `Bsub`.

**Scope restriction (quintic dimension-2 `â` left-kernel and compression elimination):** Component
of the `d = 5`, `dim â(S) = 2` cubic invertibility proof; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (mem_map mem_map_of_mem mul_mem_mul)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

namespace Matrix

private lemma mulVec_single_one_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j i : Fin n) :
    (M *ᵥ Pi.single j 1) i = M i j := by simp

private lemma q23Perm_inr0 : q23Perm (Sum.inr 0) = 0 := rfl
private lemma q23Perm_inr1 : q23Perm (Sum.inr 1) = 3 := rfl
private lemma q23Perm_inr2 : q23Perm (Sum.inr 2) = 4 := rfl

/-- Eliminates a nonzero common left kernel `η` of the bottom-right `3 × 3` block subspace `Bsub`
in the `d = 5`, `dim â(S) = 2` cubic invertibility proof. -/
lemma q23_elim_left_ker {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (r0 r3 r4 : Fin 2 → ℂ)
    {Bsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hKv12 : ∀ X ∈ (S ^ 2 : Submodule ℂ _), ∀ M₃ ∈ S, M₃ 3 1 = 0 → M₃ 3 2 = 0 →
      q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    (hU0 : ∀ X ∈ (S ^ 2 : Submodule ℂ _),
      (∀ i : Fin 3, (q23LeftOp r0 r3 r4 * X) (q23Perm (Sum.inr i)) 3 = 0) →
      ∀ M₃ ∈ S, q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    {η : Fin 3 → ℂ} (hηNe : η ≠ 0) (hLk : ∀ W ∈ Bsub, Wᵀ *ᵥ η = 0) : False := by
  let L := q23LeftOp r0 r3 r4
  obtain ⟨Mf, hMfS, hMf0, hMfc, hMff⟩ := hQ.exists_Mf
  obtain ⟨Ma, hMaS, hMa0, hMaf⟩ := hQ.exists_Ma
  obtain ⟨B₀, hB0S, hB0v0, hB0v1, hB0v2⟩ := hQ.v_surj_fin5 ![1, 0, 0]
  obtain ⟨B₁, hB1S, hB1v0, hB1v1, hB1v2⟩ := hQ.v_surj_fin5 ![0, 1, 0]
  obtain ⟨A₁, hA1S, hA1b1, hA1b2⟩ := hQ.b12_surj ![1, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hB0v0 hB0v1 hB0v2 hB1v0 hB1v1 hB1v2 hA1b1 hA1b2
  have hDot (Z : Matrix (Fin 5) (Fin 5) ℂ) (hZ : q23BrLM r0 r3 r4 Z ∈ Bsub) (j : Fin 3) :
      η 0 * (L * Z) 0 (q23Perm (Sum.inr j)) + η 1 * (L * Z) 3 (q23Perm (Sum.inr j)) +
      η 2 * (L * Z) 4 (q23Perm (Sum.inr j)) = 0 := by
    have h := congrFun (hLk _ hZ) j
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, q23BrLM, Matrix.toBlocks₂₂, q23Perm,
      mul_comm] using h
  have hDotVec (M₁ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) (w : Fin 5 → ℂ) :
      η 0 * ((L * M₁) *ᵥ w) 0 + η 1 * ((L * M₁) *ᵥ w) 3 + η 2 * ((L * M₁) *ᵥ w) 4 =
      η 1 * (M₁ 3 0 * w 0 + M₁ 3 1 * w 1 + M₁ 3 2 * w 2) +
      (η 0 * M₁ 0 3 + η 1 * M₁ 3 3 + η 2 * M₁ 4 3) * w 3 +
      (η 0 * (M₁ 0 4 - r0 0 * M₁ 1 4 - r0 1 * M₁ 2 4) +
       η 1 * (M₁ 3 4 - r3 0 * M₁ 1 4 - r3 1 * M₁ 2 4) +
       η 2 * (M₁ 4 4 - r4 0 * M₁ 1 4 - r4 1 * M₁ 2 4)) * w 4 := by
    have h := q23_LM_mulVec hQ r0 r3 r4 h1 w
    rw [h.1, h.2.1, h.2.2]; ring
  have hPair (M₁ M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) (h2 : M₂ ∈ S) :
      η 1 * M₁ 3 0 * M₂ 0 3 + (η 0 * M₁ 0 3 + η 1 * M₁ 3 3 + η 2 * M₁ 4 3) * M₂ 3 3 +
      (η 0 * (M₁ 0 4 - r0 0 * M₁ 1 4 - r0 1 * M₁ 2 4) +
       η 1 * (M₁ 3 4 - r3 0 * M₁ 1 4 - r3 1 * M₁ 2 4) +
       η 2 * (M₁ 4 4 - r4 0 * M₁ 1 4 - r4 1 * M₁ 2 4)) * M₂ 4 3 = 0 := by
    have h0 := hDot _ (hKv12 (M₁ * M₂) (sq S ▸ mul_mem_mul h1 h2) B₀ hB0S hB0v1 hB0v2) 0
    have hCol0 (r : Fin 5) :
        (L * (M₁ * M₂ * B₀)) r 0 = ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) r := by
      have hB0c0 : B₀ *ᵥ Pi.single 0 1 = Pi.single 3 1 := funext fun k => by
        fin_cases k <;> simp [mulVec_single_one_apply,
          hQ.zero_TL hB0S (i := 0) (j := 0) (by decide) (by decide),
          hQ.zero_TL hB0S (i := 1) (j := 0) (by decide) (by decide),
          hQ.zero_TL hB0S (i := 2) (j := 0) (by decide) (by decide),
          hB0v0, hQ.zero_BL hB0S (j := 0) (by decide)]
      calc (L * (M₁ * M₂ * B₀)) r 0 = ((L * (M₁ * M₂ * B₀)) *ᵥ Pi.single 0 1) r :=
            (mulVec_single_one_apply _ 0 r).symm
        _ = ((L * M₁) *ᵥ (M₂ *ᵥ (B₀ *ᵥ Pi.single 0 1))) r := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) r := by rw [hB0c0]
    change η 0 * (L * (M₁ * M₂ * B₀)) 0 0 + η 1 * (L * (M₁ * M₂ * B₀)) 3 0 +
      η 2 * (L * (M₁ * M₂ * B₀)) 4 0 = 0 at h0
    rw [hCol0 0, hCol0 3, hCol0 4, hDotVec M₁ h1] at h0
    simp only [mulVec_single_one_apply, hQ.a1_zero M₂ h2, hQ.a2_zero M₂ h2, mul_zero,
      add_zero] at h0
    linear_combination h0
  have hCol4Zero (M₁ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) :
      η 0 * (M₁ 0 4 - r0 0 * M₁ 1 4 - r0 1 * M₁ 2 4) +
      η 1 * (M₁ 3 4 - r3 0 * M₁ 1 4 - r3 1 * M₁ 2 4) +
      η 2 * (M₁ 4 4 - r4 0 * M₁ 1 4 - r4 1 * M₁ 2 4) = 0 := by
    have h := hPair M₁ Mf h1 hMfS
    rw [hMf0, hMfc, hMff] at h; linear_combination h
  have hPair2 (M₁ M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) (h2 : M₂ ∈ S) :
      η 1 * M₁ 3 0 * M₂ 0 3 + (η 0 * M₁ 0 3 + η 1 * M₁ 3 3 + η 2 * M₁ 4 3) * M₂ 3 3 = 0 := by
    have h := hPair M₁ M₂ h1 h2; rw [hCol4Zero M₁ h1, zero_mul, add_zero] at h; exact h
  by_cases hη1 : η 1 = 0
  · have hη02 : η 0 ≠ 0 ∨ η 2 ≠ 0 := by
      by_contra h; push Not at h
      exact hηNe (funext fun i => by fin_cases i <;> [exact h.1; exact hη1; exact h.2])
    obtain ⟨M₁, hM1S, hM1val⟩ : ∃ M₁ ∈ S, η 0 * M₁ 0 3 + η 2 * M₁ 4 3 = 1 := by
      rcases hη02 with h0 | h2
      · obtain ⟨M, hMS, ha, hf⟩ := hQ.af_surj (η 0)⁻¹ 0
        exact ⟨M, hMS, by simp [ha, hf, mul_inv_cancel₀ h0]⟩
      · obtain ⟨M, hMS, ha, hf⟩ := hQ.af_surj 0 (η 2)⁻¹
        exact ⟨M, hMS, by simp [ha, hf, mul_inv_cancel₀ h2]⟩
    have hc0 (M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h2 : M₂ ∈ S) : M₂ 3 3 = 0 := by
      have h := hPair2 M₁ M₂ hM1S h2
      simpa [hη1, hM1val] using h
    have hvSaf0 (M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h2 : M₂ ∈ S) (h2a : M₂ 0 3 = 0)
        (h2f : M₂ 4 3 = 0) : c2vLM 3 M₂ = 0 := by
      have hM2c3 (k : Fin 5) : M₂ k 3 = 0 := by
        fin_cases k <;> simp [h2a, hQ.a1_zero M₂ h2, hQ.a2_zero M₂ h2, hc0 M₂ h2, h2f]
      have hu0 (i : Fin 3) : (L * (M₁ * M₂)) (q23Perm (Sum.inr i)) 3 = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
          rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ => by rw [hM2c3 l, mul_zero], mul_zero]
      have hRow3 (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) (j : Fin 3) :
          (M₂ * M₃) 3 (q23Perm (Sum.inr j)) = 0 := by
        have h0 := hDot _ (hU0 (M₁ * M₂) (sq S ▸ mul_mem_mul hM1S h2) hu0 M₃ h3) j
        have hCol (r : Fin 5) :
            (L * (M₁ * M₂ * M₃)) r (q23Perm (Sum.inr j)) =
            ((L * M₁) *ᵥ ((M₂ * M₃) *ᵥ Pi.single (q23Perm (Sum.inr j)) 1)) r := by
          rw [← mulVec_single_one_apply (L * (M₁ * M₂ * M₃))]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hCol 0, hCol 3, hCol 4, hDotVec M₁ hM1S, hCol4Zero M₁ hM1S, hη1] at h0
        simpa [hM1val, mulVec_single_one_apply] using h0
      have hCol3 (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) :
          M₂ 3 0 * M₃ 0 3 + M₂ 3 4 * M₃ 4 3 = 0 := by
        have h := hRow3 M₃ h3 1
        simpa [q23Perm, Matrix.mul_apply, Fin.sum_univ_five, hQ.a1_zero M₃ h3,
          hQ.a2_zero M₃ h3, hc0 M₂ h2] using h
      have hv0 : M₂ 3 0 = 0 := by
        have h := hCol3 Ma hMaS; rw [hMa0, hMaf] at h; simpa using h
      have hd0 : M₂ 3 4 = 0 := by
        have h := hCol3 Mf hMfS; rw [hMf0, hMff] at h; simpa using h
      have hCol4 (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) :
          M₂ 3 1 * M₃ 1 4 + M₂ 3 2 * M₃ 2 4 = 0 := by
        have h := hRow3 M₃ h3 2
        simpa [q23Perm, Matrix.mul_apply, Fin.sum_univ_five, hv0, hc0 M₂ h2, hd0] using h
      have hv1 : M₂ 3 1 = 0 := by
        have h := hCol4 A₁ hA1S; rw [hA1b1, hA1b2] at h; simpa using h
      obtain ⟨A₂, hA2S, hA2b1, hA2b2⟩ := hQ.b12_surj ![0, 1]
      have hv2 : M₂ 3 2 = 0 := by
        have h := hCol4 A₂ hA2S; rw [hA2b1, hA2b2] at h; simpa using h
      funext k; fin_cases k <;> [exact hv0; exact hv1; exact hv2]
    let a0LM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => M 0 3, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hBot : ((S ⊓ ker a0LM ⊓ ker (c2fLM 3) :
        Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)).map (c2vLM 3)) = ⊥ := eq_bot_iff.mpr (by
      rintro _ ⟨M, ⟨⟨hMS, hMa⟩, hMf⟩, rfl⟩
      rw [hvSaf0 M hMS (mem_ker.mp hMa) (mem_ker.mp hMf)]; exact Submodule.zero_mem _)
    have h1 : finrank ℂ (S.map (c2vLM 3)) ≤
        finrank ℂ ((S ⊓ ker a0LM : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)).map (c2vLM 3)) + 1 :=
      finrank_map_le_inf_ker_add_one S (c2vLM 3) a0LM
    have h2 : finrank ℂ ((S ⊓ ker a0LM : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)).map (c2vLM 3)) ≤
        finrank ℂ ((S ⊓ ker a0LM ⊓ ker (c2fLM 3) :
          Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)).map (c2vLM 3)) + 1 :=
      finrank_map_le_inf_ker_add_one (S ⊓ ker a0LM) (c2vLM 3) (c2fLM 3)
    have hTop : finrank ℂ (S.map (c2vLM 3)) = 3 := by
      have hEq : S.map (c2vLM 3) = ⊤ := eq_top_iff.mpr fun y _ => by
        obtain ⟨M, hM, rfl⟩ := hQ.std.v_surj y; exact mem_map_of_mem hM
      rw [hEq, finrank_top, Module.finrank_fin_fun ℂ]
    rw [hBot, finrank_bot] at h2; omega
  · -- `η 1 ≠ 0`: `c(Ma) ≠ 0`, `c = c(Ma) a0`, `η̃ᵀ B₁ A₁ B₀` kills `f(B₀)`, `η̃ᵀ B₀ B₀ B₀` kills
    -- `a0(B₀)`, contradicting `v0(B₀) = 1`.
    have hcMa : Ma 3 3 ≠ 0 := fun hc0 => by
      have h := hPair2 B₀ Ma hB0S hMaS
      rw [hB0v0, hMa0, hc0] at h; exact hη1 (by simpa using h)
    have hLin (M₁ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) :
        η 0 * M₁ 0 3 + η 1 * M₁ 3 3 + η 2 * M₁ 4 3 = -(η 1 * (Ma 3 3)⁻¹) * M₁ 3 0 := by
      have h := hPair2 M₁ Ma h1 hMaS; rw [hMa0, mul_one] at h
      have hMul : (η 0 * M₁ 0 3 + η 1 * M₁ 3 3 + η 2 * M₁ 4 3) * Ma 3 3 = -(η 1 * M₁ 3 0) := by
        linear_combination h
      calc η 0 * M₁ 0 3 + η 1 * M₁ 3 3 + η 2 * M₁ 4 3
          = ((η 0 * M₁ 0 3 + η 1 * M₁ 3 3 + η 2 * M₁ 4 3) * Ma 3 3) * (Ma 3 3)⁻¹ := by
            field_simp [hcMa]
        _ = -(η 1 * (Ma 3 3)⁻¹) * M₁ 3 0 := by rw [hMul]; ring
    have hcProp (M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h2 : M₂ ∈ S) : M₂ 3 3 = Ma 3 3 * M₂ 0 3 := by
      have h := hPair2 B₀ M₂ hB0S h2; rw [hB0v0, hLin B₀ hB0S, hB0v0] at h
      have hMul : η 1 * (M₂ 0 3 - (Ma 3 3)⁻¹ * M₂ 3 3) = 0 := by linear_combination h
      have h0 := (mul_eq_zero.mp hMul).resolve_left hη1
      calc M₂ 3 3 = (Ma 3 3) * ((Ma 3 3)⁻¹ * M₂ 3 3) := by field_simp [hcMa]
        _ = Ma 3 3 * M₂ 0 3 := by congr 1; linear_combination -h0
    have hB0f : B₀ 4 3 = 0 := by
      have h0 := hDot _ (hKv12 (B₁ * A₁) (sq S ▸ mul_mem_mul hB1S hA1S) B₀ hB0S hB0v1 hB0v2) 1
      have hCol (r : Fin 5) :
          (L * (B₁ * A₁ * B₀)) r 3 = ((L * B₁) *ᵥ ((A₁ * B₀) *ᵥ Pi.single 3 1)) r := by
        rw [← mulVec_single_one_apply (L * (B₁ * A₁ * B₀))]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      change η 0 * (L * (B₁ * A₁ * B₀)) 0 3 + η 1 * (L * (B₁ * A₁ * B₀)) 3 3 +
        η 2 * (L * (B₁ * A₁ * B₀)) 4 3 = 0 at h0
      rw [hCol 0, hCol 3, hCol 4, hDotVec B₁ hB1S, hCol4Zero B₁ hB1S, hLin B₁ hB1S,
        hB1v0, hB1v1, hB1v2] at h0
      have hAB1 : ((A₁ * B₀) *ᵥ Pi.single 3 1) 1 = B₀ 4 3 := by
        simp [mulVec_single_one_apply, Matrix.mul_apply, Fin.sum_univ_five,
          hQ.zero_TL hA1S (i := 1) (j := 0) (by decide) (by decide),
          hQ.zero_TL hA1S (i := 1) (j := 1) (by decide) (by decide),
          hQ.zero_TL hA1S (i := 1) (j := 2) (by decide) (by decide), hQ.a1_zero A₁ hA1S, hA1b1]
      rw [hAB1] at h0
      exact (mul_eq_zero.mp (by simpa using h0)).resolve_left hη1
    have hB0a : B₀ 0 3 = 0 := by
      have h0 := hDot _ (hKv12 (B₀ * B₀) (sq S ▸ mul_mem_mul hB0S hB0S) B₀ hB0S hB0v1 hB0v2) 1
      have hCol (r : Fin 5) :
          (L * (B₀ * B₀ * B₀)) r 3 = ((L * B₀) *ᵥ ((B₀ * B₀) *ᵥ Pi.single 3 1)) r := by
        rw [← mulVec_single_one_apply (L * (B₀ * B₀ * B₀))]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      change η 0 * (L * (B₀ * B₀ * B₀)) 0 3 + η 1 * (L * (B₀ * B₀ * B₀)) 3 3 +
        η 2 * (L * (B₀ * B₀ * B₀)) 4 3 = 0 at h0
      rw [hCol 0, hCol 3, hCol 4, hDotVec B₀ hB0S, hCol4Zero B₀ hB0S, hLin B₀ hB0S,
        hB0v0, hB0v1, hB0v2] at h0
      have hBB0 : ((B₀ * B₀) *ᵥ Pi.single 3 1) 0 = B₀ 0 3 * B₀ 3 3 := by
        simp [mulVec_single_one_apply, Matrix.mul_apply, Fin.sum_univ_five,
          hQ.zero_TL hB0S (i := 0) (j := 0) (by decide) (by decide),
          hQ.zero_TL hB0S (i := 0) (j := 1) (by decide) (by decide),
          hQ.zero_TL hB0S (i := 0) (j := 2) (by decide) (by decide), hB0f]
      have hBB3 : ((B₀ * B₀) *ᵥ Pi.single 3 1) 3 = B₀ 0 3 + B₀ 3 3 * B₀ 3 3 := by
        simp [mulVec_single_one_apply, Matrix.mul_apply, Fin.sum_univ_five,
          hB0v0, hB0v1, hB0v2, hB0f]
      rw [hBB0, hBB3] at h0
      have hProd : -(η 1 * (Ma 3 3)⁻¹) * B₀ 0 3 = 0 := by
        have hMul : B₀ 3 3 = Ma 3 3 * B₀ 0 3 := hcProp B₀ hB0S
        have hSimp : η 1 * (B₀ 0 3 * B₀ 3 3) +
            -(η 1 * (Ma 3 3)⁻¹) * (B₀ 0 3 + B₀ 3 3 * B₀ 3 3) = 0 := by linear_combination h0
        rw [hMul] at hSimp
        linear_combination hSimp + η 1 * B₀ 0 3 * (Ma 3 3 * B₀ 0 3) * (inv_mul_cancel₀ hcMa)
      exact (mul_eq_zero.mp hProd).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero hη1 (inv_ne_zero hcMa)))
    have hB0c : B₀ 3 3 = 0 := by rw [hcProp B₀ hB0S, hB0a, mul_zero]
    have hEnd := hLin B₀ hB0S
    rw [hB0a, hB0c, hB0f, hB0v0] at hEnd
    exact (neg_ne_zero.mpr (mul_ne_zero hη1 (inv_ne_zero hcMa))) (by simpa using hEnd.symm)

/-- Eliminates a `(2, 1)`-compression `(V₂, W₁)` of `Bsub` when `e₀ ∈ V₂`. -/
lemma q23_elim_21_comp_e0_mem {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (r0 r3 r4 : Fin 2 → ℂ)
    {Bsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hKv12 : ∀ X ∈ (S ^ 2 : Submodule ℂ _), ∀ M₃ ∈ S, M₃ 3 1 = 0 → M₃ 3 2 = 0 →
      q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    (hU0 : ∀ X ∈ (S ^ 2 : Submodule ℂ _),
      (∀ i : Fin 3, (q23LeftOp r0 r3 r4 * X) (q23Perm (Sum.inr i)) 3 = 0) →
      ∀ M₃ ∈ S, q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    {V₂ W₁ : Submodule ℂ (Fin 3 → ℂ)} (hV2 : finrank ℂ V₂ = 2) (hW1 : finrank ℂ W₁ = 1)
    (hComp : ∀ W ∈ Bsub, ∀ x ∈ V₂, W *ᵥ x ∈ W₁)
    (he0 : (Pi.single 0 1 : Fin 3 → ℂ) ∈ V₂) : False := by
  let L := q23LeftOp r0 r3 r4
  obtain ⟨Mf, hMfS, hMf0, hMfc, hMff⟩ := hQ.exists_Mf
  obtain ⟨Ma, hMaS, hMa0, hMaf⟩ := hQ.exists_Ma
  obtain ⟨B₀, hB0S, hB0v0, hB0v1, hB0v2⟩ := hQ.v_surj_fin5 ![1, 0, 0]
  obtain ⟨B₁, hB1S, hB1v0, hB1v1, hB1v2⟩ := hQ.v_surj_fin5 ![0, 1, 0]
  obtain ⟨B₂, hB2S, hB2v0, hB2v1, hB2v2⟩ := hQ.v_surj_fin5 ![0, 0, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hB0v0 hB0v1 hB0v2 hB1v0 hB1v1 hB1v2 hB2v0 hB2v1 hB2v2
  let uVec (M₁ M₂ : Matrix (Fin 5) (Fin 5) ℂ) : Fin 3 → ℂ :=
    q23Pi3 ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1))
  have huInB (M₁ M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) (h2 : M₂ ∈ S) :
      q23BrLM r0 r3 r4 (M₁ * M₂ * B₀) *ᵥ Pi.single 0 1 = uVec M₁ M₂ := by
    rw [q23BrLM_mulVec]
    have hB0c0 : B₀ *ᵥ q23Iota3 (Pi.single 0 1) = Pi.single 3 1 := funext fun k => by
      fin_cases k <;> simp [q23Iota3, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hQ.zero_TL hB0S (i := 0) (j := 0) (by decide) (by decide),
        hQ.zero_TL hB0S (i := 1) (j := 0) (by decide) (by decide),
        hQ.zero_TL hB0S (i := 2) (j := 0) (by decide) (by decide),
        hB0v0, hQ.zero_BL hB0S (j := 0) (by decide)]
    have hEq : (L * (M₁ * M₂ * B₀)) *ᵥ q23Iota3 (Pi.single 0 1) =
        (L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1) := by
      calc (L * (M₁ * M₂ * B₀)) *ᵥ q23Iota3 (Pi.single 0 1)
          = (L * M₁) *ᵥ (M₂ *ᵥ (B₀ *ᵥ q23Iota3 (Pi.single 0 1))) := by
            simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1) := by rw [hB0c0]
    rw [hEq]
  have huMem (M₁ M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) (h2 : M₂ ∈ S) :
      uVec M₁ M₂ ∈ W₁ := by
    rw [← huInB M₁ M₂ h1 h2]
    exact hComp _ (hKv12 (M₁ * M₂) (sq S ▸ mul_mem_mul h1 h2) B₀ hB0S hB0v1 hB0v2) _ he0
  have hcMa : Ma 3 3 = 0 := by
    by_contra hne
    have hMfMa : uVec Mf Ma 0 = 0 ∧ uVec Mf Ma 2 = Ma 3 3 := by
      have h := q23_LM_mulVec hQ r0 r3 r4 hMfS (Ma *ᵥ Pi.single 3 1)
      exact ⟨by dsimp [uVec]; rw [h.1]; simp [mulVec_single_one_apply, hMf0, hMaf],
        by dsimp [uVec]; rw [h.2.2]; simp [mulVec_single_one_apply, hMff, hMaf]⟩
    have hMaMa : uVec Ma Ma 0 = Ma 3 3 ∧ uVec Ma Ma 2 = 0 := by
      have h := q23_LM_mulVec hQ r0 r3 r4 hMaS (Ma *ᵥ Pi.single 3 1)
      exact ⟨by dsimp [uVec]; rw [h.1]; simp [mulVec_single_one_apply, hMa0, hMaf],
        by dsimp [uVec]; rw [h.2.2]; simp [mulVec_single_one_apply, hMaf]⟩
    have hLI : LinearIndependent ℂ ![uVec Mf Ma, uVec Ma Ma] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 : c 1 * Ma 3 3 = 0 := by
        simpa [Fin.sum_univ_two, hMfMa.1, hMaMa.1] using congrFun hc 0
      have h2 : c 0 * Ma 3 3 = 0 := by
        simpa [Fin.sum_univ_two, hMfMa.2, hMaMa.2] using congrFun hc 2
      intro i; fin_cases i
      · exact (mul_eq_zero.mp h2).resolve_right hne
      · exact (mul_eq_zero.mp h0).resolve_right hne
    have hGe2 : 2 ≤ finrank ℂ W₁ := by
      calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
        _ = finrank ℂ (Submodule.span ℂ (Set.range ![uVec Mf Ma, uVec Ma Ma])) :=
            (finrank_span_eq_card hLI).symm
        _ ≤ finrank ℂ W₁ := Submodule.finrank_mono (Submodule.span_le.mpr (by
          rintro _ ⟨i, rfl⟩; fin_cases i
          · exact huMem Mf Ma hMfS hMaS
          · exact huMem Ma Ma hMaS hMaS))
    omega
  have hB0Ma : uVec B₀ Ma = Pi.single 1 1 := funext fun i => by
    have h := q23_LM_mulVec hQ r0 r3 r4 hB0S (Ma *ᵥ Pi.single 3 1)
    fin_cases i
    · dsimp [uVec]; rw [h.1]; simp [mulVec_single_one_apply, hcMa, hMaf]
    · dsimp [uVec]; rw [h.2.1]
      simp [mulVec_single_one_apply, hB0v0, hMa0, hQ.a1_zero Ma hMaS, hQ.a2_zero Ma hMaS,
        hcMa, hMaf]
    · dsimp [uVec]; rw [h.2.2]; simp [mulVec_single_one_apply, hcMa, hMaf]
  have hW1eq : W₁ = Submodule.span ℂ {(Pi.single 1 1 : Fin 3 → ℂ)} := by
    have he1Ne : (Pi.single 1 1 : Fin 3 → ℂ) ≠ 0 :=
      fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 1)
    exact (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (hB0Ma ▸ huMem B₀ Ma hB0S hMaS))
      (by rw [finrank_span_singleton he1Ne, hW1])).symm
  have hW1_02 (w : Fin 3 → ℂ) (hw : w ∈ W₁) : w 0 = 0 ∧ w 2 = 0 := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hW1eq ▸ hw)
    exact ⟨by simp, by simp⟩
  have hbt0 (M₁ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) :
      M₁ 0 4 - r0 0 * M₁ 1 4 - r0 1 * M₁ 2 4 = 0 := by
    have h := (hW1_02 _ (huMem M₁ Mf h1 hMfS)).1
    have hm := (q23_LM_mulVec hQ r0 r3 r4 h1 (Mf *ᵥ Pi.single 3 1)).1
    dsimp [uVec] at h; rw [hm] at h
    simpa [mulVec_single_one_apply, hMfc, hMff] using h
  have hgt0 (M₁ : Matrix (Fin 5) (Fin 5) ℂ) (h1 : M₁ ∈ S) :
      M₁ 4 4 - r4 0 * M₁ 1 4 - r4 1 * M₁ 2 4 = 0 := by
    have h := (hW1_02 _ (huMem M₁ Mf h1 hMfS)).2
    have hm := (q23_LM_mulVec hQ r0 r3 r4 h1 (Mf *ᵥ Pi.single 3 1)).2.2
    dsimp [uVec] at h; rw [hm] at h
    simpa [mulVec_single_one_apply, hMfc, hMff] using h
  have hc0 (M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h2 : M₂ ∈ S) : M₂ 3 3 = 0 := by
    have h := (hW1_02 _ (huMem Ma M₂ hMaS h2)).1
    have hm := (q23_LM_mulVec hQ r0 r3 r4 hMaS (M₂ *ᵥ Pi.single 3 1)).1
    dsimp [uVec] at h; rw [hm] at h
    simpa [mulVec_single_one_apply, hMa0, hbt0 Ma hMaS] using h
  have hV2ker : 1 ≤ finrank ℂ (V₂ ⊓ ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0) :
      Submodule ℂ _) := by
    have h := finrank_le_inf_ker_add_one V₂ (LinearMap.proj 0); omega
  obtain ⟨x, ⟨hxV2, hx0⟩, hxNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := V₂ ⊓ ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0))
    (fun hb => by rw [hb, finrank_bot] at hV2ker; omega)
  have hx0' : x 0 = 0 := mem_ker.mp hx0
  have hKillEntry (M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h2 : M₂ ∈ S) (M₃ : Matrix (Fin 5) (Fin 5) ℂ)
      (h3 : M₃ ∈ S) : ((M₂ * M₃) *ᵥ q23Iota3 x) 3 = 0 := by
    let ψ : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M₁ => M₁ 3 0 * M₂ 0 3 + (M₁ 3 4 - r3 0 * M₁ 1 4 - r3 1 * M₁ 2 4) * M₂ 4 3
        map_add' := fun _ _ => by simp; ring
        map_smul' := fun _ _ => by simp; ring }
    let afLM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ × ℂ :=
      { toFun := fun M => (M 0 3, M 4 3)
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    have hTop : finrank ℂ (S.map afLM) = 2 := by
      have hEq : S.map afLM = ⊤ := eq_top_iff.mpr fun p _ => by
        obtain ⟨M, hM, ha, hf⟩ := hQ.af_surj p.1 p.2
        exact ⟨M, hM, Prod.ext ha hf⟩
      rw [hEq, finrank_top]; simp [Module.finrank_prod]
    have h1 := finrank_map_le_inf_ker_add_one S afLM ψ
    have hPos : 1 ≤ finrank ℂ ((S ⊓ ker ψ).map afLM) := by omega
    obtain ⟨p, hpMem, hpNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (S ⊓ ker ψ).map afLM) (fun hb => by rw [hb, finrank_bot] at hPos; omega)
    obtain ⟨M₁, ⟨hM1S, hM1ψ⟩, hpEq⟩ := mem_map.mp hpMem
    have hu0 (i : Fin 3) : (L * (M₁ * M₂)) (q23Perm (Sum.inr i)) 3 = 0 := by
      have hEq : (L * (M₁ * M₂)) (q23Perm (Sum.inr i)) 3 =
          ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) (q23Perm (Sum.inr i)) := by
        rw [← mulVec_single_one_apply (L * (M₁ * M₂))]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hEq]
      have h := q23_LM_mulVec hQ r0 r3 r4 hM1S (M₂ *ᵥ Pi.single 3 1)
      fin_cases i
      · change ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) 0 = 0
        rw [h.1]; simp [mulVec_single_one_apply, hc0 M₂ h2, hbt0 M₁ hM1S]
      · change ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) 3 = 0
        rw [h.2.1]; simpa [mulVec_single_one_apply, hQ.a1_zero M₂ h2, hQ.a2_zero M₂ h2,
          hc0 M₂ h2, ψ] using mem_ker.mp hM1ψ
      · change ((L * M₁) *ᵥ (M₂ *ᵥ Pi.single 3 1)) 4 = 0
        rw [h.2.2]; simp [mulVec_single_one_apply, hc0 M₂ h2, hgt0 M₁ hM1S]
    have hW := hW1_02 _ (hComp _ (hU0 (M₁ * M₂) (sq S ▸ mul_mem_mul hM1S h2) hu0 M₃ h3) x hxV2)
    rw [q23BrLM_mulVec] at hW
    have hEq : (L * (M₁ * M₂ * M₃)) *ᵥ q23Iota3 x = (L * M₁) *ᵥ ((M₂ * M₃) *ᵥ q23Iota3 x) := by
      simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hEq] at hW
    have hm := q23_LM_mulVec hQ r0 r3 r4 hM1S ((M₂ * M₃) *ᵥ q23Iota3 x)
    have h00 : M₁ 0 3 * ((M₂ * M₃) *ᵥ q23Iota3 x) 3 = 0 := by
      have h := hW.1; simp only [q23Pi3_0] at h
      rw [hm.1, hbt0 M₁ hM1S, zero_mul, add_zero] at h; exact h
    have h04 : M₁ 4 3 * ((M₂ * M₃) *ᵥ q23Iota3 x) 3 = 0 := by
      have h := hW.2; simp only [q23Pi3_2] at h
      rw [hm.2.2, hgt0 M₁ hM1S, zero_mul, add_zero] at h; exact h
    have hAfNe : M₁ 0 3 ≠ 0 ∨ M₁ 4 3 ≠ 0 := by
      by_contra h; push Not at h
      exact hpNe (hpEq.symm.trans (Prod.ext h.1 h.2))
    rcases hAfNe with ha | hf
    · exact (mul_eq_zero.mp h00).resolve_left ha
    · exact (mul_eq_zero.mp h04).resolve_left hf
  by_cases hx2 : x 2 = 0
  · have hx1 : x 1 ≠ 0 := fun h1 => hxNe (funext fun i => by fin_cases i <;> assumption)
    have hRel (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) :
        M₃ 0 3 + B₀ 3 4 * M₃ 4 3 = 0 := by
      have h := hKillEntry B₀ hB0S M₃ h3
      have hEv : ((B₀ * M₃) *ᵥ q23Iota3 x) 3 = (M₃ 0 3 + B₀ 3 4 * M₃ 4 3) * x 1 := by
        rw [← Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hx0', hx2, hB0v0, hB0v1, hB0v2,
          hc0 B₀ hB0S]; ring
      rw [hEv] at h; exact (mul_eq_zero.mp h).resolve_right hx1
    have hMaRel := hRel Ma hMaS; rw [hMa0, hMaf] at hMaRel; simp at hMaRel
  · have hRel1 (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) :
        M₃ 1 4 * x 2 + B₁ 3 4 * (M₃ 4 3 * x 1 + M₃ 4 4 * x 2) = 0 := by
      have h := hKillEntry B₁ hB1S M₃ h3
      have hEv : ((B₁ * M₃) *ᵥ q23Iota3 x) 3 =
          M₃ 1 4 * x 2 + B₁ 3 4 * (M₃ 4 3 * x 1 + M₃ 4 4 * x 2) := by
        rw [← Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hx0', hB1v0, hB1v1, hB1v2,
          hc0 B₁ hB1S, hQ.a1_zero M₃ h3]
      rw [hEv] at h; exact h
    have hRel2 (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) :
        M₃ 2 4 * x 2 + B₂ 3 4 * (M₃ 4 3 * x 1 + M₃ 4 4 * x 2) = 0 := by
      have h := hKillEntry B₂ hB2S M₃ h3
      have hEv : ((B₂ * M₃) *ᵥ q23Iota3 x) 3 =
          M₃ 2 4 * x 2 + B₂ 3 4 * (M₃ 4 3 * x 1 + M₃ 4 4 * x 2) := by
        rw [← Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hx0', hB2v0, hB2v1, hB2v2,
          hc0 B₂ hB2S, hQ.a2_zero M₃ h3]
      rw [hEv] at h; exact h
    by_cases hB12 : B₁ 3 4 = 0 ∧ B₂ 3 4 = 0
    · obtain ⟨A₁, hA1S, hA1b1, _⟩ := hQ.b12_surj ![1, 0]
      have h := hRel1 A₁ hA1S; rw [hA1b1, hB12.1] at h; exact hx2 (by simpa using h)
    · obtain ⟨M', hM'S, hb1', hb2'⟩ := hQ.b12_surj ![1, 0]
      obtain ⟨M'', hM''S, hb1'', hb2''⟩ := hQ.b12_surj ![0, 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb1' hb2' hb1'' hb2''
      have h1' := hRel1 M' hM'S; have h2' := hRel2 M' hM'S
      have h1'' := hRel1 M'' hM''S; have h2'' := hRel2 M'' hM''S
      rw [hb1'] at h1'; rw [hb2'] at h2'; rw [hb1''] at h1''; rw [hb2''] at h2''
      have hd2 : B₂ 3 4 = 0 := (mul_eq_zero.mp (by
        linear_combination B₂ 3 4 * h1' - B₁ 3 4 * h2')).resolve_right hx2
      have hd1 : B₁ 3 4 = 0 := (mul_eq_zero.mp (by
        linear_combination B₁ 3 4 * h2'' - B₂ 3 4 * h1'')).resolve_right hx2
      exact hB12 ⟨hd1, hd2⟩

/-- Eliminates any `(2, 1)`-compression `(V₂, W₁)` of `Bsub` in the `d = 5`, `dim â(S) = 2`
cubic invertibility proof. -/
lemma q23_elim_21_comp {S : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)}
    (hQ : QuinticDimTwoStd S) (hDim5 : 5 ≤ finrank ℂ S) (r0 r3 r4 : Fin 2 → ℂ)
    {Bsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hKv12 : ∀ X ∈ (S ^ 2 : Submodule ℂ _), ∀ M₃ ∈ S, M₃ 3 1 = 0 → M₃ 3 2 = 0 →
      q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    (hU0 : ∀ X ∈ (S ^ 2 : Submodule ℂ _),
      (∀ i : Fin 3, (q23LeftOp r0 r3 r4 * X) (q23Perm (Sum.inr i)) 3 = 0) →
      ∀ M₃ ∈ S, q23BrLM r0 r3 r4 (X * M₃) ∈ Bsub)
    {V₂ W₁ : Submodule ℂ (Fin 3 → ℂ)} (hV2 : finrank ℂ V₂ = 2) (hW1 : finrank ℂ W₁ = 1)
    (hComp : ∀ W ∈ Bsub, ∀ x ∈ V₂, W *ᵥ x ∈ W₁) : False := by
  by_cases he0 : (Pi.single 0 1 : Fin 3 → ℂ) ∈ V₂
  · exact q23_elim_21_comp_e0_mem hQ r0 r3 r4 hKv12 hU0 hV2 hW1 hComp he0
  let L := q23LeftOp r0 r3 r4
  obtain ⟨Mf, hMfS, hMf0, hMfc, hMff⟩ := hQ.exists_Mf
  obtain ⟨Ma, hMaS, hMa0, hMaf⟩ := hQ.exists_Ma
  obtain ⟨B₀, hB0S, hB0v0, hB0v1, hB0v2⟩ := hQ.v_surj_fin5 ![1, 0, 0]
  obtain ⟨B₁, hB1S, hB1v0, hB1v1, hB1v2⟩ := hQ.v_surj_fin5 ![0, 1, 0]
  obtain ⟨B₂, hB2S, hB2v0, hB2v1, hB2v2⟩ := hQ.v_surj_fin5 ![0, 0, 1]
  have hSupTop : Submodule.span ℂ {(Pi.single 0 1 : Fin 3 → ℂ)} ⊔ V₂ = ⊤ := by
    have hDisj : Disjoint (Submodule.span ℂ {(Pi.single 0 1 : Fin 3 → ℂ)}) V₂ := by
      rw [Submodule.disjoint_def]
      intro v hv1 hv2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [hc] using V₂.smul_mem c⁻¹ hv2) he0
    have he0Ne : (Pi.single 0 1 : Fin 3 → ℂ) ≠ 0 :=
      fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0)
    apply Submodule.eq_top_of_finrank_eq
    have hEq := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℂ {(Pi.single 0 1 : Fin 3 → ℂ)}) V₂
    rw [hDisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton he0Ne, hV2] at hEq
    simpa [Module.finrank_fin_fun] using hEq
  have hAllInW1 (W : Matrix (Fin 3) (Fin 3) ℂ) (hWB : W ∈ Bsub) (hW0 : W *ᵥ Pi.single 0 1 = 0)
      (x : Fin 3 → ℂ) : W *ᵥ x ∈ W₁ := by
    have hx : x ∈ Submodule.span ℂ {(Pi.single 0 1 : Fin 3 → ℂ)} ⊔ V₂ :=
      hSupTop.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hW0, smul_zero, zero_add]
    exact hComp W hWB v hv
  obtain ⟨w₀, hw₀W1, hw₀Ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W₁)
    (fun hb => by rw [hb, finrank_bot] at hW1; omega)
  have hW1sp : W₁ = Submodule.span ℂ {w₀} :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hw₀W1)
      (by rw [finrank_span_singleton hw₀Ne, hW1])).symm
  obtain ⟨η0, η2, hη02, hηw0⟩ : ∃ η0 η2 : ℂ, (η0 ≠ 0 ∨ η2 ≠ 0) ∧ η0 * w₀ 0 + η2 * w₀ 2 = 0 := by
    by_cases h0 : w₀ 0 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0]⟩
    · exact ⟨w₀ 2, -w₀ 0, Or.inr (neg_ne_zero.mpr h0), by ring⟩
  have hAnn (W : Matrix (Fin 3) (Fin 3) ℂ) (hWB : W ∈ Bsub) (hW0 : W *ᵥ Pi.single 0 1 = 0)
      (j : Fin 3) : η0 * W 0 j + η2 * W 2 j = 0 := by
    have hMem := hAllInW1 W hWB hW0 (Pi.single j 1)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hW1sp ▸ hMem)
    have h0 : c * w₀ 0 = W 0 j := by simpa [Matrix.mulVec_single_one] using congrFun hc 0
    have h2 : c * w₀ 2 = W 2 j := by simpa [Matrix.mulVec_single_one] using congrFun hc 2
    rw [← h0, ← h2]; linear_combination c * hηw0
  obtain ⟨M₁, hM1S, hM1val⟩ : ∃ M₁ ∈ S, η0 * M₁ 0 3 + η2 * M₁ 4 3 = 1 := by
    rcases hη02 with h0 | h2
    · obtain ⟨M, hMS, ha, hf⟩ := hQ.af_surj η0⁻¹ 0
      exact ⟨M, hMS, by simp [ha, hf, mul_inv_cancel₀ h0]⟩
    · obtain ⟨M, hMS, ha, hf⟩ := hQ.af_surj 0 η2⁻¹
      exact ⟨M, hMS, by simp [ha, hf, mul_inv_cancel₀ h2]⟩
  let lam := η0 * (M₁ 0 4 - r0 0 * M₁ 1 4 - r0 1 * M₁ 2 4) +
    η2 * (M₁ 4 4 - r4 0 * M₁ 1 4 - r4 1 * M₁ 2 4)
  have hZeta (M₂ M₃ : Matrix (Fin 5) (Fin 5) ℂ)
      (hMem : q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) ∈ Bsub)
      (hC0 : q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) *ᵥ Pi.single 0 1 = 0) (j : Fin 3) :
      (M₂ * M₃) 3 (q23Perm (Sum.inr j)) + lam * (M₂ * M₃) 4 (q23Perm (Sum.inr j)) = 0 := by
    have h0 := hAnn _ hMem hC0 j
    have hm := q23_LM_mulVec hQ r0 r3 r4 hM1S ((M₂ * M₃) *ᵥ Pi.single (q23Perm (Sum.inr j)) 1)
    have hE0 : q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) 0 j =
        ((L * M₁) *ᵥ ((M₂ * M₃) *ᵥ Pi.single (q23Perm (Sum.inr j)) 1)) 0 := by
      rw [q23BrLM_entry, q23Perm_inr0, ← mulVec_single_one_apply (L * (M₁ * M₂ * M₃))]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hE2 : q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) 2 j =
        ((L * M₁) *ᵥ ((M₂ * M₃) *ᵥ Pi.single (q23Perm (Sum.inr j)) 1)) 4 := by
      rw [q23BrLM_entry, q23Perm_inr2, ← mulVec_single_one_apply (L * (M₁ * M₂ * M₃))]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hE0, hE2, hm.1, hm.2.2] at h0
    simp only [mulVec_single_one_apply] at h0
    dsimp only [lam]
    linear_combination h0 - ((M₂ * M₃) 3 (q23Perm (Sum.inr j))) * hM1val
  let a0LM : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M 0 3, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Q₀ : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) := S ⊓ ker a0LM ⊓ ker (c2cLM 3) ⊓ ker (c2fLM 3)
  have hQ0ge2 : 2 ≤ finrank ℂ Q₀ := by
    have h1 := finrank_le_inf_ker_add_one S a0LM
    have h2 := finrank_le_inf_ker_add_one (S ⊓ ker a0LM) (c2cLM 3)
    have h3 := finrank_le_inf_ker_add_one (S ⊓ ker a0LM ⊓ ker (c2cLM 3)) (c2fLM 3)
    dsimp only [Q₀]; omega
  have hQ0vd (M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h2 : M₂ ∈ Q₀) :
      c2vLM 3 M₂ = 0 ∧ M₂ 3 4 + lam * M₂ 4 4 = 0 := by
    have h2S : M₂ ∈ S := h2.1.1.1
    have h2a : M₂ 0 3 = 0 := mem_ker.mp h2.1.1.2
    have h2c : M₂ 3 3 = 0 := mem_ker.mp h2.1.2
    have h2f : M₂ 4 3 = 0 := mem_ker.mp h2.2
    have hM2c3 (k : Fin 5) : M₂ k 3 = 0 := by
      fin_cases k <;> simp [h2a, hQ.a1_zero M₂ h2S, hQ.a2_zero M₂ h2S, h2c, h2f]
    have hu0 (i : Fin 3) : (L * (M₁ * M₂)) (q23Perm (Sum.inr i)) 3 = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
        rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ => by rw [hM2c3 l, mul_zero], mul_zero]
    have hC0 (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) :
        q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) *ᵥ Pi.single 0 1 = 0 := funext fun i => by
      rw [mulVec_single_one_apply, q23BrLM_entry, q23Perm_inr0]
      change (L * (M₁ * M₂ * M₃)) (q23Perm (Sum.inr i)) 0 = 0
      rw [← Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_five]
      simp [hQ.zero_TL h3 (i := 0) (j := 0) (by decide) (by decide),
        hQ.zero_TL h3 (i := 1) (j := 0) (by decide) (by decide),
        hQ.zero_TL h3 (i := 2) (j := 0) (by decide) (by decide),
        hu0 i, hQ.zero_BL h3 (j := 0) (by decide)]
    have hCol3 (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) :
        M₂ 3 0 * M₃ 0 3 + (M₂ 3 4 + lam * M₂ 4 4) * M₃ 4 3 = 0 := by
      have h := hZeta M₂ M₃ (hU0 (M₁ * M₂) (sq S ▸ mul_mem_mul hM1S h2S) hu0 M₃ h3) (hC0 M₃ h3) 1
      simp only [q23Perm_inr1, Matrix.mul_apply, Fin.sum_univ_five, hQ.a1_zero M₃ h3,
        hQ.a2_zero M₃ h3, h2c, hQ.zero_BL h2S (j := 0) (by decide),
        hQ.zero_BL h2S (j := 1) (by decide), hQ.zero_BL h2S (j := 2) (by decide), h2f] at h
      linear_combination h
    have hv0 : M₂ 3 0 = 0 := by
      have h := hCol3 Ma hMaS; rw [hMa0, hMaf] at h; simpa using h
    have hdlam : M₂ 3 4 + lam * M₂ 4 4 = 0 := by
      have h := hCol3 Mf hMfS; rw [hMf0, hMff] at h; simpa using h
    have hCol4 (M₃ : Matrix (Fin 5) (Fin 5) ℂ) (h3 : M₃ ∈ S) :
        M₂ 3 1 * M₃ 1 4 + M₂ 3 2 * M₃ 2 4 = 0 := by
      have h := hZeta M₂ M₃ (hU0 (M₁ * M₂) (sq S ▸ mul_mem_mul hM1S h2S) hu0 M₃ h3) (hC0 M₃ h3) 2
      simp only [q23Perm_inr2, Matrix.mul_apply, Fin.sum_univ_five, hv0, h2c,
        hQ.zero_BL h2S (j := 0) (by decide), hQ.zero_BL h2S (j := 1) (by decide),
        hQ.zero_BL h2S (j := 2) (by decide), h2f] at h
      linear_combination h - M₃ 4 4 * hdlam
    obtain ⟨A₁, hA1S, hA1b1, hA1b2⟩ := hQ.b12_surj ![1, 0]
    obtain ⟨A₂, hA2S, hA2b1, hA2b2⟩ := hQ.b12_surj ![0, 1]
    have hv1 : M₂ 3 1 = 0 := by have h := hCol4 A₁ hA1S; rw [hA1b1, hA1b2] at h; simpa using h
    have hv2 : M₂ 3 2 = 0 := by have h := hCol4 A₂ hA2S; rw [hA2b1, hA2b2] at h; simpa using h
    exact ⟨funext fun k => by fin_cases k <;> [exact hv0; exact hv1; exact hv2], hdlam⟩
  have hQ0gGe1 : 1 ≤ finrank ℂ (Q₀ ⊓ ker (c2gLM 3) : Submodule ℂ _) := by
    have h := finrank_le_inf_ker_add_one Q₀ (c2gLM 3); omega
  obtain ⟨M₃, ⟨hM3Q0, hM3g⟩, hM3ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := Q₀ ⊓ ker (c2gLM 3)) (fun hb => by rw [hb, finrank_bot] at hQ0gGe1; omega)
  have hM3S : M₃ ∈ S := hM3Q0.1.1.1
  have hM3a : M₃ 0 3 = 0 := mem_ker.mp hM3Q0.1.1.2
  have hM3c : M₃ 3 3 = 0 := mem_ker.mp hM3Q0.1.2
  have hM3f : M₃ 4 3 = 0 := mem_ker.mp hM3Q0.2
  have hM3g0 : M₃ 4 4 = 0 := mem_ker.mp hM3g
  have hM3vd := hQ0vd M₃ hM3Q0
  have hM3v0 : M₃ 3 0 = 0 := congrFun hM3vd.1 0
  have hM3v1 : M₃ 3 1 = 0 := congrFun hM3vd.1 1
  have hM3v2 : M₃ 3 2 = 0 := congrFun hM3vd.1 2
  have hM3d0 : M₃ 3 4 = 0 := by have h := hM3vd.2; rw [hM3g0, mul_zero, add_zero] at h; exact h
  have hBdot (M₂ : Matrix (Fin 5) (Fin 5) ℂ) (h2 : M₂ ∈ S) :
      M₂ 3 0 * M₃ 0 4 + M₂ 3 1 * M₃ 1 4 + M₂ 3 2 * M₃ 2 4 = 0 := by
    have hC0 : q23BrLM r0 r3 r4 (M₁ * M₂ * M₃) *ᵥ Pi.single 0 1 = 0 := funext fun i => by
      rw [mulVec_single_one_apply, q23BrLM_entry, q23Perm_inr0]
      change (L * (M₁ * M₂ * M₃)) (q23Perm (Sum.inr i)) 0 = 0
      rw [← Matrix.mul_assoc, Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
        fin_cases k <;> simp [hQ.zero_TL hM3S (i := 0) (j := 0) (by decide) (by decide),
          hQ.zero_TL hM3S (i := 1) (j := 0) (by decide) (by decide),
          hQ.zero_TL hM3S (i := 2) (j := 0) (by decide) (by decide),
          hM3v0, hQ.zero_BL hM3S (j := 0) (by decide)]
    have h := hZeta M₂ M₃ (hKv12 (M₁ * M₂) (sq S ▸ mul_mem_mul hM1S h2) M₃ hM3S hM3v1 hM3v2)
      hC0 2
    simpa [q23Perm_inr2, Matrix.mul_apply, Fin.sum_univ_five, hM3d0, hM3g0,
      hQ.zero_BL h2 (j := 0) (by decide), hQ.zero_BL h2 (j := 1) (by decide),
      hQ.zero_BL h2 (j := 2) (by decide)] using h
  have hb0 : M₃ 0 4 = 0 := by
    have h := hBdot B₀ hB0S; rw [hB0v0, hB0v1, hB0v2] at h; simpa using h
  have hb1 : M₃ 1 4 = 0 := by
    have h := hBdot B₁ hB1S; rw [hB1v0, hB1v1, hB1v2] at h; simpa using h
  have hb2 : M₃ 2 4 = 0 := by
    have h := hBdot B₂ hB2S; rw [hB2v0, hB2v1, hB2v2] at h; simpa using h
  exact hM3ne (hQ.zero_of_coords hM3S hM3a hb0 hb1 hb2 hM3v0 hM3v1 hM3v2 hM3c hM3d0 hM3f hM3g0)


end Matrix
