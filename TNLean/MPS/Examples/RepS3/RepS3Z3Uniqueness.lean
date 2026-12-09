/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.RepS3.RepS3Z3Step1

/-!
# Unique `GL`-orbit for the `ℤ₃` phase of `Rep(S₃)`

Completes single-orbit `GL`-gauge uniqueness for the 3-block subgroup phase `H = ℤ₃` (`repS3Z3`) of
`Rep(S₃)` via diagonal square-root normalization and off-diagonal cube-root gauge elimination:

* `MPSTensor.MPOSymmetry.exists_repS3Z3_diagNormalized_gaugeEquiv`: normalizes all diagonal
  `(1,1; x,x | z,0)` and `(1,1; x,x | z,2)` entries to `1` and `-repS3CyclicSign x z`.
* `MPSTensor.MPOSymmetry.exists_multiBlockLSymbolGaugeEquiv_repS3Z3_of_diagNormalized`: eliminates
  the remaining 1-parameter off-diagonal `(1,1)` cyclic parameter `λ` via a cube root `μ³ = λ`.
* `MPSTensor.MPOSymmetry.exists_multiBlockLSymbolGaugeEquiv_repS3Z3`: every coupled-pentagon
  `L`-symbol on `repS3Z3` is `GL`-gauge equivalent to `repS3Z3LSymbol`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (`sec:examples`, `Rep(S₃)`,
lines 1959–1972).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

section RepS3Z3Uniqueness

private theorem fin3_eq : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

private theorem z3_hMe : ∀ x y : Fin 3, repS3Z3 0 x y = if x = y then 1 else 0 := fun x y ↦ by
  rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;> decide

private theorem z3_d0 : ∀ x : Fin 3, 0 < repS3Z3 0 x x := by decide

private theorem z3_d2 : ∀ x : Fin 3, 0 < repS3Z3 2 x x := by decide

private theorem z3_sym {x y : Fin 3} (h : 0 < repS3Z3 1 x y) : 0 < repS3Z3 1 y x := by
  rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;>
    first | exact absurd h (by decide) | decide

private theorem z3_regauge (g : Fin 3 → Fin 3 → Fin 3 → ℂ) (hg : ∀ a x y, g a x y ≠ 0)
    (L : MultiBlockLSymbols repS3Fusion repS3Z3) (a b x y z c : Fin 3)
    (hi : 0 < repS3Z3 a z y) (hj : 0 < repS3Z3 b x z)
    (hk : 0 < repS3Z3 c x y) (hμ : 0 < repS3Fusion a b c) :
    repS3Z3Entry (regaugeMultiBlockLSymbols (scalarMultiBlockGauge repS3Z3_le_one g hg) L)
      a b x y z c hi hj hk hμ =
    g a z y * g b x z * (g c x y)⁻¹ * repS3Z3Entry L a b x y z c hi hj hk hμ :=
  regaugeMultiBlockLSymbols_scalarMultiBlockGauge (Nf := fun u v w ↦ repS3Fusion u v w)
    repS3Z3_le_one g hg L a b x y _ _

private theorem z3_pent {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hP : MultiBlockCoupledPentagon repS3FSymbols L) (a b c e f x y z w : Fin 3)
    (hi : 0 < repS3Z3 a z y := by decide) (hj : 0 < repS3Z3 b w z := by decide)
    (hk : 0 < repS3Z3 c x w := by decide) (hl' : 0 < repS3Z3 e x y := by decide)
    (hμ : 0 < repS3Fusion b c f := by decide) (hν : 0 < repS3Fusion a f e := by decide) :
    (∑ v : Fin 3, if hv : 0 < repS3Z3 v w y ∧ 0 < repS3Fusion a b v ∧ 0 < repS3Fusion v c e then
        repS3Z3Entry L a b w y z v hi hj hv.1 hv.2.1 *
          repS3Z3Entry L v c x y w e hv.1 hk hl' hv.2.2 *
          ((repS3FInt a b c e v f : ℂ) / 2) else 0) =
      if hf : 0 < repS3Z3 f x z then
        repS3Z3Entry L b c x z w f hj hk hf hμ * repS3Z3Entry L a f x y z e hi hf hl' hν
      else 0 :=
  repS3MultiBlockCoupledPentagon_of_le_one repS3Z3_le_one hP a b c e f x y z w hi hj hk hl' hμ hν

private theorem z3_L11_diag_ne_zero {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hInv : IsInvertibleMultiBlockLSymbol L) {x z : Fin 3} (hxz : 0 < repS3Z3 1 x z)
    (hzx : 0 < repS3Z3 1 z x)
    (h2 : repS3Z3Entry L 1 1 x x z 2 hzx hxz (z3_d2 x) (by decide) =
      -(repS3CyclicSign x z : ℂ) * repS3Z3Entry L 1 1 x x z 0 hzx hxz (z3_d0 x) (by decide)) :
    repS3Z3Entry L 1 1 x x z 0 hzx hxz (z3_d0 x) (by decide) ≠ 0 := by
  intro hp0
  obtain ⟨K, hLK, _⟩ := hInv 1 1 x x
  let p : SequentialActionMultiplicity repS3Z3 1 1 x x := ⟨z, ⟨0, hzx⟩, ⟨0, hxz⟩⟩
  have h1 := congrFun (congrFun hLK p) p
  have hzero : (L 1 1 x x * K) p p = 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
    have hk_pos : 0 < repS3Z3 c x x := Nat.pos_of_ne_zero (Fin.pos k).ne'
    have hμ_pos : 0 < repS3Fusion 1 1 c := Nat.pos_of_ne_zero (Fin.pos μ).ne'
    have hk : k = ⟨0, hk_pos⟩ :=
      Fin.ext (by change k.val = 0; have := repS3Z3_le_one c x x; have := k.isLt; omega)
    have hμ : μ = ⟨0, hμ_pos⟩ :=
      Fin.ext (by change μ.val = 0; have := repS3Fusion_le_one 1 1 c; have := μ.isLt; omega)
    rw [hk, hμ]; rcases fin3_eq c with rfl | rfl | rfl
    · change repS3Z3Entry L 1 1 x x z 0 hzx hxz _ _ * K _ p = 0; rw [hp0, zero_mul]
    · exact absurd hk_pos (by rcases fin3_eq x with rfl | rfl | rfl <;> decide)
    · change repS3Z3Entry L 1 1 x x z 2 hzx hxz _ _ * K _ p = 0; rw [h2, hp0, mul_zero, zero_mul]
  rw [hzero, Matrix.one_apply_eq] at h1; exact zero_ne_one h1

/-- Second gauge-elimination stage on `repS3Z3`: normalizing all diagonal `(1,1; x,x | z,0)` and
`(1,1; x,x | z,2)` entries while preserving unit normalization and the `(1,2)`, `(2,1)`, `(2,2)`
sectors. Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1959–1972). -/
theorem exists_repS3Z3_diagNormalized_gaugeEquiv {L₁ : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hL₁ : L₁ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hU1L : ∀ b x y p q, L₁ 0 b x y p q = 1) (hU1R : ∀ a x y p q, L₁ a 0 x y p q = 1)
    (h1_12 : ∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
      repS3Z3Entry L₁ 1 2 x y x 1 hxy (z3_d2 x) hxy (by decide) = (repS3CyclicSign x y : ℂ))
    (h1_21 : ∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
      repS3Z3Entry L₁ 2 1 x y y 1 (z3_d2 y) hxy hxy (by decide) = (repS3CyclicSign x y : ℂ))
    (h1_22 : ∀ x : Fin 3,
      repS3Z3Entry L₁ 2 2 x x x 0 (z3_d2 x) (z3_d2 x) (z3_d0 x) (by decide) = 1) :
    ∃ L₂ : MultiBlockLSymbols repS3Fusion repS3Z3,
      L₂ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols ∧ MultiBlockLSymbolGaugeEquiv L₂ L₁ ∧
      (∀ b x y p q, L₂ 0 b x y p q = 1) ∧ (∀ a x y p q, L₂ a 0 x y p q = 1) ∧
      (∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
        repS3Z3Entry L₂ 1 2 x y x 1 hxy (z3_d2 x) hxy (by decide) = (repS3CyclicSign x y : ℂ)) ∧
      (∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
        repS3Z3Entry L₂ 2 1 x y y 1 (z3_d2 y) hxy hxy (by decide) = (repS3CyclicSign x y : ℂ)) ∧
      (∀ x : Fin 3,
        repS3Z3Entry L₂ 2 2 x x x 0 (z3_d2 x) (z3_d2 x) (z3_d0 x) (by decide) = 1) ∧
      (∀ x z : Fin 3, (hxz : 0 < repS3Z3 1 x z) → (hzx : 0 < repS3Z3 1 z x) →
        repS3Z3Entry L₂ 1 1 x x z 0 hzx hxz (z3_d0 x) (by decide) = 1) ∧
      (∀ x z : Fin 3, (hxz : 0 < repS3Z3 1 x z) → (hzx : 0 < repS3Z3 1 z x) →
        repS3Z3Entry L₂ 1 1 x x z 2 hzx hxz (z3_d2 x) (by decide) =
          -(repS3CyclicSign x z : ℂ)) := by
  have hMe := z3_hMe
  have hU1L' : ∀ b x y z c hi hj hk hμ, repS3Z3Entry L₁ 0 b x y z c hi hj hk hμ = 1 :=
    fun b x y _ _ _ _ _ _ ↦ hU1L b x y _ _
  have hU1R' : ∀ a x y z c hi hj hk hμ, repS3Z3Entry L₁ a 0 x y z c hi hj hk hμ = 1 :=
    fun a x y _ _ _ _ _ _ ↦ hU1R a x y _ _
  have h1_diag2 : ∀ x z : Fin 3, (hxz : 0 < repS3Z3 1 x z) → (hzx : 0 < repS3Z3 1 z x) →
      repS3Z3Entry L₁ 1 1 x x z 2 hzx hxz (z3_d2 x) (by decide) =
        -(repS3CyclicSign x z : ℂ) * repS3Z3Entry L₁ 1 1 x x z 0 hzx hxz (z3_d0 x) (by decide) := by
    intro x z hxz hzx
    have h := z3_pent hL₁.2 1 1 2 0 1 x x z x hzx hxz (z3_d2 x) (z3_d0 x) (by decide) (by decide)
    rw [Fin.sum_univ_three] at h
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq z with rfl | rfl | rfl
    all_goals first
      | exact absurd hxz (by decide)
      | (apply neg_injective
         simpa [repS3FInt, repS3Z3, repS3Fusion, h1_22, h1_12, repS3CyclicSign] using h)
  have h1_sym : ∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) → (hyx : 0 < repS3Z3 1 y x) →
      repS3Z3Entry L₁ 1 1 y y x 0 hxy hyx (z3_d0 y) (by decide) =
        repS3Z3Entry L₁ 1 1 x x y 0 hyx hxy (z3_d0 x) (by decide) := by
    intro x y hxy hyx
    have h := z3_pent hL₁.2 1 1 1 1 0 x y x y hxy hyx hxy hxy (by decide) (by decide)
    rw [Fin.sum_univ_three] at h
    have hd2 := h1_diag2 y x hyx hxy
    have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl
    all_goals first
      | exact absurd hxy (by decide)
      | simpa [repS3FInt, repS3Z3, repS3Fusion, hU1L', hU1R', h1_21, hd2, repS3CyclicSign,
          ← mul_add, hhalf] using h
  have hp01_ne : repS3Z3Entry L₁ 1 1 0 0 1 0 ≠ 0 :=
    z3_L11_diag_ne_zero hL₁.1 (by decide) (by decide) (h1_diag2 0 1 (by decide) (by decide))
  have hp02_ne : repS3Z3Entry L₁ 1 1 0 0 2 0 ≠ 0 :=
    z3_L11_diag_ne_zero hL₁.1 (by decide) (by decide) (h1_diag2 0 2 (by decide) (by decide))
  have hp12_ne : repS3Z3Entry L₁ 1 1 1 1 2 0 ≠ 0 :=
    z3_L11_diag_ne_zero hL₁.1 (by decide) (by decide) (h1_diag2 1 2 (by decide) (by decide))
  let s01 : ℂ := Complex.exp (Complex.log (repS3Z3Entry L₁ 1 1 0 0 1 0) / 2)
  let s02 : ℂ := Complex.exp (Complex.log (repS3Z3Entry L₁ 1 1 0 0 2 0) / 2)
  let s12 : ℂ := Complex.exp (Complex.log (repS3Z3Entry L₁ 1 1 1 1 2 0) / 2)
  have hsq_exp : ∀ w : ℂ, w ≠ 0 →
      (Complex.exp (Complex.log w / 2))⁻¹ * (Complex.exp (Complex.log w / 2))⁻¹ * w = 1 :=
    fun w hw ↦ by
      have hsq : Complex.exp (Complex.log w / 2) * Complex.exp (Complex.log w / 2) = w := by
        rw [← Complex.exp_add, add_halves, Complex.exp_log hw]
      rw [← mul_inv, hsq, inv_mul_cancel₀ hw]
  let g₂ : Fin 3 → Fin 3 → Fin 3 → ℂ := fun a x y ↦
    if a = 1 then
      if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then s01⁻¹
      else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then s02⁻¹
      else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then s12⁻¹
      else 1
    else 1
  have hg₂ : ∀ a x y, g₂ a x y ≠ 0 := fun a x y ↦ by
    dsimp [g₂]; split_ifs
    · exact inv_ne_zero (Complex.exp_ne_zero _)
    · exact inv_ne_zero (Complex.exp_ne_zero _)
    · exact inv_ne_zero (Complex.exp_ne_zero _)
    · exact one_ne_zero
    · exact one_ne_zero
  let G₂ := scalarMultiBlockGauge repS3Z3_le_one g₂ hg₂
  have hL₂ : regaugeMultiBlockLSymbols G₂ L₁ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols :=
    multiBlockCoupledPentagon_regauge_invariant repS3FSymbols G₂ L₁ hL₁
  obtain ⟨hU2L, hU2R⟩ :=
    repS3UnitNormalized_regauge_scalar repS3Z3_le_one hMe g₂ hg₂ (fun _ ↦ by simp [g₂]) hU1L hU1R
  have h2_12 : ∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
      repS3Z3Entry (regaugeMultiBlockLSymbols G₂ L₁) 1 2 x y x 1 hxy (z3_d2 x) hxy (by decide) =
        (repS3CyclicSign x y : ℂ) := fun x y hxy ↦ by
    rw [z3_regauge, h1_12 x y hxy]
    have h2x : g₂ 2 x x = 1 := by simp [g₂]
    rw [h2x, mul_one, mul_inv_cancel₀ (hg₂ 1 x y), one_mul]
  have h2_21 : ∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
      repS3Z3Entry (regaugeMultiBlockLSymbols G₂ L₁) 2 1 x y y 1 (z3_d2 y) hxy hxy (by decide) =
        (repS3CyclicSign x y : ℂ) := fun x y hxy ↦ by
    rw [z3_regauge, h1_21 x y hxy]
    have h2y : g₂ 2 y y = 1 := by simp [g₂]
    rw [h2y, one_mul, mul_inv_cancel₀ (hg₂ 1 x y), one_mul]
  have h2_22 : ∀ x : Fin 3,
      repS3Z3Entry (regaugeMultiBlockLSymbols G₂ L₁) 2 2 x x x 0
        (z3_d2 x) (z3_d2 x) (z3_d0 x) (by decide) = 1 := fun x ↦ by
    rw [z3_regauge, h1_22 x]; simp [g₂]
  have h2_diag0 : ∀ x z : Fin 3, (hxz : 0 < repS3Z3 1 x z) → (hzx : 0 < repS3Z3 1 z x) →
      repS3Z3Entry (regaugeMultiBlockLSymbols G₂ L₁) 1 1 x x z 0
        hzx hxz (z3_d0 x) (by decide) = 1 := fun x z hxz hzx ↦ by
    rw [z3_regauge]
    have h0x : g₂ 0 x x = 1 := by simp [g₂]
    rw [h0x, inv_one, mul_one]
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq z with rfl | rfl | rfl
    · exact absurd hxz (by decide)
    · simpa [g₂, s01] using hsq_exp _ hp01_ne
    · simpa [g₂, s02] using hsq_exp _ hp02_ne
    · rw [h1_sym 0 1 (by decide) (by decide)]; simpa [g₂, s01] using hsq_exp _ hp01_ne
    · exact absurd hxz (by decide)
    · simpa [g₂, s12] using hsq_exp _ hp12_ne
    · rw [h1_sym 0 2 (by decide) (by decide)]; simpa [g₂, s02] using hsq_exp _ hp02_ne
    · rw [h1_sym 1 2 (by decide) (by decide)]; simpa [g₂, s12] using hsq_exp _ hp12_ne
    · exact absurd hxz (by decide)
  have h2_diag2 : ∀ x z : Fin 3, (hxz : 0 < repS3Z3 1 x z) → (hzx : 0 < repS3Z3 1 z x) →
      repS3Z3Entry (regaugeMultiBlockLSymbols G₂ L₁) 1 1 x x z 2
        hzx hxz (z3_d2 x) (by decide) = -(repS3CyclicSign x z : ℂ) := fun x z hxz hzx ↦ by
    rw [z3_regauge, h1_diag2 x z hxz hzx]
    have h0x : g₂ 0 x x = 1 := by simp [g₂]
    have h2x : g₂ 2 x x = 1 := by simp [g₂]
    have h0 := h2_diag0 x z hxz hzx
    rw [z3_regauge, h0x, inv_one, mul_one] at h0
    rw [h2x, inv_one, mul_one]; linear_combination -(repS3CyclicSign x z : ℂ) * h0
  exact ⟨regaugeMultiBlockLSymbols G₂ L₁, hL₂, ⟨G₂, rfl⟩, hU2L, hU2R, h2_12, h2_21, h2_22,
    h2_diag0, h2_diag2⟩

/-- Final cube-root gauge-elimination stage on `repS3Z3`: every diagonally normalized
coupled-pentagon `L`-symbol is `GL`-gauge equivalent to `repS3Z3LSymbol`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1959–1972). -/
theorem exists_multiBlockLSymbolGaugeEquiv_repS3Z3_of_diagNormalized
    {L₂ : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hL₂ : L₂ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hU2L : ∀ b x y p q, L₂ 0 b x y p q = 1) (hU2R : ∀ a x y p q, L₂ a 0 x y p q = 1)
    (h2_12 : ∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
      repS3Z3Entry L₂ 1 2 x y x 1 hxy (z3_d2 x) hxy (by decide) = (repS3CyclicSign x y : ℂ))
    (h2_21 : ∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
      repS3Z3Entry L₂ 2 1 x y y 1 (z3_d2 y) hxy hxy (by decide) = (repS3CyclicSign x y : ℂ))
    (h2_22 : ∀ x : Fin 3,
      repS3Z3Entry L₂ 2 2 x x x 0 (z3_d2 x) (z3_d2 x) (z3_d0 x) (by decide) = 1)
    (h2_diag0 : ∀ x z : Fin 3, (hxz : 0 < repS3Z3 1 x z) → (hzx : 0 < repS3Z3 1 z x) →
      repS3Z3Entry L₂ 1 1 x x z 0 hzx hxz (z3_d0 x) (by decide) = 1)
    (h2_diag2 : ∀ x z : Fin 3, (hxz : 0 < repS3Z3 1 x z) → (hzx : 0 < repS3Z3 1 z x) →
      repS3Z3Entry L₂ 1 1 x x z 2 hzx hxz (z3_d2 x) (by decide) = -(repS3CyclicSign x z : ℂ)) :
    MultiBlockLSymbolGaugeEquiv repS3Z3LSymbol L₂ := by
  have hMe := z3_hMe
  have hU2L' : ∀ b x y z c hi hj hk hμ, repS3Z3Entry L₂ 0 b x y z c hi hj hk hμ = 1 :=
    fun b x y _ _ _ _ _ _ ↦ hU2L b x y _ _
  have hU2R' : ∀ a x y z c hi hj hk hμ, repS3Z3Entry L₂ a 0 x y z c hi hj hk hμ = 1 :=
    fun a x y _ _ _ _ _ _ ↦ hU2R a x y _ _
  let lam : ℂ := repS3Z3Entry L₂ 1 1 0 1 2 1
  have hlam_ne : lam ≠ 0 :=
    repS3Entry_ne_zero_of_unique repS3Z3_le_one hL₂.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hprod_A : ∀ x y z : Fin 3, (hxy : 0 < repS3Z3 1 x y) → (hxz : 0 < repS3Z3 1 x z) →
      (hzy : 0 < repS3Z3 1 z y) →
      repS3Z3Entry L₂ 1 1 z y x 1 hxy (z3_sym hxz) hzy (by decide) *
        repS3Z3Entry L₂ 1 1 x y z 1 hzy hxz hxy (by decide) = 1 := by
    intro x y z hxy hxz hzy
    have h := z3_pent hL₂.2 1 1 1 1 0 x y x z hxy (z3_sym hxz) hxz hxy (by decide) (by decide)
    rw [Fin.sum_univ_three] at h
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;>
      rcases fin3_eq z with rfl | rfl | rfl
    all_goals first
      | exact absurd hxy (by decide)
      | exact absurd hxz (by decide)
      | exact absurd hzy (by decide)
      | simpa [repS3FInt, repS3Z3, repS3Fusion, hU2R', h2_diag0] using h
  have hprod_B : ∀ x y z : Fin 3, (hxy : 0 < repS3Z3 1 x y) → (hxz : 0 < repS3Z3 1 x z) →
      (hzy : 0 < repS3Z3 1 z y) →
      repS3Z3Entry L₂ 1 1 x z y 1 (z3_sym hzy) hxy hxz (by decide) *
        repS3Z3Entry L₂ 1 1 x y z 1 hzy hxz hxy (by decide) = 1 := by
    intro x y z hxy hxz hzy
    have h := z3_pent hL₂.2 1 1 1 1 1 x y z y hzy (z3_sym hzy) hxy hxy (by decide) (by decide)
    rw [Fin.sum_univ_three] at h
    have hhalf : (2 : ℂ)⁻¹ + -(-1 / 2 : ℂ) = 1 := by norm_num
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;>
      rcases fin3_eq z with rfl | rfl | rfl
    all_goals first
      | exact absurd hxy (by decide)
      | exact absurd hxz (by decide)
      | exact absurd hzy (by decide)
      | simpa [repS3FInt, repS3Z3, repS3Fusion, hU2L', h2_21, h2_diag0, h2_diag2,
          repS3CyclicSign, hhalf] using h.symm
  have hq_21 : repS3Z3Entry L₂ 1 1 2 1 0 1 = lam⁻¹ :=
    eq_inv_of_mul_eq_one_left (hprod_A 0 1 2 (by decide) (by decide) (by decide))
  have hq_02 : repS3Z3Entry L₂ 1 1 0 2 1 1 = lam⁻¹ :=
    eq_inv_of_mul_eq_one_left (hprod_B 0 1 2 (by decide) (by decide) (by decide))
  have hq_12 : repS3Z3Entry L₂ 1 1 1 2 0 1 = lam := by
    have h := hprod_A 0 2 1 (by decide) (by decide) (by decide)
    rw [hq_02] at h
    exact mul_right_cancel₀ (inv_ne_zero hlam_ne) (h.trans (mul_inv_cancel₀ hlam_ne).symm)
  have hq_20 : repS3Z3Entry L₂ 1 1 2 0 1 1 = lam := by
    have h := hprod_B 2 1 0 (by decide) (by decide) (by decide)
    rw [hq_21] at h
    exact mul_right_cancel₀ (inv_ne_zero hlam_ne) (h.trans (mul_inv_cancel₀ hlam_ne).symm)
  have hq_10 : repS3Z3Entry L₂ 1 1 1 0 2 1 = lam⁻¹ := by
    have h := hprod_B 1 2 0 (by decide) (by decide) (by decide)
    rw [hq_12] at h; exact eq_inv_of_mul_eq_one_left h
  have h2_off : ∀ x y z : Fin 3, (hi : 0 < repS3Z3 1 z y) → (hj : 0 < repS3Z3 1 x z) →
      (hk : 0 < repS3Z3 1 x y) →
      repS3Z3Entry L₂ 1 1 x y z 1 hi hj hk (by decide) =
        if repS3CyclicSign x y = 1 then lam else lam⁻¹ := fun x y z hi hj hk ↦ by
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;>
      rcases fin3_eq z with rfl | rfl | rfl
    all_goals try exact absurd hi (by decide)
    all_goals try exact absurd hj (by decide)
    all_goals try exact absurd hk (by decide)
    · simp [repS3CyclicSign, lam]
    · simpa [repS3CyclicSign] using hq_02
    · simpa [repS3CyclicSign] using hq_10
    · simpa [repS3CyclicSign] using hq_12
    · simpa [repS3CyclicSign] using hq_20
    · simpa [repS3CyclicSign] using hq_21
  let mu : ℂ := Complex.exp (Complex.log lam / 3)
  have hmu_ne : mu ≠ 0 := Complex.exp_ne_zero _
  have hmu_cube : mu ^ 3 = lam := by
    dsimp only [mu]; rw [← Complex.exp_nat_mul]; push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℂ) ≠ 0), Complex.exp_log hlam_ne]
  let g₃ : Fin 3 → Fin 3 → Fin 3 → ℂ := fun a x y ↦
    if a = 1 then if repS3CyclicSign x y = 1 then mu else mu⁻¹ else 1
  have hg₃ : ∀ a x y, g₃ a x y ≠ 0 := fun a x y ↦ by
    dsimp [g₃]; split_ifs
    · exact hmu_ne
    · exact inv_ne_zero hmu_ne
    · exact one_ne_zero
  let G₃ := scalarMultiBlockGauge repS3Z3_le_one g₃ hg₃
  obtain ⟨hU3L, hU3R⟩ :=
    repS3UnitNormalized_regauge_scalar repS3Z3_le_one hMe g₃ hg₃ (fun _ ↦ by simp [g₃]) hU2L hU2R
  refine ⟨G₃, Eq.symm ?_⟩
  funext u v x y p q
  rcases p with ⟨z, i, j⟩; rcases q with ⟨c, k, μ⟩
  have hsubM : ∀ {u' v' w' : Fin 3} (i₁ i₂ : Fin (repS3Z3 u' v' w')), i₁ = i₂ :=
    fun {u' v' w'} i₁ i₂ ↦
      Fin.ext (by have := repS3Z3_le_one u' v' w'; have := i₁.isLt; have := i₂.isLt; omega)
  have hsubN : ∀ {u' v' w' : Fin 3} (μ₁ μ₂ : Fin (repS3Fusion u' v' w')), μ₁ = μ₂ :=
    fun {u' v' w'} μ₁ μ₂ ↦
      Fin.ext (by have := repS3Fusion_le_one u' v' w'; have := μ₁.isLt; have := μ₂.isLt; omega)
  have hi : 0 < repS3Z3 u z y := Nat.pos_of_ne_zero (Fin.pos i).ne'
  have hj : 0 < repS3Z3 v x z := Nat.pos_of_ne_zero (Fin.pos j).ne'
  have hk : 0 < repS3Z3 c x y := Nat.pos_of_ne_zero (Fin.pos k).ne'
  have hμ : 0 < repS3Fusion u v c := Nat.pos_of_ne_zero (Fin.pos μ).ne'
  rw [hsubM i ⟨0, hi⟩, hsubM j ⟨0, hj⟩, hsubM k ⟨0, hk⟩, hsubN μ ⟨0, hμ⟩]
  rcases fin3_eq u with rfl | rfl | rfl
  · exact (hU3L v x y _ _).trans (by simp [repS3Z3LSymbol, repS3Z3Int])
  · rcases fin3_eq v with rfl | rfl | rfl
    · exact (hU3R 1 x y _ _).trans (by simp [repS3Z3LSymbol, repS3Z3Int])
    · change repS3Z3Entry (regaugeMultiBlockLSymbols G₃ L₂) 1 1 x y z c hi hj hk hμ =
        (repS3Z3Int 1 1 x y z c : ℂ)
      rw [z3_regauge]
      by_cases hxy : x = y
      · subst hxy
        have hc : c = 0 ∨ c = 2 := by
          rcases fin3_eq c with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hk (by rcases fin3_eq x with rfl | rfl | rfl <;> decide)
          · exact Or.inr rfl
        rcases hc with rfl | rfl
        · rw [h2_diag0 x z hj hi]
          rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq z with rfl | rfl | rfl
          all_goals first
            | exact absurd hj (by decide)
            | simp [g₃, repS3Z3Int, repS3CyclicSign, hmu_ne]
        · rw [h2_diag2 x z hj hi]
          rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq z with rfl | rfl | rfl
          all_goals first
            | exact absurd hj (by decide)
            | simp [g₃, repS3Z3Int, repS3CyclicSign, hmu_ne]
      · have hc : c = 1 := by
          rcases fin3_eq c with rfl | rfl | rfl
          · exfalso; rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl
            all_goals first | exact hxy rfl | exact absurd hk (by decide)
          · rfl
          · exfalso; rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl
            all_goals first | exact hxy rfl | exact absurd hk (by decide)
        subst hc; rw [h2_off x y z hi hj hk]
        rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;>
          rcases fin3_eq z with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hxy
          | exact absurd hi (by decide)
          | exact absurd hj (by decide)
          | (simp only [g₃, repS3Z3Int, repS3CyclicSign, ← hmu_cube]
             norm_num; field_simp [hmu_ne])
    · have hc : c = 1 := by rcases fin3_eq c with rfl | rfl | rfl <;>
        first | rfl | exact absurd hμ (by decide)
      have hzx : z = x := by
        rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq z with rfl | rfl | rfl <;>
          first | rfl | exact absurd hj (by decide)
      subst hc; subst z
      change repS3Z3Entry (regaugeMultiBlockLSymbols G₃ L₂) 1 2 x y x 1 hi hj hk hμ =
        (repS3Z3Int 1 2 x y x 1 : ℂ)
      rw [z3_regauge, h2_12 x y hk]
      have h2x : g₃ 2 x x = 1 := by simp [g₃]
      rw [h2x, mul_one, mul_inv_cancel₀ (hg₃ 1 x y), one_mul]
      simp [repS3Z3Int]
  · rcases fin3_eq v with rfl | rfl | rfl
    · exact (hU3R 2 x y _ _).trans (by simp [repS3Z3LSymbol, repS3Z3Int])
    · have hc : c = 1 := by rcases fin3_eq c with rfl | rfl | rfl <;>
        first | rfl | exact absurd hμ (by decide)
      have hzy : z = y := by
        rcases fin3_eq y with rfl | rfl | rfl <;> rcases fin3_eq z with rfl | rfl | rfl <;>
          first | rfl | exact absurd hi (by decide)
      subst hc; subst z
      change repS3Z3Entry (regaugeMultiBlockLSymbols G₃ L₂) 2 1 x y y 1 hi hj hk hμ =
        (repS3Z3Int 2 1 x y y 1 : ℂ)
      rw [z3_regauge, h2_21 x y hk]
      have h2y : g₃ 2 y y = 1 := by simp [g₃]
      rw [h2y, one_mul, mul_inv_cancel₀ (hg₃ 1 x y), one_mul]
      simp [repS3Z3Int]
    · have hc : c = 0 := by rcases fin3_eq c with rfl | rfl | rfl <;>
        first | rfl | exact absurd hμ (by decide)
      have hzx : z = x := by
        rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq z with rfl | rfl | rfl <;>
          first | rfl | exact absurd hj (by decide)
      have hzy : z = y := by
        rcases fin3_eq y with rfl | rfl | rfl <;> rcases fin3_eq z with rfl | rfl | rfl <;>
          first | rfl | exact absurd hi (by decide)
      subst hc; subst hzx; subst hzy
      change repS3Z3Entry (regaugeMultiBlockLSymbols G₃ L₂) 2 2 z z z 0 hi hj hk hμ =
        (repS3Z3Int 2 2 z z z 0 : ℂ)
      rw [z3_regauge, h2_22 z]; simp [g₃, repS3Z3Int]

/-- Every coupled-pentagon `L`-symbol on `repS3Z3` (`H = ℤ₃`) is `GL`-gauge equivalent to
`repS3Z3LSymbol`. Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1959–1972). -/
theorem exists_multiBlockLSymbolGaugeEquiv_repS3Z3
    {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hL : L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols) :
    MultiBlockLSymbolGaugeEquiv repS3Z3LSymbol L := by
  have hMe := z3_hMe
  obtain ⟨L₀, hL₀, hEq₀, hU0L, hU0R⟩ :=
    exists_unitNormalized_multiBlockGaugeEquiv isFusionRing_repS3Fusion hMe repS3Z3_le_one
      repS3FSymbols_unit_left repS3FSymbols_unit_right hL
  obtain ⟨L₁, hL₁, hEq₁, hU1L, hU1R, h1_12, h1_21, h1_22⟩ :=
    exists_repS3Z3_signNormalized_gaugeEquiv hL₀ hU0L hU0R
  obtain ⟨L₂, hL₂, hEq₂, hU2L, hU2R, h2_12, h2_21, h2_22, h2_diag0, h2_diag2⟩ :=
    exists_repS3Z3_diagNormalized_gaugeEquiv hL₁ hU1L hU1R h1_12 h1_21 h1_22
  have hEq₃ := exists_multiBlockLSymbolGaugeEquiv_repS3Z3_of_diagNormalized
    hL₂ hU2L hU2R h2_12 h2_21 h2_22 h2_diag0 h2_diag2
  exact MultiBlockLSymbolGaugeEquiv.trans hEq₃
    (MultiBlockLSymbolGaugeEquiv.trans hEq₂ (MultiBlockLSymbolGaugeEquiv.trans hEq₁ hEq₀))

end RepS3Z3Uniqueness

end MPSTensor.MPOSymmetry
