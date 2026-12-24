/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.RepS3.RepS3Z3Step1
import Mathlib.RingTheory.PiTensorProduct
import TNLean.MPS.Examples.RepS3.RepS3Z2Uniqueness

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

@[expose] public section

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

section RepS3Z3Uniqueness

/-- All multiplicities at the position `(a, b; x, y | z, c)` are positive. -/
private def Z3Adm (a b x y z c : Fin 3) : Prop :=
  0 < repS3Z3 a z y ∧ 0 < repS3Z3 b x z ∧ 0 < repS3Z3 c x y ∧ 0 < repS3Fusion a b c

private instance (a b x y z c : Fin 3) : Decidable (Z3Adm a b x y z c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- All multiplicities of the outer labels of a coupled pentagon equation are positive. -/
private def Z3PentAdm (a b c e f x y z w : Fin 3) : Prop :=
  (0 < repS3Z3 a z y ∧ 0 < repS3Z3 b w z ∧ 0 < repS3Z3 c x w ∧ 0 < repS3Z3 e x y) ∧
    0 < repS3Fusion b c f ∧ 0 < repS3Fusion a f e

private instance (a b c e f x y z w : Fin 3) : Decidable (Z3PentAdm a b c e f x y z w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The entry of `L` at `(a, b; x, y | z, c)`, and `0` where one of the multiplicities vanishes. -/
private def z3E (L : MultiBlockLSymbols repS3Fusion repS3Z3) (a b x y z c : Fin 3) : ℂ :=
  if h : Z3Adm a b x y z c then repS3Z3Entry L a b x y z c h.1 h.2.1 h.2.2.1 h.2.2.2 else 0

private theorem z3E_eq (L : MultiBlockLSymbols repS3Fusion repS3Z3) {a b x y z c : Fin 3}
    (h : Z3Adm a b x y z c) :
    z3E L a b x y z c = repS3Z3Entry L a b x y z c h.1 h.2.1 h.2.2.1 h.2.2.2 :=
  dite_eq_left h

private theorem z3E_regauge (g : Fin 3 → Fin 3 → Fin 3 → ℂ) (hg : ∀ a x y, g a x y ≠ 0)
    (L : MultiBlockLSymbols repS3Fusion repS3Z3) (a b x y z c : Fin 3) :
    z3E (regaugeMultiBlockLSymbols (scalarMultiBlockGauge repS3Z3_le_one g hg) L) a b x y z c =
      g a z y * g b x z * (g c x y)⁻¹ * z3E L a b x y z c := by
  by_cases h : Z3Adm a b x y z c
  · rw [z3E_eq _ h, z3E_eq _ h, z3_regauge]
  · rw [z3E, z3E, dite_eq_right h, dite_eq_right h, mul_zero]

/-- The coupled pentagon equation on entries. -/
private theorem z3E_pent {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hP : MultiBlockCoupledPentagon repS3FSymbols L) (a b c e f x y z w : Fin 3)
    (h : Z3PentAdm a b c e f x y z w) :
    ∑ v : Fin 3, z3E L a b w y z v * z3E L v c x y w e * ((repS3FInt a b c e v f : ℂ) / 2) =
      z3E L b c x z w f * z3E L a f x y z e := by
  obtain ⟨⟨hi, hj, hk, hl⟩, hμ, hν⟩ := h
  convert z3_pent hP a b c e f x y z w hi hj hk hl hμ hν using 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : 0 < repS3Z3 v w y ∧ 0 < repS3Fusion a b v ∧ 0 < repS3Fusion v c e
    · rw [dite_eq_left hv, z3E_eq L ⟨hi, hj, hv.1, hv.2.1⟩, z3E_eq L ⟨hv.1, hk, hl, hv.2.2⟩]
    · rw [dite_eq_right hv]
      by_cases h₁ : Z3Adm a b w y z v
      · rw [show z3E L v c x y w e = 0 from
          dite_eq_right fun h₂ ↦ hv ⟨h₁.2.2.1, h₁.2.2.2, h₂.2.2.2⟩, mul_zero, zero_mul]
      · rw [show z3E L a b w y z v = 0 from dite_eq_right h₁, zero_mul, zero_mul]
  · by_cases hf : 0 < repS3Z3 f x z
    · rw [dite_eq_left hf, z3E_eq L ⟨hj, hk, hf, hμ⟩, z3E_eq L ⟨hi, hf, hl, hν⟩]
    · rw [dite_eq_right hf, show z3E L b c x z w f = 0 from dite_eq_right fun h' ↦ hf h'.2.2.1,
        zero_mul]

private theorem z3_adm_diag : ∀ x z : Fin 3, x ≠ z → (Z3Adm 1 1 x x z 0 ∧ Z3Adm 1 1 x x z 2) ∧
    Z3Adm 1 2 x z x 1 ∧ Z3Adm 2 1 x z z 1 ∧ Z3Adm 2 2 x x x 0 ∧ Z3Adm 0 1 x z z 1 ∧
    Z3Adm 1 0 x z x 1 ∧ ¬Z3Adm 1 1 x x z 1 := by
  decide +kernel

private theorem z3_L11_diag_ne_zero {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hInv : IsInvertibleMultiBlockLSymbol L) {x z : Fin 3} (hxz : x ≠ z)
    (h2 : z3E L 1 1 x x z 2 = -(repS3CyclicSign x z : ℂ) * z3E L 1 1 x x z 0) :
    z3E L 1 1 x x z 0 ≠ 0 := by
  intro hp0
  obtain ⟨K, hLK, _⟩ := hInv 1 1 x x
  have hadm := (z3_adm_diag x z hxz).1.1
  let p : SequentialActionMultiplicity repS3Z3 1 1 x x := ⟨z, ⟨0, hadm.1⟩, ⟨0, hadm.2.1⟩⟩
  have h1 := congrFun (congrFun hLK p) p
  have hL : ∀ q, L 1 1 x x p q = 0 := fun ⟨c, k, μ⟩ ↦ by
    have hq : Z3Adm 1 1 x x z c := ⟨hadm.1, hadm.2.1, k.pos, μ.pos⟩
    have hc : z3E L 1 1 x x z c = 0 := by
      rcases fin3_eq c with rfl | rfl | rfl
      · exact hp0
      · exact dite_eq_right (z3_adm_diag x z hxz).2.2.2.2.2.2
      · rw [h2, hp0, mul_zero]
    obtain rfl : k = ⟨0, hq.2.2.1⟩ := Fin.ext (by have := repS3Z3_le_one c x x; omega)
    obtain rfl : μ = ⟨0, hq.2.2.2⟩ := Fin.ext (by have := repS3Fusion_le_one 1 1 c; omega)
    exact (z3E_eq L hq).symm.trans hc
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun q _ ↦ by rw [hL q, zero_mul],
    Matrix.one_apply_eq] at h1
  exact zero_ne_one h1

/-- The normalized entries at `(1, 2)`, `(2, 1)` and `(2, 2)`. -/
private def Z3SignNormalized (L : MultiBlockLSymbols repS3Fusion repS3Z3) : Prop :=
  (∀ x y, x ≠ y → z3E L 1 2 x y x 1 = (repS3CyclicSign x y : ℂ)) ∧
    (∀ x y, x ≠ y → z3E L 2 1 x y y 1 = (repS3CyclicSign x y : ℂ)) ∧
    ∀ x, z3E L 2 2 x x x 0 = 1

/-- The entries at `(1, 1; x, x | z, c)` of a solution of the coupled pentagon equations with the
normalized `(1, 2)`, `(2, 1)` and `(2, 2)` entries. -/
private theorem z3E_diag {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hP : MultiBlockCoupledPentagon repS3FSymbols L) (hL : ∀ b x y p q, L 0 b x y p q = 1)
    (hR : ∀ a x y p q, L a 0 x y p q = 1)
    (hN : Z3SignNormalized L) {x y : Fin 3} (hxy : x ≠ y) :
    z3E L 1 1 x x y 2 = -(repS3CyclicSign x y : ℂ) * z3E L 1 1 x x y 0 ∧
      z3E L 1 1 y y x 0 = z3E L 1 1 x x y 0 := by
  obtain ⟨h12, h21, h22⟩ := hN
  have h2 : ∀ x z : Fin 3, x ≠ z →
      z3E L 1 1 x x z 2 = -(repS3CyclicSign x z : ℂ) * z3E L 1 1 x x z 0 := fun x z hxz ↦ by
    have hadm : ∀ x z : Fin 3, x ≠ z → Z3PentAdm 1 1 2 0 1 x x z x ∧ ¬Z3Adm 0 2 x x x 0 := by
      decide +kernel
    have h := z3E_pent hP 1 1 2 0 1 x x z x (hadm x z hxz).1
    rw [Fin.sum_univ_three, h12 x z hxz, h22,
      show z3E L 0 2 x x x 0 = 0 from dite_eq_right (hadm x z hxz).2,
      show z3E L 1 1 x x z 1 = 0 from dite_eq_right (z3_adm_diag x z hxz).2.2.2.2.2.2,
      show repS3FInt 1 1 2 0 2 1 = -2 from rfl] at h
    push_cast at h
    linear_combination -h
  refine ⟨h2 x y hxy, ?_⟩
  have hadm : ∀ x y : Fin 3, x ≠ y → Z3PentAdm 1 1 1 1 0 x y x y ∧
      repS3CyclicSign y x * repS3CyclicSign x y = -1 := by
    decide +kernel
  have h := z3E_pent hP 1 1 1 1 0 x y x y (hadm x y hxy).1
  have hs : (repS3CyclicSign y x : ℂ) * repS3CyclicSign x y = -1 :=
    mod_cast congrArg (Int.cast : ℤ → ℂ) (hadm x y hxy).2
  obtain ⟨-, -, -, -, h01, h10, -⟩ := z3_adm_diag x y hxy
  rw [Fin.sum_univ_three, h2 y x hxy.symm, h21 x y hxy,
    show z3E L 1 1 y y x 1 = 0 from dite_eq_right (z3_adm_diag y x hxy.symm).2.2.2.2.2.2,
    show z3E L 0 1 x y y 1 = 1 from (z3E_eq L h01).trans (hL 1 x y _ _),
    show z3E L 1 0 x y x 1 = 1 from (z3E_eq L h10).trans (hR 1 x y _ _),
    show repS3FInt 1 1 1 1 0 0 = 1 from rfl, show repS3FInt 1 1 1 1 2 0 = 1 from rfl] at h
  push_cast at h
  linear_combination h + 1 / 2 * z3E L 1 1 y y x 0 * hs

/-- The two relations between the entries at `(1, 1; x, y | z, 1)` for distinct `x, y, z`, when the
entries at `(1, 1; x, x | z, 0)` are `1`. -/
private theorem z3E_off {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hP : MultiBlockCoupledPentagon repS3FSymbols L) (hL : ∀ b x y p q, L 0 b x y p q = 1)
    (hR : ∀ a x y p q, L a 0 x y p q = 1) (hN : Z3SignNormalized L)
    (hd : ∀ x z, x ≠ z → z3E L 1 1 x x z 0 = 1) (x y z : Fin 3)
    (h : x ≠ y ∧ x ≠ z ∧ z ≠ y) :
    z3E L 1 1 z y x 1 * z3E L 1 1 x y z 1 = 1 ∧ z3E L 1 1 x z y 1 * z3E L 1 1 x y z 1 = 1 := by
  have hadm : ∀ x y z : Fin 3, (x ≠ y ∧ x ≠ z ∧ z ≠ y) →
      (Z3PentAdm 1 1 1 1 0 x y x z ∧ ¬Z3Adm 1 1 z y x 0 ∧ ¬Z3Adm 1 1 z y x 2) ∧
      Z3PentAdm 1 1 1 1 1 x y z y ∧ repS3CyclicSign y z * repS3CyclicSign x y = 1 := by
    decide +kernel
  obtain ⟨⟨hA, h0, h2⟩, hB, hs⟩ := hadm x y z h
  replace hs : (repS3CyclicSign y z : ℂ) * repS3CyclicSign x y = 1 :=
    mod_cast congrArg (Int.cast : ℤ → ℂ) hs
  obtain ⟨-, -, -, -, h01, h10, -⟩ := z3_adm_diag x y h.1
  have hA := z3E_pent hP 1 1 1 1 0 x y x z hA
  have hB := z3E_pent hP 1 1 1 1 1 x y z y hB
  rw [Fin.sum_univ_three, show z3E L 1 1 z y x 0 = 0 from dite_eq_right h0,
    show z3E L 1 1 z y x 2 = 0 from dite_eq_right h2, hd x z h.2.1,
    show z3E L 1 0 x y x 1 = 1 from (z3E_eq L h10).trans (hR 1 x y _ _),
    show repS3FInt 1 1 1 1 1 0 = 2 from rfl] at hA
  rw [Fin.sum_univ_three, (z3E_diag hP hL hR hN h.2.2.symm).1, hd y z h.2.2.symm, hN.2.1 x y h.1,
    show z3E L 0 1 x y y 1 = 1 from (z3E_eq L h01).trans (hL 1 x y _ _),
    show repS3FInt 1 1 1 1 0 1 = 1 from rfl, show repS3FInt 1 1 1 1 1 1 = 0 from rfl,
    show repS3FInt 1 1 1 1 2 1 = -1 from rfl] at hB
  push_cast at hA hB
  exact ⟨by linear_combination hA, by linear_combination -hB + 1 / 2 * hs⟩

private theorem z3_ne {x y : Fin 3} (h : 0 < repS3Z3 1 x y) : x ≠ y := by
  rintro rfl
  exact absurd h (by revert x; decide)

private theorem z3SignNormalized_iff {L : MultiBlockLSymbols repS3Fusion repS3Z3} :
    Z3SignNormalized L ↔
      (∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
        repS3Z3Entry L 1 2 x y x 1 hxy (z3_d2 x) hxy (by decide) = (repS3CyclicSign x y : ℂ)) ∧
      (∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
        repS3Z3Entry L 2 1 x y y 1 (z3_d2 y) hxy hxy (by decide) = (repS3CyclicSign x y : ℂ)) ∧
      ∀ x : Fin 3, repS3Z3Entry L 2 2 x x x 0 (z3_d2 x) (z3_d2 x) (z3_d0 x) (by decide) = 1 := by
  refine and_congr ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
    (and_congr ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩)
  · exact (z3E_eq L (z3_adm_diag x y (z3_ne hxy)).2.1).symm.trans (h x y (z3_ne hxy))
  · exact (z3E_eq L (z3_adm_diag x y hxy).2.1).trans (h x y _)
  · exact (z3E_eq L (z3_adm_diag x y (z3_ne hxy)).2.2.1).symm.trans (h x y (z3_ne hxy))
  · exact (z3E_eq L (z3_adm_diag x y hxy).2.2.1).trans (h x y _)
  · exact (z3E_eq L ⟨z3_d2 x, z3_d2 x, z3_d0 x, by decide⟩).symm.trans (h x)
  · exact (z3E_eq L ⟨z3_d2 x, z3_d2 x, z3_d0 x, by decide⟩).trans (h x)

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
  have hN : Z3SignNormalized L₁ := z3SignNormalized_iff.2 ⟨h1_12, h1_21, h1_22⟩
  have hdiag {x y : Fin 3} (hxy : x ≠ y) := z3E_diag hL₁.2 hU1L hU1R hN hxy
  have hne {x y : Fin 3} (hxy : x ≠ y) := z3_L11_diag_ne_zero hL₁.1 hxy (hdiag hxy).1
  let s01 : ℂ := Complex.exp (Complex.log (z3E L₁ 1 1 0 0 1 0) / 2)
  let s02 : ℂ := Complex.exp (Complex.log (z3E L₁ 1 1 0 0 2 0) / 2)
  let s12 : ℂ := Complex.exp (Complex.log (z3E L₁ 1 1 1 1 2 0) / 2)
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
    repS3UnitNormalized_regauge_scalar repS3Z3_le_one z3_hMe g₂ hg₂ (fun _ ↦ by simp [g₂]) hU1L
      hU1R
  have h2 {x : Fin 3} : g₂ 2 x x = 1 := by simp [g₂]
  have h0 {x : Fin 3} : g₂ 0 x x = 1 := by simp [g₂]
  have hN₂ : Z3SignNormalized (regaugeMultiBlockLSymbols G₂ L₁) := by
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_, fun x ↦ ?_⟩ <;> rw [z3E_regauge]
    · rw [hN.1 x y hxy, h2, mul_one, mul_inv_cancel₀ (hg₂ 1 x y), one_mul]
    · rw [hN.2.1 x y hxy, h2, one_mul, mul_inv_cancel₀ (hg₂ 1 x y), one_mul]
    · rw [hN.2.2 x, h2, h0, inv_one, mul_one, mul_one, mul_one]
  have hdiag0 : ∀ x z : Fin 3, x ≠ z →
      z3E (regaugeMultiBlockLSymbols G₂ L₁) 1 1 x x z 0 = 1 := fun x z hxz ↦ by
    have hlt : ∀ {x z : Fin 3}, x < z → g₂ 1 z x * g₂ 1 x z * z3E L₁ 1 1 x x z 0 = 1 := by
      intro x z hxz
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          (x = 0 ∧ z = 1) ∨ (x = 0 ∧ z = 2) ∨ (x = 1 ∧ z = 2) := by
        revert x z; decide
      · exact hsq_exp _ (hne (by decide))
      · exact hsq_exp _ (hne (by decide))
      · exact hsq_exp _ (hne (by decide))
    rw [z3E_regauge, h0, inv_one, mul_one]
    rcases lt_or_gt_of_ne hxz with h | h
    · exact hlt h
    · rw [← (hdiag hxz).2, mul_comm (g₂ 1 z x)]; exact hlt h
  obtain ⟨h2_12, h2_21, h2_22⟩ := z3SignNormalized_iff.1 hN₂
  refine ⟨regaugeMultiBlockLSymbols G₂ L₁, hL₂, ⟨G₂, rfl⟩, hU2L, hU2R, h2_12, h2_21, h2_22,
    fun x z hxz hzx ↦ ?_, fun x z hxz hzx ↦ ?_⟩
  · exact (z3E_eq _ (z3_adm_diag x z (z3_ne hxz)).1.1).symm.trans (hdiag0 x z (z3_ne hxz))
  · refine (z3E_eq _ (z3_adm_diag x z (z3_ne hxz)).1.2).symm.trans ?_
    rw [(z3E_diag hL₂.2 hU2L hU2R hN₂ (z3_ne hxz)).1, hdiag0 x z (z3_ne hxz), mul_one]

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
  have hN : Z3SignNormalized L₂ := z3SignNormalized_iff.2 ⟨h2_12, h2_21, h2_22⟩
  have hd0 : ∀ x z, x ≠ z → z3E L₂ 1 1 x x z 0 = 1 := fun x z hxz ↦
    (z3E_eq L₂ (z3_adm_diag x z hxz).1.1).trans
      (h2_diag0 x z (z3_adm_diag x z hxz).1.1.2.1 (z3_adm_diag x z hxz).1.1.1)
  have hoff := z3E_off hL₂.2 hU2L hU2R hN hd0
  generalize hlam : z3E L₂ 1 1 0 1 2 1 = lam at hoff
  have hlam_ne : lam ≠ 0 := by
    have h := (hoff 0 1 2 (by decide)).1
    rw [hlam] at h
    exact right_ne_zero_of_mul_eq_one h
  have hq_21 : z3E L₂ 1 1 2 1 0 1 = lam⁻¹ :=
    eq_inv_of_mul_eq_one_left (hlam ▸ (hoff 0 1 2 (by decide)).1)
  have hq_02 : z3E L₂ 1 1 0 2 1 1 = lam⁻¹ :=
    eq_inv_of_mul_eq_one_left (hlam ▸ (hoff 0 1 2 (by decide)).2)
  have hq_12 : z3E L₂ 1 1 1 2 0 1 = lam :=
    (eq_inv_of_mul_eq_one_left (hq_02 ▸ (hoff 0 2 1 (by decide)).1)).trans (inv_inv lam)
  have hq_20 : z3E L₂ 1 1 2 0 1 1 = lam :=
    (eq_inv_of_mul_eq_one_left (hq_21 ▸ (hoff 2 1 0 (by decide)).2)).trans (inv_inv lam)
  have hq_10 : z3E L₂ 1 1 1 0 2 1 = lam⁻¹ :=
    eq_inv_of_mul_eq_one_left (hq_12 ▸ (hoff 1 2 0 (by decide)).2)
  have h2_off : ∀ x y z : Fin 3, (x ≠ y ∧ x ≠ z ∧ z ≠ y) →
      z3E L₂ 1 1 x y z 1 = if repS3CyclicSign x y = 1 then lam else lam⁻¹ := fun x y z h ↦ by
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
        (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 0 ∧ y = 2 ∧ z = 1) ∨ (x = 1 ∧ y = 0 ∧ z = 2) ∨
          (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) := by
      revert x y z; decide
    exacts [hlam, hq_02, hq_10, hq_12, hq_20, hq_21]
  let mu : ℂ := Complex.exp (Complex.log lam / 3)
  have hmu_ne : mu ≠ 0 := Complex.exp_ne_zero _
  have hmu_cube : mu ^ 3 = lam := by
    dsimp only [mu]; rw [← Complex.exp_natCast_mul]; push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℂ) ≠ 0), Complex.exp_log hlam_ne]
  let g₃ : Fin 3 → Fin 3 → Fin 3 → ℂ := fun a x y ↦
    if a = 1 then if repS3CyclicSign x y = 1 then mu else mu⁻¹ else 1
  have hg₃ : ∀ a x y, g₃ a x y ≠ 0 := fun a x y ↦ by
    dsimp [g₃]; split_ifs
    · exact hmu_ne
    · exact inv_ne_zero hmu_ne
    · exact one_ne_zero
  let G₃ := scalarMultiBlockGauge repS3Z3_le_one g₃ hg₃
  obtain ⟨hU3L, hU3R⟩ := repS3UnitNormalized_regauge_scalar repS3Z3_le_one z3_hMe g₃ hg₃
    (fun _ ↦ by simp [g₃]) hU2L hU2R
  have key : ∀ u v x y z c, u ≠ 0 → v ≠ 0 → Z3Adm u v x y z c →
      z3E (regaugeMultiBlockLSymbols G₃ L₂) u v x y z c = (repS3Z3Int u v x y z c : ℂ) := by
    have h0 {x : Fin 3} : g₃ 0 x x = 1 := rfl
    have h2 {x : Fin 3} : g₃ 2 x x = 1 := rfl
    have hsign : ∀ x z : Fin 3, x ≠ z → (repS3CyclicSign x z = 1 ↔ repS3CyclicSign z x ≠ 1) := by
      decide +kernel
    have hsymm : ∀ x z : Fin 3, x ≠ z → g₃ 1 z x * g₃ 1 x z = 1 := fun x z hxz ↦ by
      by_cases hs : repS3CyclicSign z x = 1
      · simp only [g₃, hs, hsign x z hxz, ne_eq, not_true_eq_false, ↓reduceIte]
        exact mul_inv_cancel₀ hmu_ne
      · simp only [g₃, hs, hsign x z hxz, ne_eq, not_false_eq_true, ↓reduceIte]
        exact inv_mul_cancel₀ hmu_ne
    have h11 : ∀ x y z c, Z3Adm 1 1 x y z c →
        (x = y ∧ x ≠ z ∧ (c = 0 ∨ c = 2)) ∨ (c = 1 ∧ x ≠ y ∧ x ≠ z ∧ z ≠ y) := by decide +kernel
    have h12 : ∀ x y z c, Z3Adm 1 2 x y z c → z = x ∧ c = 1 ∧ x ≠ y := by decide +kernel
    have h21 : ∀ x y z c, Z3Adm 2 1 x y z c → z = y ∧ c = 1 ∧ x ≠ y := by decide +kernel
    have h22 : ∀ x y z c, Z3Adm 2 2 x y z c → x = y ∧ z = y ∧ c = 0 := by decide +kernel
    intro u v x y z c hu hv h
    rw [z3E_regauge]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 2) := by
      clear h; revert u v; decide
    on_goal 1 => obtain ⟨rfl, hxz, rfl | rfl⟩ | ⟨rfl, hd⟩ := h11 x y z c h
    on_goal 4 => obtain ⟨rfl, rfl, hxy⟩ := h12 x y z c h
    on_goal 5 => obtain ⟨rfl, rfl, hxy⟩ := h21 x y z c h
    on_goal 6 => obtain ⟨rfl, rfl, rfl⟩ := h22 x y z c h
    · rw [hd0 x z hxz, h0, hsymm x z hxz]
      simp [repS3Z3Int]
    · rw [z3E_eq L₂ h, h2_diag2 x z h.2.1 h.1, h2, hsymm x z hxz]
      simp [repS3Z3Int]
    · have hs : ∀ x y z : Fin 3, (x ≠ y ∧ x ≠ z ∧ z ≠ y) →
          (repS3CyclicSign z y = 1 ↔ repS3CyclicSign x y ≠ 1) ∧
            (repS3CyclicSign x z = 1 ↔ repS3CyclicSign x y ≠ 1) := by decide +kernel
      rw [h2_off x y z hd, show repS3Z3Int 1 1 x y z 1 = 1 by simp [repS3Z3Int], Int.cast_one]
      simp only [g₃, ↓reduceIte, hs x y z hd, ← hmu_cube]
      by_cases h1 : repS3CyclicSign x y = 1 <;> simp only [h1, ne_eq, not_true_eq_false,
        not_false_eq_true, ↓reduceIte] <;> field_simp
    · rw [hN.1 z y hxy, h2, mul_one, mul_inv_cancel₀ (hg₃ 1 z y), one_mul]
      simp [repS3Z3Int]
    · rw [hN.2.1 x z hxy, h2, one_mul, mul_inv_cancel₀ (hg₃ 1 x z), one_mul]
      simp [repS3Z3Int]
    · rw [hN.2.2, h2, h0]
      simp [repS3Z3Int]
  refine ⟨G₃, Eq.symm ?_⟩
  funext u v x y ⟨z, i, j⟩ ⟨c, k, μ⟩
  have h : Z3Adm u v x y z c := ⟨i.pos, j.pos, k.pos, μ.pos⟩
  obtain rfl : i = ⟨0, h.1⟩ := Fin.ext (by have := repS3Z3_le_one u z y; omega)
  obtain rfl : j = ⟨0, h.2.1⟩ := Fin.ext (by have := repS3Z3_le_one v x z; omega)
  obtain rfl : k = ⟨0, h.2.2.1⟩ := Fin.ext (by have := repS3Z3_le_one c x y; omega)
  obtain rfl : μ = ⟨0, h.2.2.2⟩ := Fin.ext (by have := repS3Fusion_le_one u v c; omega)
  by_cases hu : u = 0
  · subst hu; exact (hU3L v x y _ _).trans (by simp [repS3Z3LSymbol, repS3Z3Int])
  · by_cases hv : v = 0
    · subst hv; exact (hU3R u x y _ _).trans (by simp [repS3Z3LSymbol, repS3Z3Int])
    · exact (z3E_eq _ h).symm.trans (key u v x y z c hu hv h)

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
