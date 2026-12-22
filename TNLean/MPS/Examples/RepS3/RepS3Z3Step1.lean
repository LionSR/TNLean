/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.RepS3.RepS3Z2Uniqueness

/-!
# Coupled-pentagon sign equations for the `ℤ₃` phase of `Rep(S₃)`

Establishes the first stage of single-orbit `GL`-gauge uniqueness for the 3-block subgroup phase
`H = ℤ₃` (`repS3Z3`) of `Rep(S₃)`:

* `MPSTensor.MPOSymmetry.repS3Z3Entry`: scalar entry extractor for multiplicity-free `L`-symbols
  on `repS3Z3`.
* `MPSTensor.MPOSymmetry.repS3Z3_L22_eq_one_of_L12_eq_one`: once `L(1,2; x,y | x,1) = 1`, the
  coupled pentagon forces `L(2,2; x,x | x,0) = 1`.
* `MPSTensor.MPOSymmetry.repS3Z3_L12_eq_neg_one`: normalizing the forward cyclic edge
  `L(1,2; x,y | x,1) = 1` forces the backward cyclic edge `L(1,2; x,z | x,1) = -1`.
* `MPSTensor.MPOSymmetry.repS3Z3_L21_eq_L12`: equality `L(2,1; x,z | z,1) = L(1,2; z,y | z,1)`
  across cyclic triples `(x, y, z)`.
* `MPSTensor.MPOSymmetry.exists_repS3Z3_signNormalized_gaugeEquiv`: every unit-normalized
  coupled-pentagon `L`-symbol on `repS3Z3` is `GL`-gauge equivalent to one whose `(1,2)`, `(2,1)`,
  and `(2,2)` blocks match `repS3Z3LSymbol`.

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

section RepS3Z3Step1

private theorem fin3_eq : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

/-- The unit object acts as the identity on the three-point module category. -/
theorem z3_hMe : ∀ x y : Fin 3, repS3Z3 0 x y = if x = y then 1 else 0 := fun x y ↦ by
  rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;> decide

private theorem z3_d0 : ∀ x : Fin 3, 0 < repS3Z3 0 x x := by decide

private theorem z3_d2 : ∀ x : Fin 3, 0 < repS3Z3 2 x x := by decide

private theorem z3_unique_z {x y z z' : Fin 3} (hxy : 0 < repS3Z3 1 x y)
    (hxz : 0 < repS3Z3 1 x z) (hzy : 0 < repS3Z3 1 z y)
    (h1 : 0 < repS3Z3 1 z' y) (h2 : 0 < repS3Z3 1 x z') : z' = z := by
  rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;>
    rcases fin3_eq z with rfl | rfl | rfl <;> rcases fin3_eq z' with rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd hxy (by decide)
    | exact absurd hxz (by decide)
    | exact absurd hzy (by decide)
    | exact absurd h1 (by decide)
    | exact absurd h2 (by decide)

private theorem z3_unique_c {x y c' : Fin 3} (hxy : 0 < repS3Z3 1 x y)
    (h1 : 0 < repS3Z3 c' x y) (_h2 : 0 < repS3Fusion 1 1 c') : c' = 1 := by
  rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;>
    rcases fin3_eq c' with rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd hxy (by decide)
    | exact absurd h1 (by decide)

/-- Scalar entry extractor for multiplicity-free `L`-symbols on `repS3Z3`. -/
def repS3Z3Entry (L : MultiBlockLSymbols repS3Fusion repS3Z3) (a b x y z c : Fin 3)
    (hi : 0 < repS3Z3 a z y := by decide) (hj : 0 < repS3Z3 b x z := by decide)
    (hk : 0 < repS3Z3 c x y := by decide) (hμ : 0 < repS3Fusion a b c := by decide) : ℂ :=
  L a b x y ⟨z, ⟨0, hi⟩, ⟨0, hj⟩⟩ ⟨c, ⟨0, hk⟩, ⟨0, hμ⟩⟩

/-- The effect of a scalar gauge transformation on an entry of the L-symbols. -/
theorem z3_regauge (g : Fin 3 → Fin 3 → Fin 3 → ℂ) (hg : ∀ a x y, g a x y ≠ 0)
    (L : MultiBlockLSymbols repS3Fusion repS3Z3) (a b x y z c : Fin 3)
    (hi : 0 < repS3Z3 a z y) (hj : 0 < repS3Z3 b x z)
    (hk : 0 < repS3Z3 c x y) (hμ : 0 < repS3Fusion a b c) :
    repS3Z3Entry (regaugeMultiBlockLSymbols (scalarMultiBlockGauge repS3Z3_le_one g hg) L)
      a b x y z c hi hj hk hμ =
    g a z y * g b x z * (g c x y)⁻¹ * repS3Z3Entry L a b x y z c hi hj hk hμ :=
  regaugeMultiBlockLSymbols_scalarMultiBlockGauge (Nf := fun u v w ↦ repS3Fusion u v w)
    repS3Z3_le_one g hg L a b x y _ _

/-- The coupled pentagon equation, written on entries of the L-symbols. -/
theorem z3_pent {L : MultiBlockLSymbols repS3Fusion repS3Z3}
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

/-- On `repS3Z3`, normalizing a single `L(1,2; x,y | x,1)` entry to `1` forces
`L(2,2; x,x | x,0) = 1` via the `(1,2,2)` coupled pentagon. -/
theorem repS3Z3_L22_eq_one_of_L12_eq_one {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hP : MultiBlockCoupledPentagon repS3FSymbols L) (hU : ∀ a x y p q, L a 0 x y p q = 1)
    {x y : Fin 3} (hxy : 0 < repS3Z3 1 x y)
    (h12 : repS3Z3Entry L 1 2 x y x 1 hxy (z3_d2 x) hxy (by decide) = 1) :
    repS3Z3Entry L 2 2 x x x 0 (z3_d2 x) (z3_d2 x) (z3_d0 x) (by decide) = 1 := by
  have hUR : ∀ a u v w c hi hj hk hμ, repS3Z3Entry L a 0 u v w c hi hj hk hμ = 1 :=
    fun a u v _ _ _ _ _ _ ↦ hU a u v _ _
  have h := z3_pent hP 1 2 2 1 0 x y x x hxy (z3_d2 x) (z3_d2 x) hxy (by decide) (by decide)
  rw [Fin.sum_univ_three] at h
  rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl
  all_goals first
    | exact absurd hxy (by decide)
    | simpa [repS3FInt, repS3Z3, repS3Fusion, h12, hUR] using h.symm

/-- On `repS3Z3`, for pairwise distinct blocks `x, y, z`, normalizing `L(1,2; x,y | x,1) = 1`
forces `L(1,2; x,z | x,1) = -1` via the `(1,1,2)` coupled pentagon. -/
theorem repS3Z3_L12_eq_neg_one {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hL : L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols) {x y z : Fin 3}
    (hxy : 0 < repS3Z3 1 x y) (hxz : 0 < repS3Z3 1 x z) (hzy : 0 < repS3Z3 1 z y)
    (h12 : repS3Z3Entry L 1 2 x y x 1 hxy (z3_d2 x) hxy (by decide) = 1) :
    repS3Z3Entry L 1 2 x z x 1 hxz (z3_d2 x) hxz (by decide) = -1 := by
  have h := z3_pent hL.2 1 1 2 1 1 x y z x hzy hxz (z3_d2 x) hxy (by decide) (by decide)
  rw [Fin.sum_univ_three] at h
  have hq_ne : repS3Z3Entry L 1 1 x y z 1 hzy hxz hxy (by decide) ≠ 0 :=
    repS3Entry_ne_zero_of_unique repS3Z3_le_one hL.1 hzy hxz hxy (by decide)
      (fun _ h1 h2 ↦ z3_unique_z hxy hxz hzy h1 h2) (fun _ h1 h2 ↦ z3_unique_c hxy h1 h2)
  have h' : -(repS3Z3Entry L 1 1 x y z 1 hzy hxz hxy (by decide)) =
      repS3Z3Entry L 1 2 x z x 1 hxz (z3_d2 x) hxz (by decide) *
        repS3Z3Entry L 1 1 x y z 1 hzy hxz hxy (by decide) := by
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;>
      rcases fin3_eq z with rfl | rfl | rfl
    all_goals first
      | exact absurd hxy (by decide)
      | exact absurd hxz (by decide)
      | exact absurd hzy (by decide)
      | simpa [repS3FInt, repS3Z3, repS3Fusion, h12] using h
  have h'' : (repS3Z3Entry L 1 2 x z x 1 hxz (z3_d2 x) hxz (by decide) + 1) *
      repS3Z3Entry L 1 1 x y z 1 hzy hxz hxy (by decide) = 0 := by linear_combination -h'
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h'').resolve_right hq_ne)

/-- On `repS3Z3`, for pairwise distinct blocks `x, y, z`, the `(1,2,1)` coupled pentagon forces
`L(2,1; x,z | z,1) = L(1,2; z,y | z,1)`. -/
theorem repS3Z3_L21_eq_L12 {L : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hL : L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols) {x y z : Fin 3}
    (hxy : 0 < repS3Z3 1 x y) (hxz : 0 < repS3Z3 1 x z) (hzy : 0 < repS3Z3 1 z y) :
    repS3Z3Entry L 2 1 x z z 1 (z3_d2 z) hxz hxz (by decide) =
      repS3Z3Entry L 1 2 z y z 1 hzy (z3_d2 z) hzy (by decide) := by
  have h := z3_pent hL.2 1 2 1 1 1 x y z z hzy (z3_d2 z) hxz hxy (by decide) (by decide)
  rw [Fin.sum_univ_three] at h
  have hq_ne : repS3Z3Entry L 1 1 x y z 1 hzy hxz hxy (by decide) ≠ 0 :=
    repS3Entry_ne_zero_of_unique repS3Z3_le_one hL.1 hzy hxz hxy (by decide)
      (fun _ h1 h2 ↦ z3_unique_z hxy hxz hzy h1 h2) (fun _ h1 h2 ↦ z3_unique_c hxy h1 h2)
  have h' : repS3Z3Entry L 1 2 z y z 1 hzy (z3_d2 z) hzy (by decide) *
        repS3Z3Entry L 1 1 x y z 1 hzy hxz hxy (by decide) =
      repS3Z3Entry L 2 1 x z z 1 (z3_d2 z) hxz hxz (by decide) *
        repS3Z3Entry L 1 1 x y z 1 hzy hxz hxy (by decide) := by
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;>
      rcases fin3_eq z with rfl | rfl | rfl
    all_goals first
      | exact absurd hxy (by decide)
      | exact absurd hxz (by decide)
      | exact absurd hzy (by decide)
      | simpa [repS3FInt, repS3Z3, repS3Fusion] using h
  exact mul_right_cancel₀ hq_ne h'.symm

/-- First gauge-elimination stage on `repS3Z3`: every unit-normalized coupled-pentagon `L`-symbol
is `GL`-gauge equivalent to one whose `(1,2)`, `(2,1)`, and `(2,2)` sectors match `repS3Z3LSymbol`.
Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1959–1972). -/
theorem exists_repS3Z3_signNormalized_gaugeEquiv {L₀ : MultiBlockLSymbols repS3Fusion repS3Z3}
    (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hU0L : ∀ b x y p q, L₀ 0 b x y p q = 1) (hU0R : ∀ a x y p q, L₀ a 0 x y p q = 1) :
    ∃ L₁ : MultiBlockLSymbols repS3Fusion repS3Z3,
      L₁ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols ∧ MultiBlockLSymbolGaugeEquiv L₁ L₀ ∧
      (∀ b x y p q, L₁ 0 b x y p q = 1) ∧ (∀ a x y p q, L₁ a 0 x y p q = 1) ∧
      (∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
        repS3Z3Entry L₁ 1 2 x y x 1 hxy (z3_d2 x) hxy (by decide) = (repS3CyclicSign x y : ℂ)) ∧
      (∀ x y : Fin 3, (hxy : 0 < repS3Z3 1 x y) →
        repS3Z3Entry L₁ 2 1 x y y 1 (z3_d2 y) hxy hxy (by decide) = (repS3CyclicSign x y : ℂ)) ∧
      (∀ x : Fin 3,
        repS3Z3Entry L₁ 2 2 x x x 0 (z3_d2 x) (z3_d2 x) (z3_d0 x) (by decide) = 1) := by
  have hMe := z3_hMe
  have h0_12_01_ne : repS3Z3Entry L₀ 1 2 0 1 0 1 ≠ 0 :=
    repS3Entry_ne_zero_of_unique repS3Z3_le_one hL₀.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h0_12_12_ne : repS3Z3Entry L₀ 1 2 1 2 1 1 ≠ 0 :=
    repS3Entry_ne_zero_of_unique repS3Z3_le_one hL₀.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h0_12_20_ne : repS3Z3Entry L₀ 1 2 2 0 2 1 ≠ 0 :=
    repS3Entry_ne_zero_of_unique repS3Z3_le_one hL₀.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  let g₁ : Fin 3 → Fin 3 → Fin 3 → ℂ := fun a x y ↦
    if a = 2 ∧ x = y then
      if x = 0 then (repS3Z3Entry L₀ 1 2 0 1 0 1)⁻¹
      else if x = 1 then (repS3Z3Entry L₀ 1 2 1 2 1 1)⁻¹
      else (repS3Z3Entry L₀ 1 2 2 0 2 1)⁻¹
    else 1
  have hg₁ : ∀ a x y, g₁ a x y ≠ 0 := fun a x y ↦ by
    dsimp [g₁]; split_ifs
    · exact inv_ne_zero h0_12_01_ne
    · exact inv_ne_zero h0_12_12_ne
    · exact inv_ne_zero h0_12_20_ne
    · exact one_ne_zero
  let G₁ := scalarMultiBlockGauge repS3Z3_le_one g₁ hg₁
  have hL₁ : regaugeMultiBlockLSymbols G₁ L₀ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols :=
    multiBlockCoupledPentagon_regauge_invariant repS3FSymbols G₁ L₀ hL₀
  obtain ⟨hU1L, hU1R⟩ :=
    repS3UnitNormalized_regauge_scalar repS3Z3_le_one hMe g₁ hg₁ (fun _ ↦ by simp [g₁]) hU0L hU0R
  have h1_12_01 : repS3Z3Entry (regaugeMultiBlockLSymbols G₁ L₀) 1 2 0 1 0 1 = 1 := by
    rw [z3_regauge]; simp [g₁, inv_mul_cancel₀ h0_12_01_ne]
  have h1_12_12 : repS3Z3Entry (regaugeMultiBlockLSymbols G₁ L₀) 1 2 1 2 1 1 = 1 := by
    rw [z3_regauge]; simp [g₁, inv_mul_cancel₀ h0_12_12_ne]
  have h1_12_20 : repS3Z3Entry (regaugeMultiBlockLSymbols G₁ L₀) 1 2 2 0 2 1 = 1 := by
    rw [z3_regauge]; simp [g₁, inv_mul_cancel₀ h0_12_20_ne]
  have h1_22_0 := repS3Z3_L22_eq_one_of_L12_eq_one hL₁.2 hU1R (by decide) h1_12_01
  have h1_22_1 := repS3Z3_L22_eq_one_of_L12_eq_one hL₁.2 hU1R (by decide) h1_12_12
  have h1_22_2 := repS3Z3_L22_eq_one_of_L12_eq_one hL₁.2 hU1R (by decide) h1_12_20
  have h1_12_02 := repS3Z3_L12_eq_neg_one hL₁ (z := 2) (by decide) (by decide) (by decide) h1_12_01
  have h1_12_10 := repS3Z3_L12_eq_neg_one hL₁ (z := 0) (by decide) (by decide) (by decide) h1_12_12
  have h1_12_21 := repS3Z3_L12_eq_neg_one hL₁ (z := 1) (by decide) (by decide) (by decide) h1_12_20
  have h1_21_01 := (repS3Z3_L21_eq_L12 hL₁ (x := 0) (y := 2) (z := 1)
    (by decide) (by decide) (by decide)).trans h1_12_12
  have h1_21_12 := (repS3Z3_L21_eq_L12 hL₁ (x := 1) (y := 0) (z := 2)
    (by decide) (by decide) (by decide)).trans h1_12_20
  have h1_21_20 := (repS3Z3_L21_eq_L12 hL₁ (x := 2) (y := 1) (z := 0)
    (by decide) (by decide) (by decide)).trans h1_12_01
  have h1_21_02 := (repS3Z3_L21_eq_L12 hL₁ (x := 0) (y := 1) (z := 2)
    (by decide) (by decide) (by decide)).trans h1_12_21
  have h1_21_10 := (repS3Z3_L21_eq_L12 hL₁ (x := 1) (y := 2) (z := 0)
    (by decide) (by decide) (by decide)).trans h1_12_02
  have h1_21_21 := (repS3Z3_L21_eq_L12 hL₁ (x := 2) (y := 0) (z := 1)
    (by decide) (by decide) (by decide)).trans h1_12_10
  refine ⟨regaugeMultiBlockLSymbols G₁ L₀, hL₁, ⟨G₁, rfl⟩, hU1L, hU1R, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl
    · exact absurd hxy (by decide)
    · simpa [repS3CyclicSign] using h1_12_01
    · simpa [repS3CyclicSign] using h1_12_02
    · simpa [repS3CyclicSign] using h1_12_10
    · exact absurd hxy (by decide)
    · simpa [repS3CyclicSign] using h1_12_12
    · simpa [repS3CyclicSign] using h1_12_20
    · simpa [repS3CyclicSign] using h1_12_21
    · exact absurd hxy (by decide)
  · intro x y hxy
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl
    · exact absurd hxy (by decide)
    · simpa [repS3CyclicSign] using h1_21_01
    · simpa [repS3CyclicSign] using h1_21_02
    · simpa [repS3CyclicSign] using h1_21_10
    · exact absurd hxy (by decide)
    · simpa [repS3CyclicSign] using h1_21_12
    · simpa [repS3CyclicSign] using h1_21_20
    · simpa [repS3CyclicSign] using h1_21_21
    · exact absurd hxy (by decide)
  · intro x; rcases fin3_eq x with rfl | rfl | rfl
    · exact h1_22_0
    · exact h1_22_1
    · exact h1_22_2

end RepS3Z3Step1

end MPSTensor.MPOSymmetry
