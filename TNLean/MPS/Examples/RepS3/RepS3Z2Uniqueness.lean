/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.Fibonacci.MultiplicityFreeCoupledPentagon
import TNLean.MPS.Examples.RepS3.RepS3SubgroupLSymbols

/-!
# Unique `GL`-orbit for the `ℤ₂` phase of `Rep(S₃)` and multiplicity-free helpers

Provides shared multiplicity-free coupled-pentagon tools for `Rep(S₃)` modules and proves
single-orbit `GL`-gauge uniqueness for the 2-block subgroup phase `H = ℤ₂` (`repS3Z2`):

* `MPSTensor.MPOSymmetry.repS3MultiBlockCoupledPentagon_of_le_one`: simplified 3-term coupled
  pentagon equation for multiplicity-free `Rep(S₃)` modules.
* `MPSTensor.MPOSymmetry.repS3Entry_ne_zero_of_unique`: nonvanishing of entries in `1 × 1` blocks
  of an invertible multiplicity-free `Rep(S₃)` `L`-symbol.
* `MPSTensor.MPOSymmetry.repS3UnitNormalized_regauge_scalar`: preservation of unit normalization
  under scalar `GL`-gauges satisfying `g 0 x x = 1`.
* `MPSTensor.MPOSymmetry.exists_multiBlockLSymbolGaugeEquiv_repS3Z2`: every coupled-pentagon
  `L`-symbol on `repS3Z2` is `GL`-gauge equivalent to `repS3Z2LSymbol` (purely rational gauge).

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (`sec:examples`, `Rep(S₃)`,
lines 1943–1957).
-/

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

section RepS3MFHelpers

/-- Simplified coupled-pentagon equation on a multiplicity-free `Rep(S₃)` module `M`
(`∀ a x y, M a x y ≤ 1`), collapsing all multiplicity sums to a `Fin 3` sum over `v`. -/
theorem repS3MultiBlockCoupledPentagon_of_le_one {s : ℕ} {M : Fin 3 → Fin s → Fin s → ℕ}
    (hM1 : ∀ a x y, M a x y ≤ 1) {L : MultiBlockLSymbols repS3Fusion M}
    (hP : MultiBlockCoupledPentagon repS3FSymbols L) (a b c e f : Fin 3) (x y z w : Fin s)
    (hi : 0 < M a z y) (hj : 0 < M b w z) (hk : 0 < M c x w) (hl' : 0 < M e x y)
    (hμ : 0 < repS3Fusion b c f) (hν : 0 < repS3Fusion a f e) :
    (∑ v : Fin 3, if hv : 0 < M v w y ∧ 0 < repS3Fusion a b v ∧ 0 < repS3Fusion v c e then
        L a b w y ⟨z, ⟨0, hi⟩, ⟨0, hj⟩⟩ ⟨v, ⟨0, hv.1⟩, ⟨0, hv.2.1⟩⟩ *
          L v c x y ⟨w, ⟨0, hv.1⟩, ⟨0, hk⟩⟩ ⟨e, ⟨0, hl'⟩, ⟨0, hv.2.2⟩⟩ *
          ((repS3FInt a b c e v f : ℂ) / 2) else 0) =
      if hf : 0 < M f x z then
        L b c x z ⟨w, ⟨0, hj⟩, ⟨0, hk⟩⟩ ⟨f, ⟨0, hf⟩, ⟨0, hμ⟩⟩ *
          L a f x y ⟨z, ⟨0, hi⟩, ⟨0, hf⟩⟩ ⟨e, ⟨0, hl'⟩, ⟨0, hν⟩⟩
      else 0 := by
  have hsubM : ∀ {u : Fin 3} {v w : Fin s} (i₁ i₂ : Fin (M u v w)), i₁ = i₂ :=
    fun {u v w} i₁ i₂ ↦ Fin.ext (by have := hM1 u v w; omega)
  have hsubN : ∀ {u v w : Fin 3} (μ₁ μ₂ : Fin (repS3Fusion u v w)), μ₁ = μ₂ :=
    fun {u v w} μ₁ μ₂ ↦ Fin.ext (by have := repS3Fusion_le_one u v w; omega)
  have h := hP a b c e f x y z w ⟨0, hi⟩ ⟨0, hj⟩ ⟨0, hk⟩ ⟨0, hl'⟩ ⟨0, hμ⟩ ⟨0, hν⟩
  have hLHS : (∑ v : Fin 3, ∑ n : Fin (M v w y), ∑ η : Fin (repS3Fusion a b v),
        ∑ χ' : Fin (repS3Fusion v c e),
        L a b w y ⟨z, ⟨0, hi⟩, ⟨0, hj⟩⟩ ⟨v, n, η⟩ *
          L v c x y ⟨w, n, ⟨0, hk⟩⟩ ⟨e, ⟨0, hl'⟩, χ'⟩ *
          repS3FSymbols a b c e ⟨v, η, χ'⟩ ⟨f, ⟨0, hμ⟩, ⟨0, hν⟩⟩) =
      ∑ v : Fin 3, if hv : 0 < M v w y ∧ 0 < repS3Fusion a b v ∧ 0 < repS3Fusion v c e then
        L a b w y ⟨z, ⟨0, hi⟩, ⟨0, hj⟩⟩ ⟨v, ⟨0, hv.1⟩, ⟨0, hv.2.1⟩⟩ *
          L v c x y ⟨w, ⟨0, hv.1⟩, ⟨0, hk⟩⟩ ⟨e, ⟨0, hl'⟩, ⟨0, hv.2.2⟩⟩ *
          ((repS3FInt a b c e v f : ℂ) / 2) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : 0 < M v w y ∧ 0 < repS3Fusion a b v ∧ 0 < repS3Fusion v c e
    · rw [dite_eq_left hv,
        Finset.sum_eq_single ⟨0, hv.1⟩ (fun n _ hn ↦ (hn (hsubM n _)).elim) (by simp),
        Finset.sum_eq_single ⟨0, hv.2.1⟩ (fun η _ hη ↦ (hη (hsubN η _)).elim) (by simp),
        Finset.sum_eq_single ⟨0, hv.2.2⟩ (fun χ' _ hχ ↦ (hχ (hsubN χ' _)).elim) (by simp),
        repS3FSymbols_eq_int_div_two]
    · rw [dite_eq_right hv]
      exact Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun η _ ↦
        Finset.sum_eq_zero fun χ' _ ↦ (hv ⟨Nat.pos_of_ne_zero (Fin.pos n).ne',
          Nat.pos_of_ne_zero (Fin.pos η).ne', Nat.pos_of_ne_zero (Fin.pos χ').ne'⟩).elim
  have hRHS : (∑ l : Fin (M f x z),
        L b c x z ⟨w, ⟨0, hj⟩, ⟨0, hk⟩⟩ ⟨f, l, ⟨0, hμ⟩⟩ *
          L a f x y ⟨z, ⟨0, hi⟩, l⟩ ⟨e, ⟨0, hl'⟩, ⟨0, hν⟩⟩) =
      if hf : 0 < M f x z then
        L b c x z ⟨w, ⟨0, hj⟩, ⟨0, hk⟩⟩ ⟨f, ⟨0, hf⟩, ⟨0, hμ⟩⟩ *
          L a f x y ⟨z, ⟨0, hi⟩, ⟨0, hf⟩⟩ ⟨e, ⟨0, hl'⟩, ⟨0, hν⟩⟩
      else 0 := by
    by_cases hf : 0 < M f x z
    · rw [dite_eq_left hf,
        Finset.sum_eq_single ⟨0, hf⟩ (fun l _ hl ↦ (hl (hsubM l _)).elim) (by simp)]
    · rw [dite_eq_right hf]
      exact Finset.sum_eq_zero fun l _ ↦ (hf (Nat.pos_of_ne_zero (Fin.pos l).ne')).elim
  rw [← hLHS, ← hRHS]; exact h

/-- Nonvanishing of the unique entry in any `1 × 1` block of an invertible `Rep(S₃)` `L`-symbol
on a multiplicity-free module `M`. -/
theorem repS3Entry_ne_zero_of_unique {s : ℕ} {M : Fin 3 → Fin s → Fin s → ℕ}
    (hM1 : ∀ a x y, M a x y ≤ 1) {L : MultiBlockLSymbols repS3Fusion M}
    (hInv : IsInvertibleMultiBlockLSymbol L) {a b : Fin 3} {x y z : Fin s} {c : Fin 3}
    (hi : 0 < M a z y) (hj : 0 < M b x z) (hk : 0 < M c x y) (hμ : 0 < repS3Fusion a b c)
    (huniqZ : ∀ z' : Fin s, 0 < M a z' y → 0 < M b x z' → z' = z)
    (huniqC : ∀ c' : Fin 3, 0 < M c' x y → 0 < repS3Fusion a b c' → c' = c) :
    L a b x y ⟨z, ⟨0, hi⟩, ⟨0, hj⟩⟩ ⟨c, ⟨0, hk⟩, ⟨0, hμ⟩⟩ ≠ 0 := by
  obtain ⟨K, hLK, _⟩ := hInv a b x y
  have hsubP : Subsingleton (SequentialActionMultiplicity M a b x y) := ⟨fun p₁ p₂ ↦ by
    rcases p₁ with ⟨z₁, i₁, j₁⟩; rcases p₂ with ⟨z₂, i₂, j₂⟩
    have hz1 := huniqZ z₁ (Nat.pos_of_ne_zero (Fin.pos i₁).ne')
      (Nat.pos_of_ne_zero (Fin.pos j₁).ne')
    have hz2 := huniqZ z₂ (Nat.pos_of_ne_zero (Fin.pos i₂).ne')
      (Nat.pos_of_ne_zero (Fin.pos j₂).ne')
    subst z₁; subst z₂
    have hi' : i₁ = i₂ := Fin.ext (by have := hM1 a z y; omega)
    have hj' : j₁ = j₂ := Fin.ext (by have := hM1 b x z; omega)
    subst hi'; subst hj'; rfl⟩
  have hsubQ : Subsingleton (FusionActionMultiplicity repS3Fusion M a b x y) := ⟨fun q₁ q₂ ↦ by
    rcases q₁ with ⟨c₁, k₁, μ₁⟩; rcases q₂ with ⟨c₂, k₂, μ₂⟩
    have hc1 := huniqC c₁ (Nat.pos_of_ne_zero (Fin.pos k₁).ne')
      (Nat.pos_of_ne_zero (Fin.pos μ₁).ne')
    have hc2 := huniqC c₂ (Nat.pos_of_ne_zero (Fin.pos k₂).ne')
      (Nat.pos_of_ne_zero (Fin.pos μ₂).ne')
    subst c₁; subst c₂
    have hk' : k₁ = k₂ := Fin.ext (by have := hM1 c x y; omega)
    have hμ' : μ₁ = μ₂ := Fin.ext (by have := repS3Fusion_le_one a b c; omega)
    subst hk'; subst hμ'; rfl⟩
  exact entry_ne_zero_of_mul_eq_one_subsingleton hLK _ _

/-- A scalar `GL`-gauge with `g 0 x x = 1` preserves unit normalization of any multiplicity-free
`Rep(S₃)` `L`-symbol family. -/
theorem repS3UnitNormalized_regauge_scalar {s : ℕ} {M : Fin 3 → Fin s → Fin s → ℕ}
    (hM1 : ∀ a x y, M a x y ≤ 1) (hMe : ∀ x y : Fin s, M 0 x y = if x = y then 1 else 0)
    (g : Fin 3 → Fin s → Fin s → ℂ) (hg : ∀ a x y, g a x y ≠ 0) (hg0 : ∀ x, g 0 x x = 1)
    {L : MultiBlockLSymbols repS3Fusion M}
    (hUL : ∀ b x y p q, L 0 b x y p q = 1) (hUR : ∀ a x y p q, L a 0 x y p q = 1) :
    (∀ b x y p q,
      regaugeMultiBlockLSymbols (scalarMultiBlockGauge hM1 g hg) L 0 b x y p q = 1) ∧
    (∀ a x y p q,
      regaugeMultiBlockLSymbols (scalarMultiBlockGauge hM1 g hg) L a 0 x y p q = 1) := by
  refine ⟨fun b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ ↦ ?_, fun a x y ⟨z, i, j⟩ ⟨c, k, μ⟩ ↦ ?_⟩
  · have hz : z = y := by
      have hi : 0 < M 0 z y := Nat.pos_of_ne_zero (Fin.pos i).ne'
      rw [hMe] at hi; by_contra hne; simp [hne] at hi
    have hc : c = b := by
      have hμ : 0 < repS3Fusion 0 b c := Nat.pos_of_ne_zero (Fin.pos μ).ne'
      rw [(isFusionRing_repS3Fusion.isFusionUnit b c).1] at hμ; by_contra hne; simp [hne] at hμ
    subst z; subst c
    refine (regaugeMultiBlockLSymbols_scalarMultiBlockGauge (Nf := fun u v w ↦ repS3Fusion u v w)
      hM1 g hg L 0 b x y ⟨y, i, j⟩ ⟨b, k, μ⟩).trans ?_
    dsimp only; rw [hUL, hg0 y, one_mul, mul_inv_cancel₀ (hg b x y), one_mul]
  · have hz : z = x := by
      have hj : 0 < M 0 x z := Nat.pos_of_ne_zero (Fin.pos j).ne'
      rw [hMe] at hj; by_contra hne; simp [Ne.symm hne] at hj
    have hc : c = a := by
      have hμ : 0 < repS3Fusion a 0 c := Nat.pos_of_ne_zero (Fin.pos μ).ne'
      rw [(isFusionRing_repS3Fusion.isFusionUnit a c).2] at hμ; by_contra hne; simp [hne] at hμ
    subst z; subst c
    refine (regaugeMultiBlockLSymbols_scalarMultiBlockGauge (Nf := fun u v w ↦ repS3Fusion u v w)
      hM1 g hg L a 0 x y ⟨x, i, j⟩ ⟨a, k, μ⟩).trans ?_
    dsimp only; rw [hUR, hg0 x, mul_one, mul_one, mul_inv_cancel₀ (hg a x y)]

end RepS3MFHelpers

/-! ### Subgroup `H = ℤ₂` (`repS3Z2`) -/

section RepS3Z2Uniqueness

private theorem z2_hMe : ∀ x y : Fin 2, repS3Z2 0 x y = if x = y then 1 else 0 :=
  show ∀ x y, (id repS3Z2 : Fin 3 → Fin 2 → Fin 2 → ℕ) 0 x y = if x = y then 1 else 0 by
    decide +kernel

private def z2E (L : MultiBlockLSymbols repS3Fusion repS3Z2) (a b : Fin 3) (x y z : Fin 2)
    (c : Fin 3) (hi : 0 < repS3Z2 a z y := by decide) (hj : 0 < repS3Z2 b x z := by decide)
    (hk : 0 < repS3Z2 c x y := by decide) (hμ : 0 < repS3Fusion a b c := by decide) : ℂ :=
  L a b x y ⟨z, ⟨0, hi⟩, ⟨0, hj⟩⟩ ⟨c, ⟨0, hk⟩, ⟨0, hμ⟩⟩

private theorem z2_regauge (g : Fin 3 → Fin 2 → Fin 2 → ℂ) (hg : ∀ a x y, g a x y ≠ 0)
    (L : MultiBlockLSymbols repS3Fusion repS3Z2) (a b : Fin 3) (x y z : Fin 2) (c : Fin 3)
    (hi : 0 < repS3Z2 a z y) (hj : 0 < repS3Z2 b x z)
    (hk : 0 < repS3Z2 c x y) (hμ : 0 < repS3Fusion a b c) :
    z2E (regaugeMultiBlockLSymbols (scalarMultiBlockGauge repS3Z2_le_one g hg) L)
      a b x y z c hi hj hk hμ =
    g a z y * g b x z * (g c x y)⁻¹ * z2E L a b x y z c hi hj hk hμ :=
  regaugeMultiBlockLSymbols_scalarMultiBlockGauge (Nf := fun u v w ↦ repS3Fusion u v w)
    repS3Z2_le_one g hg L a b x y _ _

private theorem z2_pent {L : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hP : MultiBlockCoupledPentagon repS3FSymbols L) (a b c e f : Fin 3) (x y z w : Fin 2)
    (hi : 0 < repS3Z2 a z y := by decide) (hj : 0 < repS3Z2 b w z := by decide)
    (hk : 0 < repS3Z2 c x w := by decide) (hl' : 0 < repS3Z2 e x y := by decide)
    (hμ : 0 < repS3Fusion b c f := by decide) (hν : 0 < repS3Fusion a f e := by decide) :
    (∑ v : Fin 3, if hv : 0 < repS3Z2 v w y ∧ 0 < repS3Fusion a b v ∧ 0 < repS3Fusion v c e then
        z2E L a b w y z v hi hj hv.1 hv.2.1 * z2E L v c x y w e hv.1 hk hl' hv.2.2 *
          ((repS3FInt a b c e v f : ℂ) / 2) else 0) =
      if hf : 0 < repS3Z2 f x z then
        z2E L b c x z w f hj hk hf hμ * z2E L a f x y z e hi hf hl' hν
      else 0 :=
  repS3MultiBlockCoupledPentagon_of_le_one repS3Z2_le_one hP a b c e f x y z w hi hj hk hl' hμ hν

private theorem z2_step1_normalize_22 {L₀ : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hU0L : ∀ b x y p q, L₀ 0 b x y p q = 1) (hU0R : ∀ a x y p q, L₀ a 0 x y p q = 1) :
    ∃ L₁ : MultiBlockLSymbols repS3Fusion repS3Z2,
      L₁ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols ∧ MultiBlockLSymbolGaugeEquiv L₁ L₀ ∧
      (∀ b x y p q, L₁ 0 b x y p q = 1) ∧ (∀ a x y p q, L₁ a 0 x y p q = 1) ∧
      z2E L₁ 2 2 0 0 1 0 = 1 ∧ z2E L₁ 2 2 1 1 0 0 = 1 := by
  have hMe := z2_hMe
  have hU0L' : ∀ b x y z c hi hj hk hμ, z2E L₀ 0 b x y z c hi hj hk hμ = 1 :=
    fun b x y _ _ _ _ _ _ ↦ hU0L b x y _ _
  have hU0R' : ∀ a x y z c hi hj hk hμ, z2E L₀ a 0 x y z c hi hj hk hμ = 1 :=
    fun a x y _ _ _ _ _ _ ↦ hU0R a x y _ _
  have h22_eq : z2E L₀ 2 2 1 1 0 0 = z2E L₀ 2 2 0 0 1 0 := by
    have h := z2_pent hL₀.2 2 2 2 2 0 0 1 0 1; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, hU0L', hU0R'] using h
  have h22_ne : z2E L₀ 2 2 0 0 1 0 ≠ 0 :=
    repS3Entry_ne_zero_of_unique repS3Z2_le_one hL₀.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  let g₁ : Fin 3 → Fin 2 → Fin 2 → ℂ := fun a x y ↦
    if a = 2 ∧ x = 1 ∧ y = 0 then (z2E L₀ 2 2 0 0 1 0)⁻¹ else 1
  have hg₁ : ∀ a x y, g₁ a x y ≠ 0 := fun a x y ↦ by
    dsimp [g₁]; split_ifs
    · exact inv_ne_zero h22_ne
    · exact one_ne_zero
  let G₁ := scalarMultiBlockGauge repS3Z2_le_one g₁ hg₁
  obtain ⟨hU1L, hU1R⟩ :=
    repS3UnitNormalized_regauge_scalar repS3Z2_le_one hMe g₁ hg₁ (fun _ ↦ by simp [g₁]) hU0L hU0R
  refine ⟨regaugeMultiBlockLSymbols G₁ L₀,
    multiBlockCoupledPentagon_regauge_invariant repS3FSymbols G₁ L₀ hL₀, ⟨G₁, rfl⟩,
    hU1L, hU1R, ?_, ?_⟩
  · rw [z2_regauge]; simp [g₁, inv_mul_cancel₀ h22_ne]
  · rw [z2_regauge, h22_eq]; simp [g₁, inv_mul_cancel₀ h22_ne]

private theorem z2_step2_normalize_12_21 {L₁ : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hL₁ : L₁ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hU1L : ∀ b x y p q, L₁ 0 b x y p q = 1) (hU1R : ∀ a x y p q, L₁ a 0 x y p q = 1)
    (h1_22_00 : z2E L₁ 2 2 0 0 1 0 = 1) (h1_22_11 : z2E L₁ 2 2 1 1 0 0 = 1) :
    ∃ L₂ : MultiBlockLSymbols repS3Fusion repS3Z2,
      L₂ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols ∧ MultiBlockLSymbolGaugeEquiv L₂ L₁ ∧
      (∀ b x y p q, L₂ 0 b x y p q = 1) ∧ (∀ a x y p q, L₂ a 0 x y p q = 1) ∧
      z2E L₂ 2 2 0 0 1 0 = 1 ∧ z2E L₂ 2 2 1 1 0 0 = 1 ∧
      z2E L₂ 1 2 0 0 1 1 = 1 ∧ z2E L₂ 2 1 0 0 1 1 = 1 ∧ z2E L₂ 1 2 0 1 1 1 = 1 := by
  have hMe := z2_hMe
  have h12_00_ne : z2E L₁ 1 2 0 0 1 1 ≠ 0 :=
    repS3Entry_ne_zero_of_unique repS3Z2_le_one hL₁.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h21_00_ne : z2E L₁ 2 1 0 0 1 1 ≠ 0 :=
    repS3Entry_ne_zero_of_unique repS3Z2_le_one hL₁.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h12_01_ne : z2E L₁ 1 2 0 1 1 1 ≠ 0 :=
    repS3Entry_ne_zero_of_unique repS3Z2_le_one hL₁.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  let g₂ : Fin 3 → Fin 2 → Fin 2 → ℂ := fun a x y ↦
    if a = 1 then
      if x = 1 ∧ y = 0 then (z2E L₁ 1 2 0 0 1 1)⁻¹
      else if x = 0 ∧ y = 1 then (z2E L₁ 2 1 0 0 1 1)⁻¹
      else if x = 1 ∧ y = 1 then (z2E L₁ 2 1 0 0 1 1)⁻¹ * (z2E L₁ 1 2 0 1 1 1)⁻¹
      else 1
    else 1
  have hg₂ : ∀ a x y, g₂ a x y ≠ 0 := fun a x y ↦ by
    dsimp [g₂]; split_ifs
    · exact inv_ne_zero h12_00_ne
    · exact inv_ne_zero h21_00_ne
    · exact mul_ne_zero (inv_ne_zero h21_00_ne) (inv_ne_zero h12_01_ne)
    · exact one_ne_zero
    · exact one_ne_zero
  let G₂ := scalarMultiBlockGauge repS3Z2_le_one g₂ hg₂
  obtain ⟨hU2L, hU2R⟩ :=
    repS3UnitNormalized_regauge_scalar repS3Z2_le_one hMe g₂ hg₂ (fun _ ↦ by simp [g₂]) hU1L hU1R
  refine ⟨regaugeMultiBlockLSymbols G₂ L₁,
    multiBlockCoupledPentagon_regauge_invariant repS3FSymbols G₂ L₁ hL₁, ⟨G₂, rfl⟩,
    hU2L, hU2R, ?_, ?_, ?_, ?_, ?_⟩
  · rw [z2_regauge, h1_22_00]; simp [g₂]
  · rw [z2_regauge, h1_22_11]; simp [g₂]
  · rw [z2_regauge]; simp [g₂, inv_mul_cancel₀ h12_00_ne]
  · rw [z2_regauge]; simp [g₂, inv_mul_cancel₀ h21_00_ne]
  · rw [z2_regauge]; simp only [g₂]; norm_num; field_simp [h21_00_ne, h12_01_ne]

/-- The components with both labels `1` in terms of the two free parameters `a` and `b`. -/
private theorem z2E_one_one_eq {L : MultiBlockLSymbols repS3Fusion repS3Z2} {a b : ℂ}
    (h00_00 : z2E L 1 1 0 0 0 0 = a) (h00_01 : z2E L 1 1 0 0 0 1 = b)
    (h00_10 : z2E L 1 1 0 0 1 0 = -a) (h00_11 : z2E L 1 1 0 0 1 1 = b)
    (h01_01 : z2E L 1 1 0 1 0 1 = -b) (h01_02 : z2E L 1 1 0 1 0 2 = a)
    (h01_11 : z2E L 1 1 0 1 1 1 = -b) (h01_12 : z2E L 1 1 0 1 1 2 = -a)
    (h10_01 : z2E L 1 1 1 0 0 1 = -b) (h10_02 : z2E L 1 1 1 0 0 2 = -a)
    (h10_11 : z2E L 1 1 1 0 1 1 = -b) (h10_12 : z2E L 1 1 1 0 1 2 = a)
    (h11_00 : z2E L 1 1 1 1 0 0 = -a) (h11_01 : z2E L 1 1 1 1 0 1 = b)
    (h11_10 : z2E L 1 1 1 1 1 0 = a) (h11_11 : z2E L 1 1 1 1 1 1 = b)
    (x y z : Fin 2) (c : Fin 3) (hi : 0 < repS3Z2 1 z y) (hj : 0 < repS3Z2 1 x z)
    (hk : 0 < repS3Z2 c x y) (hμ : 0 < repS3Fusion 1 1 c) :
    z2E L 1 1 x y z c hi hj hk hμ =
      if c = 1 then (if x = y then b else -b)
      else (if x = 0 then 1 else -1) * (if z = 0 then 1 else -1) * a := by
  rcases fin2_eq x with rfl | rfl <;> rcases fin2_eq y with rfl | rfl <;>
    rcases fin2_eq z with rfl | rfl <;> rcases fin3_eq c with rfl | rfl | rfl
  · simpa using h00_00
  · simpa using h00_01
  · exact absurd hk (by decide)
  · simpa using h00_10
  · simpa using h00_11
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · simpa using h01_01
  · simpa using h01_02
  · exact absurd hk (by decide)
  · simpa using h01_11
  · simpa using h01_12
  · exact absurd hk (by decide)
  · simpa using h10_01
  · simpa using h10_02
  · exact absurd hk (by decide)
  · simpa using h10_11
  · simpa using h10_12
  · simpa using h11_00
  · simpa using h11_01
  · exact absurd hk (by decide)
  · simpa using h11_10
  · simpa using h11_11
  · exact absurd hk (by decide)

private theorem z2E_one_two_eq_one {L : MultiBlockLSymbols repS3Fusion repS3Z2}
    (h2_12_00 : z2E L 1 2 0 0 1 1 = 1) (h2_12_01 : z2E L 1 2 0 1 1 1 = 1)
    (h2_12_10 : z2E L 1 2 1 0 0 1 = 1) (h2_12_11 : z2E L 1 2 1 1 0 1 = 1)
    (x y z : Fin 2) (hi : 0 < repS3Z2 1 z y) (hj : 0 < repS3Z2 2 x z)
    (hk : 0 < repS3Z2 1 x y) (hμ : 0 < repS3Fusion 1 2 1) :
    z2E L 1 2 x y z 1 hi hj hk hμ = 1 := by
  rcases fin2_eq x with rfl | rfl <;> rcases fin2_eq y with rfl | rfl <;>
    rcases fin2_eq z with rfl | rfl
  · exact absurd hj (by decide)
  · exact h2_12_00
  · exact absurd hj (by decide)
  · exact h2_12_01
  · exact h2_12_10
  · exact absurd hj (by decide)
  · exact h2_12_11
  · exact absurd hj (by decide)

private theorem z2E_two_one_eq_one {L : MultiBlockLSymbols repS3Fusion repS3Z2}
    (h2_21_00 : z2E L 2 1 0 0 1 1 = 1) (h2_21_01 : z2E L 2 1 0 1 0 1 = 1)
    (h2_21_10 : z2E L 2 1 1 0 1 1 = 1) (h2_21_11 : z2E L 2 1 1 1 0 1 = 1)
    (x y z : Fin 2) (hi : 0 < repS3Z2 2 z y) (hj : 0 < repS3Z2 1 x z)
    (hk : 0 < repS3Z2 1 x y) (hμ : 0 < repS3Fusion 2 1 1) :
    z2E L 2 1 x y z 1 hi hj hk hμ = 1 := by
  rcases fin2_eq x with rfl | rfl <;> rcases fin2_eq y with rfl | rfl <;>
    rcases fin2_eq z with rfl | rfl
  · exact absurd hi (by decide)
  · exact h2_21_00
  · exact h2_21_01
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact h2_21_10
  · exact h2_21_11
  · exact absurd hi (by decide)

private theorem z2_step3_solve {L₂ : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hL₂ : L₂ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hU2L : ∀ b x y p q, L₂ 0 b x y p q = 1) (hU2R : ∀ a x y p q, L₂ a 0 x y p q = 1)
    (h2_22_00 : z2E L₂ 2 2 0 0 1 0 = 1) (h2_22_11 : z2E L₂ 2 2 1 1 0 0 = 1)
    (h2_12_00 : z2E L₂ 1 2 0 0 1 1 = 1) (h2_21_00 : z2E L₂ 2 1 0 0 1 1 = 1)
    (h2_12_01 : z2E L₂ 1 2 0 1 1 1 = 1) :
    z2E L₂ 1 2 1 0 0 1 = 1 ∧ z2E L₂ 1 2 1 1 0 1 = 1 ∧ z2E L₂ 2 1 0 1 0 1 = 1 ∧
      z2E L₂ 2 1 1 1 0 1 = 1 ∧ z2E L₂ 2 1 1 0 1 1 = 1 := by
  have hU2L' : ∀ b x y z c hi hj hk hμ, z2E L₂ 0 b x y z c hi hj hk hμ = 1 :=
    fun b x y _ _ _ _ _ _ ↦ hU2L b x y _ _
  have hU2R' : ∀ a x y z c hi hj hk hμ, z2E L₂ a 0 x y z c hi hj hk hμ = 1 :=
    fun a x y _ _ _ _ _ _ ↦ hU2R a x y _ _
  have h2_12_10 : z2E L₂ 1 2 1 0 0 1 = 1 := by
    have h := z2_pent hL₂.2 1 2 2 1 0 1 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_00, h2_22_11, hU2R'] using h
  have h2_12_11 : z2E L₂ 1 2 1 1 0 1 = 1 := by
    have h := z2_pent hL₂.2 1 2 2 1 0 1 1 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_01, h2_22_11, hU2R'] using h
  have h2_21_01 : z2E L₂ 2 1 0 1 0 1 = 1 := by
    have h := z2_pent hL₂.2 2 2 1 1 1 0 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_22_00, h2_21_00, hU2L'] using h.symm
  have h2_21_11 : z2E L₂ 2 1 1 1 0 1 = 1 := by
    have h := z2_pent hL₂.2 2 1 2 1 1 0 1 0 1; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_01, h2_12_00, h2_21_01] using h
  have h2_21_10 : z2E L₂ 2 1 1 0 1 1 = 1 := by
    have h := z2_pent hL₂.2 2 2 1 1 1 1 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_22_00, h2_21_11, hU2L'] using h.symm
  exact ⟨h2_12_10, h2_12_11, h2_21_01, h2_21_11, h2_21_10⟩

private theorem z2_step3_mixed {L₂ : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hL₂ : L₂ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hU2L : ∀ b x y p q, L₂ 0 b x y p q = 1) (hU2R : ∀ a x y p q, L₂ a 0 x y p q = 1)
    (h2_22_00 : z2E L₂ 2 2 0 0 1 0 = 1) (h2_22_11 : z2E L₂ 2 2 1 1 0 0 = 1)
    (h2_12_00 : z2E L₂ 1 2 0 0 1 1 = 1) (h2_21_00 : z2E L₂ 2 1 0 0 1 1 = 1)
    (h2_12_01 : z2E L₂ 1 2 0 1 1 1 = 1) :
    z2E L₂ 1 2 1 0 0 1 = 1 ∧ z2E L₂ 1 2 1 1 0 1 = 1 ∧ z2E L₂ 2 1 0 1 0 1 = 1 ∧
      z2E L₂ 2 1 1 1 0 1 = 1 ∧ z2E L₂ 2 1 1 0 1 1 = 1 := by
  have hU2L' : ∀ b x y z c hi hj hk hμ, z2E L₂ 0 b x y z c hi hj hk hμ = 1 :=
    fun b x y _ _ _ _ _ _ ↦ hU2L b x y _ _
  have hU2R' : ∀ a x y z c hi hj hk hμ, z2E L₂ a 0 x y z c hi hj hk hμ = 1 :=
    fun a x y _ _ _ _ _ _ ↦ hU2R a x y _ _
  have h2_12_10 : z2E L₂ 1 2 1 0 0 1 = 1 := by
    have h := z2_pent hL₂.2 1 2 2 1 0 1 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_00, h2_22_11, hU2R'] using h
  have h2_12_11 : z2E L₂ 1 2 1 1 0 1 = 1 := by
    have h := z2_pent hL₂.2 1 2 2 1 0 1 1 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_01, h2_22_11, hU2R'] using h
  have h2_21_01 : z2E L₂ 2 1 0 1 0 1 = 1 := by
    have h := z2_pent hL₂.2 2 2 1 1 1 0 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_22_00, h2_21_00, hU2L'] using h.symm
  have h2_21_11 : z2E L₂ 2 1 1 1 0 1 = 1 := by
    have h := z2_pent hL₂.2 2 1 2 1 1 0 1 0 1; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_01, h2_12_00, h2_21_01] using h
  have h2_21_10 : z2E L₂ 2 1 1 0 1 1 = 1 := by
    have h := z2_pent hL₂.2 2 2 1 1 1 1 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_22_00, h2_21_11, hU2L'] using h.symm
  exact ⟨h2_12_10, h2_12_11, h2_21_01, h2_21_11, h2_21_10⟩

private theorem z2_step3_pi {L₂ : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hL₂ : L₂ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hU2L : ∀ b x y p q, L₂ 0 b x y p q = 1) (hU2R : ∀ a x y p q, L₂ a 0 x y p q = 1)
    (h2_22_00 : z2E L₂ 2 2 0 0 1 0 = 1) (h2_22_11 : z2E L₂ 2 2 1 1 0 0 = 1)
    (h2_12_00 : z2E L₂ 1 2 0 0 1 1 = 1) (h2_21_00 : z2E L₂ 2 1 0 0 1 1 = 1)
    (h2_12_01 : z2E L₂ 1 2 0 1 1 1 = 1) :
    ∃ a b : ℂ, b ≠ 0 ∧ a = 2 * b ^ 2 ∧
      ∀ (x y z : Fin 2) (c : Fin 3) (hi : 0 < repS3Z2 1 z y) (hj : 0 < repS3Z2 1 x z)
        (hk : 0 < repS3Z2 c x y) (hμ : 0 < repS3Fusion 1 1 c),
        z2E L₂ 1 1 x y z c hi hj hk hμ =
          if c = 1 then (if x = y then b else -b)
          else (if x = 0 then 1 else -1) * (if z = 0 then 1 else -1) * a := by
  have hU2L' : ∀ b x y z c hi hj hk hμ, z2E L₂ 0 b x y z c hi hj hk hμ = 1 :=
    fun b x y _ _ _ _ _ _ ↦ hU2L b x y _ _
  have hU2R' : ∀ a x y z c hi hj hk hμ, z2E L₂ a 0 x y z c hi hj hk hμ = 1 :=
    fun a x y _ _ _ _ _ _ ↦ hU2R a x y _ _
  obtain ⟨-, -, h2_21_01, h2_21_11, h2_21_10⟩ :=
    z2_step3_mixed hL₂ hU2L hU2R h2_22_00 h2_22_11 h2_12_00 h2_21_00 h2_12_01
  let a : ℂ := z2E L₂ 1 1 0 0 0 0
  let b : ℂ := z2E L₂ 1 1 0 0 0 1
  have h00_10 : z2E L₂ 1 1 0 0 1 0 = -a := by
    have h := z2_pent hL₂.2 1 2 1 0 1 0 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_00, h2_21_01, a] using h.symm
  have h00_11 : z2E L₂ 1 1 0 0 1 1 = b := by
    have h := z2_pent hL₂.2 1 2 1 1 1 0 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_00, h2_21_01, b] using h.symm
  have h01_01 : z2E L₂ 1 1 0 1 0 1 = -b := by
    have h := z2_pent hL₂.2 2 1 1 1 1 0 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_21_00, b] using h.symm
  have h01_11 : z2E L₂ 1 1 0 1 1 1 = -b := by
    have h := z2_pent hL₂.2 1 2 1 1 1 0 1 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_01, h2_21_01, h01_01] using h.symm
  have h01_02 : z2E L₂ 1 1 0 1 0 2 = a := by
    have h := z2_pent hL₂.2 2 1 1 0 2 0 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_21_00, h2_22_00, a] using h.symm
  have h01_12 : z2E L₂ 1 1 0 1 1 2 = -a := by
    have h := z2_pent hL₂.2 2 1 1 0 2 0 0 1 1; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_21_10, h2_22_00, h00_10] using h.symm
  have h10_02 : z2E L₂ 1 1 1 0 0 2 = -a := by
    have h := z2_pent hL₂.2 1 1 2 0 1 0 0 0 1; rw [Fin.sum_univ_three] at h
    have h' : -z2E L₂ 1 1 1 0 0 2 = a := by
      simpa [repS3FInt, repS3Z2, repS3Fusion, h2_22_00, h2_12_00, a] using h
    linear_combination -h'
  have h10_12 : z2E L₂ 1 1 1 0 1 2 = a := by
    have h := z2_pent hL₂.2 1 1 2 0 1 0 0 1 1; rw [Fin.sum_univ_three] at h
    have h' : -z2E L₂ 1 1 1 0 1 2 = -a := by
      simpa [repS3FInt, repS3Z2, repS3Fusion, h2_22_00, h2_12_01, h00_10] using h
    linear_combination -h'
  have h10_01 : z2E L₂ 1 1 1 0 0 1 = -b := by
    have h := z2_pent hL₂.2 1 1 2 1 1 0 0 0 1; rw [Fin.sum_univ_three] at h
    have h' : -z2E L₂ 1 1 1 0 0 1 = b := by
      simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_00, b] using h
    linear_combination -h'
  have h10_11 : z2E L₂ 1 1 1 0 1 1 = -b := by
    have h := z2_pent hL₂.2 1 2 1 1 1 1 0 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_00, h2_21_11, h10_01] using h.symm
  have h11_01 : z2E L₂ 1 1 1 1 0 1 = b := by
    have h := z2_pent hL₂.2 1 1 2 1 1 0 1 0 1; rw [Fin.sum_univ_three] at h
    have h' : -z2E L₂ 1 1 1 1 0 1 = -b := by
      simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_01, h2_12_00, h01_01] using h
    linear_combination -h'
  have h11_11 : z2E L₂ 1 1 1 1 1 1 = b := by
    have h := z2_pent hL₂.2 1 2 1 1 1 1 1 1 0; rw [Fin.sum_univ_three] at h
    simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_01, h2_21_11, h11_01] using h.symm
  have h11_00 : z2E L₂ 1 1 1 1 0 0 = -a := by
    have h := z2_pent hL₂.2 1 1 2 2 1 0 1 0 1; rw [Fin.sum_univ_three] at h
    have h' : -z2E L₂ 1 1 1 1 0 0 = a := by
      simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_00, h01_02, hU2L'] using h
    linear_combination -h'
  have h11_10 : z2E L₂ 1 1 1 1 1 0 = a := by
    have h := z2_pent hL₂.2 1 1 2 2 1 0 1 1 1; rw [Fin.sum_univ_three] at h
    have h' : -z2E L₂ 1 1 1 1 1 0 = -a := by
      simpa [repS3FInt, repS3Z2, repS3Fusion, h2_12_01, h01_12, hU2L'] using h
    linear_combination -h'
  have hb_ne : b ≠ 0 := by
    intro hb0
    obtain ⟨K, _, hKL⟩ := hL₂.1 1 1 0 0
    let q1 : FusionActionMultiplicity repS3Fusion repS3Z2 1 1 0 0 :=
      ⟨1, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
    have h1 := congrFun (congrFun hKL q1) q1
    have hzero : (K * L₂ 1 1 0 0) q1 q1 = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rcases fin2_eq z with rfl | rfl
      · have hi : i = ⟨0, by decide⟩ :=
          Fin.ext (by change i.val = 0; have := repS3Z2_le_one 1 0 0; have := i.isLt; omega)
        have hj : j = ⟨0, by decide⟩ :=
          Fin.ext (by change j.val = 0; have := repS3Z2_le_one 1 0 0; have := j.isLt; omega)
        subst hi; subst hj; change K q1 _ * b = 0; rw [hb0, mul_zero]
      · have hi : i = ⟨0, by decide⟩ :=
          Fin.ext (by change i.val = 0; have := repS3Z2_le_one 1 1 0; have := i.isLt; omega)
        have hj : j = ⟨0, by decide⟩ :=
          Fin.ext (by change j.val = 0; have := repS3Z2_le_one 1 0 1; have := j.isLt; omega)
        subst hi; subst hj; change K q1 _ * z2E L₂ 1 1 0 0 1 1 = 0; rw [h00_11, hb0, mul_zero]
    rw [hzero, Matrix.one_apply_eq] at h1; exact zero_ne_one h1
  have hab : a = 2 * b ^ 2 := by
    have h := z2_pent hL₂.2 1 1 1 1 0 0 0 0 0; rw [Fin.sum_univ_three] at h
    have h' : a * (1 / 2) + b * b = a := by
      simpa [repS3FInt, repS3Z2, repS3Fusion, a, b, hU2L', hU2R'] using h
    linear_combination -2 * h'
  let g₃ : Fin 3 → Fin 2 → Fin 2 → ℂ := fun a _ _ ↦ if a = 1 then b⁻¹ else 1
  have hg₃ : ∀ a x y, g₃ a x y ≠ 0 := fun a _ _ ↦ by
    dsimp [g₃]; split_ifs
    · exact inv_ne_zero hb_ne
    · exact one_ne_zero
  let G₃ := scalarMultiBlockGauge repS3Z2_le_one g₃ hg₃
  obtain ⟨hU3L, hU3R⟩ :=
    repS3UnitNormalized_regauge_scalar repS3Z2_le_one hMe g₃ hg₃ (fun _ ↦ by simp [g₃]) hU2L hU2R
  refine (⟨G₃, ?_⟩ : MultiBlockLSymbolGaugeEquiv repS3Z2LSymbol L₂)
  symm
  have hsubM : ∀ {u : Fin 3} {v w : Fin 2} (i₁ i₂ : Fin (repS3Z2 u v w)), i₁ = i₂ :=
    fun {u v w} i₁ i₂ ↦ Fin.ext (by have := repS3Z2_le_one u v w; omega)
  have hsubN : ∀ {u v w : Fin 3} (μ₁ μ₂ : Fin (repS3Fusion u v w)), μ₁ = μ₂ :=
    fun {u v w} μ₁ μ₂ ↦ Fin.ext (by have := repS3Fusion_le_one u v w; omega)
  funext u v x y; ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  have hi : 0 < repS3Z2 u z y := Nat.pos_of_ne_zero (Fin.pos i).ne'
  have hj : 0 < repS3Z2 v x z := Nat.pos_of_ne_zero (Fin.pos j).ne'
  have hk : 0 < repS3Z2 c x y := Nat.pos_of_ne_zero (Fin.pos k).ne'
  have hμ : 0 < repS3Fusion u v c := Nat.pos_of_ne_zero (Fin.pos μ).ne'
  rw [hsubM i ⟨0, hi⟩, hsubM j ⟨0, hj⟩, hsubM k ⟨0, hk⟩, hsubN μ ⟨0, hμ⟩]
  rcases fin3_eq u with rfl | rfl | rfl
  · exact (hU3L v x y _ _).trans (by simp [repS3Z2LSymbol, repS3Z2Int])
  · rcases fin3_eq v with rfl | rfl | rfl
    · exact (hU3R 1 x y _ _).trans (by simp [repS3Z2LSymbol, repS3Z2Int])
    · change z2E (regaugeMultiBlockLSymbols G₃ L₂) 1 1 x y z c hi hj hk hμ =
        (repS3Z2Int 1 1 x y z c : ℂ)
      rw [z2_regauge, z2E_one_one_eq (a := a) (b := b) rfl rfl h00_10 h00_11 h01_01 h01_02 h01_11
        h01_12 h10_01 h10_02 h10_11 h10_12 h11_00 h11_01 h11_10 h11_11, hab]
      by_cases hc : c = 1
      · subst hc; simp only [g₃, repS3Z2Int, ↓reduceIte, and_self]
        split_ifs <;> (field_simp [hb_ne]; norm_num)
      · simp only [g₃, repS3Z2Int, hc, ↓reduceIte, and_self, Int.cast_mul, Int.cast_ofNat]
        split_ifs <;> (norm_num; field_simp [hb_ne])
    · have hc : c = 1 := by rcases fin3_eq c with rfl | rfl | rfl <;>
        first | rfl | exact absurd hμ (by decide)
      subst hc
      change z2E (regaugeMultiBlockLSymbols G₃ L₂) 1 2 x y z 1 hi hj hk hμ =
        (repS3Z2Int 1 2 x y z 1 : ℂ)
      rw [z2_regauge]
      rw [z2E_one_two_eq_one h2_12_00 h2_12_01 h2_12_10 h2_12_11]; simp [g₃, repS3Z2Int, hb_ne]
  · rcases fin3_eq v with rfl | rfl | rfl
    · exact (hU3R 2 x y _ _).trans (by simp [repS3Z2LSymbol, repS3Z2Int])
    · have hc : c = 1 := by rcases fin3_eq c with rfl | rfl | rfl <;>
        first | rfl | exact absurd hμ (by decide)
      subst hc
      change z2E (regaugeMultiBlockLSymbols G₃ L₂) 2 1 x y z 1 hi hj hk hμ =
        (repS3Z2Int 2 1 x y z 1 : ℂ)
      rw [z2_regauge]
      rw [z2E_two_one_eq_one h2_21_00 h2_21_01 h2_21_10 h2_21_11]; simp [g₃, repS3Z2Int, hb_ne]
    · have hc : c = 0 := by rcases fin3_eq c with rfl | rfl | rfl <;>
        first | rfl | exact absurd hμ (by decide)
      subst hc
      change z2E (regaugeMultiBlockLSymbols G₃ L₂) 2 2 x y z 0 hi hj hk hμ =
        (repS3Z2Int 2 2 x y z 0 : ℂ)
      rw [z2_regauge]
      have h22 : z2E L₂ 2 2 x y z 0 hi hj hk hμ = 1 := by
        rcases fin2_eq x with rfl | rfl <;> rcases fin2_eq y with rfl | rfl <;>
          rcases fin2_eq z with rfl | rfl
        · exact absurd hj (by decide)
        · exact h2_22_00
        · exact absurd hj (by decide)
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact absurd hj (by decide)
        · exact h2_22_11
        · exact absurd hj (by decide)
      rw [h22]; simp [g₃, repS3Z2Int]

/-- Every coupled-pentagon `L`-symbol on `repS3Z2` (`H = ℤ₂`) is `GL`-gauge equivalent to
`repS3Z2LSymbol`. Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1943–1957). -/
theorem exists_multiBlockLSymbolGaugeEquiv_repS3Z2
    {L : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hL : L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols) :
    MultiBlockLSymbolGaugeEquiv repS3Z2LSymbol L := by
  have hMe := z2_hMe
  obtain ⟨L₀, hL₀, hEq₀, hU0L, hU0R⟩ :=
    exists_unitNormalized_multiBlockGaugeEquiv isFusionRing_repS3Fusion hMe repS3Z2_le_one
      repS3FSymbols_unit_left repS3FSymbols_unit_right hL
  obtain ⟨L₁, hL₁, hEq₁, hU1L, hU1R, h1_22_00, h1_22_11⟩ :=
    z2_step1_normalize_22 hL₀ hU0L hU0R
  obtain ⟨L₂, hL₂, hEq₂, hU2L, hU2R, h2_22_00, h2_22_11, h2_12_00, h2_21_00, h2_12_01⟩ :=
    z2_step2_normalize_12_21 hL₁ hU1L hU1R h1_22_00 h1_22_11
  have hEq₃ := z2_step3_solve hL₂ hU2L hU2R h2_22_00 h2_22_11 h2_12_00 h2_21_00 h2_12_01
  exact MultiBlockLSymbolGaugeEquiv.trans hEq₃
    (MultiBlockLSymbolGaugeEquiv.trans hEq₂ (MultiBlockLSymbolGaugeEquiv.trans hEq₁ hEq₀))

end RepS3Z2Uniqueness

end MPSTensor.MPOSymmetry
