/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Fibonacci.MultiplicityFreeCoupledPentagon
public import TNLean.MPS.Examples.RepS3.RepS3SubgroupLSymbols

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

@[expose] public section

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
        Fintype.sum_eq_single ⟨0, hv.1⟩ (fun n hn ↦ (hn (hsubM n _)).elim),
        Fintype.sum_eq_single ⟨0, hv.2.1⟩ (fun η hη ↦ (hη (hsubN η _)).elim),
        Fintype.sum_eq_single ⟨0, hv.2.2⟩ (fun χ' hχ ↦ (hχ (hsubN χ' _)).elim),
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
        Fintype.sum_eq_single ⟨0, hf⟩ (fun l hl ↦ (hl (hsubM l _)).elim)]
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

/-- All multiplicities at the position `(a, b; x, y | z, c)` are positive. -/
private abbrev Z2Adm (a b : Fin 3) (x y z : Fin 2) (c : Fin 3) : Prop :=
  0 < repS3Z2 a z y ∧ 0 < repS3Z2 b x z ∧ 0 < repS3Z2 c x y ∧ 0 < repS3Fusion a b c

/-- The entry of `L` at `(a, b; x, y | z, c)`, and `0` where one of the multiplicities vanishes. -/
private def z2E (L : MultiBlockLSymbols repS3Fusion repS3Z2) (a b : Fin 3) (x y z : Fin 2)
    (c : Fin 3) : ℂ :=
  if h : Z2Adm a b x y z c then
    L a b x y ⟨z, ⟨0, h.1⟩, ⟨0, h.2.1⟩⟩ ⟨c, ⟨0, h.2.2.1⟩, ⟨0, h.2.2.2⟩⟩ else 0

private theorem z2E_eq (L : MultiBlockLSymbols repS3Fusion repS3Z2) {a b : Fin 3} {x y z : Fin 2}
    {c : Fin 3} (h : Z2Adm a b x y z c) : z2E L a b x y z c =
      L a b x y ⟨z, ⟨0, h.1⟩, ⟨0, h.2.1⟩⟩ ⟨c, ⟨0, h.2.2.1⟩, ⟨0, h.2.2.2⟩⟩ :=
  dite_eq_left h

private theorem z2E_ne_zero {L : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hInv : IsInvertibleMultiBlockLSymbol L) (a b : Fin 3) (x y z : Fin 2) (c : Fin 3)
    (h : Z2Adm a b x y z c ∧ (∀ z', 0 < repS3Z2 a z' y → 0 < repS3Z2 b x z' → z' = z) ∧
      ∀ c', 0 < repS3Z2 c' x y → 0 < repS3Fusion a b c' → c' = c) :
    z2E L a b x y z c ≠ 0 := by
  rw [z2E_eq L h.1]
  exact repS3Entry_ne_zero_of_unique repS3Z2_le_one hInv _ _ _ _ h.2.1 h.2.2

private theorem z2_regauge (g : Fin 3 → Fin 2 → Fin 2 → ℂ) (hg : ∀ a x y, g a x y ≠ 0)
    (L : MultiBlockLSymbols repS3Fusion repS3Z2) (a b : Fin 3) (x y z : Fin 2) (c : Fin 3) :
    z2E (regaugeMultiBlockLSymbols (scalarMultiBlockGauge repS3Z2_le_one g hg) L) a b x y z c =
      g a z y * g b x z * (g c x y)⁻¹ * z2E L a b x y z c := by
  by_cases h : Z2Adm a b x y z c
  · rw [z2E_eq _ h, z2E_eq _ h]
    exact regaugeMultiBlockLSymbols_scalarMultiBlockGauge (Nf := fun u v w ↦ repS3Fusion u v w)
      repS3Z2_le_one g hg L a b x y _ _
  · rw [z2E, z2E, dite_eq_right h, dite_eq_right h, mul_zero]

/-- The coupled pentagon equation on entries. -/
private theorem z2_pent_sum {L : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hP : MultiBlockCoupledPentagon repS3FSymbols L) (a b c e f : Fin 3) (x y z w : Fin 2)
    (h : (0 < repS3Z2 a z y ∧ 0 < repS3Z2 b w z ∧ 0 < repS3Z2 c x w ∧ 0 < repS3Z2 e x y) ∧
      0 < repS3Fusion b c f ∧ 0 < repS3Fusion a f e) :
    ∑ v : Fin 3, z2E L a b w y z v * z2E L v c x y w e * ((repS3FInt a b c e v f : ℂ) / 2) =
      z2E L b c x z w f * z2E L a f x y z e := by
  obtain ⟨⟨hi, hj, hk, hl⟩, hμ, hν⟩ := h
  have h := repS3MultiBlockCoupledPentagon_of_le_one repS3Z2_le_one hP a b c e f x y z w
    hi hj hk hl hμ hν
  convert h using 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : 0 < repS3Z2 v w y ∧ 0 < repS3Fusion a b v ∧ 0 < repS3Fusion v c e
    · rw [dite_eq_left hv, z2E_eq L ⟨hi, hj, hv.1, hv.2.1⟩, z2E_eq L ⟨hv.1, hk, hl, hv.2.2⟩]
    · rw [dite_eq_right hv]
      by_cases h₁ : Z2Adm a b w y z v
      · rw [show z2E L v c x y w e = 0 from
          dite_eq_right fun h₂ ↦ hv ⟨h₁.2.2.1, h₁.2.2.2, h₂.2.2.2⟩, mul_zero, zero_mul]
      · rw [show z2E L a b w y z v = 0 from dite_eq_right h₁, zero_mul, zero_mul]
  · by_cases hf : 0 < repS3Z2 f x z
    · rw [dite_eq_left hf, z2E_eq L ⟨hj, hk, hf, hμ⟩, z2E_eq L ⟨hi, hf, hl, hν⟩]
    · rw [dite_eq_right hf, show z2E L b c x z w f = 0 from dite_eq_right fun h' ↦ hf h'.2.2.1,
        zero_mul]

/-- The coupled pentagon equation on entries when `v` is the only intermediate label. -/
private theorem z2_pent {L : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hP : MultiBlockCoupledPentagon repS3FSymbols L) (a b c e f v : Fin 3) (x y z w : Fin 2)
    (s : ℤ) (h : ((0 < repS3Z2 a z y ∧ 0 < repS3Z2 b w z ∧ 0 < repS3Z2 c x w ∧
      0 < repS3Z2 e x y) ∧ 0 < repS3Fusion b c f ∧ 0 < repS3Fusion a f e) ∧
      repS3FInt a b c e v f = 2 * s ∧ ∀ v', v' ≠ v → ¬(Z2Adm a b w y z v' ∧ Z2Adm v' c x y w e)) :
    z2E L a b w y z v * z2E L v c x y w e * s = z2E L b c x z w f * z2E L a f x y z e := by
  rw [← z2_pent_sum hP a b c e f x y z w h.1, Finset.sum_eq_single v]
  · rw [h.2.1, Int.cast_mul, Int.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  · intro v' _ hv'
    by_cases h₁ : Z2Adm a b w y z v'
    · rw [show z2E L v' c x y w e = 0 from dite_eq_right fun h₂ ↦ h.2.2 v' hv' ⟨h₁, h₂⟩,
        mul_zero, zero_mul]
    · rw [show z2E L a b w y z v' = 0 from dite_eq_right h₁, zero_mul, zero_mul]
  · exact fun hv ↦ (hv (Finset.mem_univ v)).elim

private theorem z2_hMe : ∀ x y : Fin 2, repS3Z2 0 x y = if x = y then 1 else 0 :=
  fun x y ↦ by revert x y; exact Fin.forall_fin_two.2 ⟨by decide, by decide⟩

private theorem z2_step1_normalize_22 {L₀ : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hU0L : ∀ b x y p q, L₀ 0 b x y p q = 1) (hU0R : ∀ a x y p q, L₀ a 0 x y p q = 1) :
    ∃ L₁ : MultiBlockLSymbols repS3Fusion repS3Z2,
      L₁ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols ∧ MultiBlockLSymbolGaugeEquiv L₁ L₀ ∧
      (∀ b x y p q, L₁ 0 b x y p q = 1) ∧ (∀ a x y p q, L₁ a 0 x y p q = 1) ∧
      z2E L₁ 2 2 0 0 1 0 = 1 ∧ z2E L₁ 2 2 1 1 0 0 = 1 := by
  have h22_eq : z2E L₀ 2 2 1 1 0 0 = z2E L₀ 2 2 0 0 1 0 := by
    have h := z2_pent hL₀.2 2 2 2 2 0 0 0 1 0 1 1 (by decide +kernel)
    rw [(z2E_eq L₀ (by decide +kernel)).trans (hU0L 2 0 1 _ _),
      (z2E_eq L₀ (by decide +kernel)).trans (hU0R 2 0 1 _ _)] at h
    simpa only [Int.cast_one, mul_one] using h
  have h22_ne : z2E L₀ 2 2 0 0 1 0 ≠ 0 := z2E_ne_zero hL₀.1 _ _ _ _ _ _ (by decide +kernel)
  let g₁ : Fin 3 → Fin 2 → Fin 2 → ℂ := fun a x y ↦
    if a = 2 ∧ x = 1 ∧ y = 0 then (z2E L₀ 2 2 0 0 1 0)⁻¹ else 1
  have hg₁ : ∀ a x y, g₁ a x y ≠ 0 := fun a x y ↦ by
    dsimp only [g₁]; split_ifs
    · exact inv_ne_zero h22_ne
    · exact one_ne_zero
  let G₁ := scalarMultiBlockGauge repS3Z2_le_one g₁ hg₁
  obtain ⟨hU1L, hU1R⟩ := repS3UnitNormalized_regauge_scalar repS3Z2_le_one z2_hMe g₁ hg₁
    (fun _ ↦ by simp [g₁]) hU0L hU0R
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
  have h12_00_ne : z2E L₁ 1 2 0 0 1 1 ≠ 0 := z2E_ne_zero hL₁.1 _ _ _ _ _ _ (by decide +kernel)
  have h21_00_ne : z2E L₁ 2 1 0 0 1 1 ≠ 0 := z2E_ne_zero hL₁.1 _ _ _ _ _ _ (by decide +kernel)
  have h12_01_ne : z2E L₁ 1 2 0 1 1 1 ≠ 0 := z2E_ne_zero hL₁.1 _ _ _ _ _ _ (by decide +kernel)
  let g₂ : Fin 3 → Fin 2 → Fin 2 → ℂ := fun a x y ↦
    if a = 1 then
      if x = 1 ∧ y = 0 then (z2E L₁ 1 2 0 0 1 1)⁻¹
      else if x = 0 ∧ y = 1 then (z2E L₁ 2 1 0 0 1 1)⁻¹
      else if x = 1 ∧ y = 1 then (z2E L₁ 2 1 0 0 1 1)⁻¹ * (z2E L₁ 1 2 0 1 1 1)⁻¹
      else 1
    else 1
  have hg₂ : ∀ a x y, g₂ a x y ≠ 0 := fun a x y ↦ by
    dsimp only [g₂]; split_ifs
    · exact inv_ne_zero h12_00_ne
    · exact inv_ne_zero h21_00_ne
    · exact mul_ne_zero (inv_ne_zero h21_00_ne) (inv_ne_zero h12_01_ne)
    · exact one_ne_zero
    · exact one_ne_zero
  let G₂ := scalarMultiBlockGauge repS3Z2_le_one g₂ hg₂
  obtain ⟨hU2L, hU2R⟩ := repS3UnitNormalized_regauge_scalar repS3Z2_le_one z2_hMe g₂ hg₂
    (fun _ ↦ by simp [g₂]) hU1L hU1R
  refine ⟨regaugeMultiBlockLSymbols G₂ L₁,
    multiBlockCoupledPentagon_regauge_invariant repS3FSymbols G₂ L₁ hL₁, ⟨G₂, rfl⟩,
    hU2L, hU2R, ?_, ?_, ?_, ?_, ?_⟩
  · rw [z2_regauge, h1_22_00]; simp [g₂]
  · rw [z2_regauge, h1_22_11]; simp [g₂]
  · rw [z2_regauge]; simp [g₂, inv_mul_cancel₀ h12_00_ne]
  · rw [z2_regauge]; simp [g₂, inv_mul_cancel₀ h21_00_ne]
  · rw [z2_regauge]; simp [g₂]; field_simp

/-- The solution of the coupled pentagon equations in terms of the two parameters
`L(1,1; 0,0 | 0,0)` and `L(1,1; 0,0 | 0,1)`, after normalization. -/
private theorem z2E_solution {L : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hP : MultiBlockCoupledPentagon repS3FSymbols L) (hL : ∀ b x y p q, L 0 b x y p q = 1)
    (hR : ∀ a x y p q, L a 0 x y p q = 1)
    (h22_00 : z2E L 2 2 0 0 1 0 = 1) (h22_11 : z2E L 2 2 1 1 0 0 = 1)
    (h12_00 : z2E L 1 2 0 0 1 1 = 1) (h21_00 : z2E L 2 1 0 0 1 1 = 1)
    (h12_01 : z2E L 1 2 0 1 1 1 = 1) :
    ((z2E L 1 2 1 0 0 1 = 1 ∧ z2E L 1 2 1 1 0 1 = 1) ∧ z2E L 2 1 0 1 0 1 = 1 ∧
      z2E L 2 1 1 0 1 1 = 1 ∧ z2E L 2 1 1 1 0 1 = 1) ∧
    z2E L 1 1 0 0 0 0 = 2 * z2E L 1 1 0 0 0 1 ^ 2 ∧
    ∀ x y z c, Z2Adm 1 1 x y z c → z2E L 1 1 x y z c =
      if c = 1 then (if x = y then z2E L 1 1 0 0 0 1 else -z2E L 1 1 0 0 0 1)
      else (if x = 0 then 1 else -1) * (if z = 0 then 1 else -1) * z2E L 1 1 0 0 0 0 := by
  have uL (b x y z c) (h : Z2Adm 0 b x y z c) : z2E L 0 b x y z c = 1 :=
    (z2E_eq L h).trans (hL b x y _ _)
  have uR (a x y z c) (h : Z2Adm a 0 x y z c) : z2E L a 0 x y z c = 1 :=
    (z2E_eq L h).trans (hR a x y _ _)
  have h12_10 : z2E L 1 2 1 0 0 1 = 1 := by
    simpa [h12_00, h22_11, uR 1 1 0 1 1 (by decide +kernel)] using
      z2_pent hP 1 2 2 1 0 1 1 0 1 0 1 (by decide +kernel)
  have h12_11 : z2E L 1 2 1 1 0 1 = 1 := by
    simpa [h12_01, h22_11, uR 1 1 1 1 1 (by decide +kernel)] using
      z2_pent hP 1 2 2 1 0 1 1 1 1 0 1 (by decide +kernel)
  have h21_01 : z2E L 2 1 0 1 0 1 = 1 := by
    simpa [h22_00, h21_00, uL 1 0 0 0 1 (by decide +kernel)] using
      (z2_pent hP 2 2 1 1 1 0 0 0 1 0 1 (by decide +kernel)).symm
  have h21_11 : z2E L 2 1 1 1 0 1 = 1 := by
    simpa [h12_01, h12_00, h21_01] using z2_pent hP 2 1 2 1 1 1 0 1 0 1 1 (by decide +kernel)
  have h21_10 : z2E L 2 1 1 0 1 1 = 1 := by
    simpa [h22_00, h21_11, uL 1 1 0 0 1 (by decide +kernel)] using
      (z2_pent hP 2 2 1 1 1 0 1 0 1 0 1 (by decide +kernel)).symm
  generalize ha : z2E L 1 1 0 0 0 0 = a
  generalize hb : z2E L 1 1 0 0 0 1 = b
  have h00_10 : z2E L 1 1 0 0 1 0 = -a := by
    simpa [h12_00, h21_01, ha] using
      (z2_pent hP 1 2 1 0 1 1 0 0 1 0 (-1) (by decide +kernel)).symm
  have h00_11 : z2E L 1 1 0 0 1 1 = b := by
    simpa [h12_00, h21_01, hb] using (z2_pent hP 1 2 1 1 1 1 0 0 1 0 1 (by decide +kernel)).symm
  have h01_01 : z2E L 1 1 0 1 0 1 = -b := by
    simpa [h21_00, hb] using (z2_pent hP 2 1 1 1 1 1 0 0 1 0 (-1) (by decide +kernel)).symm
  have h01_11 : z2E L 1 1 0 1 1 1 = -b := by
    simpa [h12_01, h21_01, h01_01] using
      (z2_pent hP 1 2 1 1 1 1 0 1 1 0 1 (by decide +kernel)).symm
  have h01_02 : z2E L 1 1 0 1 0 2 = a := by
    simpa [h21_00, h22_00, ha] using (z2_pent hP 2 1 1 0 2 1 0 0 1 0 1 (by decide +kernel)).symm
  have h01_12 : z2E L 1 1 0 1 1 2 = -a := by
    simpa [h21_10, h22_00, h00_10] using
      (z2_pent hP 2 1 1 0 2 1 0 0 1 1 1 (by decide +kernel)).symm
  have h10_02 : z2E L 1 1 1 0 0 2 = -a := by
    simpa [h22_00, h12_00, ha, neg_eq_iff_eq_neg] using
      z2_pent hP 1 1 2 0 1 2 0 0 0 1 (-1) (by decide +kernel)
  have h10_12 : z2E L 1 1 1 0 1 2 = a := by
    simpa [h22_00, h12_01, h00_10] using z2_pent hP 1 1 2 0 1 2 0 0 1 1 (-1) (by decide +kernel)
  have h10_01 : z2E L 1 1 1 0 0 1 = -b := by
    simpa [h12_00, hb, neg_eq_iff_eq_neg] using
      z2_pent hP 1 1 2 1 1 1 0 0 0 1 (-1) (by decide +kernel)
  have h10_11 : z2E L 1 1 1 0 1 1 = -b := by
    simpa [h12_00, h21_11, h10_01] using
      (z2_pent hP 1 2 1 1 1 1 1 0 1 0 1 (by decide +kernel)).symm
  have h11_01 : z2E L 1 1 1 1 0 1 = b := by
    simpa [h12_01, h12_00, h01_01] using z2_pent hP 1 1 2 1 1 1 0 1 0 1 (-1) (by decide +kernel)
  have h11_11 : z2E L 1 1 1 1 1 1 = b := by
    simpa [h12_01, h21_11, h11_01] using
      (z2_pent hP 1 2 1 1 1 1 1 1 1 0 1 (by decide +kernel)).symm
  have h11_00 : z2E L 1 1 1 1 0 0 = -a := by
    simpa [h12_00, h01_02, uL 2 0 1 1 2 (by decide +kernel), neg_eq_iff_eq_neg] using
      z2_pent hP 1 1 2 2 1 0 0 1 0 1 (-1) (by decide +kernel)
  have h11_10 : z2E L 1 1 1 1 1 0 = a := by
    simpa [h12_01, h01_12, uL 2 0 1 1 2 (by decide +kernel)] using
      z2_pent hP 1 1 2 2 1 0 0 1 1 1 (-1) (by decide +kernel)
  refine ⟨⟨⟨h12_10, h12_11⟩, h21_01, h21_10, h21_11⟩, ?_, fun x y z c h ↦ ?_⟩
  · have h := z2_pent_sum hP 1 1 1 1 0 0 0 0 0 (by decide +kernel)
    rw [Fin.sum_univ_three, ha, hb, uL 1 0 0 0 1 (by decide +kernel),
      uR 1 0 0 0 1 (by decide +kernel), show repS3FInt 1 1 1 1 0 0 = 1 from rfl,
      show repS3FInt 1 1 1 1 1 0 = 2 from rfl,
      show z2E L 1 1 0 0 0 2 = 0 from dite_eq_right (by decide +kernel)] at h
    push_cast at h
    linear_combination -2 * h
  · rcases fin2_eq x with rfl | rfl <;> rcases fin2_eq y with rfl | rfl <;>
      rcases fin2_eq z with rfl | rfl <;> rcases fin3_eq c with rfl | rfl | rfl <;>
      first
      | exact absurd h (by decide +kernel)
      | simp [ha, hb, h00_10, h00_11, h01_01, h01_11, h01_02, h01_12, h10_02, h10_12, h10_01,
          h10_11, h11_01, h11_11, h11_00, h11_10]

/-- The parameter `L(1,1; 0,0 | 0,1)` of an invertible solution does not vanish. -/
private theorem z2E_param_ne_zero {L : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hInv : IsInvertibleMultiBlockLSymbol L)
    (h : z2E L 1 1 0 0 1 1 = z2E L 1 1 0 0 0 1) : z2E L 1 1 0 0 0 1 ≠ 0 := by
  intro hb
  obtain ⟨K, _, hKL⟩ := hInv 1 1 0 0
  let q : FusionActionMultiplicity repS3Fusion repS3Z2 1 1 0 0 :=
    ⟨1, ⟨0, by decide +kernel⟩, ⟨0, by decide +kernel⟩⟩
  have h1 := congrFun (congrFun hKL q) q
  have hL : ∀ p, L 1 1 0 0 p q = 0 := fun ⟨z, i, j⟩ ↦ by
    have hz : z2E L 1 1 0 0 z 1 = 0 := by
      rcases fin2_eq z with rfl | rfl
      · exact hb
      · exact h.trans hb
    have hi : 0 < repS3Z2 1 z 0 := Nat.pos_of_ne_zero (Fin.pos i).ne'
    have hj : 0 < repS3Z2 1 0 z := Nat.pos_of_ne_zero (Fin.pos j).ne'
    rw [z2E_eq L ⟨hi, hj, q.2.1.pos, q.2.2.pos⟩] at hz
    obtain rfl : i = ⟨0, hi⟩ := Fin.ext (by have := repS3Z2_le_one 1 z 0; omega)
    obtain rfl : j = ⟨0, hj⟩ := Fin.ext (by have := repS3Z2_le_one 1 0 z; omega)
    exact hz
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun p _ ↦ by rw [hL p, mul_zero],
    Matrix.one_apply_eq] at h1
  exact zero_ne_one h1

private theorem z2_step3_solve {L₂ : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hL₂ : L₂ ∈ MultiBlockCoupledPentagonLocus repS3FSymbols)
    (hU2L : ∀ b x y p q, L₂ 0 b x y p q = 1) (hU2R : ∀ a x y p q, L₂ a 0 x y p q = 1)
    (h2_22_00 : z2E L₂ 2 2 0 0 1 0 = 1) (h2_22_11 : z2E L₂ 2 2 1 1 0 0 = 1)
    (h2_12_00 : z2E L₂ 1 2 0 0 1 1 = 1) (h2_21_00 : z2E L₂ 2 1 0 0 1 1 = 1)
    (h2_12_01 : z2E L₂ 1 2 0 1 1 1 = 1) :
    MultiBlockLSymbolGaugeEquiv repS3Z2LSymbol L₂ := by
  obtain ⟨⟨⟨h2_12_10, h2_12_11⟩, h2_21_01, h2_21_10, h2_21_11⟩, hab, h11⟩ :=
    z2E_solution hL₂.2 hU2L hU2R h2_22_00 h2_22_11 h2_12_00 h2_21_00 h2_12_01
  have hb : z2E L₂ 1 1 0 0 0 1 ≠ 0 :=
    z2E_param_ne_zero hL₂.1 (by rw [h11 0 0 1 1 (by decide +kernel)]; rfl)
  generalize z2E L₂ 1 1 0 0 0 1 = b at hab h11 hb
  let g₃ : Fin 3 → Fin 2 → Fin 2 → ℂ := fun a _ _ ↦ if a = 1 then b⁻¹ else 1
  have hg₃ : ∀ a x y, g₃ a x y ≠ 0 := fun a _ _ ↦ by
    dsimp only [g₃]; split_ifs
    · exact inv_ne_zero hb
    · exact one_ne_zero
  let G₃ := scalarMultiBlockGauge repS3Z2_le_one g₃ hg₃
  obtain ⟨hU3L, hU3R⟩ := repS3UnitNormalized_regauge_scalar repS3Z2_le_one z2_hMe g₃ hg₃
    (fun _ ↦ by simp [g₃]) hU2L hU2R
  have key : ∀ u v x y z c, u ≠ 0 → v ≠ 0 → Z2Adm u v x y z c →
      z2E (regaugeMultiBlockLSymbols G₃ L₂) u v x y z c = (repS3Z2Int u v x y z c : ℂ) := by
    intro u v x y z c hu hv h
    rw [z2_regauge]
    by_cases h1 : u = 1 ∧ v = 1
    · obtain ⟨rfl, rfl⟩ := h1
      rw [h11 x y z c h, hab]
      by_cases hc : c = 1
      · subst hc
        simp only [g₃, repS3Z2Int, ↓reduceIte, and_self]
        split_ifs <;> simp [hb]
      · simp only [g₃, repS3Z2Int, hc, ↓reduceIte, and_self, inv_one, mul_one]
        push_cast
        field_simp
    · have hone : z2E L₂ u v x y z c = 1 ∧ (g₃ u z y * g₃ v x z * (g₃ c x y)⁻¹ = 1) := by
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
            (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 2) := by
          clear h; revert u v; decide
        all_goals
          rcases fin2_eq x with rfl | rfl <;> rcases fin2_eq y with rfl | rfl <;>
            rcases fin2_eq z with rfl | rfl <;> rcases fin3_eq c with rfl | rfl | rfl <;>
            first
            | exact absurd h (by decide +kernel)
            | exact ⟨by assumption, by simp [g₃, hb]⟩
      rw [hone.1, hone.2, repS3Z2Int, ite_eq_right h1, mul_one, Int.cast_one]
  refine ⟨G₃, Eq.symm ?_⟩
  funext u v x y ⟨z, i, j⟩ ⟨c, k, μ⟩
  have h : Z2Adm u v x y z c := ⟨i.pos, j.pos, k.pos, μ.pos⟩
  obtain rfl : i = ⟨0, h.1⟩ := Fin.ext (by have := repS3Z2_le_one u z y; omega)
  obtain rfl : j = ⟨0, h.2.1⟩ := Fin.ext (by have := repS3Z2_le_one v x z; omega)
  obtain rfl : k = ⟨0, h.2.2.1⟩ := Fin.ext (by have := repS3Z2_le_one c x y; omega)
  obtain rfl : μ = ⟨0, h.2.2.2⟩ := Fin.ext (by have := repS3Fusion_le_one u v c; omega)
  by_cases hu : u = 0
  · subst hu; exact (hU3L v x y _ _).trans (by simp [repS3Z2LSymbol, repS3Z2Int])
  · by_cases hv : v = 0
    · subst hv; exact (hU3R u x y _ _).trans (by simp [repS3Z2LSymbol, repS3Z2Int])
    · exact (z2E_eq _ h).symm.trans (key u v x y z c hu hv h)

/-- Every coupled-pentagon `L`-symbol on `repS3Z2` (`H = ℤ₂`) is `GL`-gauge equivalent to
`repS3Z2LSymbol`. Source: GLM23, `arXiv:2203.12563v3`, §6.1 (`Rep(S₃)`, lines 1943–1957). -/
theorem exists_multiBlockLSymbolGaugeEquiv_repS3Z2
    {L : MultiBlockLSymbols repS3Fusion repS3Z2}
    (hL : L ∈ MultiBlockCoupledPentagonLocus repS3FSymbols) :
    MultiBlockLSymbolGaugeEquiv repS3Z2LSymbol L := by
  obtain ⟨L₀, hL₀, hEq₀, hU0L, hU0R⟩ :=
    exists_unitNormalized_multiBlockGaugeEquiv isFusionRing_repS3Fusion z2_hMe repS3Z2_le_one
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
