/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Spectrum.BinPacking.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Classification of the spectral points of the bin-packing preorder

Every semiring homomorphism from sector profiles to the reals that is monotone for the
bin-packing preorder is a Dirichlet polynomial `a ↦ ∑ D ∈ a, D ^ α` with `1 ≤ α`.  Such a
homomorphism is determined by its values `f D` on the profiles with one sector, and `f` is a
monotone completely multiplicative function on the positive integers, hence a power function
by the comparison of the powers of `n` with the powers of two.

## Main results

* `BinPacking.eq_rpow_logb_of_monotone_of_map_mul` : a positive, monotone, completely
  multiplicative function `f` on the positive integers is `n ↦ n ^ α` with `α = logb 2 (f 2)`.
* `BinPacking.multiplicative_packing_monotone_iff_exists_rpow` : a function on the positive
  integers is unital, completely multiplicative and monotone for packings into one bin exactly
  when it is `n ↦ n ^ α` for some `1 ≤ α`.
* `BinPacking.packs_monotone_iff_exists_eq_zeta` : a semiring homomorphism to the reals is
  monotone for the bin-packing preorder exactly when it is `zeta α` for some `1 ≤ α`.
-/

@[expose] public section

namespace BinPacking

/-- A positive, monotone, completely multiplicative function on the positive integers is a
power function, with the exponent read off from its value at two.  For every `k` the power
`n ^ k` lies between two consecutive powers of two, and so does its image, which bounds the
difference of the two exponents by a constant multiple of `1 / k`. -/
theorem eq_rpow_logb_of_monotone_of_map_mul {f : ℕ+ → ℝ} (hmono : Monotone f)
    (hmul : ∀ m n, f (m * n) = f m * f n) (hpos : ∀ n, 0 < f n) (n : ℕ+) :
    f n = ((n : ℕ) : ℝ) ^ Real.logb 2 (f 2) := by
  have hone : f 1 = 1 := by
    have h := hmul 1 1
    rw [mul_one] at h
    have h1 := hpos 1
    nlinarith
  have hpow (x : ℕ+) (k : ℕ) : f (x ^ k) = f x ^ k := by
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  have hge (x : ℕ+) : 1 ≤ f x := hone ▸ hmono (PNat.coe_le_coe _ _ |>.mp x.pos)
  have hn0 : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hn1 : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2 : 0 ≤ Real.log (f 2) := Real.log_nonneg (hge 2)
  -- the two exponents agree up to `1 / k` for every `k`
  have hbound (k : ℕ) :
      k * |Real.log (f n) * Real.log 2 - Real.log (f 2) * Real.log (n : ℕ)| ≤
        Real.log (f 2) * Real.log 2 := by
    set m := Nat.log 2 ((n : ℕ) ^ k) with hm
    have hnk : (n : ℕ) ^ k ≠ 0 := pow_ne_zero _ n.ne_zero
    have h₁ : 2 ^ m ≤ (n : ℕ) ^ k := Nat.pow_log_le_self 2 hnk
    have h₂ : (n : ℕ) ^ k ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self one_lt_two _).le
    have h₁' : (2 : ℕ+) ^ m ≤ n ^ k := by
      rw [← PNat.coe_le_coe]; simpa using h₁
    have h₂' : n ^ k ≤ (2 : ℕ+) ^ (m + 1) := by
      rw [← PNat.coe_le_coe]; simpa using h₂
    have hf₁ : f 2 ^ m ≤ f n ^ k := by simpa only [hpow] using hmono h₁'
    have hf₂ : f n ^ k ≤ f 2 ^ (m + 1) := by simpa only [hpow] using hmono h₂'
    have hr₁ : (2 : ℝ) ^ m ≤ ((n : ℕ) : ℝ) ^ k := by exact_mod_cast h₁
    have hr₂ : ((n : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast h₂
    have e₁ : m * Real.log (f 2) ≤ k * Real.log (f n) := by
      simpa [Real.log_pow] using Real.log_le_log (pow_pos (hpos 2) m) hf₁
    have e₂ : k * Real.log (f n) ≤ (m + 1) * Real.log (f 2) := by
      simpa [Real.log_pow] using Real.log_le_log (pow_pos (hpos n) k) hf₂
    have e₃ : m * Real.log 2 ≤ k * Real.log (n : ℕ) := by
      simpa [Real.log_pow] using Real.log_le_log (pow_pos two_pos m) hr₁
    have e₄ : k * Real.log (n : ℕ) ≤ (m + 1) * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_le_log (pow_pos hn0 k) hr₂
    rw [← abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k), ← abs_mul, abs_le]
    have p₁ := mul_le_mul_of_nonneg_right e₁ hl2.le
    have p₂ := mul_le_mul_of_nonneg_right e₂ hl2.le
    have p₃ := mul_le_mul_of_nonneg_left e₃ hL2
    have p₄ := mul_le_mul_of_nonneg_left e₄ hL2
    constructor <;> nlinarith
  have hzero : Real.log (f n) * Real.log 2 - Real.log (f 2) * Real.log (n : ℕ) = 0 := by
    by_contra hne
    have habs := abs_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (f 2) * Real.log 2 /
      |Real.log (f n) * Real.log 2 - Real.log (f 2) * Real.log (n : ℕ)|)
    rw [div_lt_iff₀ habs] at hk
    exact absurd (hbound k) (not_le.mpr hk)
  have hlog : Real.log (f n) = Real.log (n : ℕ) * Real.logb 2 (f 2) := by
    rw [Real.logb]
    field_simp
    linarith
  rw [Real.rpow_def_of_pos hn0, ← hlog, Real.exp_log (hpos n)]

/-- A function `f` on the positive integers with `f 1 = 1` that is completely multiplicative
and monotone for packings into one bin, in the sense that the values of `f` on sectors of total
dimension at most `D` add up to at most `f D`, is a power function `n ↦ n ^ α` with `1 ≤ α`,
and conversely. -/
theorem multiplicative_packing_monotone_iff_exists_rpow (f : ℕ+ → ℝ) :
    (f 1 = 1 ∧ (∀ m n, f (m * n) = f m * f n) ∧
        ∀ (D : ℕ+) (b : Multiset ℕ+), weight b ≤ D → (b.map f).sum ≤ f D) ↔
      ∃ α : ℝ, 1 ≤ α ∧ ∀ n : ℕ+, f n = ((n : ℕ) : ℝ) ^ α := by
  constructor
  · rintro ⟨hone, hmul, hpack⟩
    have hmono : Monotone f := fun E D hED ↦ by
      simpa using hpack D {E} (by simpa using hED)
    have hge (D : ℕ+) : ((D : ℕ) : ℝ) ≤ f D := by
      simpa [hone, weight_apply] using hpack D (Multiset.replicate D 1) (by simp [weight_apply])
    have hpos (D : ℕ+) : 0 < f D :=
      lt_of_lt_of_le (by exact_mod_cast D.pos) (hge D)
    refine ⟨Real.logb 2 (f 2), ?_, eq_rpow_logb_of_monotone_of_map_mul hmono hmul hpos⟩
    rw [Real.le_logb_iff_rpow_le one_lt_two (hpos 2), Real.rpow_one]
    simpa using hge 2
  · rintro ⟨α, hα, hf⟩
    refine ⟨by simp [hf], fun m n ↦ ?_, fun D b hb ↦ ?_⟩
    · rw [hf, hf, hf, PNat.mul_coe, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    · rw [funext hf, ← zeta_apply]
      exact (zeta_le_weight_rpow hα b).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hb) (by linarith))

/-- A semiring homomorphism on sector profiles is determined by its values on the profiles with
one sector. -/
theorem ringHom_apply_eq_sum_map (φ : Multiset ℕ+ →+* ℝ) (a : Multiset ℕ+) :
    φ a = (a.map fun D ↦ φ {D}).sum := by
  induction a using Multiset.induction with
  | empty => simp
  | cons D a ih => rw [← Multiset.singleton_add, map_add, ih]; simp

/-- Classification of the spectral points: a semiring homomorphism from sector profiles to the
reals is monotone for the bin-packing preorder exactly when it is the Dirichlet polynomial at
some exponent `1 ≤ α`. -/
theorem packs_monotone_iff_exists_eq_zeta (φ : Multiset ℕ+ →+* ℝ) :
    (∀ a b, Packs a b → φ b ≤ φ a) ↔ ∃ α : ℝ, 1 ≤ α ∧ φ = zeta α := by
  constructor
  · intro hφ
    obtain ⟨α, hα, hf⟩ := (multiplicative_packing_monotone_iff_exists_rpow fun D ↦ φ {D}).mp
      ⟨by rw [← one_def, map_one], fun m n ↦ by rw [← singleton_mul_singleton, map_mul],
        fun D b hb ↦ by
          rw [← ringHom_apply_eq_sum_map]
          exact hφ _ _ (packs_singleton_iff.mpr hb)⟩
    refine ⟨α, hα, RingHom.ext fun a ↦ ?_⟩
    rw [ringHom_apply_eq_sum_map, zeta_apply]
    simp only [hf]
  · rintro ⟨α, hα, rfl⟩ a b hab
    exact hab.zeta_le hα

end BinPacking
