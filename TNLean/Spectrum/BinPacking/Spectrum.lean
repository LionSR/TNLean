/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Spectrum.BinPacking.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Multiset.Lattice

/-!
# Spectral points of the bin-packing preorder

The Dirichlet polynomial `a ↦ ∑ D ∈ a, D ^ α` is a semiring homomorphism from sector profiles
to the reals, and for `1 ≤ α` it is monotone for the bin-packing preorder, because
`x ↦ x ^ α` is superadditive on the nonnegative reals.  The largest sector is the tropical
limit `α → ∞` of these points.  Monotone homomorphisms obstruct packing also after stacking:
if `b ^ n` packs into `a ^ n` for some `n ≥ 1` then every such homomorphism takes a value on
`b` that is at most its value on `a`.

## Main definitions

* `BinPacking.zeta` : the Dirichlet polynomial at the exponent `α`, a semiring homomorphism.
* `BinPacking.maxBin` : the largest sector of a profile, zero for the empty profile.

## Main results

* `BinPacking.Packs.zeta_le` : for `1 ≤ α` the Dirichlet polynomial is monotone under packing.
* `BinPacking.zeta_le_of_packs_pow` : the same obstruction for a packing of `n`-th powers.
* `BinPacking.Packs.maxBin_le`, `BinPacking.maxBin_add`, `BinPacking.maxBin_mul` : the largest
  sector is monotone under packing, takes sums to maxima and products to products.
* `BinPacking.not_packs_five_pow_three_add_four_pow` : no power of the profile `{3, 4}` packs
  into the same power of `{5}`, although `3 ^ 2 + 4 ^ 2 ≤ 5 ^ 2`.
-/

@[expose] public section

namespace BinPacking

/-! ### Dirichlet polynomials -/

/-- The Dirichlet polynomial of a profile at the real exponent `α`: the sum of `D ^ α` over the
sectors `D`.  It is a semiring homomorphism to the reals. -/
noncomputable def zeta (α : ℝ) : Multiset ℕ+ →+* ℝ where
  toFun a := (a.map fun D : ℕ+ ↦ ((D : ℕ) : ℝ) ^ α).sum
  map_zero' := by simp
  map_add' a b := by simp
  map_one' := by simp [one_def]
  map_mul' a b := by
    induction a using Multiset.induction with
    | empty => simp
    | cons x a ih =>
      rw [← Multiset.singleton_add, add_mul, Multiset.map_add, Multiset.sum_add, ih,
        singleton_mul, Multiset.map_map, Multiset.map_add, Multiset.sum_add, add_mul]
      simp [Real.mul_rpow, Multiset.sum_map_mul_left]

theorem zeta_apply (α : ℝ) (a : Multiset ℕ+) :
    zeta α a = (a.map fun D : ℕ+ ↦ ((D : ℕ) : ℝ) ^ α).sum := rfl

@[simp]
theorem zeta_singleton (α : ℝ) (D : ℕ+) : zeta α {D} = ((D : ℕ) : ℝ) ^ α := by
  simp [zeta_apply]

@[simp]
theorem zeta_cons (α : ℝ) (D : ℕ+) (a : Multiset ℕ+) :
    zeta α (D ::ₘ a) = ((D : ℕ) : ℝ) ^ α + zeta α a := by
  simp [zeta_apply]

/-- The Dirichlet polynomial of a profile is nonnegative. -/
theorem zeta_nonneg (α : ℝ) (a : Multiset ℕ+) : 0 ≤ zeta α a := by
  induction a using Multiset.induction with
  | empty => simp
  | cons D a ih => rw [zeta_cons]; positivity

/-- At the exponent one the Dirichlet polynomial is the weight. -/
theorem zeta_one (a : Multiset ℕ+) : zeta 1 a = weight a := by
  induction a using Multiset.induction with
  | empty => simp
  | cons D a ih => simp [ih]

/-- For `1 ≤ α` the Dirichlet polynomial is at most the `α`-th power of the weight: the
function `x ↦ x ^ α` is superadditive on the nonnegative reals. -/
theorem zeta_le_weight_rpow {α : ℝ} (hα : 1 ≤ α) (b : Multiset ℕ+) :
    zeta α b ≤ (weight b : ℝ) ^ α := by
  induction b using Multiset.induction with
  | empty => simp [Real.zero_rpow (by linarith : α ≠ 0)]
  | cons x b ih =>
    rw [zeta_cons, weight_cons, Nat.cast_add]
    exact (add_le_add_right ih _).trans
      (Real.add_rpow_le_rpow_add (Nat.cast_nonneg _) (Nat.cast_nonneg _) hα)

/-- For `1 ≤ α` the Dirichlet polynomial is monotone for the bin-packing preorder. -/
theorem Packs.zeta_le {a b : Multiset ℕ+} (hab : Packs a b) {α : ℝ} (hα : 1 ≤ α) :
    zeta α b ≤ zeta α a := by
  induction a using Multiset.induction generalizing b with
  | empty => rw [packs_zero_left_iff.mp hab]
  | cons D a ih =>
    obtain ⟨c₁, c₂, rfl, h₁, h₂⟩ := packs_cons_iff.mp hab
    rw [map_add, zeta_cons]
    refine add_le_add ((zeta_le_weight_rpow hα c₁).trans ?_) (ih h₂)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h₁) (by linarith)

/-- Obstruction under stacking: if the `n`-th power of `b` packs into the `n`-th power of `a`
for some `n ≥ 1`, then for `1 ≤ α` the Dirichlet polynomial of `b` is at most that of `a`. -/
theorem zeta_le_of_packs_pow {a b : Multiset ℕ+} {n : ℕ} (hn : n ≠ 0) {α : ℝ} (hα : 1 ≤ α)
    (h : Packs (a ^ n) (b ^ n)) : zeta α b ≤ zeta α a := by
  have h' := h.zeta_le hα
  rw [map_pow, map_pow] at h'
  exact (pow_le_pow_iff_left₀ (zeta_nonneg α b) (zeta_nonneg α a) hn).mp h'

/-- Obstruction under stacking for the weight: if the `n`-th power of `b` packs into the
`n`-th power of `a` for some `n ≥ 1`, then the weight of `b` is at most the weight of `a`. -/
theorem weight_le_of_packs_pow {a b : Multiset ℕ+} {n : ℕ} (hn : n ≠ 0)
    (h : Packs (a ^ n) (b ^ n)) : weight b ≤ weight a := by
  have h' := h.weight_le
  rw [map_pow, map_pow] at h'
  exact (Nat.pow_le_pow_iff_left hn).mp h'

/-! ### The largest sector -/

/-- The largest sector of a profile, and zero for the empty profile.  It is the tropical limit
of the Dirichlet polynomials: the limit of `(zeta α a) ^ (1 / α)` as `α → ∞`. -/
def maxBin (a : Multiset ℕ+) : ℕ :=
  (a.map fun D : ℕ+ ↦ (D : ℕ)).sup

@[simp]
theorem maxBin_zero : maxBin 0 = 0 := by simp [maxBin]

@[simp]
theorem maxBin_singleton (D : ℕ+) : maxBin {D} = D := by simp [maxBin]

@[simp]
theorem maxBin_cons (D : ℕ+) (a : Multiset ℕ+) : maxBin (D ::ₘ a) = max (D : ℕ) (maxBin a) := by
  simp [maxBin]

@[simp]
theorem maxBin_one : maxBin 1 = 1 := by simp [one_def]

/-- The largest sector of a sum is the larger of the largest sectors. -/
theorem maxBin_add (a b : Multiset ℕ+) : maxBin (a + b) = max (maxBin a) (maxBin b) := by
  simp [maxBin, Multiset.sup_add]

/-- The largest sector of a product is the product of the largest sectors. -/
theorem maxBin_mul (a b : Multiset ℕ+) : maxBin (a * b) = maxBin a * maxBin b := by
  have key (x : ℕ+) : maxBin ({x} * b) = x * maxBin b := by
    induction b using Multiset.induction with
    | empty => simp
    | cons y b ih =>
      rw [← Multiset.singleton_add, mul_add, maxBin_add, ih, singleton_mul_singleton,
        maxBin_singleton, maxBin_add, maxBin_singleton, PNat.mul_coe, Nat.mul_max_mul_left]
  induction a using Multiset.induction with
  | empty => simp
  | cons x a ih =>
    rw [← Multiset.singleton_add, add_mul, maxBin_add, ih, key, maxBin_add, maxBin_singleton,
      Nat.mul_max_mul_right]

/-- The largest sector of a power is the power of the largest sector. -/
theorem maxBin_pow (a : Multiset ℕ+) (n : ℕ) : maxBin (a ^ n) = maxBin a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, maxBin_mul, ih, pow_succ]

/-- The largest sector is at most the weight. -/
theorem maxBin_le_weight (a : Multiset ℕ+) : maxBin a ≤ weight a := by
  induction a using Multiset.induction with
  | empty => simp
  | cons D a ih => rw [maxBin_cons, weight_cons]; omega

/-- The largest sector is monotone for the bin-packing preorder. -/
theorem Packs.maxBin_le {a b : Multiset ℕ+} (hab : Packs a b) : maxBin b ≤ maxBin a := by
  induction a using Multiset.induction generalizing b with
  | empty => rw [packs_zero_left_iff.mp hab]
  | cons D a ih =>
    obtain ⟨c₁, c₂, rfl, h₁, h₂⟩ := packs_cons_iff.mp hab
    rw [maxBin_add, maxBin_cons]
    exact max_le_max ((maxBin_le_weight c₁).trans h₁) (ih h₂)

/-! ### Two sectors against one -/

/-- The profile `{3, 4}` passes the test of the Dirichlet polynomial at the exponent two against
the profile `{5}`, since `3 ^ 2 + 4 ^ 2 = 5 ^ 2`. -/
theorem zeta_two_three_add_four : zeta 2 ({3} + {4}) = zeta 2 {5} := by
  simp only [map_add, zeta_singleton, Real.rpow_two]
  norm_num

/-- No power of the profile `{3, 4}` packs into the same power of the profile `{5}`, although
`3 ^ 2 + 4 ^ 2 ≤ 5 ^ 2`: the weight, which is the Dirichlet polynomial at the exponent one,
obstructs it.  This is the gap between translation-invariant conversion, governed by the
exponent one, and bounds from the rank across a cut, which see only the exponent two. -/
theorem not_packs_five_pow_three_add_four_pow {n : ℕ} (hn : n ≠ 0) :
    ¬ Packs (({5} : Multiset ℕ+) ^ n) (({3} + {4}) ^ n) := by
  intro h
  have h' := weight_le_of_packs_pow hn h
  simp at h'

end BinPacking
