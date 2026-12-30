/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.Hypergeometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Margins at the end of an affine run

If the hypergeometric averages are affine up to `m`, a maximum
separated from its two neighbors by `δ` requires sufficient probability
of sampling all `m+1` marks. This keeps the exact probability, including
the correction for the slope. These are project bounds.
-/

@[expose] public section

noncomputable section

open Finset

/-- The probability that a fixed region contains all marked sites
decreases when the number of marks increases. -/
theorem Nat.choose_mul_volume_le {L N : ℕ} (h : L ≤ N) (m : ℕ) :
    L.choose (m + 1) * N ≤ N.choose (m + 1) * L := by
  have he (n) : Nat.choose n (m + 1) * (m + 1) = n * (n - 1).choose m := by
    simpa using Nat.choose_mul (s := 1) (n := n) (k := m + 1) (by omega)
  apply le_of_mul_le_mul_right _ (show 0 < m + 1 by omega)
  rw [mul_right_comm _ N, mul_right_comm _ L, he, he]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left (L * N)
    (Nat.choose_le_choose m (Nat.sub_le_sub_right h 1))

/-- Without-replacement containment probability is at most the
corresponding independent probability. -/
theorem Nat.choose_mul_pow_le {d n : ℕ} (hd : d ≤ n) (p : ℕ) :
    d.choose p * n ^ p ≤ n.choose p * d ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    by_cases h : d ≤ p
    · rw [Nat.choose_eq_zero_of_lt (by omega : d < p + 1), zero_mul]
      exact Nat.zero_le _
    have h' : (d - p) * n ≤ (n - p) * d := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n d]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hd) _
    apply le_of_mul_le_mul_right _ (show 0 < p + 1 by omega)
    calc
      _ = d.choose p * n ^ p * ((d - p) * n) := by
        rw [mul_right_comm _ _ (p + 1), Nat.choose_succ_right_eq, pow_succ]
        ring
      _ ≤ n.choose p * d ^ p * ((n - p) * d) := Nat.mul_le_mul ih h'
      _ = _ := by
        rw [mul_right_comm (n.choose (p + 1)) _ (p + 1), Nat.choose_succ_right_eq, pow_succ]
        ring

namespace Hypergeometric

variable {N L m : ℕ} {x : ℕ → ℝ} {a e δ W : ℝ}

/-- Exact correction at the first unconstrained global layer. -/
theorem total_succ_of_affine (hp : 0 < L) (hL : L ≤ N)
    (he : ∀ i ≤ m, total N L i x = (N.choose i : ℝ) * (e + (i - (m : ℝ)) * a)) :
    total N L (m + 1) x = (N.choose (m + 1) : ℝ) * (e + a) +
      (L.choose (m + 1) : ℝ) * (x (m + 1) - x m - N * a / L) := by
  let y (i : ℕ) := e - m * a + i * (N * a / (L : ℝ))
  have hN : 0 < N := hp.trans_le hL
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hp
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hy (i) : total N L i y = (N.choose i : ℝ) * (e + (i - (m : ℝ)) * a) := by
    unfold y
    rw [total_affine hL hN]
    field_simp
    ring
  have hb (i) (hi : i ≤ m) := (he i hi).trans (hy i).symm
  have hd := total_sub_of_eq_below (m := m) (fun i hi ↦ hb i hi.le)
  rw [hb m le_rfl, sub_self] at hd
  have hx : (L.choose (m + 1) : ℝ) * (x m - y m) = 0 := by
    by_cases hm : m ≤ L
    · rw [(mul_eq_zero.mp hd.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'),
        mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : L < m + 1), Nat.cast_zero, zero_mul]
  have ht := total_sub_of_eq_below (m := m + 1) (fun i hi ↦ hb i (Nat.le_of_lt_succ hi))
  rw [hy, Nat.cast_add, Nat.cast_one] at ht
  unfold y at ht hx
  push_cast at ht
  linarith only [ht, hx]

/-- A bounded local reward limits the separation between the last
point on an affine segment and its two neighboring values. -/
theorem gap_choose (hp : 0 < L) (hL : L ≤ N)
    (hx : ∀ i, x i ∈ Set.Icc 0 W) (ha : δ ≤ a)
    (he : ∀ i ≤ m, total N L i x = (N.choose i : ℝ) * (e + (i - (m : ℝ)) * a))
    (hu : total N L (m + 1) x ≤ (N.choose (m + 1) : ℝ) * (e - δ)) :
    δ * (2 * L * (N.choose (m + 1) : ℝ) - N * (L.choose (m + 1) : ℝ)) ≤
      W * L * (L.choose (m + 1) : ℝ) := by
  rw [total_succ_of_affine hp hL he] at hu
  have hp' : 0 < (L : ℝ) := by exact_mod_cast hp
  have hr : (L.choose (m + 1) : ℝ) * N ≤ N.choose (m + 1) * (L : ℝ) := by
    exact_mod_cast Nat.choose_mul_volume_le hL m
  have hw : x m - x (m + 1) ≤ W := (sub_le_self _ (hx _).1).trans (hx _).2
  field_simp at hu
  linarith only [hu, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right hw
      (by positivity : 0 ≤ (L.choose (m + 1) : ℝ) * L)]

/-- An independent-sampling simplification with no exponential factor
in the prefactor. -/
theorem gap_pow (hm : m < N) (hL : L ≤ N) (hp : 0 < L)
    (hw : 0 ≤ W) (hd : 0 ≤ δ)
    (h : δ * (2 * L * (N.choose (m + 1) : ℝ) - N * (L.choose (m + 1) : ℝ)) ≤
      W * L * (L.choose (m + 1) : ℝ)) :
    δ * N * (2 * (N : ℝ) ^ m - L ^ m) ≤ W * L * (L : ℝ) ^ m := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (hp.trans_le hL)
  have hB : 0 < (N.choose (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hr : (L.choose (m + 1) : ℝ) * (N : ℝ) ^ (m + 1) ≤
      (N.choose (m + 1) : ℝ) * (L : ℝ) ^ (m + 1) := by
    exact_mod_cast Nat.choose_mul_pow_le hL (m + 1)
  apply le_of_mul_le_mul_right _ (mul_pos hB (Nat.cast_pos.mpr hp : 0 < (L : ℝ)))
  rw [pow_succ, pow_succ] at hr
  have he := mul_le_mul_of_nonneg_right hr
    (by positivity : 0 ≤ W * L + δ * N)
  linarith only [he, mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N : ℝ) ^ m * N)]

end Hypergeometric
