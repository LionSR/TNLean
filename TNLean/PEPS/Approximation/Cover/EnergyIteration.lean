/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterating a one-sided doubling estimate

The area of a doubled square is four times the original. Consequently
an exponentially small upper bound for E(2n) - 4 E(n) gives an
exponentially small lower bound on the total energy excess at n. The
energy density only needs to converge, with no prescribed rate.
-/

@[expose] public section

open Filter Topology

namespace TNLean.PEPS.TorusCover

variable {E : ℕ → ℝ} {p r : ℝ}

/-- Side lengths obtained by repeated doubling. -/
def doubleSide (n j : ℕ) : ℕ := 2 ^ j * n

theorem doubleSide_succ (n j : ℕ) : doubleSide n (j + 1) = 2 * doubleSide n j := by
  simp only [doubleSide, pow_succ]
  ring

theorem le_doubleSide (n j : ℕ) : n ≤ doubleSide n j :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem doubleSide_tendsto {n : ℕ} (hn : 0 < n) : Tendsto (doubleSide n) atTop atTop :=
  tendsto_atTop_mono (f := fun j : ℕ ↦ 2 ^ j) (fun _ ↦ Nat.le_mul_of_pos_right _ hn)
    (tendsto_pow_atTop_atTop_of_one_lt (by decide))

private theorem iterate_upper (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ)
    (hs : ∀ m ≥ n, E (2 * m) ≤ 4 * E m + r ^ m) (j : ℕ) :
    E (doubleSide n j) + r ^ n ≤ 4 ^ j * (E n + r ^ n) := by
  induction j with
  | zero => simp [doubleSide]
  | succ j ih =>
    have hp := pow_le_pow_of_le_one h0 h1.le (le_doubleSide n j)
    rw [doubleSide_succ, pow_succ]
    linarith [hs _ (le_doubleSide n j), pow_nonneg h0 n]

private theorem density_bound (h0 : 0 ≤ r) (h1 : r < 1)
    (hs : ∀ᶠ n in atTop, E (2 * n) ≤ 4 * E n + r ^ n) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      E (doubleSide n j) / (doubleSide n j : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ E n + r ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn' j
  have hj := iterate_upper h0 h1 n (E := E) (fun m hm ↦ hN m (hn.trans hm)) j
  have he : (doubleSide n j : ℝ) ^ 2 = (4 : ℝ) ^ j * (n : ℝ) ^ 2 := by
    unfold doubleSide
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]
    norm_num
  rw [he]
  field_simp
  linarith [pow_nonneg h0 n]

/-- One-sided iteration. No upper bound on the positive excess is assumed. -/
theorem energy_lower (h0 : 0 ≤ r) (h1 : r < 1)
    (hlim : Tendsto (fun n ↦ E n / (n : ℝ) ^ 2) atTop (𝓝 p))
    (hs : ∀ᶠ n in atTop, E (2 * n) ≤ 4 * E n + r ^ n) :
    ∀ᶠ n : ℕ in atTop, p * (n : ℝ) ^ 2 ≤ E n + r ^ n := by
  filter_upwards [density_bound h0 h1 hs, eventually_gt_atTop 0] with n h hn
  exact le_of_tendsto ((hlim.comp (doubleSide_tendsto hn)).mul_const _) (Eventually.of_forall h)

/-- Applying the same argument to the negative energies gives both sides. -/
theorem energy_control (h0 : 0 ≤ r) (h1 : r < 1)
    (hlim : Tendsto (fun n ↦ E n / (n : ℝ) ^ 2) atTop (𝓝 p))
    (hs : ∀ᶠ n in atTop, |4 * E n - E (2 * n)| ≤ r ^ n) :
    ∀ᶠ n in atTop, |E n - p * (n : ℝ) ^ 2| ≤ r ^ n := by
  have hlo := energy_lower h0 h1 hlim (hs.mono fun n hn ↦ by linarith [(abs_le.mp hn).1])
  have hlim' : Tendsto (fun n ↦ -E n / (n : ℝ) ^ 2) atTop (𝓝 (-p)) := by
    simpa only [neg_div] using hlim.neg
  have hhi := energy_lower h0 h1 (E := fun n ↦ -E n) hlim'
    (hs.mono fun n hn ↦ by linarith [(abs_le.mp hn).2])
  filter_upwards [hlo, hhi] with n hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TNLean.PEPS.TorusCover
