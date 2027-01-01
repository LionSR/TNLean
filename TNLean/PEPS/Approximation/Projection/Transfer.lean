/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.FirstSheet
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One tensor from a four-sheet global approximation

An original-alphabet pure tensor tracks the marginal of a specified
finite torus, even when no limiting target is given. The two tests are
distinct: the sample is at side `2*m`, while the tensor is repeated at
every sufficiently large side and its local state has an actual limit.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

variable {W : Type} [Fintype W] {q r m : ℕ} {C c : ℝ}

noncomputable def bond (W : Type) [Fintype W] (q r m : ℕ) (C c : ℝ) : ℕ :=
  (period r m + 1) ^ 2 * (records W q * Fold.cap C c m)

theorem bond_pos : 0 < bond W q r m C c :=
  Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem bond_le (hC : 0 < C) (hc : 0 < c) (hm : r < m) :
    (bond W q r m C c : ℝ) ≤ 16 * records W q * (C + 1) * (m : ℝ) ^ (c + 2) := by
  have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have h2 : (↑(period r m + 1) : ℝ) ≤ 4 * m := by
    exact_mod_cast (by unfold period; omega : period r m + 1 ≤ 4 * m)
  have h3 : (Fold.cap C c m : ℝ) ≤ (C + 1) * (m : ℝ) ^ c := by
    rw [Fold.cap, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add (Nat.floor_le (by positivity)) (Real.one_le_rpow h1 hc.le)
  rw [bond, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2)
    (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) (by positivity) (by positivity)).trans ?_
  rw [Real.rpow_add (by linarith : (0 : ℝ) < m), Real.rpow_two]
  exact le_of_eq (by ring)

variable [DecidableEq W] [NeZero m]

/-- Compare directly to a finite homogeneous sample. No limit or rate
assumption on target states occurs in this statement. -/
theorem transfer (hq : 2 ≤ q) (w : W ↪ Point r) (hr : 0 < r) (hm : r < m)
    (hroom : records W q ≤ q ^ m) {Ω : Ket (Site (2 * m)) q} (hΩ : ‖Ω‖ = 1)
    (h : HasPEPSApproximation C c m (q ^ 4) (Fold.ket m q Ω)) {ρ : Density W q}
    (hs : ∀ v, marginal (Window.atSite w (by omega : r ≤ 2 * m) v) Ω = ρ) :
    ∃ a : Entry (bond W q r m C c) q, ∃ τ, a.Realizes w τ ∧
      traceNorm (τ - ρ) ≤ (8 * (r : ℝ) + 14) / m := by
  obtain ⟨P, hD, hu, he⟩ := project_first_sheet hq w hm hroom hΩ h hs
  let : NeZero (records W q * Fold.cap C c m) :=
    ⟨(Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).ne'⟩
  obtain ⟨a, ha⟩ := synthesize hq r P hD hu
  have hρ := traceNorm_marginal (Window.atSite w (show r ≤ 2 * m by omega) 0) hΩ
  rw [hs] at hρ
  refine ⟨a, _, ha W w, (rim_error hq w hr hm hu hρ).trans
    ((add_le_add he le_rfl).trans (le_of_eq ?_))⟩
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

end TNLean.PEPS.Approximation.Projection
