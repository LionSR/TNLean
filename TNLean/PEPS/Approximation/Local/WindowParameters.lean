/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.AssembledWindows
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QICLean.Analysis.Norm.SchattenNorm

/-!
# Window scale and the finite-square cases

Use the exact target on a square too small for the tiling. Otherwise use the assembled
state at the chosen scale. The last lemma converts the proposed snake bond budget into
an explicit bound on its base-`q` logarithm.
-/

@[expose] public section

open ManyBody Matrix

namespace TNLean.PEPS.Approximation.ShiftedTiling

/-- The scale for a width-`w` test of full trace-norm precision `ε`. -/
noncomputable def windowScale (w : ℕ) (ε : ℝ) : ℕ := ⌈max (8 * (w : ℝ)) (6 * w / ε)⌉₊

/-- The ceiling preserves the size needed for the register and the error estimate, while
keeping the scale at most `8w/ε`. -/
theorem windowScale_bounds {w : ℕ} (hw : 1 ≤ w) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    8 * w ≤ windowScale w ε ∧ 6 * (w : ℝ) / windowScale w ε ≤ ε ∧
      (windowScale w ε : ℝ) ≤ 8 * w / ε := by
  let m := windowScale w ε
  have hl := Nat.le_ceil (max (8 * (w : ℝ)) (6 * w / ε))
  change max _ _ ≤ (m : ℝ) at hl
  have h₁ : 8 * (w : ℝ) ≤ m := (le_max_left ..).trans hl
  have h₂ : 6 * (w : ℝ) / ε ≤ m := (le_max_right ..).trans hl
  have hm : 0 < (m : ℝ) := by
    have : 0 < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    linarith
  refine ⟨by exact_mod_cast h₁, (div_le_iff₀ hm).mpr (by linarith [(div_le_iff₀ hε).mp h₂]), ?_⟩
  change (⌈max _ _⌉₊ : ℝ) ≤ _
  by_cases h : 6 * (w : ℝ) / ε ≤ 8 * w
  · rw [max_eq_left h, show (8 * (w : ℝ)) = (↑(8 * w : ℕ) : ℝ) by push_cast; rfl,
      Nat.ceil_natCast]
    apply (le_div_iff₀ hε).mpr
    push_cast
    linarith [mul_le_mul_of_nonneg_left hε₁ (by positivity : 0 ≤ 8 * (w : ℝ))]
  · rw [max_eq_right (le_of_not_ge h)]
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * (w : ℝ) / ε)).le.trans
    have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast hw
    rw [div_add' _ _ _ hε.ne']
    apply div_le_div_of_nonneg_right _ hε.le
    linarith

/-- A single physical vector for each target and precision, with the exact target used on
the small-square branch. -/
noncomputable def finiteWindowState {L q w : ℕ} (hq : 2 ≤ q) (hw : 1 ≤ w)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :=
  let m := windowScale w ε
  have hm : 8 * w ≤ m := (windowScale_bounds hw hε hε₁).1
  letI : NeZero m := ⟨by omega⟩
  if hL : 3 * m ≤ L then windowState hL hw hm hq Ω hΩ else Ω

/-- The explicit finite-square vector is normalized and satisfies every tested marginal
simultaneously in the full trace norm. -/
theorem finiteWindowState_marginals {L q w : ℕ} (hq : 2 ≤ q) (hw : 1 ≤ w)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1) :
    let ψ := finiteWindowState hq hw hε hε₁ Ω hΩ
    ‖ψ‖ = 1 ∧ ∀ x y R, R ⊆ window L w x y →
      traceNorm (regionState ψ R - regionState Ω R) ≤ ε := by
  dsimp only
  unfold finiteWindowState
  dsimp only
  split
  · next hL =>
    obtain ⟨hm, herr, _⟩ := windowScale_bounds hw hε hε₁
    have : NeZero (windowScale w ε) := ⟨by omega⟩
    obtain ⟨hn, hall⟩ := windowState_marginals hL hw hm hq Ω hΩ
    exact ⟨hn, fun x y R hR ↦ (hall x y R hR).trans herr⟩
  · exact ⟨hΩ, fun _ _ _ _ ↦ by rw [sub_self, traceNorm_zero]; exact hε.le⟩

/-- The logarithm of the explicit coherent-sum bond budget is at most
`320 * w^2 / ε^2`, with `320 = 5 * 8^2` from the scale estimate. -/
theorem logb_window_bond_budget {w q : ℕ} (hw : 1 ≤ w) (hq : 2 ≤ q)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let m := windowScale w ε
    Real.logb q ((m : ℝ) * q ^ (9 * m ^ 2 / 2 : ℕ)) ≤ 320 * (w : ℝ) ^ 2 / ε ^ 2 := by
  let m := windowScale w ε
  obtain ⟨hlo, _, hhi⟩ := windowScale_bounds hw hε hε₁
  change 8 * w ≤ m at hlo
  change (m : ℝ) ≤ _ at hhi
  have hm : 2 ≤ m := by omega
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpower : m ≤ q ^ m := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left hq _)
  have hlog : Real.logb q m ≤ m := by
    have := Real.logb_le_logb_of_le hq' hpos (show (m : ℝ) ≤ q ^ m by exact_mod_cast hpower)
    simpa [Real.logb_pow, Real.logb_self_eq_one hq'] using this
  have hhalf : ((9 * m ^ 2 / 2 : ℕ) : ℝ) * 2 ≤ 9 * (m : ℝ) ^ 2 := by
    exact_mod_cast Nat.div_mul_le_self (9 * m ^ 2) 2
  change Real.logb q ((m : ℝ) * _) ≤ _
  rw [Real.logb_mul hpos.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one hq', mul_one]
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ 5 * (m : ℝ) ^ 2 := by linarith [mul_nonneg hpos.le (sub_nonneg.mpr hm')]
    _ ≤ 5 * (8 * w / ε) ^ 2 := by gcongr
    _ = _ := by ring

end TNLean.PEPS.Approximation.ShiftedTiling
