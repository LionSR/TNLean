/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Matches
import QICLean.Entropy.Conditional.ControlledContinuity

/-!
# Entropy continuity on a matched window

Only the number of sites in the window enters. The two exteriors
can have very different dimensions.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

open scoped InnerProductSpace ComplexOrder

variable {A V W : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {q : ℕ} {δ : ℝ} {f : A ↪ V} {g : A ↪ W}
  {Ω : EuclideanSpace ℂ (V → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}

/-- Entropy continuity in terms of the full trace norm error. -/
theorem Matches.entropy (h : Matches f g Ω ψ δ) (hq : 1 ≤ q)
    (hΩ : ‖Ω‖ = 1) (hψ : ‖ψ‖ = 1) :
    |regionEntropy Ω (Finset.univ.map f) - regionEntropy ψ (Finset.univ.map g)| ≤
      4 * √(δ / 2) * (1 + Fintype.card A * Real.log q) := by
  let e := windowConfigEquiv (X := Qudits V q) f
  let e' := windowConfigEquiv (X := Qudits W q) g
  have hs := Entropy.abs_vonNeumannEntropy_sub_le_sqrt
    ((regionState_posSemidef (Finset.univ.map f) Ω).submatrix e)
    ((regionState_posSemidef (Finset.univ.map g) ψ).submatrix e')
    ((trace_submatrix_equiv e _).trans (trace_regionState_eq_one hΩ))
    ((trace_submatrix_equiv e' _).trans (trace_regionState_eq_one hψ))
  rw [vonNeumannEntropy_submatrix_equiv e _ (regionState_isHermitian _ Ω),
    vonNeumannEntropy_submatrix_equiv e' _ (regionState_isHermitian _ ψ)] at hs
  have hd : Real.log (Real.exp 1 * (Fintype.card (A → Fin q) : ℝ)) =
      1 + Fintype.card A * Real.log q := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_mul (by positivity)
      (by positivity), Real.log_exp, Real.log_pow]
  rw [hd, traceDistance] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_
    (add_nonneg zero_le_one (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))))
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (matches_iff.mp h) zero_le_two))
    (by positivity)

/-- The same continuity cost works for every subset. -/
theorem Matches.region_entropy (h : Matches f g Ω ψ δ) (hq : 1 ≤ q)
    (hΩ : ‖Ω‖ = 1) (hψ : ‖ψ‖ = 1) (T : Finset A) :
    |regionEntropy Ω (T.map f) - regionEntropy ψ (T.map g)| ≤
      4 * √(δ / 2) * (1 + Fintype.card A * Real.log q) := by
  have hs := (h.restrict (Function.Embedding.subtype (· ∈ T))).entropy hq hΩ hψ
  rw [← Finset.map_map, ← Finset.map_map, Finset.univ_map_subtype,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Fintype.card_coe] at hs
  have hl := Real.log_natCast_nonneg q
  refine hs.trans ?_
  gcongr
  exact Finset.card_le_univ _

end TNLean.PEPS.TorusInformation
