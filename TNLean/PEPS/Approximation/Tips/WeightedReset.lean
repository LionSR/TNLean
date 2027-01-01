/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.PairedIncrement
public import TNLean.PEPS.Approximation.Tips.ResetUnitary
import QICLean.Analysis.Real.InformationResetScalar

/-!
# Information reset independent of the ambient size

The error depends on the sum of the exponential spatial losses and
the number of newly tested sites. No restriction is imposed on the
sizes of the old core, the conditioning system or the whole sample.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

open GaussianFilter

noncomputable def threshold (q : ℕ) (Δ p : ℝ) :=
  max 1 (8 * √(prefactor Δ (2 * p + 10)) * (1 + Real.log q))

variable {H : Matrix (V → Fin q) (V → Fin q) ℂ} {v b Δ p E : ℝ} {d : V → V → ℝ}
  {A C X Y B : Finset V} {r : V → ℝ} {Ω : EuclideanSpace ℂ (V → Fin q)} {L : ℕ}

theorem slope_ge_one (hv : 0 ≤ v) (hΔ : 0 < Δ) (hp : 0 ≤ p) : 1 ≤ slope v Δ p := by
  unfold slope
  linarith [mul_nonneg hv (resetCutoff_pos hΔ hp).le]

private theorem round_budget {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-x) ≤ Real.exp (-(1 / 2) * ⌈x⌉₊) :=
  Real.exp_le_exp.mpr (by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)])

/-- Weighted incremental reset. The ordinary reset takes `B = ∅`. -/
theorem Collar.information (hc : Collar d A C X Y r) (hq : 1 ≤ q) (hH : H.IsHermitian)
    (hprop : Propagates (reindex (pack V q) (pack V q) (doubledHamiltonian H)) d v)
    (hv : 0 ≤ v) (hΩ : ‖Ω‖ = 1) (hg : IsGapped H E Δ)
    (hs : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (hb : 0 ≤ b) (hi : regionMutualInformation Ω A C ≤ b)
    (hp : 0 < p) (hL : threshold q Δ p ≤ L)
    (hB : B ⊆ X) (hX : (X \ B).card ≤ L ^ 2)
    (hw : ∑ x ∈ X ∪ Y, Real.exp (-r x) ≤
      Real.exp (-(slope v Δ (2 * p + 10) * (1 + b + Real.log L)))) :
    regionMutualInformation Ω X Y ≤ regionMutualInformation Ω B Y + (L : ℝ) ^ (-p) := by
  have hl : (1 : ℝ) ≤ L := (le_max_left _ _).trans hL
  have ha : 0 ≤ 2 * p + 10 := by positivity
  have hbudget := one_le_mul_of_one_le_of_one_le (slope_ge_one hv hΔ ha)
    (show 1 ≤ 1 + b + Real.log L by linarith [Real.log_nonneg hl])
  obtain ⟨U, hu, hU, he⟩ := hc.reset hH hprop hv hΩ hg hs hΔ hb hi ha
    (by exact_mod_cast hl : 1 ≤ L) (hw.trans (round_budget hbudget))
  rw [add_comm, ← sub_le_iff_le_add]
  refine (paired_increment hΩ hB hc.left (hc.disjoint.symm.mono_left hc.right) hu hU he).trans
    (Real.eight_mul_sqrt_mul_le_rpow_neg (l := Real.log q) hl
      ((le_max_right _ _).trans hL) le_rfl ?_)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hX)
    (Real.log_nonneg hq')) 1

end TNLean.PEPS.Approximation.Tips
