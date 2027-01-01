/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import QICLean.Analysis.Optimization.DensitySimplex

/-!
# Extracting a boundary value from an entropy derivative

A normalized matrix element of a product of complex powers has modulus at
most one on the imaginary axis. Its derivative at zero controls the largest
value on the other boundary. Using a strict lower bound avoids an assumption
that the supremum is attained.
-/

@[expose] public section

open Complex HadamardThreeLines

namespace TNLean.PEPS.TorusCover

/-- The right boundary contains a value exceeding any strict lower estimate
obtained by differentiating the three-lines inequality at zero. -/
theorem exists_large_boundary {f : ℂ → ℂ} {d : ℂ} {a : ℝ}
    (hf : Differentiable ℂ f)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    (hu : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1)
    (h0 : f 0 = 1) (hd : HasDerivAt f d 0) (ha : a < d.re) :
    ∃ z : ℂ, z.re = 1 ∧ Real.exp a < ‖f z‖ := by
  by_contra! h
  have hd' : HasDerivAt (fun x : ℝ ↦ (f x).re) d.re 0 := by
    have hz : HasDerivAt f d ((0 : ℝ) : ℂ) := by simpa using hd
    exact hz.real_of_complex
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul a).exp
  have hle : d.re - a ≤ 0 := by
    apply Entropy.deriv_nonpos_of_le_right (hd'.sub he) one_pos
    intro x hx
    have hm : (x : ℂ) ∈ verticalClosedStrip 0 1 := by
      exact ⟨by simpa using hx.1.le, by simpa using hx.2.le⟩
    have h3 := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hm hf.diffContOnCl hb
      (a := 1) (b := Real.exp a) (fun z hz ↦ hu z hz) (fun z hz ↦ h z hz)
    rw [Real.one_rpow, one_mul, ofReal_re, Real.rpow_def_of_pos (Real.exp_pos a),
      Real.log_exp] at h3
    have h4 := (re_le_norm (f x)).trans h3
    simpa [h0, sub_nonpos] using h4
  exact ha.not_ge (sub_nonpos.mp hle)

end TNLean.PEPS.TorusCover
