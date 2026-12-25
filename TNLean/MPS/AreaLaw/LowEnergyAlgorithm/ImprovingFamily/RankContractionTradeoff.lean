/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Probability.Sampling.ViableSubspaceBootstrap
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The trade-off between the rank and the contraction of an approximate projector

An operator that improves viable sets has two parameters: the rank `D` across the two cuts and the
contraction `Δ` above the gap. This module relates the forms in which Arad, Landau, Vazirani and
Vidick, arXiv:1602.08828v2, state the trade-off between them.

## Main results

* `Submodule.exists_isViable_finrank_lt_of_pow_mul_lt_half`: the existence of a small viable set
  needs only `D ^ c Δ < 1 / 2` for a constant `c`; here `c = 29`.
* `TNLean.MPS.AreaLaw.eventually_two_rpow_log_rpow_mul_contraction_lt_one`: the operator obtained by
  hard truncation and a Chebyshev polynomial satisfies `2 ^ ((log₂ D) ^ (3 / 2 - μ)) Δ < 1` for
  every `μ > 0`, once its width is large.

## References

* Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, line 705 (footnote) and line 1891;
  Corollary `c:goodagsphardtrunc`, lines 979–986, for the two parameters.
-/

@[expose] public section

open scoped TensorProduct
open Filter

namespace Submodule

/-- **A constant power of the rank suffices.** If the parameters of the improving operators satisfy
`D ^ 29 Δ < 1 / 2`, then there is a `0.015`-viable set of dimension below `q₁`, under the sampling
condition from `q₁` on. ALVV, arXiv:1602.08828v2, line 705, footnote: a trade-off `D ^ c Δ < 1 / 2`
with a large enough constant `c` suffices. For `D ≥ 2` it implies `D ^ 12 Δ ≤ 10⁻⁵`, the form used
in `prop:albootstrap-dg`. -/
theorem exists_isViable_finrank_lt_of_pow_mul_lt_half {M F : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {D : ℕ} {Δ : ℝ} {T T' : Submodule ℂ (M ⊗[ℂ] F)}
    (hTT' : IsCloseTo 0.005 T T') (hT'T : IsCloseTo 0.005 T' T)
    (A : Fin (D ^ 2) → M →L[ℂ] M)
    (hA : ∀ δ < 1, ∀ S : Submodule ℂ M, IsViable δ S T' →
      IsViable (Δ / (1 - δ) ^ 2) (⨆ i, S.map (A i : M →ₗ[ℂ] M)) T')
    (hD : 2 ≤ D) (hΔ : (D : ℝ) ^ 29 * Δ < 1 / 2) {q₁ : ℕ} (hq₁ : 4 * D ^ 2 ≤ q₁)
    (hcond : ∀ q, q₁ ≤ q → bootstrapFailure D q (Module.finrank ℂ T') < 1) :
    ∃ W : Submodule ℂ M, Module.finrank ℂ W < q₁ ∧ IsViable 0.015 W T := by
  refine exists_isViable_finrank_lt_of_bootstrap hTT' hT'T A hA hD ?_ hq₁ hcond
  have hD' : (2 : ℝ) ^ 17 ≤ (D : ℝ) ^ 17 := by gcongr; exact_mod_cast hD
  have hsplit : (D : ℝ) ^ 29 * Δ = D ^ 17 * (D ^ 12 * Δ) := by ring
  rw [hsplit] at hΔ
  by_contra! h
  have := mul_le_mul hD' h.le (by norm_num) (by positivity)
  norm_num at this
  linarith

end Submodule

namespace TNLean.MPS.AreaLaw

/-- **The trade-off with exponent near `3 / 2`.** Let `D = (qℓ) ^ (68ℓ)` and
`Δ = 4 exp (-4 ℓ² √(γ / (3t + 4ℓ - η₀)))` be the parameters of the operator of width `ℓ` in
Corollary `c:goodagsphardtrunc`. For every `μ` in `(0, 1]` and every fixed local dimension, gap `γ`,
truncation level and lower cutoff, `2 ^ ((log₂ D) ^ (3 / 2 - μ)) Δ < 1` when `ℓ` is large. ALVV,
arXiv:1602.08828v2, line 1891. -/
theorem eventually_two_rpow_log_rpow_mul_contraction_lt_one {q : ℕ} (hq : 1 ≤ q) {γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (t η₀ : ℝ) :
    ∀ᶠ ℓ : ℕ in atTop,
      (2 : ℝ) ^ (Real.logb 2 (((q * ℓ) ^ (68 * ℓ) : ℕ) : ℝ) ^ (3 / 2 - μ)) *
        (4 * Real.exp (-4 * ((ℓ * ℓ : ℕ) : ℝ) * √(γ / (3 * t + 4 * ℓ - η₀)))) < 1 := by
  have hs : 0 < 3 / 2 - μ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- `log₂ D ≤ C ℓ ^ (1 + μ / 2)`.
  set C : ℝ := 68 * ((q : ℝ) ^ (μ / 2) / (μ / 2)) / Real.log 2
  have hC : 0 ≤ C := by positivity
  set c : ℝ := 4 * √(γ / 5)
  have hc : 0 < c := by positivity
  have hlim : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (μ / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_gt_atTop ((Real.log 2 * C ^ (3 / 2 - μ) + Real.log 4) / c),
    eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (|3 * t - η₀|),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with ℓ hbig hℓ1 hℓt hℓ0
  have hℓ1' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hqℓ : (1 : ℝ) ≤ q * ℓ := by exact_mod_cast Nat.mul_pos hq hℓ1
  have hrank : Real.logb 2 (((q * ℓ) ^ (68 * ℓ) : ℕ) : ℝ) ≤ C * (ℓ : ℝ) ^ (1 + μ / 2) := by
    have h := Real.log_le_rpow_div (zero_le_one.trans hqℓ) (half_pos hμ)
    rw [Real.mul_rpow (by positivity) hℓ0.le] at h
    rw [Real.logb, Nat.cast_pow, Real.log_pow, Real.rpow_add hℓ0, Real.rpow_one]
    push_cast
    calc 68 * (ℓ : ℝ) * Real.log (q * ℓ) / Real.log 2
        ≤ 68 * (ℓ : ℝ) * ((q : ℝ) ^ (μ / 2) * (ℓ : ℝ) ^ (μ / 2) / (μ / 2)) / Real.log 2 := by
          gcongr
      _ = _ := by simp only [C]; ring
  have hrank0 : 0 ≤ Real.logb 2 (((q * ℓ) ^ (68 * ℓ) : ℕ) : ℝ) := by
    refine Real.logb_nonneg one_lt_two ?_
    exact_mod_cast Nat.one_le_pow _ _ (Nat.mul_pos hq hℓ1)
  have hpow : Real.logb 2 (((q * ℓ) ^ (68 * ℓ) : ℕ) : ℝ) ^ (3 / 2 - μ) ≤
      C ^ (3 / 2 - μ) * (ℓ : ℝ) ^ (3 / 2 - μ / 4) := by
    refine (Real.rpow_le_rpow hrank0 hrank hs.le).trans ?_
    rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hℓ0.le]
    gcongr
    nlinarith [sq_nonneg μ]
  have hcontr : c * (ℓ : ℝ) ^ (3 / 2 : ℝ) ≤
      4 * ((ℓ * ℓ : ℕ) : ℝ) * √(γ / (3 * t + 4 * ℓ - η₀)) := by
    obtain ⟨hl, hr⟩ := abs_le.mp hℓt
    have h1 : √(γ / 5) / √ℓ ≤ √(γ / (3 * t + 4 * ℓ - η₀)) := by
      rw [← Real.sqrt_div' _ hℓ0.le, div_div]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hγ.le (by linarith) (by linarith))
    have hsqrt : √(ℓ : ℝ) * √ℓ = ℓ := Real.mul_self_sqrt hℓ0.le
    have h2 : (ℓ : ℝ) ^ (3 / 2 : ℝ) = ℓ * √ℓ := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hℓ0, Real.rpow_one,
        Real.sqrt_eq_rpow]
    calc c * (ℓ : ℝ) ^ (3 / 2 : ℝ) = 4 * (ℓ * ℓ) * (√(γ / 5) / √ℓ) := by
          have : √(ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓ0).ne'
          rw [h2]
          simp only [c]
          field_simp
          linear_combination hsqrt
      _ ≤ _ := by push_cast; gcongr
  have hsplit : (ℓ : ℝ) ^ (3 / 2 : ℝ) = (ℓ : ℝ) ^ (3 / 2 - μ / 4) * (ℓ : ℝ) ^ (μ / 4) := by
    rw [← Real.rpow_add hℓ0, sub_add_cancel]
  have hone : 1 ≤ (ℓ : ℝ) ^ (3 / 2 - μ / 4) := Real.one_le_rpow hℓ1' (by linarith)
  have h4 (x : ℝ) : 4 * Real.exp x = Real.exp (Real.log 4 + x) := by
    rw [Real.exp_add, Real.exp_log four_pos]
  rw [Real.rpow_def_of_pos two_pos, h4, ← Real.exp_add, Real.exp_lt_one_iff]
  rw [div_lt_iff₀ hc] at hbig
  rw [hsplit] at hcontr
  have h1 := mul_le_mul_of_nonneg_left hpow hlog2.le
  have h2 := mul_lt_mul_of_pos_left hbig (zero_lt_one.trans_le hone)
  have h3 : Real.log 4 ≤ (ℓ : ℝ) ^ (3 / 2 - μ / 4) * Real.log 4 :=
    le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) hone
  linarith

end TNLean.MPS.AreaLaw
