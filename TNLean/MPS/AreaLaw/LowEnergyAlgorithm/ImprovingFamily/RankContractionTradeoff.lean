/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Probability.Sampling.ViableSubspaceBootstrap
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import QICLean.Analysis.Subspace.FamilyImage
import QICLean.Probability.Sampling.ViableSubspaceRandomSampling

/-!
# The trade-off between the rank and the contraction of an approximate projector

An operator that improves viable sets has two parameters: the rank `D` across the two cuts and the
contraction `Δ` above the gap. This module relates the forms in which Arad, Landau, Vazirani and
Vidick, arXiv:1602.08828v2, state the trade-off between them.

## Main results

* `Submodule.exists_isViable_finrank_lt_of_pow_mul_lt_half`: the existence of a small viable set
  needs only `D ^ c Δ < 1 / 2` for a constant `c`; here `c = 29`.
* `Submodule.exists_isViable_finrank_sq_le`: a viable set of dimension `q` and error `δ` yields
  one of dimension at most `√q` and error `δ / 2`, under an explicit trade-off.
* `TNLean.MPS.AreaLaw.eventually_two_rpow_log_rpow_mul_contraction_lt_one`: the operator obtained by
  hard truncation and a Chebyshev polynomial satisfies `2 ^ ((log₂ D) ^ (3 / 2 - μ)) Δ < 1` for
  every `μ > 0`, once its width is large.

## References

* Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, line 705 (footnote), line 732 and
  line 1891; Corollary `c:goodagsphardtrunc`, lines 979–986, for the two parameters.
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

/-- **Amplification to the square root of the dimension and half the error.** Let the `D ^ 2`
operators `A i` turn every `δ'`-viable set for `T` into a `Δ / (1 - δ') ^ 2`-viable one. A
`δ`-viable set of dimension `q` yields a `δ / 2`-viable set of dimension at most `√q` if some sample
size `s ≥ 1` satisfies `(D ^ 2 s) ^ 2 ≤ q`, the trade-off `128 q ^ 2 Δ ≤ δ (1 - δ) ^ 2 s ^ 2` and
`16 (2 dim T log (1 + 2 √(8 q / (1 - δ))) + log q) < s`.

**Scope restriction (explicit conditions):** ALVV, arXiv:1602.08828v2, line 732, states this step in
the overview, under a "slightly more stringent" trade-off between `D` and `Δ` that it does not
specify. The trade-off here contains `q`: at `s ≈ √q / D ^ 2` it is
`128 q D ^ 4 Δ ≤ δ (1 - δ) ^ 2`, so fixed operators cover only `q` up to about
`δ (1 - δ) ^ 2 / (128 D ^ 4 Δ)`. See `docs/paper-gaps/alvv16_approximation_parameters.tex`. -/
theorem exists_isViable_finrank_sq_le {M F : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {D s : ℕ} {δ Δ : ℝ} {T : Submodule ℂ (M ⊗[ℂ] F)} (A : Fin (D ^ 2) → M →L[ℂ] M)
    (hA : ∀ δ' < 1, ∀ S : Submodule ℂ M, IsViable δ' S T →
      IsViable (Δ / (1 - δ') ^ 2) (⨆ i, S.map (A i : M →ₗ[ℂ] M)) T)
    {W : Submodule ℂ M} (hW : IsViable δ W T) (hδ1 : δ < 1) (hs : 1 ≤ s)
    (hD : 1 ≤ D) (hdim : (D ^ 2 * s) ^ 2 ≤ Module.finrank ℂ W)
    (htrade : 128 * (Module.finrank ℂ W : ℝ) ^ 2 * Δ ≤ δ * (1 - δ) ^ 2 * (s : ℝ) ^ 2)
    (hsample : 16 * (2 * Module.finrank ℂ T *
      Real.log (1 + 2 * √(8 * Module.finrank ℂ W / (1 - δ))) + Real.log (Module.finrank ℂ W)) < s) :
    ∃ S : Submodule ℂ M, Module.finrank ℂ S ^ 2 ≤ Module.finrank ℂ W ∧ IsViable (δ / 2) S T := by
  set q := Module.finrank ℂ W
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hsq : s ≤ q := calc
    s ≤ D ^ 2 * s := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ (D ^ 2 * s) ^ 2 := Nat.le_self_pow two_ne_zero _
    _ ≤ q := hdim
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hqR : (0 : ℝ) < q := by exact_mod_cast hs.trans hsq
  -- a random sample of dimension `s`
  let Aset : Finset (Fin q) := Finset.univ.map (Fin.castLEEmb hsq)
  have hcard : Aset.card = s := by simp [Aset]
  set δ' : ℝ := (1 - δ) * s / (8 * q) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hfail : (1 + 2 / √((1 - δ) * Aset.card / (8 * Fintype.card (Fin q)))) ^
      (2 * Module.finrank ℂ T) * Fintype.card (Fin q) * Real.exp (-(Aset.card / 16)) < 1 := by
    rw [hcard, Fintype.card_fin, ← hδ']
    have hroot : 1 + 2 / √δ' ≤ 1 + 2 * √(8 * q / (1 - δ)) := by
      rw [div_eq_mul_inv, ← Real.sqrt_inv, hδ', inv_div]
      gcongr
      exact le_mul_of_one_le_right h1δ.le hsR
    calc (1 + 2 / √δ') ^ (2 * Module.finrank ℂ T) * q * Real.exp (-(s / 16))
        ≤ (1 + 2 * √(8 * q / (1 - δ))) ^ (2 * Module.finrank ℂ T) * q * Real.exp (-(s / 16)) := by
          gcongr
      _ = Real.exp (2 * Module.finrank ℂ T * Real.log (1 + 2 * √(8 * q / (1 - δ))) + Real.log q +
            -(s / 16)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hqR,
            show (2 : ℝ) * Module.finrank ℂ T = ((2 * Module.finrank ℂ T : ℕ) : ℝ) by
              push_cast; rfl,
            Real.exp_natCast_mul, Real.exp_log (by positivity)]
      _ < 1 := (Real.exp_lt_one_iff).mpr (by linarith only [hsample])
  obtain ⟨U, hU⟩ := exists_isViable_randomSubspace (stdOrthonormalBasis ℂ W) Aset hW hfail
  rw [hcard, Fintype.card_fin, ← hδ'] at hU
  have hS := hA (1 - δ') (by linarith only [hδ'0]) _ hU
  rw [sub_sub_cancel] at hS
  refine ⟨_, ?_, hS.of_le ?_⟩
  · refine (Nat.pow_le_pow_left ?_ 2).trans hdim
    have h := finrank_iSup_map_le_card_mul
      (randomSubspace (stdOrthonormalBasis ℂ W) Aset U) fun i ↦ (A i).toLinearMap
    rwa [Fintype.card_fin, finrank_randomSubspace, hcard] at h
  · rw [div_le_iff₀ (by positivity), hδ', div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith only [htrade]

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
