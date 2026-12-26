/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.AffineFilterTrimCore
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalFilterIteration
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalMPS
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# Nested-window convergence of iterated 2-local affine filter-and-trim

This module proves nested-window convergence of the literal Step 3 loop
`fullIntervalFilterTrimIterate` for the exact 2-local affine filter `K = 1 - A⁻¹ • H`
(`A = 2 (L + η_LD + 1)`) of ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1640):
given any open-MPS reference subspace `Uref` that is `ε`-close to `G(c₁)` (`0 ≤ c₀ < c₁ < η_LD`)
and any root subspace `S₀` that is `3 / 200`-close to `G(c₁)`, running
`τ = ldAffineRefinementSteps L η_LD c₀ c₁ δ'` steps at trimming radius `ξ_R` satisfying the
per-step leakage budget `ξ_R √((L - 1) Dref²) + √ε ≤ 2 * ldAffinePerStepBudget` yields a
`δ'`-close subspace for `G(c₀)`.
-/

@[expose] public section

open ManyBody (interval)
open scoped MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section AffineRefinementParameters

/-- Explicit iteration count `τ ≥ 1` for the exact 2-local affine filter-and-trim refinement from
`G(c₁)` to `G(c₀)` at accuracy `delta'`:
`max 1 ⌈(A / (2 (c₁ - c₀))) log(4 / delta')⌉`. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1634–1640. -/
noncomputable def ldAffineRefinementSteps (L : ℕ) (etaLD c₀ c₁ delta' : ℝ) : ℕ :=
  max 1 ⌈(affineFilterScale L etaLD / (2 * (c₁ - c₀))) * Real.log (4 / delta')⌉₊

/-- Deterministic in-band amplification envelope `exp(2 c₀ τ / A)` over `τ` affine steps.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640. -/
noncomputable def ldAffineAmplificationBound (L : ℕ) (etaLD c₀ c₁ delta' : ℝ) : ℝ :=
  Real.exp (2 * c₀ * (ldAffineRefinementSteps L etaLD c₀ c₁ delta' : ℝ) /
    affineFilterScale L etaLD)

/-- Deterministic per-step collective-trimming error budget `ζ = delta' / (256 τ M_ub)`.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and eq. `(eq:algo-xi-ld)`. -/
noncomputable def ldAffinePerStepBudget (L : ℕ) (etaLD c₀ c₁ delta' : ℝ) : ℝ :=
  delta' / (256 * (ldAffineRefinementSteps L etaLD c₀ c₁ delta' : ℝ) *
    ldAffineAmplificationBound L etaLD c₀ c₁ delta')


end AffineRefinementParameters

section IteratedAffineConvergence

private theorem affine_ratio_bounds {L : ℕ} {etaLD E0 c₀ c₁ delta' : ℝ}
    (hE0 : 0 ≤ E0) (hE0L : E0 ≤ (L : ℝ)) (hc₀ : 0 ≤ c₀) (hsep : c₀ < c₁) (hc₁ : c₁ < etaLD)
    (hd0 : 0 < delta') :
    let A := affineFilterScale L etaLD
    let lam0 := 1 - (E0 + c₀) / A
    let lam1 := 1 - (E0 + c₁) / A
    let lamMax := 1 - E0 / A
    let M := lamMax / lam0
    let ρ := lam1 / lam0
    let τ := ldAffineRefinementSteps L etaLD c₀ c₁ delta'
    0 < lam0 ∧ 0 ≤ lam1 ∧ 0 ≤ lamMax ∧ 1 ≤ M ∧ M ≤ 2 ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧
      M ^ τ ≤ ldAffineAmplificationBound L etaLD c₀ c₁ delta' ∧
      ρ ^ (2 * τ) ≤ delta' / 4 := by
  intro A lam0 lam1 lamMax M ρ τ
  have hApos : 0 < A := by
    dsimp only [A, affineFilterScale]; linarith only [hc₀, hsep, hc₁, Nat.cast_nonneg (α := ℝ) L]
  have hAdenom : A / 2 ≤ A - (E0 + c₀) := by
    dsimp only [A, affineFilterScale]; linarith only [hE0L, hsep, hc₁]
  have hlam0_half : 1 / 2 ≤ lam0 := by
    have hdiv : (E0 + c₀) / A ≤ 1 / 2 := by rw [div_le_iff₀ hApos]; linarith only [hAdenom]
    dsimp only [lam0]; linarith only [hdiv]
  have hlam0 : 0 < lam0 := by linarith only [hlam0_half]
  have hlam1 : 0 ≤ lam1 := by
    dsimp only [lam1]; rw [sub_nonneg, div_le_one hApos]
    dsimp only [A, affineFilterScale]
    linarith only [hE0L, hc₀, hsep, hc₁, Nat.cast_nonneg (α := ℝ) L]
  have hlamMax : 0 ≤ lamMax := by
    dsimp only [lamMax]; rw [sub_nonneg, div_le_one hApos]
    dsimp only [A, affineFilterScale]
    linarith only [hE0L, hc₀, hsep, hc₁, Nat.cast_nonneg (α := ℝ) L]
  have hM1 : 1 ≤ M := (one_le_div hlam0).mpr (by
    have := div_le_div_of_nonneg_right (show E0 ≤ E0 + c₀ by linarith only [hc₀]) hApos.le
    dsimp only [lam0, lamMax]; linarith only [this])
  have hM_le : M ≤ 1 + 2 * c₀ / A := by
    dsimp only [M]; rw [div_le_iff₀ hlam0]
    have hdiff : lamMax - lam0 = c₀ / A := by dsimp only [lam0, lamMax]; ring
    have hmul := mul_le_mul_of_nonneg_left hlam0_half
      (div_nonneg (show 0 ≤ 2 * c₀ by linarith only [hc₀]) hApos.le)
    have hhalf : 2 * c₀ / A * (1 / 2) = c₀ / A := by ring
    have hexp : (1 + 2 * c₀ / A) * lam0 = lam0 + 2 * c₀ / A * lam0 := by ring
    linarith only [hdiff, hmul, hhalf, hexp]
  have hM2 : M ≤ 2 := by
    have : 2 * c₀ / A ≤ 1 := (div_le_one hApos).mpr (by
      dsimp only [A, affineFilterScale]; linarith only [hsep, hc₁, Nat.cast_nonneg (α := ℝ) L])
    linarith only [hM_le, this]
  have hρ0 : 0 ≤ ρ := div_nonneg hlam1 hlam0.le
  have hρ_le : ρ ≤ 1 - (c₁ - c₀) / A := by
    dsimp only [ρ]; rw [div_le_iff₀ hlam0]
    have hlam0_le1 : lam0 ≤ 1 := by
      have : 0 ≤ (E0 + c₀) / A := div_nonneg (by linarith only [hE0, hc₀]) hApos.le
      dsimp only [lam0]; linarith only [this]
    have hdiff : lam0 - lam1 = (c₁ - c₀) / A := by dsimp only [lam0, lam1]; ring
    have hgap := mul_le_mul_of_nonneg_left hlam0_le1
      (div_nonneg (sub_nonneg.mpr hsep.le) hApos.le)
    linarith only [hdiff, hgap]
  have hρ1 : ρ ≤ 1 := by
    have : 0 ≤ (c₁ - c₀) / A := div_nonneg (sub_nonneg.mpr hsep.le) hApos.le
    linarith only [hρ_le, this]
  refine ⟨hlam0, hlam1, hlamMax, hM1, hM2, hρ0, hρ1, ?_, ?_⟩
  · have hexp1 : M ≤ Real.exp (2 * c₀ / A) :=
      hM_le.trans (by linarith only [Real.add_one_le_exp (2 * c₀ / A)])
    calc M ^ τ ≤ (Real.exp (2 * c₀ / A)) ^ τ := pow_le_pow_left₀ (by positivity) hexp1 τ
      _ = Real.exp ((τ : ℝ) * (2 * c₀ / A)) := (Real.exp_natCast_mul τ (2 * c₀ / A)).symm
      _ = ldAffineAmplificationBound L etaLD c₀ c₁ delta' := by
          unfold ldAffineAmplificationBound; congr 1; ring
  · have hstep : (A / (2 * (c₁ - c₀))) * Real.log (4 / delta') ≤ (τ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hexp_le : ρ ≤ Real.exp (-((c₁ - c₀) / A)) := hρ_le.trans (Real.one_sub_le_exp_neg _)
    have harg : Real.log (4 / delta') ≤ 2 * (τ : ℝ) * ((c₁ - c₀) / A) := by
      have hpos : 0 < 2 * ((c₁ - c₀) / A) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hstep hpos.le
      have hcancel : A / (2 * (c₁ - c₀)) * Real.log (4 / delta') * (2 * ((c₁ - c₀) / A)) =
          Real.log (4 / delta') := by
        field_simp [hApos.ne', (sub_pos.mpr hsep).ne']
      linarith only [hmul, hcancel]
    clear_value τ ρ A
    calc ρ ^ (2 * τ) ≤ (Real.exp (-((c₁ - c₀) / A))) ^ (2 * τ) := pow_le_pow_left₀ hρ0 hexp_le _
      _ = Real.exp (-((2 * (τ : ℝ)) * ((c₁ - c₀) / A))) := by
          rw [← Real.exp_natCast_mul]; push_cast; congr 1; ring
      _ ≤ Real.exp (-Real.log (4 / delta')) := Real.exp_le_exp.mpr (by linarith only [harg])
      _ = delta' / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- Scalar part of the per-step leakage budget of ALVV, arXiv:1602.08828v2, Figure `fig:algo1`
(lines 1634–1640): a leakage `η ≤ δ' / (128 τ M_ub)` with `M^τ ≤ M_ub` accumulates to at most
`δ' / 32` in band and `δ' / 4` out of band over `τ` steps. -/
private theorem affine_budget_bounds {η delta' τ Mτ amp : ℝ} (hτpos : 0 < τ)
    (hMτ1 : 1 ≤ Mτ) (hMamp : Mτ ≤ amp) (hd0 : 0 < delta')
    (hη : η ≤ delta' / (128 * τ * amp)) :
    4 * η * τ * Mτ ≤ delta' / 32 ∧ 32 * η * τ ≤ delta' / 4 := by
  have hden : 0 < 128 * τ * Mτ := mul_pos (mul_pos (by norm_num) hτpos)
    (by linarith only [hMτ1])
  have hη_le : η ≤ delta' / (128 * τ * Mτ) := hη.trans (div_le_div_of_nonneg_left hd0.le hden
    (mul_le_mul_of_nonneg_left hMamp (mul_nonneg (by norm_num) hτpos.le)))
  have hMτ_ne : Mτ ≠ 0 := (by linarith only [hMτ1] : 0 < Mτ).ne'
  constructor
  · have h1 : 4 * η * τ * Mτ ≤ 4 * (delta' / (128 * τ * Mτ)) * τ * Mτ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hη_le (by norm_num)) hτpos.le) (by linarith only [hMτ1])
    have h2 : 4 * (delta' / (128 * τ * Mτ)) * τ * Mτ = delta' / 32 := by
      field_simp [hτpos.ne', hMτ_ne]; ring
    linarith only [h1, h2]
  · have h1 : 32 * η * τ ≤ 32 * (delta' / (128 * τ * Mτ)) * τ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (by norm_num)) hτpos.le
    have h2 : 32 * (delta' / (128 * τ * Mτ)) * τ = delta' / (4 * Mτ) := by
      field_simp [hτpos.ne', hMτ_ne]; ring
    have h3 : delta' / (4 * Mτ) ≤ delta' / 4 :=
      div_le_div_of_nonneg_left hd0.le (by norm_num) (by linarith only [hMτ1])
    linarith only [h1, h2, h3]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- One filter step `v = c⁻¹ K u` with `λ₀ ≤ c` (ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1634–1640): the in-band error grows by at most `λ_max / λ₀`, the out-of-band part shrinks by
`λ₁ / λ₀`, and `‖v‖ ≤ 4`. -/
private theorem filter_step_bounds (G1 : Submodule ℂ E) [G1.HasOrthogonalProjection]
    {K : E →L[ℂ] E} {u w w' : E} {lam0 lam1 lamMax c : ℝ} (hlam0 : 0 < lam0) (hlam1 : 0 ≤ lam1)
    (hlamMax : 0 ≤ lamMax) (hM2 : lamMax / lam0 ≤ 2) (hρ1 : lam1 / lam0 ≤ 1)
    (hc : lam0 ≤ c)
    (hcomm1 : G1.starProjection (K u) = K (G1.starProjection u))
    (hcomm2 : G1ᗮ.starProjection (K u) = K (G1ᗮ.starProjection u))
    (hnorm1 : ‖K (G1.starProjection u - w)‖ ≤ lamMax * ‖G1.starProjection u - w‖)
    (hnorm2 : ‖K (G1ᗮ.starProjection u)‖ ≤ lam1 * ‖G1ᗮ.starProjection u‖)
    (hw : (c⁻¹ : ℝ) • K w = w') (hw' : ‖w'‖ = 1) (he : ‖G1.starProjection u - w‖ ≤ 1 / 2)
    (hγ : ‖G1ᗮ.starProjection u‖ ^ 2 ≤ 2) :
    ‖G1.starProjection (((c⁻¹ : ℝ) : ℂ) • K u) - w'‖ ≤
        lamMax / lam0 * ‖G1.starProjection u - w‖ ∧
      ‖G1ᗮ.starProjection (((c⁻¹ : ℝ) : ℂ) • K u)‖ ≤ lam1 / lam0 * ‖G1ᗮ.starProjection u‖ ∧
      ‖((c⁻¹ : ℝ) : ℂ) • K u‖ ≤ 4 := by
  have hcinv : 0 ≤ c⁻¹ := inv_nonneg.mpr (hlam0.le.trans hc)
  have hG1v_err : ‖G1.starProjection (((c⁻¹ : ℝ) : ℂ) • K u) - w'‖ ≤
      lamMax / lam0 * ‖G1.starProjection u - w‖ := by
    have heq : G1.starProjection (((c⁻¹ : ℝ) : ℂ) • K u) - w' =
        ((c⁻¹ : ℝ) : ℂ) • K (G1.starProjection u - w) := by
      rw [map_smul, hcomm1, ← hw, map_sub, smul_sub, Complex.coe_smul, Complex.coe_smul]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hcinv]
    calc c⁻¹ * ‖K (G1.starProjection u - w)‖
        ≤ c⁻¹ * (lamMax * ‖G1.starProjection u - w‖) := mul_le_mul_of_nonneg_left hnorm1 hcinv
      _ = (lamMax / c) * ‖G1.starProjection u - w‖ := by ring
      _ ≤ lamMax / lam0 * ‖G1.starProjection u - w‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hlamMax hlam0 hc) (norm_nonneg _)
  have hG1ov : ‖G1ᗮ.starProjection (((c⁻¹ : ℝ) : ℂ) • K u)‖ ≤
      lam1 / lam0 * ‖G1ᗮ.starProjection u‖ := by
    rw [map_smul, hcomm2, norm_smul, Complex.norm_real, Real.norm_of_nonneg hcinv]
    calc c⁻¹ * ‖K (G1ᗮ.starProjection u)‖
        ≤ c⁻¹ * (lam1 * ‖G1ᗮ.starProjection u‖) := mul_le_mul_of_nonneg_left hnorm2 hcinv
      _ = (lam1 / c) * ‖G1ᗮ.starProjection u‖ := by ring
      _ ≤ lam1 / lam0 * ‖G1ᗮ.starProjection u‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hlam1 hlam0 hc) (norm_nonneg _)
  refine ⟨hG1v_err, hG1ov, ?_⟩
  generalize ((c⁻¹ : ℝ) : ℂ) • K u = v at hG1v_err hG1ov ⊢
  have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection v G1
  have h1 : ‖G1.starProjection v‖ ≤ 2 := by
    have htri := norm_sub_norm_le (G1.starProjection v) w'
    rw [hw'] at htri
    have h2 := mul_le_mul hM2 he (norm_nonneg _) zero_le_two
    linarith only [htri, hG1v_err, h2]
  have h2 : ‖G1ᗮ.starProjection v‖ ^ 2 ≤ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hG1ov.trans ?_) 2).trans hγ
    exact mul_le_of_le_one_left (norm_nonneg _) hρ1
  have h1sq : ‖G1.starProjection v‖ ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2; linarith only [this]
  have hvsq : ‖v‖ ^ 2 ≤ 4 ^ 2 := by linarith only [hpy, h1sq, h2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hvsq

/-- In-band step of the filter-and-trim induction (ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1634–1640): one filter step multiplies the in-band error by at most `M`, and one trim adds
in-band leakage at most `4 η`. -/
private theorem inband_step_bound (G1 : Submodule ℂ E) [G1.HasOrthogonalProjection]
    {u v u' w w' : E} {M η : ℝ} {n : ℕ} (hM1 : 1 ≤ M) (hη0 : 0 ≤ η)
    (hG1v_err : ‖G1.starProjection v - w'‖ ≤ M * ‖G1.starProjection u - w‖)
    (he_n : ‖G1.starProjection u - w‖ ≤ 4 * η * (n : ℝ) * M ^ n)
    (hleak : ‖G1.starProjection (v - u')‖ ≤ η * ‖v‖) (hv_norm4 : ‖v‖ ≤ 4) :
    ‖G1.starProjection u' - w'‖ ≤ 4 * η * ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) := by
  have hsplit : G1.starProjection u' - w' =
      (G1.starProjection v - w') - G1.starProjection (v - u') := by
    rw [map_sub]; abel
  have h1 : ‖G1.starProjection u' - w'‖ ≤
      ‖G1.starProjection v - w'‖ + ‖G1.starProjection (v - u')‖ := by
    rw [hsplit]; exact norm_sub_le _ _
  have hM1n : (1 : ℝ) ≤ M ^ (n + 1) := one_le_pow₀ hM1
  calc ‖G1.starProjection u' - w'‖
      ≤ M * (4 * η * (n : ℝ) * M ^ n) + η * 4 := by
        have hle1 := hG1v_err.trans (mul_le_mul_of_nonneg_left he_n (by linarith only [hM1]))
        have hle2 := hleak.trans (mul_le_mul_of_nonneg_left hv_norm4 hη0)
        linarith only [h1, hle1, hle2]
    _ = 4 * η * (n : ℝ) * M ^ (n + 1) + 4 * η * 1 := by rw [pow_succ]; ring
    _ ≤ 4 * η * (n : ℝ) * M ^ (n + 1) + 4 * η * M ^ (n + 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hM1n
          (mul_nonneg (by norm_num) hη0 : 0 ≤ 4 * η))
    _ = 4 * η * ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) := by push_cast; ring

/-- Out-of-band step of the filter-and-trim induction (ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, lines 1634–1640): the filter contracts the out-of-band weight by `ρ`, and the trim
moves at most `32 η` of squared weight out of band. -/
private theorem orth_step_bound (G1 : Submodule ℂ E) [G1.HasOrthogonalProjection]
    {u v u' : E} {ρ η : ℝ} {n : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη0 : 0 ≤ η)
    (hu'norm : ‖u'‖ ≤ ‖v‖) (hleak : ‖G1.starProjection (v - u')‖ ≤ η * ‖v‖)
    (hv_norm4 : ‖v‖ ≤ 4) (hG1ov : ‖G1ᗮ.starProjection v‖ ≤ ρ * ‖G1ᗮ.starProjection u‖)
    (hγ_n : ‖G1ᗮ.starProjection u‖ ^ 2 ≤ ρ ^ (2 * n) + 32 * η * (n : ℝ)) :
    ‖G1ᗮ.starProjection u'‖ ^ 2 ≤ ρ ^ (2 * (n + 1)) + 32 * η * ((n + 1 : ℕ) : ℝ) := by
  have hpyu := Submodule.norm_sq_eq_add_norm_sq_starProjection u' G1
  have hpyv := Submodule.norm_sq_eq_add_norm_sq_starProjection v G1
  have hnormsq : ‖u'‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu'norm 2
  have hdiff_G1 : ‖G1.starProjection v‖ - ‖G1.starProjection u'‖ ≤ η * ‖v‖ := by
    calc ‖G1.starProjection v‖ - ‖G1.starProjection u'‖
        ≤ ‖G1.starProjection v - G1.starProjection u'‖ := norm_sub_norm_le _ _
      _ = ‖G1.starProjection (v - u')‖ := by rw [map_sub]
      _ ≤ η * ‖v‖ := hleak
  have hsum_G1 : ‖G1.starProjection v‖ + ‖G1.starProjection u'‖ ≤ 2 * ‖v‖ := by
    have h1 := G1.norm_starProjection_apply_le v
    have h2 := (G1.norm_starProjection_apply_le u').trans hu'norm
    linarith only [h1, h2]
  have hsq_diff : ‖G1.starProjection v‖ ^ 2 - ‖G1.starProjection u'‖ ^ 2 ≤ 32 * η := by
    have hfac : ‖G1.starProjection v‖ ^ 2 - ‖G1.starProjection u'‖ ^ 2 =
        (‖G1.starProjection v‖ + ‖G1.starProjection u'‖) *
          (‖G1.starProjection v‖ - ‖G1.starProjection u'‖) := by ring
    rw [hfac]
    have h1 := mul_le_mul_of_nonneg_left hdiff_G1
      (add_nonneg (norm_nonneg (G1.starProjection v)) (norm_nonneg (G1.starProjection u')))
    have h2 := mul_le_mul_of_nonneg_right hsum_G1 (mul_nonneg hη0 (norm_nonneg v))
    have hv2 : ‖v‖ ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (norm_nonneg v) hv_norm4 2; linarith only [this]
    have h3 : 2 * ‖v‖ * (η * ‖v‖) = 2 * η * ‖v‖ ^ 2 := by ring
    have h4 := mul_le_mul_of_nonneg_left hv2
      (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hη0)
    linarith only [h1, h2, h3, h4]
  have hγv_sq : ‖G1ᗮ.starProjection v‖ ^ 2 ≤ ρ ^ 2 * (ρ ^ (2 * n) + 32 * η * (n : ℝ)) := by
    calc ‖G1ᗮ.starProjection v‖ ^ 2 ≤ (ρ * ‖G1ᗮ.starProjection u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hG1ov 2
      _ = ρ ^ 2 * ‖G1ᗮ.starProjection u‖ ^ 2 := by ring
      _ ≤ ρ ^ 2 * (ρ ^ (2 * n) + 32 * η * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hγ_n (sq_nonneg ρ)
  have hρsq1 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hpow_eq : ρ ^ 2 * ρ ^ (2 * n) = ρ ^ (2 * (n + 1)) := by
    rw [← pow_add, show 2 + 2 * n = 2 * (n + 1) by ring]
  have h32 : ρ ^ 2 * (32 * η * (n : ℝ)) ≤ 32 * η * (n : ℝ) :=
    mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) hη0) (Nat.cast_nonneg n))
      hρsq1
  have hdist_r : ρ ^ 2 * (ρ ^ (2 * n) + 32 * η * (n : ℝ)) =
      ρ ^ (2 * (n + 1)) + ρ ^ 2 * (32 * η * (n : ℝ)) := by rw [mul_add, hpow_eq]
  calc ‖G1ᗮ.starProjection u'‖ ^ 2
      ≤ ‖G1ᗮ.starProjection v‖ ^ 2 +
          (‖G1.starProjection v‖ ^ 2 - ‖G1.starProjection u'‖ ^ 2) := by
        linarith only [hpyu, hpyv, hnormsq]
    _ ≤ ρ ^ (2 * (n + 1)) + 32 * η * (n : ℝ) + 32 * η := by
        linarith only [hγv_sq, hdist_r, h32, hsq_diff]
    _ = ρ ^ (2 * (n + 1)) + 32 * η * ((n + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Final closeness step of ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1640):
a vector `u ∈ S` within `δ' / 32` in band and `δ' / 2` squared out of band of a unit `g ∈ G₁`
forces `S` to capture at least `1 - δ'` of the squared weight of `g`. -/
private theorem one_sub_le_norm_starProjection_sq_of_bounds (G1 S : Submodule ℂ E)
    [G1.HasOrthogonalProjection] [S.HasOrthogonalProjection] {u g : E} {delta' : ℝ}
    (hd0 : 0 < delta') (hd1 : delta' < 1) (hu : u ∈ S) (hg : g ∈ G1) (hgnorm : ‖g‖ = 1)
    (heτ_bound : ‖G1.starProjection u - g‖ ≤ delta' / 32)
    (hγτ_bound : ‖G1ᗮ.starProjection u‖ ^ 2 ≤ delta' / 2) :
    1 - delta' ≤ ‖S.starProjection g‖ ^ 2 := by
  have hdist : ‖u - g‖ ^ 2 ≤ delta' := by
    have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection (u - g) G1
    have hG1g : G1.starProjection g = g := G1.starProjection_eq_self_iff.mpr hg
    have hG1og : G1ᗮ.starProjection g = 0 := G1ᗮ.starProjection_apply_eq_zero_iff.mpr
      (by rw [Submodule.orthogonal_orthogonal]; exact hg)
    rw [map_sub, map_sub, hG1g, hG1og, sub_zero] at hpy
    have h1 : ‖G1.starProjection u - g‖ ^ 2 ≤ (delta' / 32) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) heτ_bound 2
    have h2 : (delta' / 32) ^ 2 ≤ delta' / 2 := by
      have hsq : delta' ^ 2 ≤ delta' := by
        simpa [sq] using mul_le_mul_of_nonneg_left hd1.le hd0.le
      linarith only [hsq, hd0]
    linarith only [hpy, h1, h2, hγτ_bound]
  have hproj_sq : ‖g - S.starProjection g‖ ^ 2 ≤ ‖g - u‖ ^ 2 := by
    have horth : inner ℂ (g - S.starProjection g) (S.starProjection g - u) = 0 := by
      rw [show g - S.starProjection g = Sᗮ.starProjection g from
        (Submodule.starProjection_orthogonal_val (K := S) g).symm]
      exact Submodule.inner_left_of_mem_orthogonal
        (S.sub_mem (S.starProjection_apply_mem g) hu) (Sᗮ.starProjection_apply_mem g)
    have hsplit : g - u = (g - S.starProjection g) + (S.starProjection g - u) := by abel
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth]
    simp only [map_zero, mul_zero, add_zero]
    linarith only [sq_nonneg ‖S.starProjection g - u‖]
  have hpyS := Submodule.norm_sq_eq_add_norm_sq_starProjection g S
  have h1 : ‖g - S.starProjection g‖ ^ 2 ≤ delta' := by
    calc ‖g - S.starProjection g‖ ^ 2 ≤ ‖g - u‖ ^ 2 := hproj_sq
      _ = ‖u - g‖ ^ 2 := by rw [norm_sub_rev]
      _ ≤ delta' := hdist
  have h2 : g - S.starProjection g = Sᗮ.starProjection g := by
    rw [Submodule.starProjection_orthogonal_val]
  rw [hgnorm, one_pow, ← h2] at hpyS
  linarith only [hpyS, h1]

/-- **Nested-window convergence of literal `fullIntervalFilterTrimIterate` for `K = 1 - A⁻¹ • H`.**
For `0 ≤ c₀ < c₁ < etaLD`, `0 < delta' < 1`, and any open-MPS reference `Uref` that is `eps`-close
to `G(c₁)` with `xiR √((L - 1) Dref²) + √eps ≤ 2 * ldAffinePerStepBudget L etaLD c₀ c₁ delta'`,
running `τ = ldAffineRefinementSteps L etaLD c₀ c₁ delta'` steps of `fullIntervalFilterTrimIterate`
refines any `3 / 200`-close subspace for `G(c₁)` into a `delta'`-close subspace for `G(c₀)`.
ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1640) and Theorem 6.3 (`t:alg2`). -/
theorem isCloseTo_fullIntervalFilterTrimIterate_affine {L q Dref : ℕ}
    (hq : 0 < q) (hDref : 1 ≤ Dref)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {etaLD c₀ c₁ delta' xiR eps : ℝ} (hc₀ : 0 ≤ c₀) (hsep : c₀ < c₁) (hc₁ : c₁ < etaLD)
    (hd0 : 0 < delta') (hd1 : delta' < 1) (hxi : 0 < xiR)
    (Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (hUG : let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      Submodule.IsCloseTo eps Uref
        (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw + c₁)))
    (hU : ∀ y ∈ Uref, IsOpenMPS L q Dref (fun z ↦ y z))
    (hbudget : xiR * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) + Real.sqrt eps ≤
      2 * ldAffinePerStepBudget L etaLD c₀ c₁ delta')
    (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))
    (hS₀ : let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let hRaw : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      Submodule.IsCloseTo (3 / 200 : ℝ) (nativeFullIntervalSpace L q S₀)
        (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw + c₁))) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let K := affineFilterCLM Φ (affineFilterScale L etaLD)
    let τ := ldAffineRefinementSteps L etaLD c₀ c₁ delta'
    Submodule.IsCloseTo delta'
      (nativeFullIntervalSpace L q (fullIntervalFilterTrimIterate L q K xiR S₀ τ))
      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw + c₀)) := by
  intro config hRaw K τ
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨hE0, hE0L, -⟩ := bond_hamiltonian_eigenvalues_bounds hq Φ h0 h1
  let A := affineFilterScale L etaLD
  let G0 := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
    (minEigenvalue hRaw + c₀)
  let G1 := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
    (minEigenvalue hRaw + c₁)
  have hG01 : G0 ≤ G1 :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues
      (by linarith only [hsep])
  let lam0 := 1 - (minEigenvalue hRaw + c₀) / A
  let lam1 := 1 - (minEigenvalue hRaw + c₁) / A
  let lamMax := 1 - minEigenvalue hRaw / A
  let M := lamMax / lam0
  let ρ := lam1 / lam0
  obtain ⟨hlam0, hlam1, hlamMax, hM1, hM2, hρ0, hρ1, hMpow_le, hρpow_le⟩ :=
    affine_ratio_bounds (L := L) hE0 hE0L hc₀ hsep hc₁ hd0
  obtain ⟨hKcomm1, hKcomm2, hKnorm1, hKnorm2, htraj_ex⟩ :=
    affineFilter_spectral_properties hq Φ h0 h1 hc₀ hsep hc₁
  have hτ1 : 1 ≤ τ := le_max_left _ _
  have hτpos : (0 : ℝ) < τ := by exact_mod_cast (by omega : 0 < τ)
  have hMτ1 : (1 : ℝ) ≤ M ^ τ := one_le_pow₀ hM1
  let η : ℝ := xiR * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) + Real.sqrt eps
  have hη0 : 0 ≤ η := by positivity
  obtain ⟨h4η_tau, h32η_tau⟩ :=
    affine_budget_bounds hτpos hMτ1 hMpow_le hd0 (hbudget.trans (le_of_eq (by
      unfold ldAffinePerStepBudget; ring)))
  rw [Submodule.isCloseTo_iff]
  intro t ht
  by_cases ht0 : t = 0
  · simp [ht0]
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  let g := ((‖t‖⁻¹ : ℝ) : ℂ) • t
  have hgG0 : g ∈ G0 := Submodule.smul_mem G0 _ ht
  have hgnorm : ‖g‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le),
      inv_mul_cancel₀ htpos.ne']
  obtain ⟨htraj, ct, hhtraj, hhtraj_tau, hct_step⟩ := htraj_ex τ g hgG0 hgnorm
  have hinv : ∀ n ≤ τ,
      ∃ u ∈ nativeFullIntervalSpace L q (fullIntervalFilterTrimIterate L q K xiR S₀ n),
        ‖G1.starProjection u - htraj n‖ ≤ 4 * η * (n : ℝ) * M ^ n ∧
        ‖G1ᗮ.starProjection u‖ ^ 2 ≤ ρ ^ (2 * n) + 32 * η * (n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨u0, hu0, hPu0, -, hu0n⟩ :=
        hS₀.exists_mem_starProjection_eq_and_norm_sq_le (by norm_num)
          (hG01 (by convert (hhtraj 0 (Nat.zero_le τ)).1 using 0))
      refine ⟨u0, hu0, by rw [hPu0, sub_self, norm_zero]; simp, ?_⟩
      have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection u0 G1
      rw [hPu0] at hpy
      rw [(hhtraj 0 (Nat.zero_le τ)).2, one_pow] at hpy hu0n
      simp only [mul_zero, pow_zero, Nat.cast_zero, add_zero]
      linarith only [hpy, hu0n]
    | succ n ih =>
      intro hntau
      obtain ⟨u, hu, he_n, hγ_n⟩ := ih (by omega)
      obtain ⟨hct_lo, hT_htraj⟩ := hct_step n (by omega)
      let v : EuclideanSpace ℂ (Fin L → Fin q) := (((ct n)⁻¹ : ℝ) : ℂ) • K u
      have hv_mem : v ∈ nativeFullIntervalSpace L q
          ((fullIntervalFilterTrimIterate L q K xiR S₀ n).map
            (fullIntervalFilter L q K).toLinearMap) := by
        rw [nativeFullIntervalSpace_filter_image]
        exact Submodule.smul_mem _ _ ⟨u, hu, rfl⟩
      have he_half : 4 * η * (n : ℝ) * M ^ n ≤ 1 / 2 := by
        have hMn : M ^ n ≤ M ^ τ := pow_le_pow_right₀ hM1 (by omega)
        have hnR : (n : ℝ) ≤ (τ : ℝ) := by exact_mod_cast (by omega : n ≤ τ)
        have hprod : 4 * η * (n : ℝ) * M ^ n ≤ 4 * η * (τ : ℝ) * M ^ τ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnR (mul_nonneg (by norm_num) hη0)) hMn
            (pow_nonneg (by linarith only [hM1]) n)
            (mul_nonneg (mul_nonneg (by norm_num) hη0) hτpos.le)
        linarith only [hprod, h4η_tau, hd1]
      have hγ_two : ‖G1ᗮ.starProjection u‖ ^ 2 ≤ 2 := by
        have hnR : (n : ℝ) ≤ (τ : ℝ) := by exact_mod_cast (by omega : n ≤ τ)
        have hητ : 32 * η * (n : ℝ) ≤ delta' / 4 :=
          (mul_le_mul_of_nonneg_left hnR (mul_nonneg (by norm_num) hη0)).trans h32η_tau
        have hρn1 : ρ ^ (2 * n) ≤ 1 := pow_le_one₀ hρ0 hρ1
        linarith only [hγ_n, hητ, hρn1, hd1]
      obtain ⟨hG1v_err, hG1ov, hv_norm4⟩ := filter_step_bounds G1 (K := K) (u := u)
        hlam0 hlam1 hlamMax hM2 hρ1 hct_lo (hKcomm1 u) (hKcomm2 u)
        (hKnorm1 _) (hKnorm2 _ (by convert G1ᗮ.starProjection_apply_mem u using 0))
        hT_htraj (hhtraj (n + 1) hntau).2 (he_n.trans he_half) hγ_two
      obtain ⟨u', hu', hu'norm, hleak⟩ :=
        norm_starProjection_sub_trimProj_le hDref hxi _ hUG hU hv_mem
      refine ⟨u', hu', ?_, ?_⟩
      · exact inband_step_bound G1 hM1 hη0 hG1v_err he_n (by convert hleak using 0) hv_norm4
      · exact orth_step_bound G1 hρ0 hρ1 hη0 hu'norm (by convert hleak using 0) hv_norm4 hG1ov
          hγ_n
  obtain ⟨uτ, huτ, heτ, hγτ⟩ := hinv τ le_rfl
  rw [hhtraj_tau] at heτ
  set Sτ := nativeFullIntervalSpace L q (fullIntervalFilterTrimIterate L q K xiR S₀ τ)
  have hSτ_g := one_sub_le_norm_starProjection_sq_of_bounds G1 Sτ hd0 hd1 huτ (hG01 hgG0)
    hgnorm (heτ.trans h4η_tau) (by linarith only [hγτ, hρpow_le, h32η_tau])
  have hscale : Sτ.starProjection g = ((‖t‖⁻¹ : ℝ) : ℂ) • Sτ.starProjection t := by
    dsimp only [g]; rw [map_smul]
  rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le),
    mul_pow, inv_pow] at hSτ_g
  have hmul := mul_le_mul_of_nonneg_right hSτ_g (sq_nonneg ‖t‖)
  have hcancel : (‖t‖ ^ 2)⁻¹ * ‖Sτ.starProjection t‖ ^ 2 * ‖t‖ ^ 2 = ‖Sτ.starProjection t‖ ^ 2 := by
    field_simp [htpos.ne']
  linarith only [hmul, hcancel]


/-- **Trimming radius for a reference bond.** At radius `ξ = ζ / (D √(L + 1))` the trimming
leakage of a bond-`D` reference with reference accuracy `ζ²` is at most `2 ζ`: this is the
per-step leakage budget of `isCloseTo_fullIntervalFilterTrimIterate_affine`. ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640. -/
theorem trimRadius_budget_le (L : ℕ) {D : ℕ} (hD : 1 ≤ D) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ζ / ((D : ℝ) * Real.sqrt ((L : ℝ) + 1)) * Real.sqrt (((L - 1 : ℕ) : ℝ) * (D ^ 2 : ℕ)) +
      Real.sqrt (ζ ^ 2) ≤ 2 * ζ := by
  have hLle : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (by omega : L - 1 ≤ L + 1)
  have hroot : Real.sqrt (((L - 1 : ℕ) : ℝ) * (D ^ 2 : ℕ)) ≤ (D : ℝ) * Real.sqrt ((L : ℝ) + 1) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLle) (Nat.cast_nonneg _)
  have hpos : 0 < (D : ℝ) * Real.sqrt ((L : ℝ) + 1) :=
    mul_pos (by exact_mod_cast hD) (Real.sqrt_pos.mpr (by positivity))
  rw [Real.sqrt_sq hζ, div_mul_eq_mul_div]
  have h : ζ * Real.sqrt (((L - 1 : ℕ) : ℝ) * (D ^ 2 : ℕ)) / ((D : ℝ) * Real.sqrt ((L : ℝ) + 1)) ≤
      ζ := (div_le_iff₀ hpos).mpr (by linarith only [mul_le_mul_of_nonneg_left hroot hζ])
  linarith only [h]

/-- Every vector of a full-interval span with trimming rank bound `count / ξ²` is an open
matrix product state of bond `count ⌈count / ξ²⌉`. -/
theorem isOpenMPS_of_mem_nativeFullIntervalSpace_of_rankBound {L q count : ℕ}
    {xiR : ℝ} (hxiR0 : 0 < xiR)
    {R : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (hRspan : IsIntervalSpanWithRankBound L q 0 L count xiR R) :
    ∀ y ∈ nativeFullIntervalSpace L q R,
      IsOpenMPS L q (count * ⌈(count : ℝ) / xiR ^ 2⌉₊) (fun z ↦ y z) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨n, hn, vectors, hspan, hranks⟩ := hRspan
  have hrank (k : Fin n) (j : ℕ) (hj : j < L - 1) :
      Matrix.schmidtRank (WithLp.ofLp
        (ManyBody.cutVector (intervalTrimCut L 0 L j) (vectors k))) ≤
        ⌈(count : ℝ) / xiR ^ 2⌉₊ := by
    have hreal : (Matrix.schmidtRank (WithLp.ofLp
        (ManyBody.cutVector (intervalTrimCut L 0 L j) (vectors k))) : ℝ) ≤
        (count : ℝ) / xiR ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hxiR0), mul_comm]; exact hranks j hj k
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  exact (isOpenMPS_fullIntervalRead_of_mem_span vectors hrank (by rw [← hspan]; exact hy)).mono
    (Nat.mul_le_mul_right _ hn)

end IteratedAffineConvergence

end TNLean.MPS.AreaLaw.ALVV
