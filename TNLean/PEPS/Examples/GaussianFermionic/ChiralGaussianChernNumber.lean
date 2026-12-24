/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TNLean.PEPS.Examples.GaussianFermionic.ChiralGaussianPEPS

/-!
# Stereographic Berry curvature, Chern number, and gaplessness of the chiral Gaussian PEPS

**Sources.** Wahl, Haßler, Tu, Cirac, Schuch 2014 (arXiv:1405.0447, Phys. Rev. B 90, 115133),
§§II–III (`References/1405.0447/resubmit_v05.tex` lines 216–456, especially `eq:dx`–`eq:dz` and
`eq:Chern`); Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Appendix A.

For every parameter `lam ∈ (0, 1)`, this module establishes:
1. The exact stereographic parametrization of `(d_x, d_y, d_z)` on `(0, 2π)²` in terms of
   `u_lam(θ) = c(lam) cos(θ/2) / sin(θ/2)` with `c(lam) = lam / (2 * (1 - lam)) > 0`.
2. Partial differentiability of `(d_x, d_y, d_z)` on `(0, 2π)²`, the closed-form Berry curvature
   `Ω_lam(kx, ky) = -2 u'(kx) v'(ky) / (1 + u(kx)² + v(ky)²)²`, its strict negativity, uniform
   boundedness, `2π`-periodicity in each momentum coordinate, and integrability on `(0, 2π)²`.
3. Exact evaluation of the quantized Chern number `C(lam) = -1` (independent of `lam ∈ (0, 1)`),
   as an iterated interval integral on `[0, 2π]²`, on the symmetric Brillouin zone `[-π, π]²`
   (matching arXiv:1405.0447 `eq:Chern`), and as a two-dimensional product-measure integral on
   `(0, 2π)²`, via elementary antiderivatives and the fundamental theorem of calculus.
4. Gaplessness no-go for quadratic Bloch parent Hamiltonians: any two-band Bloch parent
   Hamiltonian `H(k) = ε(k) (d_x σ_x + d_y σ_y + d_z σ_z)` (with or without a scalar shift
   `μ(k) • 1`) that is Fréchet differentiable at `k = (0, 0)` must satisfy `ε(0, 0) = 0`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter MeasureTheory Set

namespace TNLean.PEPS

/-! ### Exact stereographic parametrization on `(0, 2π)²` -/

/-- Positive stereographic scale factor `c(lam) = lam / (2 (1 - lam))` for `lam ∈ (0, 1)`.
Source: arXiv:1405.0447, §II.B (`eq:dx`–`eq:dz`, lines 335–339). -/
noncomputable def chiralStereoScale (lam : ℝ) : ℝ :=
  lam / (2 * (1 - lam))

/-- Stereographic coordinate `u_lam(θ) = c(lam) cos(θ/2) / sin(θ/2)` on `(0, 2π)`.
Source: arXiv:1405.0447, §II.B (`eq:dx`–`eq:dz`, lines 335–339). -/
noncomputable def chiralStereoCoord (lam θ : ℝ) : ℝ :=
  chiralStereoScale lam * (Real.cos (θ / 2) / Real.sin (θ / 2))

/-- For `lam ∈ (0, 1)`, the stereographic scale factor `chiralStereoScale lam` is positive. -/
theorem chiralStereoScale_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    0 < chiralStereoScale lam := by
  have : 0 < 1 - lam := sub_pos.mpr h1
  unfold chiralStereoScale; positivity

private lemma sin_half_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])

private lemma one_sub_cos_eq_two_sin_sq_half (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
  rw [h1, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma sin_eq_two_sin_half_cos_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have h1 : Real.sin θ = Real.sin (2 * (θ / 2)) := by ring_nf
  rw [h1, Real.sin_two_mul]

private lemma one_sub_cos_mul_cos_eq_half (kx ky : ℝ) :
    1 - Real.cos kx * Real.cos ky =
      2 * Real.sin (kx / 2) ^ 2 * Real.cos (ky / 2) ^ 2 +
        2 * Real.sin (ky / 2) ^ 2 * Real.cos (kx / 2) ^ 2 := by
  have hx : Real.cos kx = 1 - 2 * Real.sin (kx / 2) ^ 2 := by
    linarith [one_sub_cos_eq_two_sin_sq_half kx]
  have hy : Real.cos ky = 1 - 2 * Real.sin (ky / 2) ^ 2 := by
    linarith [one_sub_cos_eq_two_sin_sq_half ky]
  rw [hx, hy, show Real.cos (kx / 2) ^ 2 = 1 - Real.sin (kx / 2) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (kx / 2)],
    show Real.cos (ky / 2) ^ 2 = 1 - Real.sin (ky / 2) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (ky / 2)]]; ring

private lemma stereo_denom_pos (u v : ℝ) : 0 < 1 + u ^ 2 + v ^ 2 := by positivity

/-- Exact stereographic factorization of `chiralDetReal lam kx ky` on `(0, 2π)²`.
Source: arXiv:1405.0447, lines 336–339. -/
theorem chiralDetReal_eq_stereo {lam kx ky : ℝ} (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hky : ky ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    chiralDetReal lam kx ky =
      16 * (1 - lam) ^ 2 * Real.sin (kx / 2) ^ 2 * Real.sin (ky / 2) ^ 2 *
        (1 + chiralStereoCoord lam kx ^ 2 + chiralStereoCoord lam ky ^ 2) := by
  have hsx := (sin_half_pos hkx).ne'; have hsy := (sin_half_pos hky).ne'
  have h1m := sub_ne_zero.mpr h1.ne'
  unfold chiralDetReal chiralStereoCoord chiralStereoScale
  rw [one_sub_cos_eq_two_sin_sq_half kx, one_sub_cos_eq_two_sin_sq_half ky,
    one_sub_cos_mul_cos_eq_half kx ky]
  field_simp [hsx, hsy, h1m]; ring

/-- On `(0, 2π)²`, `chiralDetReal lam kx ky` is strictly positive for `lam < 1`. -/
theorem chiralDetReal_pos_of_mem_Ioo {lam kx ky : ℝ} (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hky : ky ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    0 < chiralDetReal lam kx ky := by
  rw [chiralDetReal_eq_stereo h1 hkx hky]
  have := sin_half_pos hkx; have := sin_half_pos hky; have := sub_pos.mpr h1
  have := stereo_denom_pos (chiralStereoCoord lam kx) (chiralStereoCoord lam ky); positivity

/-- Exact stereographic formula for `d_x(lam, kx, ky)` on `(0, 2π)²`:
`d_x = -2 u / (1 + u² + v²)`. Source: arXiv:1405.0447, line 336 (`eq:dx`). -/
theorem chiralBlochDx_eq_stereo {lam kx ky : ℝ} (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hky : ky ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    chiralBlochDx lam kx ky =
      -(2 * chiralStereoCoord lam kx) /
        (1 + chiralStereoCoord lam kx ^ 2 + chiralStereoCoord lam ky ^ 2) := by
  have hsx := (sin_half_pos hkx).ne'; have hsy := (sin_half_pos hky).ne'
  have h1m := sub_ne_zero.mpr h1.ne'
  have hR := (stereo_denom_pos (chiralStereoCoord lam kx) (chiralStereoCoord lam ky)).ne'
  rw [chiralBlochDx, chiralDetReal_eq_stereo h1 hkx hky, sin_eq_two_sin_half_cos_half kx,
    one_sub_cos_eq_two_sin_sq_half ky]
  unfold chiralStereoCoord chiralStereoScale at hR ⊢; field_simp [hsx, hsy, h1m, hR]; ring

private lemma chiralBloch_swap (lam kx ky : ℝ) :
    chiralBlochDy lam kx ky = -chiralBlochDx lam ky kx ∧
    chiralBlochDx lam kx ky = -chiralBlochDy lam ky kx ∧
    chiralBlochDz lam kx ky = chiralBlochDz lam ky kx := by
  have hd : chiralDetReal lam kx ky = chiralDetReal lam ky kx := by unfold chiralDetReal; ring
  exact ⟨by simp only [chiralBlochDy, chiralBlochDx, hd, neg_div, neg_neg],
    by simp only [chiralBlochDx, chiralBlochDy, hd, neg_div],
    by simp only [chiralBlochDz, hd]; split_ifs <;> ring⟩

/-- Exact stereographic formula for `d_y(lam, kx, ky)` on `(0, 2π)²`:
`d_y = 2 v / (1 + u² + v²)`. Source: arXiv:1405.0447, line 337 (`eq:dy`). -/
theorem chiralBlochDy_eq_stereo {lam kx ky : ℝ} (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hky : ky ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    chiralBlochDy lam kx ky =
      (2 * chiralStereoCoord lam ky) /
        (1 + chiralStereoCoord lam kx ^ 2 + chiralStereoCoord lam ky ^ 2) := by
  rw [(chiralBloch_swap lam kx ky).1, chiralBlochDx_eq_stereo h1 hky hkx]; ring

/-- Exact stereographic formula for `d_z(lam, kx, ky)` on `(0, 2π)²`:
`d_z = (1 - u² - v²) / (1 + u² + v²)`. Source: arXiv:1405.0447, line 338 (`eq:dz`). -/
theorem chiralBlochDz_eq_stereo {lam kx ky : ℝ} (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hky : ky ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    chiralBlochDz lam kx ky =
      (1 - chiralStereoCoord lam kx ^ 2 - chiralStereoCoord lam ky ^ 2) /
        (1 + chiralStereoCoord lam kx ^ 2 + chiralStereoCoord lam ky ^ 2) := by
  have hdet_ne := (chiralDetReal_pos_of_mem_Ioo h1 hkx hky).ne'
  have hsx := (sin_half_pos hkx).ne'; have hsy := (sin_half_pos hky).ne'
  have h1m := sub_ne_zero.mpr h1.ne'
  have hR := (stereo_denom_pos (chiralStereoCoord lam kx) (chiralStereoCoord lam ky)).ne'
  simp only [chiralBlochDz, hdet_ne, ↓reduceIte]
  rw [chiralDetReal_eq_stereo h1 hkx hky, one_sub_cos_eq_two_sin_sq_half kx,
    one_sub_cos_eq_two_sin_sq_half ky, one_sub_cos_mul_cos_eq_half kx ky]
  unfold chiralStereoCoord chiralStereoScale at hR ⊢; field_simp [hsx, hsy, h1m, hR]; ring

/-! ### Partial derivatives and exact Berry curvature on `(0, 2π)²` -/

/-- Exact derivative of the stereographic coordinate `u_lam(θ) = c(lam) cos(θ/2) / sin(θ/2)`
on `(0, 2π)`: `u_lam'(θ) = -c(lam) / (2 sin²(θ/2))`. -/
theorem hasDerivAt_chiralStereoCoord {lam θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    HasDerivAt (chiralStereoCoord lam)
      (-(chiralStereoScale lam / (2 * Real.sin (θ / 2) ^ 2))) θ := by
  have hs := (sin_half_pos hθ).ne'
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  have hquot : HasDerivAt (fun t : ℝ => Real.cos (t / 2) / Real.sin (t / 2))
      (-(1 / (2 * Real.sin (θ / 2) ^ 2))) θ := by
    convert (hhalf.cos).div (hhalf.sin) hs using 1
    have hsc := Real.sin_sq_add_cos_sq (θ / 2); field_simp [hs]; linarith
  change HasDerivAt
    (fun t : ℝ => chiralStereoScale lam * (Real.cos (t / 2) / Real.sin (t / 2))) _ θ
  convert hquot.const_mul (chiralStereoScale lam) using 1; ring

/-- Stereographic identity relating `sin²(θ/2)` to `u_lam(θ)`:
`c(lam) / (2 sin²(θ/2)) = (c(lam)² + u_lam(θ)²) / (2 c(lam))`. -/
theorem chiralStereoCoord_deriv_eq_quad {lam θ : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    chiralStereoScale lam / (2 * Real.sin (θ / 2) ^ 2) =
      (chiralStereoScale lam ^ 2 + chiralStereoCoord lam θ ^ 2) / (2 * chiralStereoScale lam) := by
  have hc := (chiralStereoScale_pos h0 h1).ne'; have hs := (sin_half_pos hθ).ne'
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  unfold chiralStereoCoord; field_simp [hc, hs]; linear_combination -hsc

/-- Partial derivatives of `(d_x, d_y, d_z)` with respect to `kx` on `(0, 2π)²`. -/
theorem hasDerivAt_chiralBloch_kx {lam kx ky : ℝ} (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hky : ky ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    let u := chiralStereoCoord lam kx
    let v := chiralStereoCoord lam ky
    let u' := -(chiralStereoScale lam / (2 * Real.sin (kx / 2) ^ 2))
    HasDerivAt (fun t : ℝ => chiralBlochDx lam t ky)
      ((2 * (u ^ 2 - v ^ 2 - 1) / (1 + u ^ 2 + v ^ 2) ^ 2) * u') kx ∧
    HasDerivAt (fun t : ℝ => chiralBlochDy lam t ky)
      ((-(4 * u * v) / (1 + u ^ 2 + v ^ 2) ^ 2) * u') kx ∧
    HasDerivAt (fun t : ℝ => chiralBlochDz lam t ky)
      ((-(4 * u) / (1 + u ^ 2 + v ^ 2) ^ 2) * u') kx := by
  set u := chiralStereoCoord lam kx; set v := chiralStereoCoord lam ky
  have hR := (stereo_denom_pos u v).ne'
  have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2 + v ^ 2) (2 * u) u := by
    convert ((hasDerivAt_pow 2 u).const_add (1 : ℝ)).add_const (v ^ 2) using 1; ring
  have hdu := hasDerivAt_chiralStereoCoord (lam := lam) hkx
  have hmem := Ioo_mem_nhds hkx.1 hkx.2
  refine ⟨?_, ?_, ?_⟩
  · have hx : HasDerivAt (fun t : ℝ => -(2 * t) / (1 + t ^ 2 + v ^ 2))
        (2 * (u ^ 2 - v ^ 2 - 1) / (1 + u ^ 2 + v ^ 2) ^ 2) u := by
      have hnum : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) u :=
        (by simpa using (hasDerivAt_id u).const_mul (-2 : ℝ) :
          HasDerivAt (fun t : ℝ => (-2 : ℝ) * t) (-2) u).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by ring)
      convert hnum.div hden hR using 1; field_simp [hR]; ring
    exact (hx.comp (h := chiralStereoCoord lam) kx hdu).congr_of_eventuallyEq
      (by filter_upwards [hmem] with t ht; exact chiralBlochDx_eq_stereo h1 ht hky)
  · have hy : HasDerivAt (fun t : ℝ => (2 * v) / (1 + t ^ 2 + v ^ 2))
        (-(4 * u * v) / (1 + u ^ 2 + v ^ 2) ^ 2) u := by
      convert (hasDerivAt_const u (2 * v)).div hden hR using 1; field_simp [hR]; ring
    exact (hy.comp (h := chiralStereoCoord lam) kx hdu).congr_of_eventuallyEq
      (by filter_upwards [hmem] with t ht; exact chiralBlochDy_eq_stereo h1 ht hky)
  · have hz : HasDerivAt (fun t : ℝ => (1 - t ^ 2 - v ^ 2) / (1 + t ^ 2 + v ^ 2))
        (-(4 * u) / (1 + u ^ 2 + v ^ 2) ^ 2) u := by
      have hnum : HasDerivAt (fun t : ℝ => 1 - t ^ 2 - v ^ 2) (-(2 * u)) u := by
        convert ((hasDerivAt_pow 2 u).const_sub (1 : ℝ)).sub_const (v ^ 2) using 1; ring
      convert hnum.div hden hR using 1; field_simp [hR]; ring
    exact (hz.comp (h := chiralStereoCoord lam) kx hdu).congr_of_eventuallyEq
      (by filter_upwards [hmem] with t ht; exact chiralBlochDz_eq_stereo h1 ht hky)

/-- Partial derivatives of `(d_x, d_y, d_z)` with respect to `ky` on `(0, 2π)²`. -/
theorem hasDerivAt_chiralBloch_ky {lam kx ky : ℝ} (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hky : ky ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    let u := chiralStereoCoord lam kx
    let v := chiralStereoCoord lam ky
    let v' := -(chiralStereoScale lam / (2 * Real.sin (ky / 2) ^ 2))
    HasDerivAt (fun t : ℝ => chiralBlochDx lam kx t)
      (((4 * u * v) / (1 + u ^ 2 + v ^ 2) ^ 2) * v') ky ∧
    HasDerivAt (fun t : ℝ => chiralBlochDy lam kx t)
      ((2 * (1 + u ^ 2 - v ^ 2) / (1 + u ^ 2 + v ^ 2) ^ 2) * v') ky ∧
    HasDerivAt (fun t : ℝ => chiralBlochDz lam kx t)
      ((-(4 * v) / (1 + u ^ 2 + v ^ 2) ^ 2) * v') ky := by
  obtain ⟨hdx, hdy, hdz⟩ := hasDerivAt_chiralBloch_kx h1 hky hkx
  refine ⟨?_, ?_, ?_⟩
  · convert hdy.neg.congr_of_eventuallyEq
      (Eventually.of_forall fun t => (chiralBloch_swap lam kx t).2.1) using 1; ring
  · convert hdx.neg.congr_of_eventuallyEq
      (Eventually.of_forall fun t => (chiralBloch_swap lam kx t).1) using 1; ring
  · convert hdz.congr_of_eventuallyEq
      (Eventually.of_forall fun t => (chiralBloch_swap lam kx t).2.2) using 1; ring

/-- Berry curvature `Ω_lam(kx, ky) = (1/2) d̂ · (∂_{kx} d̂ × ∂_{ky} d̂)` of the chiral Gaussian
fermionic PEPS Bloch vector. Source: arXiv:1405.0447, line 391 (`eq:Chern`). -/
noncomputable def chiralBerryCurvature (lam kx ky : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (chiralBlochDx lam kx ky *
        (deriv (fun t => chiralBlochDy lam t ky) kx * deriv (fun t => chiralBlochDz lam kx t) ky -
          deriv (fun t => chiralBlochDz lam t ky) kx * deriv (fun t => chiralBlochDy lam kx t) ky) +
      chiralBlochDy lam kx ky *
        (deriv (fun t => chiralBlochDz lam t ky) kx * deriv (fun t => chiralBlochDx lam kx t) ky -
          deriv (fun t => chiralBlochDx lam t ky) kx * deriv (fun t => chiralBlochDz lam kx t) ky) +
      chiralBlochDz lam kx ky *
        (deriv (fun t => chiralBlochDx lam t ky) kx * deriv (fun t => chiralBlochDy lam kx t) ky -
          deriv (fun t => chiralBlochDy lam t ky) kx * deriv (fun t => chiralBlochDx lam kx t) ky))

/-- Closed-form Berry curvature in stereographic coordinates on `(0, 2π)²`:
`Ω_lam(kx, ky) = (-2 / (1 + u² + v²)²) * u'(kx) * v'(ky)`.
Source: arXiv:1405.0447, §II.B (`eq:Chern`, line 391). -/
theorem chiralBerryCurvature_eq_stereo {lam kx ky : ℝ} (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hky : ky ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    chiralBerryCurvature lam kx ky =
      (-(2 / (1 + chiralStereoCoord lam kx ^ 2 + chiralStereoCoord lam ky ^ 2) ^ 2)) *
        (-(chiralStereoScale lam / (2 * Real.sin (kx / 2) ^ 2))) *
        (-(chiralStereoScale lam / (2 * Real.sin (ky / 2) ^ 2))) := by
  have hR := (stereo_denom_pos (chiralStereoCoord lam kx) (chiralStereoCoord lam ky)).ne'
  obtain ⟨hdx_x, hdy_x, hdz_x⟩ := hasDerivAt_chiralBloch_kx h1 hkx hky
  obtain ⟨hdx_y, hdy_y, hdz_y⟩ := hasDerivAt_chiralBloch_ky h1 hkx hky
  unfold chiralBerryCurvature
  rw [chiralBlochDx_eq_stereo h1 hkx hky, chiralBlochDy_eq_stereo h1 hkx hky,
    chiralBlochDz_eq_stereo h1 hkx hky, hdx_x.deriv, hdy_x.deriv, hdz_x.deriv,
    hdx_y.deriv, hdy_y.deriv, hdz_y.deriv]
  field_simp [hR]; ring

/-- Strictly negative sign of the Berry curvature on `(0, 2π)²` for every `lam ∈ (0, 1)`. -/
theorem chiralBerryCurvature_neg {lam kx ky : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hky : ky ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    chiralBerryCurvature lam kx ky < 0 := by
  rw [chiralBerryCurvature_eq_stereo h1 hkx hky]
  have := chiralStereoScale_pos h0 h1; have := sin_half_pos hkx; have := sin_half_pos hky
  have := stereo_denom_pos (chiralStereoCoord lam kx) (chiralStereoCoord lam ky)
  have : 0 < (2 / (1 + chiralStereoCoord lam kx ^ 2 + chiralStereoCoord lam ky ^ 2) ^ 2) *
      (chiralStereoScale lam / (2 * Real.sin (kx / 2) ^ 2)) *
      (chiralStereoScale lam / (2 * Real.sin (ky / 2) ^ 2)) := by positivity
  linarith

/-- Uniform pointwise bound on `|Ω_lam(kx, ky)|` across `(0, 2π)²`:
`|Ω_lam(kx, ky)| ≤ (c(lam)² + 1)² / (2 c(lam)²)`. -/
theorem chiralBerryCurvature_abs_le {lam kx ky : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hky : ky ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    |chiralBerryCurvature lam kx ky| ≤
      (chiralStereoScale lam ^ 2 + 1) ^ 2 / (2 * chiralStereoScale lam ^ 2) := by
  have hc := chiralStereoScale_pos h0 h1
  have hR := stereo_denom_pos (chiralStereoCoord lam kx) (chiralStereoCoord lam ky)
  rw [abs_of_neg (chiralBerryCurvature_neg h0 h1 hkx hky),
    chiralBerryCurvature_eq_stereo h1 hkx hky,
    chiralStereoCoord_deriv_eq_quad h0 h1 hkx, chiralStereoCoord_deriv_eq_quad h0 h1 hky]
  set c := chiralStereoScale lam; set u := chiralStereoCoord lam kx
  set v := chiralStereoCoord lam ky
  have hrew : -(-(2 / (1 + u ^ 2 + v ^ 2) ^ 2) * -((c ^ 2 + u ^ 2) / (2 * c)) *
      -((c ^ 2 + v ^ 2) / (2 * c))) =
      ((c ^ 2 + u ^ 2) * (c ^ 2 + v ^ 2)) / (2 * c ^ 2 * (1 + u ^ 2 + v ^ 2) ^ 2) := by
    field_simp [hc.ne', hR.ne']
  rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1u : c ^ 2 + u ^ 2 ≤ (c ^ 2 + 1) * (1 + u ^ 2 + v ^ 2) := by
    have : 0 ≤ c ^ 2 * u ^ 2 + c ^ 2 * v ^ 2 + 1 + v ^ 2 := by positivity
    linarith
  have h1v : c ^ 2 + v ^ 2 ≤ (c ^ 2 + 1) * (1 + u ^ 2 + v ^ 2) := by
    have : 0 ≤ c ^ 2 * u ^ 2 + c ^ 2 * v ^ 2 + 1 + u ^ 2 := by positivity
    linarith
  have hprod : (c ^ 2 + u ^ 2) * (c ^ 2 + v ^ 2) ≤ (c ^ 2 + 1) ^ 2 * (1 + u ^ 2 + v ^ 2) ^ 2 :=
    (mul_le_mul h1u h1v (by positivity) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ 2 * c ^ 2)).trans_eq (by ring)

private lemma chiralBloch_periodic_left (lam ky : ℝ) :
    Function.Periodic (fun kx => chiralBlochDx lam kx ky) (2 * Real.pi) ∧
    Function.Periodic (fun kx => chiralBlochDy lam kx ky) (2 * Real.pi) ∧
    Function.Periodic (fun kx => chiralBlochDz lam kx ky) (2 * Real.pi) := by
  have hd : ∀ kx, chiralDetReal lam (kx + 2 * Real.pi) ky = chiralDetReal lam kx ky := fun kx => by
    simp [chiralDetReal, Real.cos_add_two_pi]
  exact ⟨fun kx => by simp [chiralBlochDx, hd kx, Real.sin_add_two_pi],
    fun kx => by simp [chiralBlochDy, hd kx, Real.cos_add_two_pi],
    fun kx => by simp [chiralBlochDz, hd kx, Real.cos_add_two_pi]⟩

private lemma deriv_periodic_shift {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) (x : ℝ) :
    deriv f (x + T) = deriv f x := by
  rw [← deriv_comp_add_const f T x]; congr 1; funext t; exact hf t

/-- Symmetry of the Berry curvature under coordinate reflection `(kx, ky) ↦ (ky, kx)`. -/
theorem chiralBerryCurvature_swap (lam kx ky : ℝ) :
    chiralBerryCurvature lam kx ky = chiralBerryCurvature lam ky kx := by
  dsimp only [chiralBerryCurvature]
  have s := chiralBloch_swap lam
  rw [(s kx ky).1, (s kx ky).2.1, (s kx ky).2.2,
    show (fun t => chiralBlochDx lam t ky) = -(fun t => chiralBlochDy lam ky t) from
      funext fun t => (s t ky).2.1,
    show (fun t => chiralBlochDy lam t ky) = -(fun t => chiralBlochDx lam ky t) from
      funext fun t => (s t ky).1,
    show (fun t => chiralBlochDz lam t ky) = fun t => chiralBlochDz lam ky t from
      funext fun t => (s t ky).2.2,
    show (fun t => chiralBlochDx lam kx t) = -(fun t => chiralBlochDy lam t kx) from
      funext fun t => (s kx t).2.1,
    show (fun t => chiralBlochDy lam kx t) = -(fun t => chiralBlochDx lam t kx) from
      funext fun t => (s kx t).1,
    show (fun t => chiralBlochDz lam kx t) = fun t => chiralBlochDz lam t kx from
      funext fun t => (s kx t).2.2]
  simp only [deriv.neg]; ring

/-- `2π`-periodicity of `chiralBerryCurvature lam` in the first momentum coordinate `kx`. -/
theorem chiralBerryCurvature_periodic_left (lam ky : ℝ) :
    Function.Periodic (fun kx => chiralBerryCurvature lam kx ky) (2 * Real.pi) := fun kx => by
  dsimp only [chiralBerryCurvature]
  obtain ⟨hdx, hdy, hdz⟩ := chiralBloch_periodic_left lam ky
  rw [show chiralBlochDx lam (kx + 2 * Real.pi) ky = chiralBlochDx lam kx ky from hdx kx,
    show chiralBlochDy lam (kx + 2 * Real.pi) ky = chiralBlochDy lam kx ky from hdy kx,
    show chiralBlochDz lam (kx + 2 * Real.pi) ky = chiralBlochDz lam kx ky from hdz kx,
    deriv_periodic_shift hdx kx, deriv_periodic_shift hdy kx, deriv_periodic_shift hdz kx,
    show (fun t => chiralBlochDx lam (kx + 2 * Real.pi) t) = fun t => chiralBlochDx lam kx t from
      funext fun t => (chiralBloch_periodic_left lam t).1 kx,
    show (fun t => chiralBlochDy lam (kx + 2 * Real.pi) t) = fun t => chiralBlochDy lam kx t from
      funext fun t => (chiralBloch_periodic_left lam t).2.1 kx,
    show (fun t => chiralBlochDz lam (kx + 2 * Real.pi) t) = fun t => chiralBlochDz lam kx t from
      funext fun t => (chiralBloch_periodic_left lam t).2.2 kx]

/-- `2π`-periodicity of `chiralBerryCurvature lam` in the second momentum coordinate `ky`. -/
theorem chiralBerryCurvature_periodic_right (lam kx : ℝ) :
    Function.Periodic (fun ky => chiralBerryCurvature lam kx ky) (2 * Real.pi) := fun ky =>
  (chiralBerryCurvature_swap lam kx (ky + 2 * Real.pi)).trans
    ((chiralBerryCurvature_periodic_left lam kx ky).trans (chiralBerryCurvature_swap lam ky kx))

/-! ### Integrability and exact quantized Chern number `C = -1` -/

private lemma continuousOn_chiralStereoCoord (lam : ℝ) :
    ContinuousOn (chiralStereoCoord lam) (Ioo (0 : ℝ) (2 * Real.pi)) :=
  continuousOn_const.mul
    ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn.div
      (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn
      fun _ hθ => (sin_half_pos hθ).ne')

/-- Continuity of `chiralBerryCurvature lam` on `(0, 2π) × (0, 2π)`. -/
theorem chiralBerryCurvature_continuousOn_Ioo {lam : ℝ} (h1 : lam < 1) :
    ContinuousOn (fun p : ℝ × ℝ => chiralBerryCurvature lam p.1 p.2)
      (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) := by
  set S : Set (ℝ × ℝ) := Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)
  have hu : ContinuousOn (fun p : ℝ × ℝ => chiralStereoCoord lam p.1) S :=
    (continuousOn_chiralStereoCoord lam).comp continuousOn_fst fun _ hp => hp.1
  have hv : ContinuousOn (fun p : ℝ × ℝ => chiralStereoCoord lam p.2) S :=
    (continuousOn_chiralStereoCoord lam).comp continuousOn_snd fun _ hp => hp.2
  have hux : ContinuousOn (fun p : ℝ × ℝ => -(chiralStereoScale lam / (2 * Real.sin (p.1 / 2) ^ 2)))
      S := (continuousOn_const.div (continuousOn_const.mul
    ((Real.continuous_sin.comp (continuous_fst.div_const 2)).pow 2).continuousOn)
    fun _ (hp : _ ∈ S) => mul_ne_zero two_ne_zero (pow_ne_zero 2 (sin_half_pos hp.1).ne')).neg
  have huy : ContinuousOn (fun p : ℝ × ℝ => -(chiralStereoScale lam / (2 * Real.sin (p.2 / 2) ^ 2)))
      S := (continuousOn_const.div (continuousOn_const.mul
    ((Real.continuous_sin.comp (continuous_snd.div_const 2)).pow 2).continuousOn)
    fun _ (hp : _ ∈ S) => mul_ne_zero two_ne_zero (pow_ne_zero 2 (sin_half_pos hp.2).ne')).neg
  have hfac : ContinuousOn (fun p : ℝ × ℝ =>
      -(2 / (1 + chiralStereoCoord lam p.1 ^ 2 + chiralStereoCoord lam p.2 ^ 2) ^ 2)) S :=
    (continuousOn_const.div (((continuousOn_const.add (hu.pow 2)).add (hv.pow 2)).pow 2)
      fun _ _ => pow_ne_zero 2 (stereo_denom_pos _ _).ne').neg
  exact ((hfac.mul hux).mul huy).congr fun p hp => chiralBerryCurvature_eq_stereo h1 hp.1 hp.2

/-- Two-dimensional integrability of `chiralBerryCurvature lam` on `(0, 2π) × (0, 2π)`. -/
theorem chiralBerryCurvature_integrableOn_Ioo {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    IntegrableOn (fun p : ℝ × ℝ => chiralBerryCurvature lam p.1 p.2)
      (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) volume := by
  set S : Set (ℝ × ℝ) := Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hS_fin : volume S ≠ ⊤ := by
    change (volume.prod volume) S ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  refine (integrableOn_const (C := (chiralStereoScale lam ^ 2 + 1) ^ 2 /
      (2 * chiralStereoScale lam ^ 2)) (hs := hS_fin)).mono'
    ((chiralBerryCurvature_continuousOn_Ioo h1).aestronglyMeasurable hS_meas) ?_
  filter_upwards [ae_restrict_mem hS_meas] with p hp
  rw [Real.norm_eq_abs]; exact chiralBerryCurvature_abs_le h0 h1 hp.1 hp.2

/-- Interval integrability of `ky ↦ Ω_lam(kx, ky)` on `[0, 2π]` for every `kx ∈ (0, 2π)`. -/
theorem chiralBerryCurvature_intervalIntegrable_ky {lam kx : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    IntervalIntegrable (fun ky => chiralBerryCurvature lam kx ky) volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  have hcont : ContinuousOn (fun ky => chiralBerryCurvature lam kx ky)
      (Ioo (0 : ℝ) (2 * Real.pi)) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ => chiralBerryCurvature lam p.1 p.2)
      (f := fun ky : ℝ => (kx, ky)) (chiralBerryCurvature_continuousOn_Ioo h1)
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hkx, hy⟩)
  refine (integrableOn_const (C := (chiralStereoScale lam ^ 2 + 1) ^ 2 /
      (2 * chiralStereoScale lam ^ 2)) (hs := measure_Ioo_lt_top.ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ky hky
  rw [Real.norm_eq_abs]; exact chiralBerryCurvature_abs_le h0 h1 hkx hky

private lemma tendsto_chiralStereoCoord_nhdsGT_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (chiralStereoCoord lam) (𝓝[>] (0 : ℝ)) atTop := by
  have hc := chiralStereoScale_pos h0 h1
  have hhalf : Tendsto (fun θ : ℝ => θ / 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun θ : ℝ => θ / 2) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) / 2)) :=
      ((continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    rwa [zero_div] at h
  have hsin : Tendsto (fun θ : ℝ => Real.sin (θ / 2)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have h : Tendsto (fun θ : ℝ => Real.sin (θ / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sin 0)) :=
            (Real.continuous_sin.tendsto 0).comp hhalf
          rwa [Real.sin_zero] at h)
      (by filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with θ hθ
          exact sin_half_pos hθ)
  have hnum : Tendsto (fun θ : ℝ => chiralStereoScale lam * Real.cos (θ / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (chiralStereoScale lam)) := by
    have hcos : Tendsto (fun θ : ℝ => Real.cos (θ / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.cos 0)) :=
      (Real.continuous_cos.tendsto 0).comp hhalf
    rw [Real.cos_zero] at hcos; simpa only [mul_one] using hcos.const_mul (chiralStereoScale lam)
  exact (Tendsto.pos_mul_atTop hc hnum (tendsto_inv_nhdsGT_zero.comp hsin)).congr fun θ => by
    unfold chiralStereoCoord; dsimp only [Function.comp_apply]; ring

private lemma tendsto_chiralStereoCoord_nhdsLT_two_pi {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (chiralStereoCoord lam) (𝓝[<] (2 * Real.pi)) atBot := by
  have hsub : Tendsto (fun θ : ℝ => 2 * Real.pi - θ) (𝓝[<] (2 * Real.pi)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun θ : ℝ => 2 * Real.pi - θ) (𝓝[<] (2 * Real.pi))
          (𝓝 (2 * Real.pi - 2 * Real.pi)) :=
        ((continuous_const.sub continuous_id).tendsto (2 * Real.pi)).mono_left nhdsWithin_le_nhds
      rwa [sub_self] at h
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < 2 * Real.pi)
      change (0 : ℝ) < 2 * Real.pi - θ; linarith
  have hneg : Tendsto (fun θ : ℝ => -chiralStereoCoord lam (2 * Real.pi - θ))
      (𝓝[<] (2 * Real.pi)) atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_chiralStereoCoord_nhdsGT_zero h0 h1).comp hsub)
  refine hneg.congr fun θ => ?_
  unfold chiralStereoCoord
  rw [show (2 * Real.pi - θ) / 2 = Real.pi - θ / 2 by ring, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

private lemma hasDerivAt_inner_antideriv {a : ℝ} (ha : 0 < a) (v : ℝ) :
    HasDerivAt (fun t : ℝ => t / (a ^ 2 * (a ^ 2 + t ^ 2)) + (1 / a ^ 3) * Real.arctan (t / a))
      (2 / (a ^ 2 + v ^ 2) ^ 2) v := by
  have hden_ne : a ^ 2 + v ^ 2 ≠ 0 := by positivity
  have ha_ne : a ≠ 0 := ha.ne'
  have hd : HasDerivAt (fun t : ℝ => a ^ 2 * (a ^ 2 + t ^ 2)) (a ^ 2 * (2 * v)) v := by
    convert ((hasDerivAt_pow 2 v).const_add (a ^ 2)).const_mul (a ^ 2) using 1; ring
  have h1 : HasDerivAt (fun t : ℝ => t / (a ^ 2 * (a ^ 2 + t ^ 2)))
      ((a ^ 2 - v ^ 2) / (a ^ 2 * (a ^ 2 + v ^ 2) ^ 2)) v := by
    convert (hasDerivAt_id' v).div hd (by positivity : a ^ 2 * (a ^ 2 + v ^ 2) ≠ 0) using 1
    field_simp [ha_ne, hden_ne]; ring
  have h2 : HasDerivAt (fun t : ℝ => (1 / a ^ 3) * Real.arctan (t / a))
      (1 / (a ^ 2 * (a ^ 2 + v ^ 2))) v := by
    have harc : HasDerivAt (fun t : ℝ => Real.arctan (t / a))
        (1 / (1 + (v / a) ^ 2) * (1 / a)) v :=
      ((hasDerivAt_id' v).div_const a).arctan
    convert harc.const_mul (1 / a ^ 3) using 1
    have h1v : 1 + (v / a) ^ 2 ≠ 0 := by positivity
    field_simp [ha_ne, hden_ne, h1v]
  convert h1.add h2 using 1; field_simp [ha_ne, hden_ne]; ring

private lemma tendsto_inner_antideriv_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t / (a ^ 2 * (a ^ 2 + t ^ 2)) + (1 / a ^ 3) * Real.arctan (t / a))
      atTop (𝓝 (Real.pi / (2 * a ^ 3))) := by
  have hden : Tendsto (fun t : ℝ => a ^ 2 * (a ^ 2 * (t⁻¹) ^ 2 + 1)) atTop (𝓝 (a ^ 2)) := by
    have h0 : Tendsto (fun t : ℝ => a ^ 2 * (t⁻¹) ^ 2 + 1) atTop (𝓝 1) := by
      simpa only [zero_pow two_ne_zero, mul_zero, zero_add] using
        ((tendsto_inv_atTop_zero.pow 2).const_mul (a ^ 2)).add_const (1 : ℝ)
    simpa only [mul_one] using h0.const_mul (a ^ 2)
  have hrat : Tendsto (fun t : ℝ => t / (a ^ 2 * (a ^ 2 + t ^ 2))) atTop (𝓝 0) :=
    (by have h := tendsto_inv_atTop_zero.div hden (sq_pos_of_pos ha).ne'; rwa [zero_div] at h :
      Tendsto (fun t : ℝ => t⁻¹ / (a ^ 2 * (a ^ 2 * (t⁻¹) ^ 2 + 1))) atTop (𝓝 0)).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hd : a ^ 2 + t ^ 2 ≠ 0 := by positivity
          have hd' : a ^ 2 * (t⁻¹) ^ 2 + 1 ≠ 0 := by positivity
          field_simp [ht.ne', ha.ne', hd, hd'])
  have harc : Tendsto (fun t : ℝ => (1 / a ^ 3) * Real.arctan (t / a))
      atTop (𝓝 (Real.pi / (2 * a ^ 3))) := by
    have h : Tendsto (fun t : ℝ => (1 / a ^ 3) * Real.arctan (t / a))
        atTop (𝓝 ((1 / a ^ 3) * (Real.pi / 2))) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Filter.Tendsto.atTop_div_const ha tendsto_id)).const_mul (1 / a ^ 3)
    rwa [show (1 / a ^ 3) * (Real.pi / 2) = Real.pi / (2 * a ^ 3) by ring] at h
  simpa only [zero_add] using hrat.add harc

private lemma tendsto_inner_antideriv_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t / (a ^ 2 * (a ^ 2 + t ^ 2)) + (1 / a ^ 3) * Real.arctan (t / a))
      atBot (𝓝 (-(Real.pi / (2 * a ^ 3)))) :=
  (((tendsto_inner_antideriv_atTop ha).comp tendsto_neg_atBot_atTop).neg).congr fun t => by
    simp only [Function.comp_apply, neg_sq, neg_div, Real.arctan_neg]; ring

/-- Exact inner integral of the Berry curvature over `ky ∈ [0, 2π]` at fixed `kx ∈ (0, 2π)`:
`∫ ky in 0..2π, Ω_lam(kx, ky) = π u_lam'(kx) / ((1 + u_lam(kx)²) √(1 + u_lam(kx)²))`. -/
theorem chiralBerryCurvature_inner_integral {lam kx : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hkx : kx ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    ∫ ky in (0 : ℝ)..(2 * Real.pi), chiralBerryCurvature lam kx ky =
      Real.pi * (-(chiralStereoScale lam / (2 * Real.sin (kx / 2) ^ 2))) /
        ((1 + chiralStereoCoord lam kx ^ 2) * Real.sqrt (1 + chiralStereoCoord lam kx ^ 2)) := by
  set u := chiralStereoCoord lam kx; set a := Real.sqrt (1 + u ^ 2)
  set K := chiralStereoScale lam / (2 * Real.sin (kx / 2) ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have ha3 : a ^ 3 = (1 + u ^ 2) * a := by rw [pow_succ', ha2]; ring
  set F : ℝ → ℝ := fun ky =>
    K * (chiralStereoCoord lam ky / (a ^ 2 * (a ^ 2 + chiralStereoCoord lam ky ^ 2)) +
      (1 / a ^ 3) * Real.arctan (chiralStereoCoord lam ky / a))
  have hderiv : ∀ ky ∈ Ioo (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (chiralBerryCurvature lam kx ky) ky := fun ky hky => by
    have hcomp : HasDerivAt F
        (K * (2 / (a ^ 2 + chiralStereoCoord lam ky ^ 2) ^ 2 *
          (-(chiralStereoScale lam / (2 * Real.sin (ky / 2) ^ 2))))) ky :=
      ((hasDerivAt_inner_antideriv ha (chiralStereoCoord lam ky)).comp ky
        (hasDerivAt_chiralStereoCoord hky)).const_mul K
    convert hcomp using 1
    rw [chiralBerryCurvature_eq_stereo h1 hkx hky, ha2]; dsimp only [u, K]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by positivity) hderiv
    (chiralBerryCurvature_intervalIntegrable_ky h0 h1 hkx)
    (((tendsto_inner_antideriv_atTop ha).comp
      (tendsto_chiralStereoCoord_nhdsGT_zero h0 h1)).const_mul K)
    (((tendsto_inner_antideriv_atBot ha).comp
      (tendsto_chiralStereoCoord_nhdsLT_two_pi h0 h1)).const_mul K), ha3]
  have h1u : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp [ha.ne', h1u]; ring

private lemma hasDerivAt_outer_antideriv (u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.pi * t / Real.sqrt (1 + t ^ 2))
      (Real.pi / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) u := by
  have h1u_pos : 0 < 1 + u ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr h1u_pos
  have hnum : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  have hden : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2)) (u / Real.sqrt (1 + u ^ 2)) u := by
    have h1 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2))
        (↑(2 : ℕ) * u ^ (2 - 1) / (2 * Real.sqrt (1 + u ^ 2))) u :=
      ((hasDerivAt_pow 2 u).const_add (1 : ℝ)).sqrt h1u_pos.ne'
    convert h1 using 1; field_simp [hsq_pos.ne']; ring
  convert hnum.div hden hsq_pos.ne' using 1
  field_simp [hsq_pos.ne', h1u_pos.ne']; rw [Real.sq_sqrt h1u_pos.le]; ring

private lemma tendsto_outer_antideriv_atTop :
    Tendsto (fun t : ℝ => Real.pi * t / Real.sqrt (1 + t ^ 2)) atTop (𝓝 Real.pi) := by
  have hsq_lim : Tendsto (fun t : ℝ => (t⁻¹) ^ 2 + 1) atTop (𝓝 1) := by
    simpa only [zero_pow two_ne_zero, zero_add] using
      (tendsto_inv_atTop_zero.pow 2).add_const (1 : ℝ)
  have hden : Tendsto (fun t : ℝ => Real.sqrt ((t⁻¹) ^ 2 + 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => Real.sqrt ((t⁻¹) ^ 2 + 1)) atTop (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp hsq_lim
    rwa [Real.sqrt_one] at h
  refine (by have h := tendsto_const_nhds (x := Real.pi).div hden one_ne_zero; rwa [div_one] at h :
    Tendsto (fun t : ℝ => Real.pi / Real.sqrt ((t⁻¹) ^ 2 + 1)) atTop (𝓝 Real.pi)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hsq : Real.sqrt (1 + t ^ 2) = t * Real.sqrt ((t⁻¹) ^ 2 + 1) := by
    rw [show 1 + t ^ 2 = t ^ 2 * ((t⁻¹) ^ 2 + 1) by field_simp [ht.ne'],
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hr_ne := (Real.sqrt_pos.mpr (by positivity : 0 < (t⁻¹) ^ 2 + 1)).ne'
  rw [hsq]; field_simp [ht.ne', hr_ne]

private lemma tendsto_outer_antideriv_atBot :
    Tendsto (fun t : ℝ => Real.pi * t / Real.sqrt (1 + t ^ 2)) atBot (𝓝 (-Real.pi)) :=
  ((tendsto_outer_antideriv_atTop.comp tendsto_neg_atBot_atTop).neg).congr fun t => by
    simp only [Function.comp_apply, neg_sq]; ring

/-- Exact iterated integral of the Berry curvature over `[0, 2π] × [0, 2π]`:
`∫ kx in 0..2π, ∫ ky in 0..2π, Ω_lam(kx, ky) = -2π` for every `lam ∈ (0, 1)`.
Source: arXiv:1405.0447, line 391 (`eq:Chern`) and line 455. -/
theorem chiralBerryCurvature_iteratedIntegral {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∫ kx in (0 : ℝ)..(2 * Real.pi),
      ∫ ky in (0 : ℝ)..(2 * Real.pi), chiralBerryCurvature lam kx ky = -(2 * Real.pi) := by
  set G : ℝ → ℝ := fun kx =>
    Real.pi * chiralStereoCoord lam kx / Real.sqrt (1 + chiralStereoCoord lam kx ^ 2)
  set I : ℝ → ℝ := fun kx => ∫ ky in (0 : ℝ)..(2 * Real.pi), chiralBerryCurvature lam kx ky
  have hderiv : ∀ kx ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt G (I kx) kx := fun kx hkx => by
    have hcomp : HasDerivAt G
        (Real.pi / ((1 + chiralStereoCoord lam kx ^ 2) *
          Real.sqrt (1 + chiralStereoCoord lam kx ^ 2)) *
          (-(chiralStereoScale lam / (2 * Real.sin (kx / 2) ^ 2)))) kx :=
      (hasDerivAt_outer_antideriv (chiralStereoCoord lam kx)).comp kx
        (hasDerivAt_chiralStereoCoord hkx)
    convert hcomp using 1
    dsimp only [I]; rw [chiralBerryCurvature_inner_integral h0 h1 hkx]; ring
  have hint : IntervalIntegrable I volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
    have hprod : Integrable (fun p : ℝ × ℝ => chiralBerryCurvature lam p.1 p.2)
        ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact chiralBerryCurvature_integrableOn_Ioo h0 h1
    rw [show I = fun kx => ∫ ky in Ioo (0 : ℝ) (2 * Real.pi), chiralBerryCurvature lam kx ky from
      funext fun kx => by
        dsimp only [I]
        rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]]
    exact hprod.integral_prod_left
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by positivity) hderiv hint
    (tendsto_outer_antideriv_atTop.comp (tendsto_chiralStereoCoord_nhdsGT_zero h0 h1))
    (tendsto_outer_antideriv_atBot.comp (tendsto_chiralStereoCoord_nhdsLT_two_pi h0 h1))]; ring

/-- Chern number of the chiral Gaussian fermionic PEPS:
`C(lam) = (1 / (2π)) ∫_0^{2π} ∫_0^{2π} Ω_lam(kx, ky) dky dkx`.
Source: arXiv:1405.0447, line 391 (`eq:Chern`). -/
noncomputable def chiralChernNumber (lam : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ kx in (0 : ℝ)..(2 * Real.pi),
      ∫ ky in (0 : ℝ)..(2 * Real.pi), chiralBerryCurvature lam kx ky

/-- Quantization of the Chern number: `chiralChernNumber lam = -1` for every `lam ∈ (0, 1)`.
Source: arXiv:1405.0447, line 391 (`eq:Chern`) and line 455. -/
theorem chiralChernNumber_eq_neg_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    chiralChernNumber lam = -1 := by
  rw [chiralChernNumber, chiralBerryCurvature_iteratedIntegral h0 h1]
  field_simp [show 2 * Real.pi ≠ 0 by positivity]

/-- Symmetric Brillouin-zone form of the quantized Chern number on `[-π, π] × [-π, π]`, matching
arXiv:1405.0447 `eq:Chern` (line 391) verbatim. -/
theorem chiralChernNumber_brillouinZone {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (1 / (2 * Real.pi)) *
      ∫ kx in (-Real.pi)..Real.pi,
        ∫ ky in (-Real.pi)..Real.pi, chiralBerryCurvature lam kx ky = -1 := by
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simp_rw [show ∀ kx, ∫ ky in (-Real.pi)..Real.pi, chiralBerryCurvature lam kx ky =
      ∫ ky in (0 : ℝ)..(2 * Real.pi), chiralBerryCurvature lam kx ky from fun kx => by
    simpa [hpi] using
      (chiralBerryCurvature_periodic_right lam kx).intervalIntegral_add_eq (-Real.pi) 0]
  have hper : Function.Periodic
      (fun kx => ∫ ky in (0 : ℝ)..(2 * Real.pi), chiralBerryCurvature lam kx ky) (2 * Real.pi) :=
    fun kx => intervalIntegral.integral_congr fun ky _ =>
      chiralBerryCurvature_periodic_left lam ky kx
  rw [show ∫ kx in (-Real.pi)..Real.pi,
      ∫ ky in (0 : ℝ)..(2 * Real.pi), chiralBerryCurvature lam kx ky =
      ∫ kx in (0 : ℝ)..(2 * Real.pi),
        ∫ ky in (0 : ℝ)..(2 * Real.pi), chiralBerryCurvature lam kx ky by
      simpa [hpi] using hper.intervalIntegral_add_eq (-Real.pi) 0]
  exact chiralChernNumber_eq_neg_one h0 h1

/-- Two-dimensional product-measure Bochner integral form of the quantized Chern number on
`(0, 2π) × (0, 2π)`. Source: arXiv:1405.0447, line 391 (`eq:Chern`). -/
theorem chiralChernNumber_prodIntegral {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (1 / (2 * Real.pi)) *
      ∫ p in Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi),
        chiralBerryCurvature lam p.1 p.2 = -1 := by
  rw [show volume = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod _ (by simpa [← Measure.volume_eq_prod] using
      chiralBerryCurvature_integrableOn_Ioo h0 h1)]
  simp_rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact chiralChernNumber_eq_neg_one h0 h1

/-! ### Quadratic Bloch parent-Hamiltonian gaplessness no-go -/

/-- Two-band Pauli–Bloch Hamiltonian `d_x σ_x + d_y σ_y + d_z σ_z`.
Source: arXiv:1405.0447, lines 384–388. -/
def blochHamiltonian (dx dy dz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(dz : ℂ), (dx : ℂ) - Complex.I * (dy : ℂ);
     (dx : ℂ) + Complex.I * (dy : ℂ), -(dz : ℂ)]

/-- Quadratic Bloch parent Hamiltonian `H(k) = ε(k) (d_x(lam, k) σ_x + d_y(lam, k) σ_y +
d_z(lam, k) σ_z)` with real dispersion `ε : ℝ × ℝ → ℝ`.
Source: arXiv:1405.0447, lines 247–249, 384–388. -/
noncomputable def chiralBlochParentHam (ε : ℝ × ℝ → ℝ) (lam : ℝ) (k : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (ε k : ℂ) • blochHamiltonian (chiralBlochDx lam k.1 k.2)
    (chiralBlochDy lam k.1 k.2) (chiralBlochDz lam k.1 k.2)

/-- `blochHamiltonian dx dy dz` is Hermitian for all real `(dx, dy, dz)`. -/
theorem blochHamiltonian_isHermitian (dx dy dz : ℝ) :
    (blochHamiltonian dx dy dz).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blochHamiltonian, sub_eq_add_neg]

/-- Squaring identity `(d · σ)² = (d_x² + d_y² + d_z²) I₂`. -/
theorem blochHamiltonian_sq (dx dy dz : ℝ) :
    (blochHamiltonian dx dy dz) ^ 2 = ((dx ^ 2 + dy ^ 2 + dz ^ 2 : ℝ) : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [blochHamiltonian, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]; dsimp)
  · simp only [mul_one]; linear_combination -(dy : ℂ) ^ 2 * Complex.I_sq
  · simp only [mul_zero]; ring
  · simp only [mul_zero]; ring
  · simp only [mul_one]; linear_combination -(dy : ℂ) ^ 2 * Complex.I_sq

/-- `blochHamiltonian dx dy dz` is traceless. -/
theorem blochHamiltonian_trace (dx dy dz : ℝ) :
    Matrix.trace (blochHamiltonian dx dy dz) = 0 := by
  simp [blochHamiltonian, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- `chiralBlochParentHam ε lam k` is Hermitian for every dispersion `ε` and momentum `k`. -/
theorem chiralBlochParentHam_isHermitian (ε : ℝ × ℝ → ℝ) (lam : ℝ) (k : ℝ × ℝ) :
    (chiralBlochParentHam ε lam k).IsHermitian := by
  unfold chiralBlochParentHam
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (blochHamiltonian_isHermitian _ _ _).eq]

/-- Single-particle dispersion identity `H(k)² = ε(k)² I₂`, showing that the two bands are
`± |ε(k)|` and the gap at `k` is `2 |ε(k)|`. -/
theorem chiralBlochParentHam_sq (ε : ℝ × ℝ → ℝ) (lam : ℝ) (k : ℝ × ℝ) :
    (chiralBlochParentHam ε lam k) ^ 2 = ((ε k ^ 2 : ℝ) : ℂ) • 1 := by
  unfold chiralBlochParentHam
  rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq (blochHamiltonian _ _ _),
    blochHamiltonian_sq, chiralBloch_norm_sq, Complex.ofReal_one, one_smul]
  push_cast; rw [sq]

private lemma differentiableAt_of_mul_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε g : E → ℝ} {x₀ : E} (hg0 : g x₀ = 0)
    (hε_cont : ContinuousAt ε x₀) (hε0 : ε x₀ ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun x => ε x * g x) x₀) :
    DifferentiableAt ℝ g x₀ := by
  obtain ⟨L, hL⟩ := hdiff
  refine ⟨(ε x₀)⁻¹ • L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO] at hL ⊢
  have hinv_cont : ContinuousAt (fun x => (ε x)⁻¹) x₀ := hε_cont.inv₀ hε0
  have h1 : (fun x => (ε x)⁻¹ * (ε x * g x - L (x - x₀))) =o[𝓝 x₀] (fun x => x - x₀) := by
    have hL' : (fun x => ε x * g x - L (x - x₀)) =o[𝓝 x₀] (fun x => ‖x - x₀‖) := by
      simpa [hg0] using hL.norm_right
    have h1' : (fun x => (ε x)⁻¹ * (ε x * g x - L (x - x₀))) =o[𝓝 x₀] (fun x => ‖x - x₀‖) := by
      simpa only [one_mul] using
        (hinv_cont.norm.isBoundedUnder_le.isBigO_one ℝ).mul_isLittleO hL'
    exact h1'.of_norm_right
  have h2 : (fun x => ((ε x)⁻¹ - (ε x₀)⁻¹) * L (x - x₀)) =o[𝓝 x₀] (fun x => x - x₀) := by
    have hsub : (fun x => (ε x)⁻¹ - (ε x₀)⁻¹) =o[𝓝 x₀] (fun _ => (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa only [sub_self] using hinv_cont.tendsto.sub_const (ε x₀)⁻¹
    have h2' : (fun x => ((ε x)⁻¹ - (ε x₀)⁻¹) * L (x - x₀)) =o[𝓝 x₀] (fun x => ‖x - x₀‖) := by
      simpa only [one_mul] using
        hsub.mul_isBigO (L.isBigO_comp (f := fun x => x - x₀) (𝓝 x₀)).norm_right
    exact h2'.of_norm_right
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hε_cont.eventually_ne hε0] with x hx
  simp only [hg0, sub_zero, smul_apply, smul_eq_mul]; field_simp [hx, hε0]; ring

/-- Scalar gaplessness no-go: if `ε` is continuous at `(0, 0)` and `ε(k) d_x(lam, k)` is Fréchet
differentiable at `(0, 0)`, then `ε(0, 0) = 0`. Source: arXiv:1405.0447, §§II.B–C. -/
theorem chiralBlochDx_mul_differentiableAt_zero_imp {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {ε : ℝ × ℝ → ℝ} (hε : ContinuousAt ε (0, 0))
    (hdiff : DifferentiableAt ℝ (fun k : ℝ × ℝ => ε k * chiralBlochDx lam k.1 k.2) (0, 0)) :
    ε (0, 0) = 0 := by
  by_contra hne
  exact chiralBlochDx_not_differentiableAt_zero h0 h1
    (differentiableAt_of_mul_differentiableAt (chiralBloch_at_trims h0 h1).1.1 hε hne hdiff)

private lemma gapless_of_dz_dx_differentiableAt {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {ε : ℝ × ℝ → ℝ}
    (hdz_diff : DifferentiableAt ℝ (fun k : ℝ × ℝ => ε k * chiralBlochDz lam k.1 k.2) (0, 0))
    (hdx_diff : DifferentiableAt ℝ (fun k : ℝ × ℝ => ε k * chiralBlochDx lam k.1 k.2) (0, 0)) :
    ε (0, 0) = 0 := by
  have hdz_cont : ContinuousAt (fun k : ℝ × ℝ => chiralBlochDz lam k.1 k.2) (0, 0) := by
    rw [ContinuousAt, (chiralBloch_at_trims h0 h1).1.2.2]
    exact chiralBlochDz_tendsto_neg_one h0 h1
  have hdz0 : chiralBlochDz lam 0 0 ≠ 0 := by
    rw [(chiralBloch_at_trims h0 h1).1.2.2]; norm_num
  have hε_cont : ContinuousAt ε (0, 0) :=
    (hdz_diff.continuousAt.div hdz_cont hdz0).congr
      (by filter_upwards [hdz_cont.eventually_ne hdz0] with k hk
          exact mul_div_cancel_right₀ (ε k) hk)
  exact chiralBlochDx_mul_differentiableAt_zero_imp h0 h1 hε_cont hdx_diff

/-- Entrywise gaplessness no-go for quadratic Bloch parent Hamiltonians: for any dispersion
`ε : ℝ × ℝ → ℝ` (with no a priori regularity hypothesis on `ε`), if every entry of
`chiralBlochParentHam ε lam` is Fréchet differentiable at `(0, 0)`, then `ε(0, 0) = 0`.
Source: arXiv:1405.0447, §§II.B–C (lines 329–373, 414–435). -/
theorem chiralBlochParentHam_gapless_at_zero_of_entrywise {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {ε : ℝ × ℝ → ℝ}
    (hH : ∀ i j, DifferentiableAt ℝ (fun k : ℝ × ℝ => chiralBlochParentHam ε lam k i j) (0, 0)) :
    ε (0, 0) = 0 :=
  gapless_of_dz_dx_differentiableAt h0 h1
    ((Complex.reCLM.differentiableAt.comp ((0 : ℝ), (0 : ℝ)) (hH 0 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun k => by simp [chiralBlochParentHam, blochHamiltonian]))
    ((Complex.reCLM.differentiableAt.comp ((0 : ℝ), (0 : ℝ)) (hH 0 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun k => by simp [chiralBlochParentHam, blochHamiltonian]))

private def matrixEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  let f : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  ⟨f, f.continuous_of_finiteDimensional⟩

/-- Gaplessness no-go for quadratic Bloch parent Hamiltonians: if `chiralBlochParentHam ε lam` is
Fréchet differentiable at `(0, 0)`, then `ε(0, 0) = 0` (so the single-particle gap `2 |ε(0, 0)|`
vanishes at `k = (0, 0)`). Source: arXiv:1405.0447, §§II.B–C. -/
theorem chiralBlochParentHam_gapless_at_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {ε : ℝ × ℝ → ℝ}
    (hH : DifferentiableAt ℝ (chiralBlochParentHam ε lam) ((0 : ℝ), (0 : ℝ))) :
    ε (0, 0) = 0 :=
  chiralBlochParentHam_gapless_at_zero_of_entrywise h0 h1 fun i j =>
    (matrixEntryCLM i j).differentiableAt.comp ((0 : ℝ), (0 : ℝ)) hH

/-- Gaplessness no-go allowing an arbitrary momentum-dependent scalar shift `μ(k) I₂`: if
`k ↦ μ(k) I₂ + ε(k) (d̂(lam, k) · σ)` is Fréchet differentiable at `(0, 0)`, then `ε(0, 0) = 0`.
Source: arXiv:1405.0447, §§II.B–C. -/
theorem chiralBlochParentHam_add_scalar_gapless_at_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {μ ε : ℝ × ℝ → ℝ}
    (hH : DifferentiableAt ℝ
      (fun k : ℝ × ℝ => (μ k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        chiralBlochParentHam ε lam k) ((0 : ℝ), (0 : ℝ))) :
    ε (0, 0) = 0 := by
  have hentry : ∀ i j, DifferentiableAt ℝ
      (fun k : ℝ × ℝ => (((μ k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        chiralBlochParentHam ε lam k) i j).re) ((0 : ℝ), (0 : ℝ)) := fun i j =>
    Complex.reCLM.differentiableAt.comp ((0 : ℝ), (0 : ℝ))
      ((matrixEntryCLM i j).differentiableAt.comp ((0 : ℝ), (0 : ℝ)) hH)
  exact gapless_of_dz_dx_differentiableAt h0 h1
    ((((hentry 0 0).sub (hentry 1 1)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun k => by
        simp [chiralBlochParentHam, blochHamiltonian]; ring))
    ((hentry 0 1).congr_of_eventuallyEq
      (Eventually.of_forall fun k => by
        simp [chiralBlochParentHam, blochHamiltonian]))

/-- Non-locality / non-differentiability of the gapped flat-band parent Hamiltonian (`ε ≡ 1`) at
`k = (0, 0)`. Source: arXiv:1405.0447, §II.A (lines 220–237). -/
theorem chiralFlatBandHam_not_differentiableAt_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ¬ DifferentiableAt ℝ (chiralBlochParentHam (fun _ => 1) lam) ((0 : ℝ), (0 : ℝ)) :=
  fun hH => one_ne_zero (chiralBlochParentHam_gapless_at_zero h0 h1 hH)

end TNLean.PEPS
