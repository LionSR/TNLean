/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The slope between two conjugate boundary values

A transfer row on the strip from zero to one can interpolate between a
translation and its inverse. The energy occurs in the inward logarithmic
derivative after a scalar normalization. The estimate below applies to
one eigenvalue. It needs contractivity of the row on the open strip,
the adjoint relation, and just the first derivative at zero.

The argument proves the two-point inequality from the Schwarz lemma.
For a point of the disc and its negative the factors simplify, so the
boundary limit requires only an ordinary real derivative.
-/

@[expose] public section

noncomputable section

open Complex Metric Filter Set
open scoped Topology ComplexConjugate Real

namespace MPOTensor.TransferRow

private lemma sq_defect (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

private def move (a z : ℂ) := (z - a) / (1 - conj a * z)

private lemma denom_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  have h : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg a) hz) ha
  exact sub_ne_zero.mpr fun eq ↦ by rw [← eq, norm_one] at h; exact lt_irrefl _ h

private lemma move_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖move a z‖ ≤ 1 := by
  rw [move, norm_div, div_le_iff₀ (norm_pos_iff.mpr (denom_ne ha hz)), one_mul]
  have h : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    exact mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  rw [← sq_defect] at h
  nlinarith [norm_nonneg (1 - conj a * z), norm_nonneg (z-a)]

private lemma move_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖move a z‖ < 1 := by
  rw [move, norm_div, div_lt_iff₀ (norm_pos_iff.mpr (denom_ne ha hz.le)), one_mul]
  have h : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    exact mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  rw [← sq_defect] at h
  nlinarith [norm_nonneg (1 - conj a * z), norm_nonneg (z-a)]

private lemma move_differentiable {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (move a) (ball 0 1) := by
  intro z hz
  exact ((differentiableWithinAt_id.sub_const a).div
    (differentiableWithinAt_const _ |>.sub (differentiableWithinAt_id.const_mul (conj a)))
    (denom_ne ha (mem_ball_zero_iff.mp hz).le))

private lemma move_cancel {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    move (-a) (move a z) = z := by
  have d := denom_ne (a := -a) (by simpa) (move_lt ha hz).le
  have he : move a z * (1 - conj a * z) = z - a :=
    div_mul_cancel₀ _ (denom_ne ha hz.le)
  rw [move, div_eq_iff d, map_neg]
  calc
    _ = z * (1 - -conj a * move a z) +
        (move a z * (1 - conj a * z) - (z - a)) := by ring
    _ = _ := by rw [he, sub_self, add_zero]

private lemma pick {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ 1) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖f z - f a‖ ≤ ‖move a z‖ * ‖1 - conj (f a) * f z‖ := by
  rcases (hb a ha).lt_or_eq with h | h
  · let g w := (f (move (-a) w) - f a) / (1 - conj (f a) * f (move (-a) w))
    have ha' : ‖-a‖ < 1 := by simpa
    have dom : MapsTo (move (-a)) (ball 0 1) (ball 0 1) := fun w hw ↦
      mem_ball_zero_iff.mpr (move_lt ha' (mem_ball_zero_iff.mp hw))
    have small (w) (hw : w ∈ ball (0 : ℂ) 1) : ‖f (move (-a) w)‖ ≤ 1 :=
      hb _ (mem_ball_zero_iff.mp (dom hw))
    have hg : DifferentiableOn ℂ g (ball 0 1) := by
      have de := hd.comp (move_differentiable ha') dom
      exact (de.sub_const _).div (differentiableOn_const _ |>.sub (de.const_mul _))
        (fun w hw ↦ denom_ne h (small w hw))
    have gz : g 0 = 0 := by simp [g, move]
    have bound : MapsTo g (ball 0 1) (closedBall 0 1) :=
      fun w hw ↦ mem_closedBall_zero_iff.mpr (move_le h (small w hw))
    have p := Complex.norm_le_norm_of_mapsTo_ball hg bound gz (move_lt ha hz)
    simpa only [g, move_cancel ha hz, norm_div, div_le_iff₀
      (norm_pos_iff.mpr (denom_ne h (hb z hz)))] using p
  · have mx : IsMaxOn (norm ∘ f) (ball 0 1) a := fun w hw ↦
      (hb w (mem_ball_zero_iff.mp hw)).trans_eq h.symm
    have he : f z = f a := Complex.eq_const_of_exists_max hd (mem_ball_zero_iff.mpr ha) mx
      (mem_ball_zero_iff.mpr hz)
    rw [he, sub_self, norm_zero]
    positivity

private lemma antipodal_bound {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ 1) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1)
    (hr : f (-r) = conj (f r)) :
    (1 - r ^ 2) * |(f r).im| ≤ 1 - ‖f r‖ ^ 2 := by
  have ra : ‖(r : ℂ)‖ < 1 := by simpa [abs_of_nonneg r0]
  have p := pick hd hb ra (z := -(r : ℂ)) (by rwa [norm_neg])
  have val : ‖move r (-r)‖ = 2 * r / (1 + r ^ 2) := by
    rw [move, norm_div, Complex.conj_ofReal,
      show -(r : ℂ) - r = ((-(2 * r) : ℝ) : ℂ) by push_cast; ring,
      show 1 - (r : ℂ) * -r = ((1 + r ^ 2 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [hr, val, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at p
  have hs := pow_le_pow_left₀ (by positivity) p 2
  have ha := hb r ra
  have dd := sq_defect (f r) (conj (f r))
  rw [Complex.norm_conj] at dd
  have hdif : ‖conj (f r) - f r‖ ^ 2 = 4 * |(f r).im| ^ 2 := by
    rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [mul_pow, mul_pow, hdif] at hs
  rw [hdif] at dd
  have h0 : 0 ≤ 1 - ‖f r‖ ^ 2 := by nlinarith [norm_nonneg (f r)]
  have sq : ((1 - r ^ 2) * |(f r).im|) ^ 2 ≤ (r * (1 - ‖f r‖ ^ 2)) ^ 2 := by
    linarith only [hs, congrArg (fun t : ℝ ↦ r ^ 2 * t) dd]
  apply le_trans _ (mul_le_of_le_one_left h0 r1.le)
  nlinarith [mul_nonneg r0 h0]

/-- The inward comparison at the two ends of a diameter, for conjugate
values. Only the derivative at the right end is needed. -/
theorem disc_slope {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ 1)
    (symm : ∀ r : ℝ, 0 ≤ r → r < 1 → f (-r) = conj (f r))
    (unit : ‖f 1‖ = 1) {c : ℝ} (der : HasDerivAt f (c * f 1) 1) :
    |(f 1).im| ≤ c := by
  let u (r : ℝ) := (f r * conj (f 1)).re
  have ident : f 1 * conj (f 1) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]
    simp
  have u1 : u 1 = 1 := by unfold u; rw [Complex.ofReal_one, ident]; rfl
  have du : HasDerivAt u c 1 := by
    have d : HasDerivAt (fun z ↦ f z * conj (f 1)) (c : ℂ) ((1 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_one, mul_assoc, ident, mul_one] using der.mul_const (conj (f 1))
    exact d.real_of_complex
  let m (r : ℝ) := (1 + r) * |(f r).im| / 2
  have cm : ContinuousAt m 1 := by
    have d : ContinuousAt (fun x : ℝ ↦ f x) 1 :=
      (show ContinuousAt f ((1 : ℝ) : ℂ) by simpa using der.continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    exact (continuousAt_const.add continuousAt_id |>.mul
      (Complex.continuous_im.continuousAt.comp d).abs).div_const _
  have lim := du.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
  have cmp : ∀ᶠ r in 𝓝[<] (1 : ℝ), m r ≤ slope u 1 r := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr h0
    have r1 : r < 1 := hr
    have r0 : 0 ≤ r := (show 0 < r from h0).le
    have bound := antipodal_bound hd hb r0 r1 (symm r r0 r1)
    have dist := sq_nonneg ‖f r - f 1‖
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, unit] at dist
    rw [slope_def_field, u1, le_div_iff_of_neg (by linarith)]
    unfold u m
    linarith only [dist, bound]
  have := le_of_tendsto_of_tendsto cm.continuousWithinAt lim cmp
  simpa [m, show (1 : ℝ) + 1 = 2 by norm_num] using this

/-- Cayley transform with a quarter turn of the disc. -/
def halfPlane (z : ℂ) := (1 + I * z) / (1 - I * z)

private lemma denominator {z : ℂ} (h : ‖z‖ < 1) : 1 - I * z ≠ 0 := by
  have h0 : ‖I * z‖ < 1 := by simpa
  exact sub_ne_zero.mpr fun e ↦ (by rw [← e, norm_one] at h0; exact lt_irrefl _ h0)

private lemma halfPlane_pos {z : ℂ} (h : ‖z‖ < 1) : 0 < (halfPlane z).re := by
  rw [halfPlane, Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr (denominator h))
  have h1 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [Complex.normSq_apply] at h1
  simp
  nlinarith

/-- Conformal map from the disc to the unit strip, sending 1 to 0. -/
def stripPoint (z : ℂ) := 1 / 2 + I * Complex.log (halfPlane z) / (π : ℂ)

theorem stripPoint_mem {z : ℂ} (h : ‖z‖ < 1) :
    (stripPoint z).re ∈ Ioo 0 1 := by
  have b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (halfPlane_pos h)))
  have r : (stripPoint z).re = 1 / 2 - (halfPlane z).arg / π := by
    rw [stripPoint, Complex.add_re, Complex.div_ofReal_re]
    simp [sub_eq_add_neg, Complex.log_im, neg_div]
  rw [r, mem_Ioo]
  have hi := (div_lt_iff₀ Real.pi_pos).mpr (show (halfPlane z).arg < 1 / 2 * π by linarith)
  have lo := (lt_div_iff₀ Real.pi_pos).mpr (show -(1 / 2) * π < (halfPlane z).arg by linarith)
  constructor <;> linarith

theorem stripPoint_differentiable :
    DifferentiableOn ℂ stripPoint (ball 0 1) := by
  intro z hz
  have hz' := mem_ball_zero_iff.mp hz
  have d : DifferentiableAt ℂ halfPlane z := by
    exact (differentiableAt_const _ |>.add (differentiableAt_id.const_mul _)).div
      (differentiableAt_const _ |>.sub (differentiableAt_id.const_mul _)) (denominator hz')
  have ds := d.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (halfPlane_pos hz')))
  exact (((ds.const_mul I).div_const _).const_add _).differentiableWithinAt

private lemma stripPoint_reflect {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) :
    stripPoint (-r) = 1 - conj (stripPoint r) := by
  have h : ‖(r : ℂ)‖ < 1 := by simpa [abs_of_nonneg r0]
  have ht : (halfPlane r).arg ≠ π := by
    have p := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (halfPlane_pos h))
    linarith [Real.pi_pos]
  have he : halfPlane (-r) = conj (halfPlane r) := by
    simp [halfPlane, sub_eq_add_neg]
  rw [stripPoint, he, Complex.log_conj _ ht, stripPoint]
  simp [map_ofNat]
  ring

private lemma halfPlane_one : halfPlane 1 = I := by
  rw [halfPlane, mul_one, div_eq_iff (by intro h; have := congrArg Complex.im h; simp at this)]
  rw [mul_sub, mul_one, I_mul_I, sub_neg_eq_add, add_comm]

private lemma stripPoint_one : stripPoint 1 = 0 := by
  have pn : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [stripPoint, halfPlane_one, Complex.log_I]
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma stripPoint_derivative : HasDerivAt stripPoint (-(π : ℂ)⁻¹) 1 := by
  have d := (hasDerivAt_id' (1 : ℂ)).const_mul I
  have hp : HasDerivAt halfPlane (-1) 1 := by
    have h0 : 1 - I * 1 ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    have a := (d.const_add 1).div (d.const_sub 1) h0
    have val : (I * 1 * (1 - I * 1) - (1 + I * 1) * -(I * 1)) / (1 - I * 1) ^ 2 = -1 := by
      rw [div_eq_iff (pow_ne_zero 2 h0)]
      calc
        _ = -1 * (1 - I * 1) ^ 2 + (I ^ 2 + 1) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [← val]
    exact a
  have hlog := hp.clog (by rw [halfPlane_one]; simp [Complex.mem_slitPlane_iff])
  have v := ((hlog.const_mul I).div_const (π : ℂ)).const_add (1 / 2)
  have val : I * (-1 / halfPlane 1) / (π : ℂ) = -(π : ℂ)⁻¹ := by
    rw [halfPlane_one, ← mul_div_assoc, mul_neg, mul_one, neg_div, div_self I_ne_zero]
    ring
  rw [val] at v
  exact v

/-- If a normalized row on the unit strip interpolates between a phase
and its conjugate, the logarithmic derivative at zero is at least π
times the modulus of the imaginary part of the phase. -/
theorem strip_slope {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Complex.re ⁻¹' Ioo 0 1))
    (hb : ∀ z : ℂ, z.re ∈ Ioo 0 1 → ‖f z‖ ≤ 1)
    (symm : ∀ z : ℂ, z.re ∈ Ioo 0 1 → f (1 - conj z) = conj (f z))
    (unit : ‖f 0‖ = 1) {d : ℝ} (der : HasDerivAt f (-d * f 0) 0) :
    π * |(f 0).im| ≤ d := by
  let g := f ∘ stripPoint
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    hd.comp stripPoint_differentiable fun _ hz ↦ stripPoint_mem (mem_ball_zero_iff.mp hz)
  have hz : g 1 = f 0 := by simp [g, stripPoint_one]
  have dh : HasDerivAt g (((d / π : ℝ) : ℂ) * g 1) 1 := by
    have h0 : HasDerivAt f (-d * f 0) (stripPoint 1) := by rwa [stripPoint_one]
    convert h0.comp _ stripPoint_derivative using 1
    rw [hz, Complex.ofReal_div]
    ring
  have hsym (r : ℝ) (r0 : 0 ≤ r) (r1 : r < 1) : g (-r) = conj (g r) := by
    simp only [g, Function.comp_apply, stripPoint_reflect r0 r1]
    exact symm _ (stripPoint_mem (by simpa [abs_of_nonneg r0]))
  have h := disc_slope hg (fun z hz ↦ hb _ (stripPoint_mem hz)) hsym (by rwa [hz]) dh
  rwa [hz, le_div_iff₀ Real.pi_pos, mul_comm] at h

/-- Real coordinate of the imaginary axis under the strip map, equal
to the hyperbolic tangent at half the scaled height. -/
def radius (y : ℝ) := (Real.exp (π * y) - 1) / (Real.exp (π * y) + 1)

theorem radius_lt (y : ℝ) : |radius y| < 1 := by
  rw [radius, abs_lt]
  have p := Real.exp_pos (π * y)
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem stripPoint_radius (y : ℝ) :
    stripPoint (-I * radius y) - 1 / 2 = I * y := by
  have h : halfPlane (-I * radius y) = (Real.exp (π * y) : ℂ) := by
    rw [halfPlane, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    congr 1
    have p := Real.exp_pos (π * y)
    have h0 := lt_of_le_of_lt (le_abs_self _) (radius_lt y)
    rw [div_eq_iff (sub_pos.mpr h0).ne', radius]
    field_simp
    ring
  rw [stripPoint, h, add_sub_cancel_left, ← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp, Complex.ofReal_mul]
  have pn : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end MPOTensor.TransferRow
