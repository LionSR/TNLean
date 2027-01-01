/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Detecting a simple line from positive two-line traces

Consider a bounded family of thermal traces on a compact space of
symmetry parameters. On the regular charges the coefficients can be
read from a second normalization of the traces, as limits of moments
of positive measures of uniformly bounded mass. An integral against
one fixed weak limit then computes the thermal mean square. No
uniform rate of convergence of the traces is needed.

The argument works both for characters of the shift torus and for
matrix coefficients at enhanced symmetry. See the circle defect
classification for TNLean #11725.
-/

@[expose] public section

noncomputable section

namespace ChargeSpectrum

open Filter MeasureTheory Topology
open scoped ComplexConjugate NNReal

variable {X T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
  [CompactSpace T] [T2Space T]

/-- The Fourier data of a comparison with one family of lines.
Only the charges with a nonzero specified coefficient require a
limit. The remaining coefficients can be left uncontrolled. -/
structure IsPositiveProbe (χ : X → T → ℂ) (c : X → ℂ) : Prop where
  continuous : ∀ x, Continuous (χ x)
  bounded : ∀ x t, ‖χ x t‖ ≤ 1
  positive : ∃ (M : ℝ≥0) (μ : ℕ → FiniteMeasure T), (∀ n, (μ n).mass ≤ M) ∧
    ∀ x, c x ≠ 0 → Tendsto (fun n ↦ ∫ t, χ x t ∂(μ n)) atTop (𝓝 (c x))

/-- The regular part of a normalized two-line trace, up to complex
conjugation. The thermal weights may also include multiplicities. -/
def thermalProbe (χ : X → T → ℂ) (c : X → ℂ) (w : X → ℝ) (t : T) : ℂ :=
  ∑' x, (w x : ℂ) * conj (c x) * χ x t

namespace IsPositiveProbe

variable {χ : X → T → ℂ} {c : X → ℂ} (h : IsPositiveProbe χ c)

include h

/-- A single finite positive measure witnesses every specified moment. -/
theorem exists_measure :
    ∃ μ : FiniteMeasure T, ∀ x, c x ≠ 0 → (∫ t, χ x t ∂μ) = c x := by
  obtain ⟨M, ν, bound, moments⟩ := h.positive
  have freq : ∃ᶠ n in atTop, ν n ∈ {m : FiniteMeasure T | m.mass ≤ M} :=
    (Eventually.of_forall bound).frequently
  have compact := isCompact_setOfPred_finiteMeasure_le_of_compactSpace T M
  obtain ⟨μ, _, limit⟩ := compact.exists_mapClusterPt_of_frequently freq
  refine ⟨μ, fun x hx ↦ ?_⟩
  let L := 𝓝 μ ⊓ map ν atTop
  have : NeBot L := limit
  have left : Tendsto (fun ρ : FiniteMeasure T ↦ ∫ t, χ x t ∂ρ) L (𝓝 (∫ t, χ x t ∂μ)) :=
    (FiniteMeasure.continuous_integral_of_continuous_of_compactSpace
      (h.continuous x)).continuousAt.mono_left inf_le_left
  have right : Tendsto (fun ρ : FiniteMeasure T ↦ ∫ t, χ x t ∂ρ)
      (map ν atTop) (𝓝 (c x)) := by
    rw [tendsto_map'_iff]
    exact moments x hx
  exact tendsto_nhds_unique left (right.mono_left inf_le_right)

omit [BorelSpace T] [CompactSpace T] [T2Space T] in
private theorem summand_bound (w : X → ℝ) (x : X) (t : T) :
    ‖(w x : ℂ) * conj (c x) * χ x t‖ ≤ ‖w x‖ * ‖c x‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj]
  exact mul_le_of_le_one_right (by positivity) (h.bounded x t)

variable [Countable X]

omit [CompactSpace T] [T2Space T] in
/-- The mean square is the integral of the normalized trace against
any witness for the limiting positive moments. -/
theorem integral_thermalProbe (μ : FiniteMeasure T)
    (moments : ∀ x, c x ≠ 0 → (∫ t, χ x t ∂μ) = c x)
    (w : X → ℝ) (hw : Summable fun x ↦ ‖w x‖ * ‖c x‖) :
    (∫ t, thermalProbe χ c w t ∂μ) = ((∑' x, w x * ‖c x‖ ^ 2 : ℝ) : ℂ) := by
  let f (x : X) (t : T) : ℂ := (w x : ℂ) * conj (c x) * χ x t
  have sum (t : T) : Summable fun x ↦ f x t :=
    hw.of_norm_bounded fun x ↦ h.summand_bound w x t
  have hs : HasSum (fun x ↦ ∫ t, f x t ∂μ) (∫ t, thermalProbe χ c w t ∂μ) :=
    hasSum_integral_of_dominated_convergence (fun x _ ↦ ‖w x‖ * ‖c x‖)
      (fun x ↦ (continuous_const.mul (h.continuous x)).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ (h.summand_bound w x)) (ae_of_all _ fun _ ↦ hw)
      (integrable_const _) (ae_of_all _ fun t ↦ (sum t).hasSum)
  rw [← hs.tsum_eq, Complex.ofReal_tsum]
  refine tsum_congr fun x ↦ ?_
  unfold f
  rw [integral_const_mul]
  by_cases hx : c x = 0
  · simp [hx]
  rw [moments x hx, mul_assoc, Complex.conj_mul']
  push_cast
  rfl

/-- Pointwise disappearance of the traces forces the thermal mean
square of the coefficients to vanish. Uniform boundedness is enough. -/
theorem tendsto_meanSquare_zero (w : ℕ → X → ℝ)
    (hw : ∀ n, Summable fun x ↦ ‖w n x‖ * ‖c x‖)
    (bound : ∃ B : ℝ, ∀ n t, ‖thermalProbe χ c (w n) t‖ ≤ B)
    (vanish : ∀ t, Tendsto (fun n ↦ thermalProbe χ c (w n) t) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' x, w n x * ‖c x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨μ, moments⟩ := h.exists_measure
  obtain ⟨B, hB⟩ := bound
  have cont (n : ℕ) : Continuous (thermalProbe χ c (w n)) :=
    continuous_tsum (fun x ↦ continuous_const.mul (h.continuous x)) (hw n)
      (h.summand_bound (w n))
  have limit : Tendsto (fun n ↦ ∫ t, thermalProbe χ c (w n) t ∂μ) atTop
      (𝓝 (∫ _ : T, (0 : ℂ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ (cont n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ (hB n)) (ae_of_all _ vanish)
  simp_rw [fun n ↦ h.integral_thermalProbe μ moments (w n) (hw n), integral_zero] at limit
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re, Complex.zero_re] using limit.re

omit h in
/-- A finite list of comparison families exhausts the simple lines
whenever the regular charges retain a nonvanishing combined thermal
weight and unmatched lines have zero vacuum overlap. -/
theorem exists_match {I : Type*} [Fintype I] (χ : I → X → T → ℂ) (c : I → X → ℂ)
    (w : I → ℕ → X → ℝ) (matchAt : I → T → Prop)
    (probe : ∀ i, IsPositiveProbe (χ i) (c i))
    (summable : ∀ i n, Summable fun x ↦ ‖w i n x‖ * ‖c i x‖)
    (bound : ∀ i, ∃ B : ℝ, ∀ n t, ‖thermalProbe (χ i) (c i) (w i n) t‖ ≤ B)
    (sewing : ∀ i t, ¬matchAt i t →
      Tendsto (fun n ↦ thermalProbe (χ i) (c i) (w i n) t) atTop (𝓝 0))
    (mass : ¬ Tendsto (fun n ↦ ∑ i, ∑' x, w i n x * ‖c i x‖ ^ 2) atTop (𝓝 0)) :
    ∃ i t, matchAt i t := by
  by_contra! none
  apply mass
  simpa using tendsto_finsetSum Finset.univ fun i _ ↦
    (probe i).tendsto_meanSquare_zero (w i) (summable i) (bound i)
      (fun t ↦ sewing i t (none i t))

end IsPositiveProbe

end ChargeSpectrum

end
