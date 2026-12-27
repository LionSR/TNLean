/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Coefficients.BNTCoefficientRescaling
public import TNLean.MPS.MPDO.Coefficients.LengthIndependentCoefficients
import Mathlib.Analysis.Complex.Basic

/-!
# A finite criterion for removing length dependence

For a positive diagonal presentation, if one fixed complex rescaling of
each label makes every coefficient agree on three equally spaced positive
lengths, then a positive rescaling makes every diagonal entry equal to one.
The equations for its moduli are linear after taking logarithms.

Thus discarding finitely many heights and restricting to an arithmetic
progression give no extra freedom in the question after Theorem 4.14 of
arXiv:1606.00608. The scales here can even violate the spectral-radius-one
convention for a normal tensor.
-/

@[expose] public section

open scoped ComplexOrder

namespace MPOTensor

variable {Λ : Type*} {c : BNTLabelCoefficientFamily Λ}

namespace PositiveBNTLabelChiTracePowerForm

/-- The modulus of a rescaled coefficient is a positive moment sum.
There is no cancellation because all the roots have the same phase. -/
theorem norm_rescale_coeff (H : PositiveBNTLabelChiTracePowerForm c) (s : Λ → ℂ)
    {L : ℕ} (hL : 0 < L) (a b g : Λ) :
    ‖(c.rescale s).coeff L a b g‖ =
      ∑ k, (‖s a * s b / s g‖ * ‖H.chi.entry a b g k‖) ^ L := by
  rw [BNTLabelCoefficientFamily.rescale_coeff, norm_mul, norm_pow, H.tracePower L hL]
  simp only [mul_pow, ← Finset.mul_sum]
  congr 1
  apply Complex.ofReal_injective
  rw [DiagonalChiFamily.tracePowerCoeff, Complex.norm_of_nonneg' (Finset.sum_nonneg fun k _ ↦
    pow_nonneg (H.posEntries a b g k).le L), Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Complex.ofReal_pow, Complex.norm_of_nonneg' (H.posEntries a b g k).le]

private theorem moment_eq_one {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {n r : ℕ} (hr : 0 < r) (h₁ : ∑ i, x i ^ (n + r) = ∑ i, x i ^ n)
    (h₂ : ∑ i, x i ^ (n + r + r) = ∑ i, x i ^ n) (k : ι) : x k = 1 := by
  have hz : ∑ i, x i ^ n * (x i ^ r - 1) ^ 2 = 0 := by
    calc
      _ = ∑ i, (x i ^ (n + r + r) - 2 * x i ^ (n + r) + x i ^ n) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add, pow_add]
        ring
      _ = 0 := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h₁, h₂]
                  ring
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (pow_nonneg (hx i).le n) (sq_nonneg (x i ^ r - 1))).mp hz k (Finset.mem_univ _)
  have hpow := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left
    (pow_ne_zero _ (hx k).ne')))
  exact (pow_left_inj₀ (hx k).le zero_le_one hr.ne').mp (hpow.trans (one_pow r).symm)

/-- Three equal values of one rescaled coefficient force every root of that
triple to be the same prescribed quotient of label moduli. -/
theorem entry_eq_of_three_rescaled_coeffs (H : PositiveBNTLabelChiTracePowerForm c)
    (s : Λ → ℂ) (hs : ∀ a, s a ≠ 0) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (a b g : Λ)
    (h₁ : (c.rescale s).coeff (n + r) a b g = (c.rescale s).coeff n a b g)
    (h₂ : (c.rescale s).coeff (n + r + r) a b g = (c.rescale s).coeff n a b g)
    (k : Fin (H.chi.dim a b g)) :
    (↑‖s a‖ * ↑‖s b‖ / ↑‖s g‖ : ℂ) * H.chi.entry a b g k = 1 := by
  have h₁' := congrArg norm h₁
  have h₂' := congrArg norm h₂
  rw [H.norm_rescale_coeff s (by omega), H.norm_rescale_coeff s hn] at h₁' h₂'
  have hp (i : Fin (H.chi.dim a b g)) :
      0 < ‖s a * s b / s g‖ * ‖H.chi.entry a b g i‖ :=
    mul_pos (norm_pos_iff.mpr (div_ne_zero (mul_ne_zero (hs a) (hs b)) (hs g)))
      (norm_pos_iff.mpr (H.posEntries a b g i).ne')
  have h := congrArg Complex.ofReal (moment_eq_one hp hr h₁' h₂' k)
  simpa only [Complex.ofReal_mul, Complex.norm_of_nonneg' (H.posEntries a b g k).le,
    norm_div, norm_mul, Complex.ofReal_div, Complex.ofReal_one] using h

/-- A single finite system detects removable dependence. If a nonzero complex
normalization equalizes three equally spaced heights, a positive real normalization
already works at every height. Conversely, any positive solution works on every
such progression with its original multiplicities. -/
theorem exists_rescale_three_iff (H : PositiveBNTLabelChiTracePowerForm c)
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (∃ s : Λ → ℂ, (∀ a, s a ≠ 0) ∧ ∀ a b g,
      (c.rescale s).coeff (n + r) a b g = (c.rescale s).coeff n a b g ∧
      (c.rescale s).coeff (n + r + r) a b g = (c.rescale s).coeff n a b g) ↔
    ∃ t : Λ → ℝ, (∀ a, 0 < t a) ∧ ∀ a b g k,
      (↑(t a) * ↑(t b) / ↑(t g) : ℂ) * H.chi.entry a b g k = 1 := by
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨fun a ↦ ‖s a‖, fun a ↦ norm_pos_iff.mpr (hs a), fun a b g ↦
      H.entry_eq_of_three_rescaled_coeffs s hs hn hr a b g (h a b g).1 (h a b g).2⟩
  · rintro ⟨t, ht, he⟩
    let s : Λ → ℂ := fun a ↦ t a
    have hf : (c.rescale s).HasPositiveLengthChiTracePowerForm (H.chi.rescale s) := by
      intro L hL a b g
      rw [DiagonalChiFamily.tracePowerCoeff_rescale, BNTLabelCoefficientFamily.rescale_coeff,
        H.tracePower L hL]
    have hi := hf.lengthIndependent_of_forall_entry_eq_one he
    refine ⟨s, fun a ↦ Complex.ofReal_ne_zero.mpr (ht a).ne', fun a b g ↦ ?_⟩
    exact ⟨hi.coeff_eq (by omega : 0 < n + r) hn a b g,
      hi.coeff_eq (by omega : 0 < n + r + r) hn a b g⟩

end PositiveBNTLabelChiTracePowerForm

end MPOTensor
