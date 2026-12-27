/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Coefficients.BNTCoefficientRescaling

/-!
# A ratio independent of the scale of each operator

In equation (87) of arXiv:1606.00608 the operator at a fixed height can
be multiplied by an arbitrary nonzero number for each label. The three
coefficients in the ratio below have cancelling label factors. This test
still applies if the numbers vary freely with the height.
-/

@[expose] public section

namespace MPOTensor.BNTLabelCoefficientFamily

variable {Λ Γ : Type*} {C : BNTLabelCoefficientFamily Λ}
  {D : BNTLabelCoefficientFamily Γ} {L K : ℕ}

/-- The scale-invariant quotient of three structure constants. As usual in
Lean, a zero denominator gives zero. -/
noncomputable def diagonalRatio (C : BNTLabelCoefficientFamily Λ) (L : ℕ) (a b : Λ) :=
  C.coeff L a a a ^ 2 / (C.coeff L a a b * C.coeff L a b a)

/-- Arbitrary changes of scale of the individual operators preserve the ratio
under the corresponding identification of labels. -/
theorem diagonalRatio_eq (e : Λ → Γ) (s : Λ → ℂ) (hs : ∀ i, s i ≠ 0)
    (h : ∀ a b c, C.coeff L a b c = (s a * s b / s c) * D.coeff K (e a) (e b) (e c))
    (a b : Λ) : C.diagonalRatio L a b = D.diagonalRatio K (e a) (e b) := by
  unfold diagonalRatio
  rw [h, h, h, mul_div_cancel_right₀ _ (hs a), mul_pow, mul_mul_mul_comm,
    show s a * s a / s b * (s a * s b / s a) = s a ^ 2 by
      field_simp [hs a, hs b]]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (hs a))

theorem diagonalRatio_rescale (C : BNTLabelCoefficientFamily Λ) (s : Λ → ℂ)
    (hs : ∀ i, s i ≠ 0) (L : ℕ) (a b : Λ) :
    (C.rescale s).diagonalRatio L a b = C.diagonalRatio L a b :=
  diagonalRatio_eq id (fun i ↦ s i ^ L) (fun i ↦ pow_ne_zero _ (hs i))
    (fun _ _ _ ↦ by rw [rescale_coeff, div_pow, mul_pow]; rfl) a b

end MPOTensor.BNTLabelCoefficientFamily
