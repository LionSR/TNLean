/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.SweepContraction

/-!
# A finite inverse-square bound from exact sweep moments

For a self-adjoint sweep `D` with a fixed point `Ω`, the Chebyshev recurrence of
the second kind sends a centered perturbation `w` to a vector whose norm is
controlled by the contraction on `Ωᗮ`. Its overlap with `v` grows linearly for
as long as the moments `⟪v, D^j w⟫` stay constant. The recurrence has a conserved
quadratic form, so this estimate does not require spectral calculus.
-/

public section

open scoped InnerProductSpace

namespace TNLean.PEPS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : E →L[ℂ] E} {Ω v w : E} {m : ℕ}

private theorem exists_wave_pair (hD : ∀ x y, ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ)
    (hΩ : D Ω = Ω) (hw : ⟪Ω, w⟫_ℂ = 0)
    (hm : ∀ a < m, ⟪v, (D ^ a) w⟫_ℂ = ⟪v, w⟫_ℂ) (j : ℕ) :
    ∃ x y : E, ⟪Ω, x⟫_ℂ = 0 ∧ ⟪Ω, y⟫_ℂ = 0 ∧
      ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (⟪D x, y⟫_ℂ).re = ‖w‖ ^ 2 ∧
      (∀ a : ℕ, a + j ≤ m → ⟪v, (D ^ a) x⟫_ℂ = (j : ℂ) * ⟪v, w⟫_ℂ) ∧
      (∀ a : ℕ, a + (j+1) ≤ m → ⟪v, (D ^ a) y⟫_ℂ = ((j : ℂ) + 1) * ⟪v, w⟫_ℂ) := by
  induction j with
  | zero =>
    refine ⟨0, w, by simp, hw, by simp, by simp, fun a ha ↦ ?_⟩
    simp [hm a (by omega)]
  | succ j ih =>
    obtain ⟨x, y, hx, hy, he, hmx, hmy⟩ := ih
    refine ⟨y, D y + D y - x, hy, ?_, ?_, by simpa using hmy, fun a ha ↦ ?_⟩
    · rw [inner_sub_right, inner_add_right, ← hD, hΩ, hy, hx, add_zero, sub_zero]
    · have hn := norm_sub_sq (𝕜 := ℂ) (D y + D y) x
      have hr : (⟪D y, x⟫_ℂ).re = (⟪D x, y⟫_ℂ).re := by
        rw [hD]
        exact inner_re_symm (𝕜 := ℂ) _ _
      rw [norm_add_sq (𝕜 := ℂ), inner_add_left] at hn
      simp only [RCLike.re_to_complex, Complex.add_re, hr] at hn
      rw [inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re, hr]
      have hy2 : (⟪D y, D y⟫_ℂ).re = ‖D y‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
      linarith
    · have hp : (D ^ a) (D y) = (D ^ (a + 1)) y := by rw [pow_succ]; rfl
      rw [map_sub, map_add, hp,
        inner_sub_right, inner_add_right, hmy (a+1) (by omega), hmx a (by omega)]
      push_cast
      ring

/-- Exact moments through degree `m-1` imply an inverse-square bound with
the detectability-lemma constant `b`. -/
theorem gap_mul_sq_inner_le_of_sweep (hD : ∀ x y, ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ)
    (hΩ : D Ω = Ω) (hw : ⟪Ω, w⟫_ℂ = 0)
    (hm : ∀ a < m, ⟪v, (D ^ a) w⟫_ℂ = ⟪v, w⟫_ℂ)
    {b γ : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (hcontract : ∀ x, ⟪Ω, x⟫_ℂ = 0 → (b + γ) * ‖D x‖ ^ 2 ≤ b * ‖x‖ ^ 2) :
    γ * ((m : ℝ) * ‖⟪v, w⟫_ℂ‖) ^ 2 ≤ (b + γ) * ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨x, y, hx, _, he, hmx, _⟩ := exists_wave_pair hD hΩ hw hm m
  have hh : ‖x‖ ^ 2 - ‖D x‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hn := sq_nonneg ‖D x - y‖
    rw [norm_sub_sq (𝕜 := ℂ)] at hn
    change 0 ≤ ‖D x‖ ^ 2 - 2 * (⟪D x, y⟫_ℂ).re + ‖y‖ ^ 2 at hn
    linarith
  have hx' : γ * ‖x‖ ^ 2 ≤ (b + γ) * ‖w‖ ^ 2 := by
    linarith [hcontract x hx, mul_le_mul_of_nonneg_left hh (add_nonneg hb hγ)]
  have heq : (m : ℝ) * ‖⟪v, w⟫_ℂ‖ = ‖⟪v, x⟫_ℂ‖ := by
    simpa using (congrArg norm (hmx 0 (by omega))).symm
  rw [heq]
  calc
    _ ≤ γ * (‖v‖ * ‖x‖) ^ 2 := by gcongr; exact norm_inner_le_norm _ _
    _ = γ * ‖x‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hx' (sq_nonneg _)

end TNLean.PEPS
