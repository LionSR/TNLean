/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.OmissionProfile
public import TNLean.MPS.Examples.PVBS.WState.LongBounds

/-!
# Second-order construction near full range

A positive correction to the pair test absorbs the contribution
of windows missing both particles. This permits decreasing the local
vacuum reward by a quantity of order `(N-L)²/N²`. The resulting
gap matches the upper bound through second order. Project result.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

private theorem omission_parameters {n l d D : ℝ}
    (hn : n = l + d) (hd : 0 < d) (hl : 4 * d ≤ 3 * l) (hD : 0 ≤ D) (hu : 3 * D ≤ d ^ 2) :
    let α := d / n + d / (6 * l)
    let w := 2 * (d - (1 - α) * D / l) / n
    α ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 ≤ w ∧ w < 1 ∧
      d ^ 2 ≤ l ^ 2 * w ∧ 3 * d ≤ 2 * (n * w) ∧
      2 * ((1 - α) * d ^ 2 / (6 * l)) + w * d ≤ n * w * α := by
  intro α w
  have hl' : 0 < l := by linarith
  have hn' : 0 < n := by linarith
  have hα : 0 < α := by unfold α; positivity
  have ha : α ≤ 1 := by
    unfold α
    linarith only [(div_le_iff₀ hn').mpr (by linarith : d ≤ (1 / 2) * n),
      (div_le_iff₀ (show 0 < 6 * l by positivity)).mpr (by linarith : d ≤ (1 / 2) * (6 * l))]
  have h₁ := sub_nonneg.mpr ha
  have he : n * w = 2 * (d - (1 - α) * D / l) := mul_div_cancel₀ _ hn'.ne'
  have h₂ : (1 - α) * D ≤ D := by linarith only [mul_nonneg hα.le hD]
  have h₃ : 3 * d ≤ 2 * (n * w) := by
    rw [he]
    field_simp
    linarith only [h₂, hu, mul_le_mul_of_nonneg_left hl hd.le, sq_nonneg d]
  have hw : 0 ≤ w := nonneg_of_mul_nonneg_right (by linarith) hn'
  have hw' : w < 1 := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    rw [he]
    linarith only [div_nonneg (mul_nonneg h₁ hD) hl'.le, hn, hl, hd]
  refine ⟨⟨hα, ha⟩, hw, hw', ?_, h₃, ?_⟩
  · have hdn : 2 * (d * n) ≤ 3 * l ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hl hd.le,
        mul_le_mul_of_nonneg_left hl hl'.le, congrArg (d * ·) hn, sq_nonneg l]
    linarith only [mul_le_mul_of_nonneg_right hdn hw,
      mul_le_mul_of_nonneg_right h₃ hd.le, sq_nonneg d]
  have hs : d / (3 * l) ≤ α := by
    unfold α
    have h : d / (3 * l) ≤ d / n := by gcongr; linarith
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have hb : 2 * d * (1 - α) ≤ n * w := by
    rw [he]
    have hh := (div_le_iff₀ (show 0 < 3 * l by positivity)).mp hs
    field_simp
    linarith only [h₂, hu, mul_le_mul_of_nonneg_right hh hd.le]
  have ht := mul_le_mul_of_nonneg_right hb (show 0 ≤ d / (6 * l) by positivity)
  have hx : n * w * α = w * d + n * w * (d / (6 * l)) := by
    unfold α
    field_simp
  rw [hx]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

local notation "d" => ((N : ℝ) - L)
local notation "μ" => meanDeficit d

/-- Explicit improvement to the elementary construction. The vacuum
is assigned the weight `2(d−(1−α)D/L)/N`, with `α=d/N+d/(6L)`. -/
theorem maximumGap_omission_lower (hL : L < N) (hn : 4 * (N - L) ≤ 3 * L) :
    2 * μ * (1 - (d / N + d / (6 * L))) ≤ N * (maximumGap N 1 L - longGap N L) := by
  have hl : 4 * d ≤ 3 * L := by
    rw [← Nat.cast_sub hL.le]
    exact_mod_cast hn
  have hd : 1 ≤ d := by
    rw [← Nat.cast_sub hL.le]
    exact_mod_cast (show 1 ≤ N - L by omega)
  have hp : 0 < (L : ℝ) := by linarith
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let α := d / N + d / (6 * L)
  let w := 2 * (d - (1 - α) * μ / L) / N
  obtain ⟨hα, hw, hw', ht, hs, hu⟩ := omission_parameters (D := μ) (n := (N : ℝ))
    (by ring) (by linarith) hl (by unfold meanDeficit; nlinarith) (by unfold meanDeficit; linarith)
  have he : N * w = 2 * (d - (1 - α) * μ / L) := mul_div_cancel₀ _ hN.ne'
  have hr := realizesGap_single_of_pair (by omega) hL.le (w := w) hw hw' ht hs
    (numberSector_omissionTest_le hL (by omega) ⟨hw, hw'.le⟩ hα he hu)
  have hg := (admitsGap_of_translationInvariant hL.le (mul_pos hp (sub_pos.mpr hw')) hr)
    |>.le_maximumGap (NeZero.pos N) hL.le
  apply le_trans (le_of_eq _) (mul_le_mul_of_nonneg_left (sub_le_sub_right hg
    (longGap N L)) hN.le)
  unfold longGap
  field_simp
  ring

end MPSTensor.WState
