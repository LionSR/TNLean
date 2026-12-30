/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.OmissionTrial
public import TNLean.MPS.Examples.PVBS.WState.LongBounds

/-!
# Upper bound to second order in the omitted range

Eliminating the uniform local reward from the separating-window
trial gives the exact second-order coefficient. This estimate holds
for arbitrary Hermitian Hamiltonians under the centered width budget.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

private theorem eliminate_uniform {l d D δ s : ℝ} (hd : 0 < d) (hl : 3 * d ≤ l)
    (hp : 0 ≤ D) (hu : 3 * D ≤ d ^ 2) (hs : s ≤ l)
    (h : 4 * l * d * (d * l - 2 * D) - 16 * d ^ 2 * D -
      l * d * (4 * d + l) * (l - s) ≤ 2 * (l + d) * (s - δ) * (d * l - D)) :
    (l + d) * (δ - l) + 2 * l * d ≤ 2 * D * (1 + 5 * d / l) := by
  have hl' : 0 < l := by linarith
  have h₀ := sub_nonneg.mpr hl
  have ht : 0 < d * l - D := by
    nlinarith only [hu, mul_nonneg hd.le h₀, mul_pos hd hd]
  have hb : 0 ≤ 2 * (l + d) * (d * l - D) - l * d * (4 * d + l) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (add_pos hl' hd).le,
      mul_nonneg hd.le (mul_nonneg h₀ (show 0 ≤ 3 * l + d by positivity)),
      pow_pos hd 3]
  have he : ((l + d) * (δ - l) + 2 * l * d) * (d * l - D) ≤
      2 * D * (d * l + 4 * d ^ 2) := by
    linarith only [h, mul_nonneg hb (sub_nonneg.mpr hs)]
  have hr : d * l + 4 * d ^ 2 ≤ (1 + 5 * d / l) * (d * l - D) := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ l + 5 * d by positivity),
      mul_nonneg (sq_nonneg d) (show 0 ≤ 2 * l - 5 * d by linarith)]
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc (2 * D)]
  exact he.trans (mul_le_mul_of_nonneg_left hr (by positivity))

local notation "d" => ((N : ℝ) - L)
local notation "D" => meanDeficit d

theorem gap_omission_upper {δ : ℝ} (h : AdmitsGap N 1 L δ)
    (hL : L < N) (hn : 3 * (N - L) ≤ L) :
    (N : ℝ) * (δ - longGap N L) ≤ 2 * D * (1 + 5 * d / L) := by
  obtain ⟨s, hs, ht⟩ := exists_omission_bound h hL (by omega)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hd : 1 ≤ d := by
    rw [← Nat.cast_sub hL.le]
    exact_mod_cast (show 1 ≤ N - L by omega)
  have hl : 3 * d ≤ L := by
    rw [← Nat.cast_sub hL.le]
    exact_mod_cast hn
  have he : L + d = (N : ℝ) := by ring
  refine le_trans (le_of_eq ?_) (eliminate_uniform (show 0 < d by linarith) hl
    (by unfold meanDeficit; nlinarith) (by unfold meanDeficit; linarith) hs (by rwa [he]))
  unfold longGap
  field_simp
  ring

/-- Sharp upper correction to the elementary long-window bound. -/
theorem maximumGap_omission_upper (hL : L < N) (hn : 3 * (N - L) ≤ L) :
    N * (maximumGap N 1 L - longGap N L) ≤ 2 * D * (1 + 5 * d / L) := by
  have hδ := (admitsGap_of_translationInvariant hL.le
    (longGap_pos (by omega : N < 2 * L)) (realizesGap_long (by omega) hL.le))
  exact gap_omission_upper (hδ.isGreatest (NeZero.pos N) hL.le).1 hL hn

end MPSTensor.WState
