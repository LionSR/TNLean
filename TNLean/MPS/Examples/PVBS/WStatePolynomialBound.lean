/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockSeparation
public import TNLean.MPS.Examples.PVBS.WStateQuadraticBound

/-!
# Polynomial consequences of the exact periodic W-state obstruction

The dimension inequality `N ≤ D²` implies the cubic estimates in the notation
of the cut argument of arXiv:quant-ph/0608197, lines 2182--2225, and the
asymptotic lower bound discussed at arXiv:2011.12127, line 2362.
For the matching construction see `WStateConstruction`.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

/-- The periodic separation length is more than sufficient to rule out a W state. -/
theorem lt_periodic_wState_poly_bound {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 2 * periodicMultiBlockSpanLength D D := by
  have h := le_sq_of_mpv_eq_smul_wIndicator A hc hW
  have : blockInjectivityBound D ≤ periodicMultiBlockSpanLength D D := le_max_left _ _
  have hb := blockInjectivityBound_add D
  have hpos : 2 * D < D ^ 2 + 2 := by
    have hd : 0 < D := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at h; omega
    nlinarith [Nat.sub_add_cancel hd]
  omega

/-- The cubic estimate for every nonzero multiple follows already from `N ≤ D²`. -/
theorem lt_thirtySix_mul_pow_three_of_mpv_eq_smul_wIndicator {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 36 * D ^ 3 := by
  have h := le_sq_of_mpv_eq_smul_wIndicator A hc hW
  have hD : 0 < D := Nat.pos_of_ne_zero fun he ↦ by simp [he] at h; omega
  have := Nat.pow_le_pow_right hD (show 2 ≤ 3 by decide)
  omega

/-- **Unconditional all-length cubic bound for exact periodic W-state representations:**
every `IsPeriodicWState A N` at any positive length `N > 0` satisfies `N < 36 * D ^ 3`. -/
theorem lt_thirtySix_mul_pow_three_of_isPeriodicWState {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) (hW : IsPeriodicWState A N) :
    N < 36 * D ^ 3 :=
  lt_thirtySix_mul_pow_three_of_mpv_eq_smul_wIndicator A hN one_ne_zero
    (fun σ ↦ by simpa using hW σ)

end MPSTensor
