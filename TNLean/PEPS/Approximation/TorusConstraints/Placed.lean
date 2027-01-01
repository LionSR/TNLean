/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Sector

/-!
# The two operator bounds with the original physical factor

The energy comparison still uses one square after inclusion in a
larger system. Every matrix acts as the identity on its spectators.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

variable {h : Density (Point k) q} {J Δ ε e : ℝ}

variable {hs : k ≤ n} {Ω : Ket (Site n) q}

open SpectralFilter
open scoped MatrixOrder ComplexOrder

open Function TorusSeams TorusCover TorusSweep

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {g : TorusVertex m n ↪ W} {z : Ket W q} {b t : ℕ}
  {hk : 0 < k} {hn : side k d ≤ n} {hm : side k d ≤ m} {μ η : ℝ}

variable {j : Site n ↪ W}

/-- Gap in units of the common test strength. -/
noncomputable def gap (Δ J : ℝ) := Δ / positiveNormalization 1 Δ J

theorem gap_pos (hΔ : 0 < Δ) (J : ℝ) : 0 < gap Δ J :=
  div_pos hΔ (positiveNormalization_pos ..)

theorem Accurate.placed_forward (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian)
    (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω) (j : Site n ↪ W) :
    (gap Δ J : ℂ) • (1 - TorusPreparation.test j Ω) ≤
      (∑ x, readTest j hn hn h Δ J e x) +
        ((cost (n ^ 2) Δ J ε - shift (n ^ 2) Δ J (density hs h Ω) e : ℝ) : ℂ) • 1 := by
  have hp := placeAlong_le_placeAlong (X := Qudits W q) j (ha.forward (J := J) (e := e) hh hΔ hg)
  rw [placeAlong_smul, placeAlong_sub, placeAlong_one, placeAlong_add, placeAlong_sum,
    placeAlong_smul, placeAlong_one] at hp
  exact hp

theorem Accurate.placed_reverse (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian)
    (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω) (j : Site n ↪ W) :
    ((shift (n ^ 2) Δ J (density hs h Ω) e - cost (n ^ 2) Δ J ε : ℝ) : ℂ) • 1 ≤
      ∑ x, readTest j hn hn h Δ J e x := by
  have hp := placeAlong_le_placeAlong (X := Qudits W q) j (ha.reverse (J := J) (e := e) hh hΔ hg)
  rw [placeAlong_smul, placeAlong_one, placeAlong_sum] at hp
  exact hp

/-- On its own ground state the shift vanishes. This form also
controls transitions between two orthogonal physical sectors. -/
theorem Accurate.controls (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian)
    (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω) (hε : 0 ≤ ε) (j : Site n ↪ W) :
    Controls (actions (readTest j hn hn h Δ J (density hs h Ω)))
      (toEuclideanCLM (𝕜 := ℂ) (TorusPreparation.test j Ω)) (gap Δ J) (cost (n ^ 2) Δ J ε) := by
  have hp := ha.placed_forward (J := J) (e := density hs h Ω) hh hΔ hg j
  rw [shift, sub_self, mul_zero, zero_div, sub_zero] at hp
  intro v hv
  exact (sector_bound (physical_projection j hg.1) hp v).trans
    (add_le_add_right (mul_le_of_le_one_right (cost_nonneg _ _ _ hε)
      (pow_le_one₀ (norm_nonneg _) hv)) _)

omit [NeZero n] in
/-- Exchanging the two densities reverses the sign. Changing the
number of anchors multiplies the shift by the area ratio. -/
theorem exchange_shift {N : ℕ} {κ : ℝ} (hκ : 0 < κ) (hN : (N : ℝ) ^ 2 = κ * (n : ℝ) ^ 2)
    (u e Δ J : ℝ) :
    shift (n ^ 2) Δ J e u = -shift (N ^ 2) Δ J u e / κ := by
  unfold shift
  rw [Nat.cast_pow, Nat.cast_pow, hN]
  field_simp
  ring

end TNLean.PEPS.TorusConstraints
