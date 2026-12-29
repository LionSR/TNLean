/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CappedPositive
public import TNLean.Algebra.QuadraticPositive
public import TNLean.MPS.Examples.PVBS.WState.ProfileComparison
public import TNLean.MPS.Examples.PVBS.WStateBlocking

/-!
# Sharp universal upper coefficient for the W gap

On every proper interval the gap at the W state is strictly below
`L³/N²`. Up to two thirds of the ring use a parabolic trial with
variable exterior weights. Beyond that point use a capped parabola
with constant exterior weights. Equality at full range shows that
the coefficient cannot be improved uniformly. Project result.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

open IntervalTrial

/-- The strict cubic upper bound holds for arbitrary admissible
families, even at finite aspect ratio. -/
theorem gap_lt_cubic {δ : ℝ} (h : AdmitsGap N 1 L δ) (hL : 2 ≤ L) (hN : L < N) :
    δ < (L : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
  have hp : 0 < L := by omega
  rcases le_total L (2 * (N - L)) with hd | hd
  · refine gap_lt_cubic_of_profile h hp hN ?_ (parabola_passes hL hd)
    rw [Nat.add_sub_of_le hN.le]
    exact parabola_symmetric N
  refine gap_lt_cubic_of_profile h hp hN ?_ (capped_passes (by omega) hd)
  have he := capped_symmetric L (N - L)
  rwa [Nat.add_sub_of_le hN.le] at he

/-- Optimal upper coefficient, with equality only at full range. -/
theorem maximumGap_cubic_upper (hL : 2 ≤ L) (hN : L ≤ N) :
    maximumGap N 1 L ≤ (L : ℝ) ^ 3 / (N : ℝ) ^ 2 ∧
      (maximumGap N 1 L = (L : ℝ) ^ 3 / (N : ℝ) ^ 2 ↔ L = N) := by
  rcases hN.eq_or_lt with h | h
  · subst L
    have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    rw [maximumGap_full (NeZero.pos N), show (N : ℝ) ^ 3 / (N : ℝ) ^ 2 = N by field_simp]
    simp
  have ht := gap_lt_cubic (maximumGap_admits hL h.le) hL h
  exact ⟨ht.le, iff_of_false ht.ne h.ne⟩

end MPSTensor.WState
