/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundarySmallGroups
public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryCover

/-!
# Sharp full-separability thresholds for the small groups

In the square and quaternion groups the three order-four abelian subgroups
meet in the center. In the triangle group the rotations and the three pairs
consisting of a reflection and the identity meet at the identity. In each
case the abelian-cover decomposition reaches the necessary PPT bound.

## References

* Sperling and Walmsley, arXiv:1803.04747, Eq. (47) (conditional Smolin blocks).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {v : ℝ} {a b n : ℕ}

theorem FullySeparable.negativity_eq_zero
    (h : FullySeparable (noisy v (regularBoundaryDensity (G := G) n)))
    (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1)) :
    negativity (noisy v (cut G e)) = 0 := by
  have hp := h.grouped e
  rw [noisy_submatrix] at hp
  exact (ppt_iff_negativity_zero e v).mp hp.transpose.psd

open DihedralGroup in
/-- Full separability for the order-six triangle group `S₃`, on `n + 2` sites. -/
theorem fullySeparable_triangle (n : ℕ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    FullySeparable (noisy v (regularBoundaryDensity (G := DihedralGroup 3) (n + 1))) ↔
      v ≤ 1 / 4 := by
  constructor
  · intro h
    have hh := h.negativity_eq_zero (a := n) (b := 0) finSumFinEquiv.symm
    rw [negativity_triangle _ hv hv'] at hh
    linarith [le_max_right 0 (4 * v - 1)]
  · intro h
    let Z : Finset (DihedralGroup 3) := {1}
    let S : Fin 4 → Finset (DihedralGroup 3) :=
      ![{1, r 1, r 2}, {1, sr 0}, {1, sr 1}, {1, sr 2}]
    apply fullySeparable_of_cover Z S 3 (by decide) (by decide) (by decide) _ hv
    rw [show Z.card = 1 by decide]
    norm_num
    linarith

open DihedralGroup in
/-- The order-eight square group `D₄` has the same full-separability threshold
at every boundary length of at least two. -/
theorem fullySeparable_square (n : ℕ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    FullySeparable (noisy v (regularBoundaryDensity (G := DihedralGroup 4) (n + 1))) ↔
      v ≤ 1 / 5 := by
  constructor
  · intro h
    have hh := h.negativity_eq_zero (a := n) (b := 0) finSumFinEquiv.symm
    rw [negativity_square _ hv hv'] at hh
    linarith [le_max_right 0 (5 * v - 1)]
  · intro h
    let Z : Finset (DihedralGroup 4) := {1, r 2}
    let S : Fin 3 → Finset (DihedralGroup 4) :=
      ![{1, r 1, r 2, r 3}, {1, r 2, sr 0, sr 2}, {1, r 2, sr 1, sr 3}]
    apply fullySeparable_of_cover Z S 2 (by decide) (by decide) (by decide) _ hv
    rw [show Z.card = 2 by decide]
    norm_num
    linarith

open QuaternionGroup in
/-- The quaternion group `Q₈` has the same sharp threshold as the square group. -/
theorem fullySeparable_quaternion (n : ℕ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    FullySeparable (noisy v (regularBoundaryDensity (G := QuaternionGroup 2) (n + 1))) ↔
      v ≤ 1 / 5 := by
  constructor
  · intro h
    have hh := h.negativity_eq_zero (a := n) (b := 0) finSumFinEquiv.symm
    rw [negativity_quaternion _ hv hv'] at hh
    linarith [le_max_right 0 (5 * v - 1)]
  · intro h
    let Z : Finset (QuaternionGroup 2) := {1, a 2}
    let S : Fin 3 → Finset (QuaternionGroup 2) :=
      ![{1, a 1, a 2, a 3}, {1, a 2, xa 0, xa 2}, {1, a 2, xa 1, xa 3}]
    apply fullySeparable_of_cover Z S 2 (by decide) (by decide) (by decide) _ hv
    rw [show Z.card = 2 by decide]
    norm_num
    linarith

end TNLean.PEPS.RegularBoundary
