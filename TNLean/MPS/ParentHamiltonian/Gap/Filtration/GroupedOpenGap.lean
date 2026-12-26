/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Filtration.GroupedProjections
public import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.FixedAmbientMartingaleBound

/-!
# The first grouped martingale differences

The filtration advances by \(p\) sites and the parent interaction has range
\(2p\). The first two products in the grouped condition C3 vanish, so the
condition needs verification only from the second grouped index onwards. The
resulting energy bounds are in `SparseGroupedOpenGap`.

## References

* Nachtergaele, arXiv:cond-mat/9410110, condition C3-prime, lines 1095--1120, and
  Theorem 2.1(ii), lines 1131--1136.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The first grouped difference vanishes: neither the empty prefix nor the
length-\(p\) prefix contains a range-\(2p\) interaction. This discharges the
first index of the full-range martingale estimate. -/
theorem grouped_martingaleDifference_zero (A : MPTensor α (Fin D))
    {p N : ℕ} (hp : 0 < p) :
    (groupedNestedGroundProjectionsES A p N).martingaleDifference 0 = 0 := by
  simp only [FrustrationFree.NestedGroundProjections.martingaleDifference,
    groupedNestedGroundProjectionsES, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  rw [openPrefixGroundProjectionES_eq_one_of_lt A (by omega),
    openPrefixGroundProjectionES_eq_one_of_lt A (by omega), sub_self]

/-- At the first complete grouped window, the local ground projection
annihilates the grouped martingale difference by idempotence. -/
theorem groupedIntervalGroundProjectionES_comp_martingaleDifference_one
    (A : MPTensor α (Fin D)) {p N : ℕ} (hp : 0 < p) :
    (groupedIntervalGroundProjectionES A p N 1).comp
      ((groupedNestedGroundProjectionsES A p N).martingaleDifference 1) = 0 := by
  have hQ : groupedIntervalGroundProjectionES A p N 1 =
      openPrefixGroundProjectionES A (2 * p) N (2 * p) := by
    simp only [groupedIntervalGroundProjectionES, openPrefixGroundProjectionES,
      show p * (1 + 1) = 2 * p by omega,
      hamiltonian_prefix_parentChainInteraction_eq_restrict_at_endpoint A (2 * p) N]
  simp only [hQ, FrustrationFree.NestedGroundProjections.martingaleDifference,
    groupedNestedGroundProjectionsES,
    show p * (1 + 1) = 2 * p by omega,
    openPrefixGroundProjectionES_eq_one_of_lt A (by omega : p < 2 * p),
    ← Module.End.mul_eq_comp, mul_one]
  rw [mul_sub, mul_one]
  exact sub_eq_zero.mpr
    ((fixedAmbientNestedGroundProjectionsES A (2 * p) N).isSymmetricProjection
      (2 * p)).isIdempotentElem.eq.symm

/-- The grouped C3 bound needs verification only from the second grouped
index onwards. The omitted products vanish identically. -/
theorem grouped_martingaleDifference_norm_le_of_two_le
    (A : MPTensor α (Fin D)) {p N M : ℕ} (hp : 0 < p)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hC3 : ∀ n, 2 ≤ n → n < M →
      ‖LinearMap.toContinuousLinearMap
        ((groupedIntervalGroundProjectionES A p N n).comp
          ((groupedNestedGroundProjectionsES A p N).martingaleDifference n))‖ ≤ ε) :
    ∀ n ∈ Finset.range M,
      ‖LinearMap.toContinuousLinearMap
        ((groupedIntervalGroundProjectionES A p N n).comp
          ((groupedNestedGroundProjectionsES A p N).martingaleDifference n))‖ ≤ ε := by
  intro n hn
  rcases n with _ | n
  · simpa only [grouped_martingaleDifference_zero A hp, LinearMap.comp_zero,
      map_zero, norm_zero] using hε
  · rcases n with _ | n
    · simpa only [Nat.zero_add,
        groupedIntervalGroundProjectionES_comp_martingaleDifference_one A hp,
        map_zero, norm_zero] using hε
    · exact hC3 _ (by omega) (Finset.mem_range.mp hn)

end MPSTensor
