/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Filtration.FixedAmbient

/-!
# Grouped open-chain ground projections

The filtration advances by \(p\) sites and the parent interaction has range
\(2p\). The local martingale window is therefore one parent interaction.
This gives constants one in conditions C1 and C2 and an overlap width of one
in the grouped index.

## References

* Nachtergaele, arXiv:cond-mat/9410110, conditions C1-prime and C3-prime,
  lines 1095--1120, and Theorem 2.1(ii), lines 1131--1136.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Prefix ground projections sampled at lengths \(pn\), as in the grouped
martingale argument of Nachtergaele, Theorem 2.1(ii). -/
noncomputable def groupedNestedGroundProjectionsES (A : MPTensor α (Fin D))
    (p N : ℕ) :
    FrustrationFree.NestedGroundProjections (E := EuclideanSpace ℂ (Fin N → α)) where
  projection n := openPrefixGroundProjectionES A (2 * p) N (p * n)
  isSymmetricProjection n := Submodule.isSymmetricProjection_starProjection _
  antitone_range := fun _ _ h ↦ by
    simpa only [openPrefixGroundProjectionES, Submodule.range_starProjection] using
      ker_hamiltonian_prefix_parentChainInteraction_antitone A (2 * p) N (Nat.mul_le_mul_left p h)

/-- The ground projection of the length-\(2p\) interval ending at
\(p(n+1)\), as in Nachtergaele's condition C3-prime. -/
noncomputable def groupedIntervalGroundProjectionES (A : MPTensor α (Fin D))
    (p N n : ℕ) :
    EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α) :=
  (LinearMap.ker
    (Matrix.toEuclideanLin
        ((parentChainInteraction A (2 * p) N).restrict fun i ↦ p * (n + 1) - 2 * p ≤ i.val ∧ i.val +
            2 * p ≤ p * (n + 1)).hamiltonian)).starProjection.toLinearMap

/-- Outside the two active grouped indices, the grouped martingale difference
commutes with the local ground projection. This is the locality step in
Nachtergaele's proof of Theorem 2.1(ii). -/
theorem grouped_martingaleDifference_commute (A : MPTensor α (Fin D))
    {p N m n : ℕ} (hp : 0 < p)
    (hout : m < n - 1 ∨ n < m) :
    ((groupedNestedGroundProjectionsES A p N).martingaleDifference m).comp
        (groupedIntervalGroundProjectionES A p N n) =
      (groupedIntervalGroundProjectionES A p N n).comp
        ((groupedNestedGroundProjectionsES A p N).martingaleDifference m) := by
  have hQ : groupedIntervalGroundProjectionES A p N n =
      openIntervalGroundProjectionES A (2 * p) (2 * p - 1) N (p * (n + 1) - 1) := by
    simp only [groupedIntervalGroundProjectionES, openIntervalGroundProjectionES,
      Nat.sub_add_cancel (by omega : 1 ≤ 2 * p),
      Nat.sub_add_cancel (by nlinarith : 1 ≤ p * (n + 1))]
  simp only [hQ, FrustrationFree.NestedGroundProjections.martingaleDifference,
    groupedNestedGroundProjectionsES, LinearMap.sub_comp, LinearMap.comp_sub]
  rcases hout with hleft | hright
  · have hsep := Nat.mul_le_mul_left p (show m + 2 ≤ n by omega)
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_two] at hsep ⊢
    rw [openPrefixGroundProjectionES_commute_openIntervalGroundProjectionES_of_le
        A (by omega),
      openPrefixGroundProjectionES_commute_openIntervalGroundProjectionES_of_le
        A (by omega)]
  · have hsep := Nat.mul_le_mul_left p (show n + 1 ≤ m by omega)
    simp only [Nat.mul_add, Nat.mul_one] at hsep ⊢
    rw [openPrefixGroundProjectionES_commute_openIntervalGroundProjectionES_of_lt
        A (by omega),
      openPrefixGroundProjectionES_commute_openIntervalGroundProjectionES_of_lt
        A (by omega)]

end MPSTensor
