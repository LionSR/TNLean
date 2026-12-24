/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Filtration.GroupedProjections
public import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.OpenParentGap
import QICLean.ManyBody.Hamiltonian.Martingale.NachtergaeleFullRangeEstimate
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.FixedAmbientMartingaleBound
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian

/-!
# Open-chain coercivity from grouped martingale differences

The filtration advances by \(p\) sites and the parent interaction has range
\(2p\). The local martingale window is therefore one parent interaction.
This gives constants one in conditions C1 and C2 and an overlap width of one
in the grouped index.

Theorem 2.1 has distinct parts: (i) assumes C1--C3 at a single length,
whereas (ii) assumes C1-prime, C2 and C3-prime and concludes the grouped
estimate for \(N=l_0 M\). The latter is printed at lines 1131--1136 of
`References/cond-mat_9410110/main.tex` (theorem `gapestimate`).

It also contains the following results.

* `MPSTensor.grouped_hamiltonian_parentChainInteraction_C1`,
  `MPSTensor.grouped_hamiltonian_restrict_parentChainInteraction_C2`: energy bounds for grouped
  open-chain windows.

## References

* Nachtergaele, arXiv:cond-mat/9410110, conditions C1-prime and C3-prime,
  lines 1095--1120, and Theorem 2.1(ii), lines 1131--1136.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace

section GroupedWindowBounds

/-!
## Energy bounds for grouped open-chain windows

For an interaction of range \(2p\), the martingale windows ending at
\(p(n+1)\) form a subfamily of the ordinary open-chain windows. Positivity
therefore bounds their total energy by the full open-chain energy. Each window
is itself a projection, so its local gap is one.

These are conditions C1-prime and C2 in Nachtergaele,
arXiv:cond-mat/9410110, Theorem 2.1(ii), at interaction range \(2p\).
-/

private theorem sum_grouped_le {p M : ℕ} (hp : 0 < p)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Finset.range M, f (p * (n + 1) - 1)) ≤
      ∑ n ∈ Finset.range (p * M), f n := by
  have hinj : Function.Injective (fun n : ℕ ↦ p * (n + 1) - 1) := by
    intro m n h
    change p * (m + 1) - 1 = p * (n + 1) - 1 at h
    have hmul : p * (m + 1) = p * (n + 1) :=
      (Nat.sub_add_cancel (show 1 ≤ p * (m + 1) from Nat.mul_pos hp (Nat.succ_pos m))).symm.trans
        ((congrArg (· + 1) h).trans
          (Nat.sub_add_cancel (show 1 ≤ p * (n + 1) from Nat.mul_pos hp (Nat.succ_pos n))))
    exact Nat.add_right_cancel (Nat.mul_left_cancel hp hmul)
  rw [← Finset.sum_image hinj.injOn]
  apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ hf i)
  exact fun k hk ↦ (Finset.mem_image.mp hk).elim fun n h ↦
    h.2 ▸ Finset.mem_range.mpr
      ((Nat.sub_lt (Nat.mul_pos hp (Nat.succ_pos n)) (Nat.zero_lt_succ 0)).trans_le
        (Nat.mul_le_mul_left p (Finset.mem_range.mp h.1)))

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The grouped windows satisfy the upper and lower energy bounds in
Nachtergaele's condition C1-prime with constant one, because they form a
subfamily of the open-chain interaction terms. -/
theorem grouped_hamiltonian_parentChainInteraction_C1 (A : MPTensor α (Fin D)) {p M : ℕ}
    (hp : 0 < p) (x : EuclideanSpace ℂ (Fin (p * M) → α)) :
    0 ≤ ∑ n ∈ Finset.range M,
      (⟪Matrix.toEuclideanLin
          ((parentChainInteraction A (2 * p) (p * M)).restrict fun i ↦ p * (n + 1) - 2 * p ≤ i.val ∧
              i.val + 2 * p ≤ p * (n + 1)).hamiltonian x, x⟫_ℂ).re ∧
      (∑ n ∈ Finset.range M,
        (⟪Matrix.toEuclideanLin
            ((parentChainInteraction A (2 * p) (p * M)).restrict fun i ↦ p * (n + 1) - 2 * p ≤
                i.val ∧ i.val + 2 * p ≤ p * (n + 1)).hamiltonian x, x⟫_ℂ).re) ≤
        (⟪Matrix.toEuclideanLin (parentChainInteraction A (2 * p) (p * M)).hamiltonian x,
            x⟫_ℂ).re := by
  refine ⟨Finset.sum_nonneg fun n _ ↦ (Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_restrict_parentChainInteraction A (2 * p) (p * M) _)).2 x, ?_⟩
  have hend (n : ℕ) : p * (n + 1) - 1 + 1 = p * (n + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos n))
  have hsum := sum_grouped_le (M := M) hp
    (fun n ↦ (⟪Matrix.toEuclideanLin
        ((parentChainInteraction A (2 * p) (p * M)).restrict fun i ↦ n + 1 - 2 * p ≤ i.val ∧
            i.val + 2 * p ≤ n + 1).hamiltonian x, x⟫_ℂ).re)
    (fun n ↦ (Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_hamiltonian_restrict_parentChainInteraction A (2 * p) (p * M) _)).2 x)
  simp only [hend] at hsum
  exact hsum.trans
    (parentChainInteraction_C1_full_range_quadratic_form A (Nat.mul_pos two_pos hp) x).2

/-- Each grouped window has local gap one, including the initial zero window.
This is Nachtergaele's condition C2 for the grouped filtration at range \(2p\). -/
theorem grouped_hamiltonian_restrict_parentChainInteraction_C2 (A : MPTensor α (Fin D)) {p M n : ℕ}
    (hn : n < M) (x : EuclideanSpace ℂ (Fin (p * M) → α)) :
    ‖((LinearMap.id : EuclideanSpace ℂ (Fin (p * M) → α) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (p * M) → α)) -
      groupedIntervalGroundProjectionES A p (p * M) n) x‖ ^ 2 ≤
      (⟪Matrix.toEuclideanLin
          ((parentChainInteraction A (2 * p) (p * M)).restrict fun i ↦ p * (n + 1) - 2 * p ≤ i.val ∧
              i.val + 2 * p ≤ p * (n + 1)).hamiltonian x, x⟫_ℂ).re := by
  simpa only [groupedIntervalGroundProjectionES] using
    parentChainInteraction_C2_full_range_norm_sq A (L := 2 * p) (Nat.mul_le_mul_left p hn) x

end MPSTensor

end GroupedWindowBounds

section GroupedOpenGap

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

/-- The grouped martingale estimate for the range-\(2p\) open parent
Hamiltonian: every eigenvalue is `0` or at least \((1-\epsilon\sqrt2)^2\). Conditions C1 and
C2 have constants one; the active grouped window has two indices, giving this coefficient.
This is the chosen-range specialization of Nachtergaele's Theorem 2.1(ii),
arXiv:cond-mat/9410110, lines 1131--1136. -/
theorem hamiltonian_parentChainInteraction_gap_of_grouped_c3
    (A : MPTensor α (Fin D)) {p M : ℕ} (hp : 0 < p)
    {ε : ℝ} (hε : 0 ≤ ε) (hεlt : ε < 1 / Real.sqrt 2)
    (hC3 : ∀ n ∈ Finset.range M,
      ‖LinearMap.toContinuousLinearMap
        ((groupedIntervalGroundProjectionES A p (p * M) n).comp
          ((groupedNestedGroundProjectionsES A p (p * M)).martingaleDifference n))‖ ≤ ε) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A (2 * p) (p * M)).hamiltonian) μ →
        μ = 0 ∨ (((1 - ε * Real.sqrt 2) ^ 2 : ℝ) : ℂ) ≤ μ := by
  have hgap :=
    FrustrationFree.NestedGroundProjections.forall_hasEigenvalue_of_nachtergaele_c1_c3_full_range
      (groupedNestedGroundProjectionsES A p (p * M))
      (groupedIntervalGroundProjectionES A p (p * M))
      (fun n ↦ Matrix.toEuclideanLin
          ((parentChainInteraction A (2 * p) (p * M)).restrict fun i ↦ p * (n + 1) - 2 * p ≤ i.val ∧
              i.val + 2 * p ≤ p * (n + 1)).hamiltonian)
      (Matrix.toEuclideanLin (parentChainInteraction A (2 * p) (p * M)).hamiltonian) M 1
      (show openPrefixGroundProjectionES A (2 * p) (p * M) 0 = 1 from
        openPrefixGroundProjectionES_eq_one_of_lt A (by omega))
      (γ := (1 : ℝ)) (d := (1 : ℝ)) (ε := ε)
      (by norm_num) (by norm_num) hε (by simpa using hεlt)
      (fun _ _ ↦ Submodule.isSymmetricProjection_starProjection _)
      (fun _ _ _ hout ↦ grouped_martingaleDifference_commute A hp hout)
      (fun x ↦ by simpa only [one_mul] using grouped_hamiltonian_parentChainInteraction_C1 A hp x)
      (fun n hn x ↦ by simpa only [one_mul] using
        grouped_hamiltonian_restrict_parentChainInteraction_C2 A (Finset.mem_range.mp hn) x)
      hC3 (Matrix.isPositive_toEuclideanLin_iff.mpr
        (posSemidef_hamiltonian_parentChainInteraction A (2 * p) (p * M)))
      (by simp only [groupedNestedGroundProjectionsES, openPrefixGroundProjectionES,
        Submodule.range_starProjection,
        hamiltonian_prefix_parentChainInteraction_self_eq_hamiltonian_parentChainInteraction])
  simpa only [Nat.reduceAdd, Nat.cast_ofNat, div_one, one_mul] using hgap

end MPSTensor

end GroupedOpenGap
