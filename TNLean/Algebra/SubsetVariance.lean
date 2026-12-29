/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.SubsetMoments
public import TNLean.Algebra.BooleanDifferences

/-!
# Lifting a variance estimate from a region to the full system

For a set function depending only on a region, it suffices to bound
its layer sums inside the region. Adding spectators gives Pascal's
recursion on both sides. The estimate includes regions with zero
or one site.
-/

@[expose] public section

namespace Nat

private theorem variance_pascal (n k : ℕ) :
    subsetVarianceCoeff n (k + 1) + subsetVarianceCoeff n k ≤
      subsetVarianceCoeff (n + 1) (k + 1) := by
  by_cases hn : 2 ≤ n
  · unfold subsetVarianceCoeff
    rw [show n + 1 - 1 = (n - 1).succ by omega, choose_succ_succ,
      show n + 1 - 2 = (n - 2).succ by omega, choose_succ_succ, cast_add, cast_add]
    linarith
  have h (j : ℕ) : subsetVarianceCoeff n j = 0 := by
    simp [subsetVarianceCoeff, show n - 1 = n - 2 by omega]
  rw [h, h, zero_add]
  exact subsetVarianceCoeff_nonneg _ _

end Nat

namespace Finset

variable {V : Type*} {F : Finset V → ℝ} {C : ℝ} {D U : Finset V}

/-- A local layer bound lifts to every larger population with the
same coefficient per ordered occupied-empty pair. -/
theorem IsLocalOn.sum_powersetCard_le (hF : IsLocalOn F D) (hC : 0 ≤ C)
    (h : ∀ k, ∑ S ∈ D.powersetCard k, F S ≤ Nat.subsetVarianceCoeff D.card k * C)
    (hD : D ⊆ U) (k : ℕ) :
    ∑ S ∈ U.powersetCard k, F S ≤ Nat.subsetVarianceCoeff U.card k * C := by
  classical
  have main (T : Finset V) (hT : Disjoint D T) (j : ℕ) :
      ∑ S ∈ (D ∪ T).powersetCard j, F S ≤ Nat.subsetVarianceCoeff (D ∪ T).card j * C := by
    induction T using Finset.induction_on generalizing j with
    | empty => simpa using h j
    | @insert a T ha ih =>
      obtain ⟨had, hT⟩ := disjoint_insert_right.mp hT
      have han : a ∉ D ∪ T := by simp [had, ha]
      rw [union_insert, card_insert_of_notMem han]
      cases j with
      | zero => simpa [Nat.subsetVarianceCoeff] using h 0
      | succ j =>
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.variance_pascal _ j) hC)
        rw [add_mul]
        refine le_trans (le_of_eq ?_) (add_le_add (ih hT (j + 1)) (ih hT j))
        simp only [powersetCard_eq_filter, sum_filter, sum_powerset_insert han]
        congr 1
        refine sum_congr rfl fun S hS ↦ ?_
        have haS : a ∉ S := fun he ↦ han (mem_powerset.mp hS he)
        simp only [card_insert_of_notMem haS, Nat.succ_inj, hF.insert_eq had]
  simpa [union_sdiff_of_subset hD] using main (U \ D) disjoint_sdiff_self_right k

end Finset
