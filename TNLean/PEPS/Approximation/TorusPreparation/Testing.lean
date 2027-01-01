/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Comparison
public import TNLean.PEPS.Approximation.Cover.ExactInputRecovery

/-!
# Two elementary tests for local channels

Moving an operator to an untouched copy makes a matrix functional
tracial. Such a functional is fixed by its value on the identity.
To test a linear assertion on a union it suffices to use products
of operators on the two parts.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A tracial linear functional on a full matrix algebra. -/
theorem tracial (φ : Matrix α α ℂ →ₗ[ℂ] ℂ) (ht : ∀ M N, φ (M * N) = φ (N * M))
    (M : Matrix α α ℂ) : Fintype.card α * φ M = M.trace * φ 1 := by
  let E (i j : α) := single i j (1 : ℂ)
  have h₁ (i j : α) : φ (E i j * M * E j i) = φ (E j j * M) := by
    rw [ht, ← Matrix.mul_assoc]
    simp only [E, single_mul_single_same, one_mul]
  have h₂ (i j : α) : φ (E i j * M * E j i) = M j j * φ (E i i) := by
    rw [show E i j * M * E j i = M j j • E i i by
      simp [E, single_mul_mul_single, smul_single], map_smul, smul_eq_mul]
  calc
    _ = ∑ _i : α, ∑ j, φ (E j j * M) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← map_sum, ← Finset.sum_mul]
      simp only [E, sum_single_one, one_mul]
    _ = ∑ i, ∑ j, M j j * φ (E i i) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (h₁ i j).symm.trans (h₂ i j)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, E, sum_single_one, trace,
        Matrix.diag_apply]

variable {V : Type} [DecidableEq V] {q : ℕ} {S B : Finset V}

/-- Additive induction over tensor products of two disjoint regions. -/
theorem union_induction (h : Disjoint S B)
    {P : Matrix (RegionConfig (Qudits V q) (S ∪ B)) (RegionConfig (Qudits V q) (S ∪ B)) ℂ → Prop}
    (M : Matrix (RegionConfig (Qudits V q) (S ∪ B)) (RegionConfig (Qudits V q) (S ∪ B)) ℂ)
    (hz : P 0) (ha : ∀ M N, P M → P N → P (M + N))
    (hp : ∀ X Y, P (reindex (regionUnionEquiv (β := Qudits V q) h).symm
      (regionUnionEquiv h).symm (X ⊗ₖ Y))) : P M := by
  refine Matrix.induction_on' M hz ha ?_
  intro i j z
  let e := regionUnionEquiv (β := Qudits V q) h
  have ht := hp (single (e i).1 (e j).1 z) (single (e i).2 (e j).2 1)
  change P (reindex e.symm e.symm (_ ⊗ₖ _)) at ht
  rw [single_kronecker_single, mul_one, Prod.mk.eta, Prod.mk.eta,
    reindex_apply, submatrix_single_equiv, Equiv.symm_symm, e.symm_apply_apply,
    e.symm_apply_apply] at ht
  exact ht

end TNLean.PEPS.TorusPreparation
