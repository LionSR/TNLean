/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Order.PosSemidefCommute
public import QICLean.Analysis.Projection.PosSemidefSupport
import QICLean.Analysis.Support.MarginalSupport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Support of the commuting reference product

A ring state is supported on the product of its commuting reference bonds
as soon as the forbidden part of every bond has zero expectation. Only the
local marginals enter that test. There is no strict positivity requirement
on the state or the bonds.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 3.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}

private theorem exists_left_factor_of_zero_forbidden_trace
    (hρ : ρ.PosSemidef) {l : List (Matrix ι ι ℂ)} (hp : ∀ A ∈ l, A.PosSemidef)
    (hc : l.Pairwise fun A B ↦ A * B = B * A)
    (hz : ∀ A, ∀ hA : A ∈ l, trace ((1 - (hp A hA).supportProj) * ρ) = 0) :
    ∃ X, ρ = l.prod * X := by
  induction l with
  | nil => exact ⟨ρ, by simp⟩
  | cons A l ih =>
    rw [List.pairwise_cons] at hc
    have hA := hp A List.mem_cons_self
    have hfix : hA.supportProj * ρ = ρ := by
      have h := hρ.proj_mul_eq_zero_of_trace_eq_zero
        hA.isHermitian.one_sub_supportProj_isHermitian hA.isHermitian.one_sub_supportProj_idem
        (hz A List.mem_cons_self)
      rw [Matrix.sub_mul, Matrix.one_mul] at h
      exact (sub_eq_zero.mp h).symm
    obtain ⟨Y, hY⟩ := ih (fun B hB ↦ hp B (List.mem_cons_of_mem _ hB)) hc.2
      (fun B hB ↦ hz B (List.mem_cons_of_mem _ hB))
    have hcomm := Commute.list_prod_right l A fun B hB ↦ hc.1 B hB
    have hproj : Commute hA.supportProj l.prod := by
      rw [PosSemidef.supportProj, hA.isHermitian.supportProj_eq_cfc]
      exact hcomm.cfc_real _
    obtain ⟨W, hW⟩ := hA.exists_supportProj_eq_mul
    refine ⟨W * Y, ?_⟩
    calc
      ρ = hA.supportProj * (l.prod * Y) := by rw [← hY, hfix]
      _ = (A * l.prod) * (W * Y) := by
        rw [← Matrix.mul_assoc, hproj.eq, hW, ← Matrix.mul_assoc, hcomm.symm.eq, Matrix.mul_assoc]

/-- Vanishing of all local forbidden probabilities implies support on the
ordered product of any list of commuting positive bonds. -/
theorem PosSemidef.supportProj_list_prod_mul_of_trace_eq_zero
    (hρ : ρ.PosSemidef) {l : List (Matrix ι ι ℂ)} (hp : ∀ A ∈ l, A.PosSemidef)
    (hc : l.Pairwise fun A B ↦ A * B = B * A)
    (hz : ∀ A, ∀ hA : A ∈ l, trace ((1 - (hp A hA).supportProj) * ρ) = 0) :
    (posSemidef_list_prod hp hc).supportProj * ρ = ρ := by
  obtain ⟨X, hX⟩ := exists_left_factor_of_zero_forbidden_trace hρ hp hc hz
  rw [hX, ← Matrix.mul_assoc, (posSemidef_list_prod hp hc).supportProj_mul_self]

end Matrix
