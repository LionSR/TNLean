/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Periodic.Labelled
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Positivity

/-!
# Keeping a short list of unnormalized outcomes

Apply Carathéodory to the uniform average of the contributions, then
restore the cardinality. There is no division by any outcome weight.
The new weights need only be nonnegative. Their square roots multiply
the kets, which need not be normalized separately.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

variable {Z E W : Type} [Fintype Z] [Nonempty Z]

/-- Replace a sum by a bounded positive combination from the same family. -/
theorem compress_sum [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (f : Z → E) :
    ∃ (I : Type) (_ : Fintype I) (z : I → Z) (c : I → ℂ),
      Fintype.card I ≤ Module.finrank ℝ E + 1 ∧
        ∑ i, (‖c i‖ ^ 2 : ℝ) • f (z i) = ∑ x, f x := by
  let n := (Fintype.card Z : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have h : n⁻¹ • (∑ x, f x) ∈ convexHull ℝ (Set.range f) := by
    rw [Finset.smul_sum]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hn.le) ?_
      (fun x _ ↦ subset_convexHull ℝ _ (Set.mem_range_self x))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  obtain ⟨I, iI, g, w, hg, hlin, hw, -, he⟩ := eq_pos_convex_span_of_mem_convexHull h
  choose z hz using fun i ↦ hg (Set.mem_range_self i)
  refine ⟨I, iI, z, (fun i ↦ (Real.sqrt (n * w i) : ℂ)), ?_, ?_⟩
  · exact hlin.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  · calc
      _ = n • ∑ i, w i • g i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hz i, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (mul_nonneg hn.le (hw i).le), mul_smul]
      _ = _ := by rw [he, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- An upper bound on the number of records for an arbitrary labelled test. -/
def records (W : Type) [Fintype W] (q : ℕ) : ℕ :=
  q ^ Fintype.card W * q ^ Fintype.card W * 2 + 1

theorem compress_densities [Fintype W] {q : ℕ} (f : Z → Density W q) :
    ∃ (I : Type) (_ : Fintype I) (z : I → Z) (c : I → ℂ),
      Fintype.card I ≤ records W q ∧
        ∑ i, (‖c i‖ ^ 2 : ℝ) • f (z i) = ∑ x, f x := by
  classical
  simpa only [records, Density, Module.finrank_matrix, Complex.finrank_real_complex,
    Fintype.card_fun, Fintype.card_fin] using compress_sum f

end TNLean.PEPS.Approximation.Projection
