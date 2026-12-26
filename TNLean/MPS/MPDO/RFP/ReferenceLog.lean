/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ReferenceSupport
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Logarithms on the support of a commuting bond product

The scalar convention `Real.log 0 = 0` agrees with replacing a zero
eigenvalue by one before taking the logarithm. The exponential equals the
bond on its support. This remains true for a product of commuting bonds.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 6.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- Exponentiating the logarithm of a possibly singular positive bond gives
the same operator on its range. -/
theorem PosSemidef.exp_log_mul_self {A : Matrix α α ℂ} (ha : A.PosSemidef) :
    exp (CFC.log A) * A = A * A := by
  have hf := A.finite_real_spectrum
  have hsa := isHermitian_iff_isSelfAdjoint.mp ha.isHermitian
  rw [← CFC.real_exp_eq_normedSpace_exp IsSelfAdjoint.log, CFC.log,
    ← cfc_comp' Real.exp Real.log A (by fun_prop) (hf.continuousOn _) hsa]
  have hid := cfc_id' ℝ A hsa
  calc
    _ = cfc (fun x : ℝ ↦ Real.exp (Real.log x)) A * cfc (fun x : ℝ ↦ x) A := by rw [hid]
    _ = cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ x) A := by
      rw [← cfc_mul _ _ A (hf.continuousOn _) (hf.continuousOn _),
        ← cfc_mul _ _ A (hf.continuousOn _) (hf.continuousOn _)]
      refine cfc_congr fun x hx ↦ ?_
      rcases (spectrum_nonneg_of_nonneg ha.nonneg hx).eq_or_lt with hz | hp
      · simp [← hz]
      · simp [Real.exp_log hp]
    _ = _ := by rw [hid]

private theorem exp_sum_log_mul_prod {l : List (Matrix α α ℂ)}
    (hp : ∀ A ∈ l, A.PosSemidef) (hc : l.Pairwise fun A B ↦ A * B = B * A) :
    exp (l.map CFC.log).sum * l.prod = l.prod * l.prod := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [List.pairwise_cons] at hc
    have htail := ih (fun B hB ↦ hp B (List.mem_cons_of_mem _ hB)) hc.2
    have hcomm := Commute.list_prod_right l A fun B hB ↦ hc.1 B hB
    have hsum : Commute A (l.map CFC.log).sum := by
      refine Commute.list_sum_right _ _ fun Z hZ ↦ ?_
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hZ
      have h : Commute A B := hc.1 B hB
      exact (h.symm.cfc_real Real.log).symm
    rw [List.map_cons, List.sum_cons, List.prod_cons,
      Matrix.exp_add_of_commute (CFC.log A) _ (hsum.cfc_real Real.log)]
    calc
      _ = (exp (CFC.log A) * A) * (exp (l.map CFC.log).sum * l.prod) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (exp (l.map CFC.log).sum),
          hsum.exp_right.symm.eq, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = A * l.prod * (A * l.prod) := by
        rw [(hp A List.mem_cons_self).exp_log_mul_self, htail]
        simpa only [sq] using (hcomm.mul_pow 2).symm

/-- The exponential of the sum of bond logarithms agrees with the product
on any invariant subspace where the product has positive definite matrix
`G`. No global invertibility assumption is needed. -/
theorem exp_sum_log_mul_of_prod_mul {l : List (Matrix α α ℂ)}
    (hp : ∀ A ∈ l, A.PosSemidef) (hc : l.Pairwise fun A B ↦ A * B = B * A)
    {V : Matrix α ι ℂ} {G : Matrix ι ι ℂ} (hg : G.PosDef) (hv : l.prod * V = V * G) :
    exp (l.map CFC.log).sum * V = V * G := by
  classical
  have he := congrArg (fun Z ↦ Z * V) (exp_sum_log_mul_prod hp hc)
  rw [Matrix.mul_assoc, Matrix.mul_assoc l.prod, hv,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc l.prod, hv] at he
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit
  have h := congrArg (fun Z ↦ Z * G⁻¹) he
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] using h

end Matrix
