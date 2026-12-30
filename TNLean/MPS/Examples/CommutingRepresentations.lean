/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Words.Diagonal
import TNLean.MPS.ParentHamiltonian.Stationary.UpperTriangularDecomp
import QICLean.Kraus.Wielandt.SpanGrowth.AlgebraSpan
import QICLean.Kraus.IrreducibleAction
import QICLean.Algebra.MatrixAlgebra.ScalarCommutant

/-!
# Commuting periodic tensors are equivalent to diagonal tensors

An arbitrary commuting complex matrix family has a diagonal replacement of the
same dimension preserving traces of all words, even if the original matrices have
Jordan blocks. This concerns the periodic representations in arXiv:quant-ph/0608197,
lines 712–729 and 2157–2170.
-/

@[expose] public section

open MPTensor Matrix
open scoped Matrix

namespace MPSTensor

variable {d D : ℕ}

/-- Every tensor with pairwise commuting letters has a single diagonal representation
of the same dimension at all lengths. The matrices need not be normal. -/
theorem exists_diagonal_sameMPV_of_commute (A : MPSTensor d D)
    (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ a : Fin d → Fin D → ℂ, SameMPV A (fun i ↦ diagonal (a i)) := by
  classical
  obtain ⟨r, n, hn, hsum, V, B, hIso, hCompl, hOrth, hDiag, hUT, hIrr⟩ :=
    exists_upperTriangular_irreducible_decomp A
  have block (j : Fin r) (w : List (Fin d)) :=
    (upperTriangular_evalWord A V B hIso hCompl hOrth hDiag hUT w).2 j
  have scalar (j : Fin r) (i : Fin d) : ∃ c : ℂ, B j i = c • 1 := by
    have : NeZero (n j) := ⟨(hn j).ne'⟩
    have hcomm (k : Fin d) : B j i * B j k = B j k * B j i := by
      have h := (block j [i, k]).symm.trans ((congrArg (fun X ↦ (V j)ᴴ * X * V j)
        (show Kraus.evalWord A [i, k] = Kraus.evalWord A [k, i] by
          simpa using (hc i k).eq)).trans (block j [k, i]))
      simpa using h
    obtain ⟨l, hl⟩ := Kraus.exists_cumulativeSpan_eq_top_of_algSpan_eq_top (B j)
      (Matrix.burnside_matrix _ (Kraus.isIrreducibleAction_of_isIrreducibleFamily _ (hIrr j)))
    unfold Kraus.cumulativeSpan at hl
    obtain ⟨c, he⟩ := Matrix.isScalar_of_commute_span_eq_top (B j i) hl
      (fun _ ⟨w, _, hw⟩ ↦ hw.symm ▸ Kraus.commutes_evalWord_of_commutes_letters _ _ hcomm w)
    exact ⟨c, by rw [he, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  choose x hx using scalar
  let e : (Σ j, Fin (n j)) ≃ Fin D := finSigmaFinEquiv.trans (finCongr hsum)
  let a := fun (i : Fin d) (k : Fin D) ↦ x (e.symm k).1 i
  refine ⟨a, fun N σ ↦ ?_⟩
  have hw (j : Fin r) (w : List (Fin d)) :
      Kraus.evalWord (B j) w = (w.map (x j)).prod • 1 := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [Kraus.evalWord_cons, hx, ih, smul_mul_assoc, one_mul, smul_smul]
      simp
  rw [mpv_diagonal, ← Equiv.sum_comp e, Fintype.sum_sigma, mpv_eq, coeff_eq]
  conv_lhs =>
    arg 1
    rw [← Matrix.one_mul (Kraus.evalWord A _), ← hCompl, Finset.sum_mul]
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, block, hw,
    Matrix.trace_smul, Matrix.trace_one, List.map_ofFn, List.prod_ofFn]
  simp [a, mul_comm]

end MPSTensor
