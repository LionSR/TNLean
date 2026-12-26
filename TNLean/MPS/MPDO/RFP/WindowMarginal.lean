/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Operator.Simple.CommutingForm

/-!
# Marginals of cyclic windows

The reduced block state computes the expectation of a local observable
on every translate, including windows crossing the chosen cut. This
uses only translation invariance of the periodic contraction.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 1 and 3.
-/

@[expose] public section

open scoped Matrix Kronecker Fin.CommRing
open Matrix ManyBody

namespace MPOTensor

variable {N d D L : ℕ}

private theorem normalizedMPO_shift (M : MPOTensor d D) [NeZero N]
    (i : Fin N) (σ τ : Fin N → Fin d) :
    normalizedMPO M N (fun j ↦ σ (i + j)) (fun j ↦ τ (i + j)) =
      normalizedMPO M N σ τ := by
  simp only [normalizedMPO, Matrix.smul_apply, mpo_apply]
  suffices ∀ m : ℕ, mpoMatrixEntry M (fun j ↦ σ ((m : Fin N) + j))
      (fun j ↦ τ ((m : Fin N) + j)) = mpoMatrixEntry M σ τ by
    rw [← Fin.cast_val_eq_self i, this]
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih, ← mpoMatrixEntry_comp_finRotate M (fun j ↦ σ ((m : Fin N) + j))
      (fun j ↦ τ ((m : Fin N) + j))]
    simp only [Function.comp_def, finRotate_apply, Nat.cast_succ, add_assoc, add_comm (1 : Fin N)]

private theorem window_shift [NeZero N] (h : L ≤ N) (i : Fin N)
    (u : Fin L → Fin d) (w : Fin (N - L) → Fin d) :
    (fun j ↦ (windowComplementEquiv L N h i).symm (u, w) (i + j)) =
      Fin.append u w ∘ Fin.cast (show N = L + (N - L) by omega) := by
  let e := windowComplementEquiv (d := d) L N h i
  let σ := e.symm (u, w)
  have hu : MPSTensor.extractWindow L i σ = u := congrArg Prod.fst (e.apply_symm_apply (u, w))
  have hw : (fun r : Fin (N - L) ↦ σ ⟨(i.val + L + r.val) % N, Nat.mod_lt _ i.pos⟩) = w :=
    congrArg Prod.snd (e.apply_symm_apply (u, w))
  have hn := Nat.add_sub_cancel' h
  have he (j : Fin (L + (N - L))) : σ (i + Fin.cast hn j) = Fin.append u w j := by
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact congrFun hu j
    | right j =>
      rw [Fin.append_right]
      simpa only [Fin.add_def, Fin.val_cast, Fin.val_natAdd, Nat.add_assoc] using congrFun hw j
  funext j
  simpa only [Fin.cast_cast, Fin.cast_refl, id_eq, Function.comp_apply] using
    he (Fin.cast hn.symm j)

/-- In window and cyclic complement coordinates, tracing out the complement
always gives the same reduced state as for the first block. -/
theorem partialTraceRight_windowComplement (M : MPOTensor d D) (h : L ≤ N) (i : Fin N) :
    partialTraceRight (Matrix.reindex (windowComplementEquiv L N h i)
      (windowComplementEquiv L N h i) (normalizedMPO M N)) = M.reducedBlockState N L h := by
  have : NeZero N := i.neZero
  ext u v
  rw [partialTraceRight_apply, reducedBlockState_eq_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← normalizedMPO_shift M i,
    window_shift, window_shift]

/-- Every translate of a window observable has the expectation computed
from the first block marginal. -/
theorem trace_placeAlong_mul_normalizedMPO (M : MPOTensor d D) (h : L ≤ N) (i : Fin N)
    (A : ChainOperator d L) :
    trace (placeAlong (X := fun _ ↦ Fin d) (ringWindow h i) A * normalizedMPO M N) =
      trace (A * M.reducedBlockState N L h) := by
  let e := windowComplementEquiv (d := d) L N h i
  rw [trace_mul_comm, ← trace_submatrix_equiv e.symm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm _,
    trace_mul_comm A, ← partialTraceRight_windowComplement M h i, trace_partialTraceRight_mul,
    ← reindex_placeAlong_ringWindow_windowComplement L N h i A]
  rfl

end MPOTensor
