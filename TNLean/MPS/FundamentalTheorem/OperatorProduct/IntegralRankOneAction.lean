/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.FundamentalTheorem.WordModule.WordModule
public import TNLean.MPS.FundamentalTheorem.OperatorProduct.MultiBlockFusion
import TNLean.MPS.FundamentalTheorem.WordModule.SimpleSeparation
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Length-independent actions are integral

If the periodic operators of a matrix product operator tensor `T` act on the periodic states of an
admissible tensor `A` by one scalar `c` that does not depend on the length, then `c` is a
nonnegative integer (`Notes/OpenProblemsTN/checks/asym_fibonacci_categorical_data.md`, §6.4): it is
the number of blocks of the action tensor `T · A` that are gauge related to `A`, by
`MPSTensor.exists_nat_eq_of_forall_trace_evalWord_eq_sum_mul`.

## Main results

* `MPSTensor.exists_nat_eq_of_forall_trace_evalWord_eq_mul`: in terms of word traces.
* `MPOTensor.exists_nat_eq_of_mpo_mulVec_mpv_eq_smul`: in terms of periodic operators.
-/

@[expose] public section

open MPTensor

open scoped Matrix

/-- If every nonempty word trace of `B` is `c` times that of an admissible tensor `A`, then `c` is
a nonnegative integer. -/
theorem MPSTensor.exists_nat_eq_of_forall_trace_evalWord_eq_mul {α : Type*} [Finite α]
    {DB DA : ℕ} (B : MPTensor α (Fin DB)) {A : MPTensor α (Fin DA)} (hA : IsAdmissible A) (c : ℂ)
    (h : ∀ w : List α, w ≠ [] →
      (Kraus.evalWord B w).trace = c * (Kraus.evalWord A w).trace) :
    ∃ m : ℕ, c = m :=
  exists_nat_eq_of_forall_trace_evalWord_eq_sum_mul B (E := fun _ : Unit => A) (fun _ => hA)
    (fun y y' hyy' => absurd (Subsingleton.elim y y') hyy') (fun _ => c)
    (fun w hw => by simpa using h w hw) ()

/-- **Length-independent actions on an admissible tensor are integral.** If at every positive
length the periodic operator of `T` acts on the periodic state of an admissible tensor `A` as
multiplication by one scalar `c`, then `c` is a nonnegative integer. -/
theorem MPOTensor.exists_nat_eq_of_mpo_mulVec_mpv_eq_smul {α : Type*} [Fintype α] {D DA : ℕ}
    (T : MPTensor (α × α) (Fin D)) {A : MPTensor α (Fin DA)} (hA : IsAdmissible A) (c : ℂ)
    (h : ∀ N : ℕ, 0 < N →
      mpo T N *ᵥ (fun τ : Fin N → α => mpv A τ) = c • fun σ : Fin N → α => mpv A σ) :
    ∃ m : ℕ, c = m :=
  MPSTensor.exists_nat_eq_of_forall_trace_evalWord_eq_mul (actTensor T A) hA c <| by
    simpa using (MPSTensor.forall_sum_mpv_eq_iff (B := fun _ : Unit => actTensor T A)
      (E := fun _ : Unit => A) (c := fun _ => c)).1 fun N hN => by
        simpa only [mpo_mulVec_mpv, Finset.univ_unique, Finset.sum_singleton] using h N hN
