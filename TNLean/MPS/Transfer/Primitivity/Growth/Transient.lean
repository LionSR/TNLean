/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Transition
import TNLean.MPS.Transfer.Primitivity.Growth.FiniteGrowth
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting only the ranks on cycles

Transient observations need one step once their successors are full.
If the total rank on all cycles is at most `r` and the sum on the
entire set is `R`, at most `(D-2)r + 2R - p` steps suffice for all `p`
observations. The point is that deleting a transient loses one
observation and saves at least two dimensions in this count.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {I : Type*} {U : I → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module F (U i)]
  {S : Submodule F (End F V)}

/-- An upper bound on the rank on cycles improves the cost of all
transitions, even when there are arbitrarily many transient states. -/
theorem full_of_cycle_rank [DecidableEq I]
    (P : ∀ i, V →ₗ[F] U i) (hP : ∀ i, P i ≠ 0)
    (f : I → I) (X : I → End F V) (hX : ∀ i, X i ∈ S)
    (ht : ∀ i, Follows (P i) (X i) (P (f i))) (hd : 2 ≤ finrank F V)
    {N : ℕ} (hN : 0 < N) (he : S ^ N = ⊤) (r : ℕ)
    (hr : ∀ t : Finset I, t.image f = t → ∑ i ∈ t, finrank F (range (P i)) ≤ r)
    (s : Finset I) (hs : ∀ i ∈ s, f i ∈ s) (k : ℕ)
    (hk : (finrank F V - 2) * r + 2 * (∑ i ∈ s, finrank F (range (P i))) ≤ s.card + k) :
    ∀ i ∈ s, (S ^ k).map (postcomp V (P i)) = range (postcomp V (P i)) := by
  have hpos (i : I) : 1 ≤ finrank F (range (P i)) :=
    Nat.pos_of_ne_zero (fun h ↦ hP i (range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)))
  have hc (i : I) : 2 * 1 ≤ 2 * finrank F (range (P i)) := Nat.mul_le_mul_left 2 (hpos i)
  intro i hi
  apply rowDim_eq_iff.mp
  refine saturated_of_cycles (f := f) (m := 1) (b := (finrank F V - 2) * r)
    (c := fun i ↦ 2 * finrank F (range (P i)))
    (p := fun i n ↦ rowDim S (P i) n = finrank F V * finrank F (range (P i)))
    hc (fun i ↦ (ht i).full (hX i)) ?_ s hs k ?_ i hi
  · intro t hp j hj
    rw [← Finset.mul_sum, one_mul, Nat.lt_succ_iff] at hj
    have hm := Nat.mul_le_mul_left (finrank F V - 2) (hr t hp)
    rw [Nat.sub_mul] at hm
    have hj' : finrank F V * (∑ i ∈ t, finrank F (range (P i))) ≤ t.card + j := by omega
    have hcl := Finset.image_subset_iff.mp hp.le
    intro i hi
    exact rowDim_eq_iff.mpr (full_of_transitions P hP f X hX ht hd hN he t hcl j hj' i hi)
  · simpa only [← Finset.mul_sum, one_mul, Nat.lt_succ_iff] using hk

end MPSTensor.WordGrowth
