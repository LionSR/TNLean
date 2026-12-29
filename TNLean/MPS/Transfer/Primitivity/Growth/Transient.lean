/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Transition
import Mathlib.Data.Finset.Erase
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
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    by_cases hp : s.image f = s
    · refine full_of_transitions P hP f X hX ht hd hN he s hs k ?_
      have hm := Nat.mul_le_mul_left (finrank F V - 2) (hr s hp)
      rw [Nat.sub_mul] at hm
      omega
    obtain ⟨a, ha, hmiss⟩ : ∃ a ∈ s, a ∉ s.image f := by
      by_contra! hz
      exact hp (Finset.Subset.antisymm (Finset.image_subset_iff.mpr hs) hz)
    have hm (i : I) (hi : i ∈ s) : f i ∈ s.erase a :=
      Finset.mem_erase.mpr ⟨fun e ↦ hmiss (e ▸ Finset.mem_image_of_mem f hi), hs i hi⟩
    have hle : (s.erase a).card ≤ ∑ i ∈ s.erase a, finrank F (range (P i)) := by
      simpa using (Finset.sum_le_sum (s := s.erase a) (f := fun _ ↦ 1)
        (g := fun i ↦ finrank F (range (P i))) (fun i _ ↦ hpos i))
    have hh := Finset.card_erase_add_one ha
    rw [← Finset.sum_erase_add _ _ ha] at hk
    have := hpos a
    have hk' : 0 < k := by omega
    have hi := ih (s.erase a) (Finset.erase_ssubset ha)
      (fun i h ↦ hm i (Finset.mem_of_mem_erase h)) (k - 1) (by omega)
    intro i hi'
    rw [← Nat.sub_add_cancel hk']
    exact rowDim_eq_iff.mp ((ht i).full (hX i) _ (rowDim_eq_iff.mpr (hi _ (hm i hi'))))

end MPSTensor.WordGrowth
