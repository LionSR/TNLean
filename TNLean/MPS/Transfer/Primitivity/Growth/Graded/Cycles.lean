/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Graded.Average
import TNLean.MPS.Transfer.Primitivity.Growth.FiniteGrowth
import Mathlib.Data.Finset.Image
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A period saving in the length of the transient

On a permutation of the heads the total observed dimension is
nondecreasing, hence is at most the average over any subsequent period.
Once constant, recurrence in the same degree identifies the final space
even though the individual spaces can keep rotating.

Project result.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth.Graded

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {m n : ℕ} {S : Submodule F (End F V)}

namespace Resolution

variable {ι : Type*} [LinearOrder ι] {A : ι → End F V} {w : List ι} {h : ℕ}
variable (r : Resolution (Submodule.span F (Set.range A)) m)

private theorem saturated_of_constant {I : Type*} {U : I → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module F (U i)]
    (r : Resolution S m) (P : ∀ i, V →ₗ[F] U i) (s : Finset I)
    (he : ∀ j ≥ n, ∑ i ∈ s, rowDim S (P i) j = ∑ i ∈ s, rowDim S (P i) n) :
    ∀ i ∈ s, r.Saturated (P i) n := by
  obtain ⟨j, hj, _, hy⟩ := r.later n n
  have hle (i : I) : (S ^ n).map (postcomp V (P i)) ≤ (S ^ j).map (postcomp V (P i)) :=
    Submodule.map_mono ((r.le_range n).trans_eq hy.symm)
  have hd (i : I) (_ : i ∈ s) : rowDim S (P i) n ≤ rowDim S (P i) j :=
    Submodule.finrank_mono (hle i)
  intro i hi
  have hh := (Finset.sum_eq_sum_iff_of_le hd).mp (he j hj).symm i hi
  rw [Saturated, ← hy]
  exact (Submodule.eq_of_le_of_finrank_le (hle i) hh.ge).ge

/-- On a union of cycles, only the average dimension per residue is needed. -/
theorem saturated_cycles
    (f : Head A h → Head A h) (X : Head A h → End F V)
    (hx : ∀ i, X i ∈ Submodule.span F (Set.range A))
    (ht : ∀ i, Follows (headMap A i.val) (X i) (headMap A (f i).val))
    (s : Finset (Head A h)) (hp : s.image f = s) (k : ℕ)
    (hk : finrank F V * (∑ i ∈ s, finrank F (range (headMap A i.val))) <
      m * (s.card + k + 1)) :
    ∀ i ∈ s, r.Saturated (headMap A i.val) k := by
  let S := Submodule.span F (Set.range A)
  let P (i : Head A h) := headMap A i.val
  let G (n : ℕ) := ∑ i ∈ s, rowDim S (P i) n
  obtain ⟨hm, hd⟩ := growth_on_cycles (c := fun i ↦ finrank F (range (P i)))
    (g := fun i ↦ rowDim S (P i)) s hp (fun i ↦ (ht i).rank_le)
    (fun i ↦ rowDim_zero S (headMap_ne_zero i.prop.2))
    (fun i ↦ (ht i).step (hx i)) (fun i ↦ (ht i).stay (hx i)) k
  rcases hd with he | he
  · exact saturated_of_constant r P s he
  have hsum : m * (s.card + k + 1) ≤ finrank F V * ∑ i ∈ s, finrank F (range (P i)) := by
    calc
      _ = ∑ _ ∈ Finset.range m, (s.card + k + 1) := by simp
      _ ≤ ∑ j ∈ Finset.range m, G (k + 1 + j) :=
        Finset.sum_le_sum fun j _ ↦ he.trans (hm (Nat.le_add_right _ j))
      _ ≤ _ := by
        dsimp only [G]
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ r.sum_rowDim_le i.val (k + 1)
  exact (hk.not_ge hsum).elim

/-- Closed sets of heads. The factor `2m` covers the initial dimension
and the one step lost when a transient head is removed. -/
theorem saturated
    (f : Head A h → Head A h) (X : Head A h → End F V)
    (hx : ∀ i, X i ∈ Submodule.span F (Set.range A))
    (ht : ∀ i, Follows (headMap A i.val) (X i) (headMap A (f i).val))
    (s : Finset (Head A h)) (hs : ∀ i ∈ s, f i ∈ s) (k : ℕ)
    (hk : max (2 * m) (finrank F V) * (∑ i ∈ s, finrank F (range (headMap A i.val))) <
      m * (s.card + k + 1)) :
    ∀ i ∈ s, r.Saturated (headMap A i.val) k := by
  let P (i : Head A h) := headMap A i.val
  let M := max (2 * m) (finrank F V)
  have hcost (i : Head A h) : 2 * m ≤ M * finrank F (range (P i)) := by
    have hpos : 0 < finrank F (range (P i)) :=
      Nat.pos_of_ne_zero fun hz ↦
        headMap_ne_zero i.prop.2 (range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
    exact (le_max_left _ _).trans (Nat.le_mul_of_pos_right M hpos)
  refine saturated_of_cycles (p := fun i n ↦ r.Saturated (P i) n) (b := 0)
    (c := fun i ↦ M * finrank F (range (P i))) (f := f) hcost
    (fun i _ ↦ r.back (ht i) (hx i)) ?_ s hs k ?_
  · intro t hp j hj
    rw [zero_add, ← Finset.mul_sum] at hj
    exact r.saturated_cycles f X hx ht t hp j
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right _ _)) hj)
  · rwa [zero_add, ← Finset.mul_sum]

end Resolution

end MPSTensor.WordGrowth.Graded
