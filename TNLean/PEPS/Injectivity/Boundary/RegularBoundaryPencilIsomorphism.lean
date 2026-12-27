/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryPencil

/-!
# An isomorphism preserves the configuration of lines

The commutator image of an element supported on one pair is a single
central line. The image of any noncentral element contains at least one
line. As the lines are the same size, an isomorphism must map each of
the former lines onto a line in the target.

## References

* Brooksbank, Maglione and Wilson, arXiv:1508.03033 (pairs of alternating forms).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.RegularBoundary.Pencil

variable {K ι : Type*} [Field K] [Fintype ι]
    {w w' : ι → K × K}

/-- The union of the chosen lines in the central plane. -/
def cone (w : ι → K × K) (z : K × K) : Prop := ∃ i c, z = (c : K) • w i

private theorem line_injective (hw : Distinct w) (i : ι) :
    Function.Injective (line w i) := by
  intro a b h
  have he : a • w i = b • w i := congrArg Heisenberg.z h
  have hs : (a - b) • w i = 0 := by rw [sub_smul, he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right (hw.1 i))

/-- A group isomorphism sends the chosen representative of each line to a target line. -/
theorem image_line [Finite K] (hw : Distinct w) (hw' : Distinct w')
    (f : Extension w ≃* Extension w') (i : ι) :
    ∃ z, cone w' z ∧ f (plane w (w i)) = plane w' z := by
  classical
  let a : Extension w := ⟨Pi.single i 1, 0, 0⟩
  have hn : ∃ j, (f a).x j ≠ 0 ∨ (f a).y j ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := line_in_image w a i (Or.inl (by simp [a])) 1
    have he : f (line w i 1) = 1 := by
      rw [← hx, map_mul, map_mul, map_mul, map_inv, map_inv, comm]
      simp [fun j => (h j).1, fun j => (h j).2, (plane_zero w' 0).mpr rfl]
    have hz : line w i 1 = 1 := f.injective (he.trans (map_one f).symm)
    exact hw.1 i (by simpa [line, plane_zero] using hz)
  obtain ⟨j, hj⟩ := hn
  choose h hh using line_in_image w' (f a) j hj
  let c : K → K := fun t => -(f.symm (h t)).y i
  have he (t : K) : f (line w i (c t)) = line w' j t := by
    rw [← hh, show line w i (c t) = _ from (comm_single w i (f.symm (h t))).symm]
    simp [a]
  have hi : Function.Injective c := by
    intro x y heq
    apply line_injective hw' j
    rw [← he, ← he, heq]
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective hi 1
  refine ⟨_, ⟨j, t, rfl⟩, ?_⟩
  simpa [ht, line] using he t

theorem plane_nsmul (w : ι → K × K) (x : K × K) (n : ℕ) :
    plane w (n • x) = plane w x ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, (plane_zero w _).mpr rfl]
  | succ n ih => rw [succ_nsmul, plane_add, ih, pow_succ]

end TNLean.PEPS.RegularBoundary.Pencil
