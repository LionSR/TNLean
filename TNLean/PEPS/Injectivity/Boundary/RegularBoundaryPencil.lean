/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryPrime
public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryRadical

/-!
# Central quotients attached to a pencil of lines

Take Heisenberg coordinates over a product ring. A linear map adds the
central coordinates along chosen directions in a plane. The group law
uses an upper triangular cocycle, so even the definition avoids halves.
A coordinate pair is free in the projective kernel exactly when the
corresponding central line acts trivially.

## References

* Brooksbank, Maglione and Wilson, arXiv:1508.03033 (pairs of alternating forms).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.RegularBoundary.Pencil

variable {K ι : Type*} [Field K] [Fintype ι] (w : ι → K × K)

/-- Sum the central coordinates along the chosen lines. -/
def push : (ι → K) →+ K × K where
  toFun x := ∑ i, x i • w i
  map_zero' := by simp
  map_add' x y := by simp [add_smul, sum_add_distrib]

/-- Class-two group with one coordinate pair per line. -/
abbrev Extension := Heisenberg (push w)

/-- The central plane. -/
def plane (z : K × K) : Extension w := ⟨0, 0, z⟩

/-- The central axis corresponding to one coordinate pair. -/
def line (i : ι) (c : K) := plane w (c • w i)

theorem plane_add (x y : K × K) : plane w (x + y) = plane w x * plane w y := by
  simp [plane, Heisenberg.mul_def]

theorem plane_zero (z : K × K) : plane w z = 1 ↔ z = 0 := by
  simp [plane, Heisenberg.one_def]

theorem central (z : K × K) (g : Extension w) : plane w z * g = g * plane w z := by
  simp [plane, Heisenberg.mul_def, add_comm]

theorem comm (g h : Extension w) :
    g * h * g⁻¹ * h⁻¹ = plane w (∑ i, (g.x i * h.y i - h.x i * g.y i) • w i) := by
  rw [Heisenberg.commutator]
  rfl

/-- Each nonzero coordinate pair realizes its entire line as commutators. -/
theorem line_in_image (g : Extension w) (i : ι) (hi : g.x i ≠ 0 ∨ g.y i ≠ 0) (c : K) :
    ∃ h : Extension w, h * g * h⁻¹ * g⁻¹ = line w i c := by
  classical
  rcases hi with hx | hy
  · refine ⟨⟨0, Pi.single i (-c / g.x i), 0⟩, ?_⟩
    rw [comm, sum_eq_single i]
    · simp [line, mul_div_cancel₀ _ hx]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  · refine ⟨⟨Pi.single i (c / g.y i), 0, 0⟩, ?_⟩
    rw [comm, sum_eq_single i]
    · simp [line, hy]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp

theorem comm_single [DecidableEq ι] (i : ι) (g : Extension w) :
    let a : Extension w := ⟨Pi.single i 1, 0, 0⟩
    g * a * g⁻¹ * a⁻¹ = line w i (-g.y i) := by
  dsimp only
  rw [comm, sum_eq_single i]
  · simp [line]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Distinct directions, tested by the determinant. -/
def Distinct : Prop :=
  (∀ i, w i ≠ 0) ∧ ∀ i j, i ≠ j → (w i).1 * (w j).2 ≠ (w j).1 * (w i).2

omit [Fintype ι] in
theorem Distinct.span {w : ι → K × K} (hw : Distinct w) {i j : ι} (h : i ≠ j)
    (z : K × K) : ∃ a b : K, a • w i + b • w j = z := by
  let d := (w i).1 * (w j).2 - (w j).1 * (w i).2
  have hd : d ≠ 0 := sub_ne_zero.mpr (hw.2 i j h)
  refine ⟨(z.1 * (w j).2 - (w j).1 * z.2) / d, ((w i).1 * z.2 - z.1 * (w i).2) / d, ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> unfold d <;> ring

theorem Distinct.surjective [Nontrivial ι] {w : ι → K × K} (hw : Distinct w) :
    Function.Surjective (push w) := by
  classical
  obtain ⟨i, j, h⟩ := exists_pair_ne ι
  have hs (r : ι) (c : K) : push w (Pi.single r c) = c • w r := by
    change (∑ s, (Pi.single r c : ι → K) s • w s) = _
    rw [sum_eq_single r]
    · simp
    · exact fun s _ hs => by simp [Pi.single_eq_of_ne hs]
    · simp
  intro z
  obtain ⟨a, b, he⟩ := hw.span h z
  exact ⟨Pi.single i a + Pi.single j b, by rw [map_add, hs, hs, he]⟩

variable [Fintype K] [DecidableEq ι] (l : IrrepLabel (Extension w))

/-- A vector belongs to the projective kernel exactly when all its occupied lines act
trivially. -/
theorem radical_iff (g : Extension w) :
    radical l g ↔ ∀ i, g.x i ≠ 0 ∨ g.y i ≠ 0 → kills l (line w i) := by
  constructor
  · intro hr i hi c
    obtain ⟨h, he⟩ := line_in_image w g i hi c
    rw [← he]
    exact hr h
  intro hs h
  rw [comm]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, (plane_zero w 0).mpr rfl, map_one]
  | @insert i s hi ih =>
    rw [sum_insert hi, plane_add, map_mul, ih, mul_one]
    by_cases h : g.x i ≠ 0 ∨ g.y i ≠ 0
    · exact hs i h _
    push Not at h
    simp [h.1, h.2, (plane_zero w 0).mpr rfl]

theorem kills_of_two {w : ι → K × K} (hw : Distinct w) {l : IrrepLabel (Extension w)}
    {i j : ι} (h : i ≠ j) (hi : kills l (line w i)) (hj : kills l (line w j)) :
    kills l (plane w) := by
  intro z
  obtain ⟨a, b, rfl⟩ := hw.span h z
  rw [plane_add, map_mul, show act l (plane w (a • w i)) = 1 from hi a,
    show act l (plane w (b • w j)) = 1 from hj b, mul_one]

end TNLean.PEPS.RegularBoundary.Pencil
