/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryPencil

/-!
# The rank count for a pencil of lines

The projective kernel has a free central coordinate and a free pair of
coordinates at every line in the kernel of the central character. The
degree is therefore the field size raised to the number of remaining
lines. Distinctness leaves just three possible cases.

## References

* Brooksbank, Maglione and Wilson, arXiv:1508.03033 (pairs of alternating forms).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.RegularBoundary.Pencil

variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι]
    {w : ι → K × K} (l : IrrepLabel (Extension w))

open scoped Classical in
/-- Indices on which the central character vanishes in additive notation. -/
def inactive := univ.filter fun i => kills l (line w i)

theorem mem_inactive (i : ι) : i ∈ inactive l ↔ kills l (line w i) := by
  classical
  simp [inactive]

private def restrictRadical :
    {g : Extension w // radical l g} ≃ (inactive l → K) × (inactive l → K) × K × K where
  toFun g := (fun i => g.val.x i, fun i => g.val.y i, g.val.z)
  invFun v :=
    ⟨⟨fun i => if h : i ∈ inactive l then v.1 ⟨i, h⟩ else 0,
      fun i => if h : i ∈ inactive l then v.2.1 ⟨i, h⟩ else 0, v.2.2⟩,
      (radical_iff _ _ _).mpr fun i hi => by
        by_cases h : i ∈ inactive l
        · exact (mem_inactive _ _).mp h
        · simp [h] at hi⟩
  left_inv g := by
    have hz (i) (hi : i ∉ inactive l) : g.val.x i = 0 ∧ g.val.y i = 0 := by
      by_contra! h
      exact hi ((mem_inactive l i).mpr ((radical_iff w l g.val).mp g.property i (by tauto)))
    apply Subtype.ext
    apply Heisenberg.ext
    · funext i
      by_cases h : i ∈ inactive l
      · simp [h]
      · simp [h, (hz i h).1]
    · funext i
      by_cases h : i ∈ inactive l
      · simp [h]
      · simp [h, (hz i h).2]
    · rfl
  right_inv v := by
    ext <;> simp

/-- Each line on which the central character is nontrivial contributes one factor of the field
size. -/
theorem pencil_degree :
    l.dim = Fintype.card K ^ (Fintype.card ι - (inactive l).card) := by
  classical
  have hc : ∀ x y z : Extension w, x * y * x⁻¹ * y⁻¹ * z = z * (x * y * x⁻¹ * y⁻¹) := by
    intro x y z
    rw [comm, central]
  have h := degree_radical l hc
  rw [← Fintype.card_subtype, Fintype.card_congr (restrictRadical l),
    Heisenberg.card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_coe] at h
  let p := Fintype.card K
  let k := Fintype.card ι
  let s := (inactive l).card
  change p ^ s * (p ^ s * (p * p)) * l.dim ^ 2 = p * p * (p ^ k) ^ 2 at h
  have he : p ^ s * p ^ (k - s) = p ^ k := by
    rw [← pow_add, Nat.add_sub_of_le (inactive l).card_le_univ]
  have hp : 0 < p := Fintype.card_pos
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  apply mul_left_cancel₀ (show p ^ s * (p ^ s * (p * p)) ≠ 0 by positivity)
  rw [h, ← he]
  ring

theorem inactive_univ (h : kills l (plane w)) : inactive l = univ := by
  exact eq_univ_of_forall fun i => (mem_inactive l i).mpr fun c => h _

theorem inactive_card (hw : Distinct w) (h : ¬ kills l (plane w))
    (hne : (inactive l).Nonempty) : (inactive l).card = 1 := by
  obtain ⟨i, hi⟩ := hne
  refine card_eq_one.mpr ⟨i, eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩⟩
  by_contra hji
  exact h (kills_of_two hw hji ((mem_inactive l j).mp hj) ((mem_inactive l i).mp hi))

end TNLean.PEPS.RegularBoundary.Pencil
