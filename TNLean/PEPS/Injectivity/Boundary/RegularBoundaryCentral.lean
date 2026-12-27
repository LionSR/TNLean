/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryCover
public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryRadical

/-!
# Central overlap and Plancherel weights

If a central subgroup contains every commutator, the projective kernel
contains that subgroup and the square of each degree is at most its
index. When every element of the subgroup is itself a commutator, that
index is also the number of linear labels.

## References

* Brooksbank, Maglione and Wilson, arXiv:1508.03033 (pairs of alternating forms).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] {Z : Finset G}
    (hz : ∀ z ∈ Z, ∀ x, z * x = x * z)
    (hc : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ Z)

include hz hc

/-- The squared degree is bounded by the index of the central subgroup. -/
theorem central_degree_bound (l : IrrepLabel G) :
    Z.card * l.dim ^ 2 ≤ Fintype.card G := by
  classical
  rw [← degree_radical l (fun x y => hz _ (hc x y))]
  refine Nat.mul_le_mul_right _ (card_le_card fun z h => mem_filter.mpr ⟨mem_univ _, ?_⟩)
  intro x
  rw [← hz z h x, mul_inv_cancel_right, mul_inv_cancel, map_one]

/-- When the central subgroup consists exactly of commutators, its index counts linear labels. -/
theorem central_linear_mass (hs : AbelianSet Z)
    (he : ∀ z ∈ Z, ∃ x y : G, x * y * x⁻¹ * y⁻¹ = z) :
    Z.card * (∑ l : IrrepLabel G, if l.dim = 1 then l.dim ^ 2 else 0) = Fintype.card G := by
  classical
  let H := Subgroup.ofDiv (Z : Set G) ⟨1, hs.1⟩ hs.2.1
  let : Fintype H := Z.fintypeCoeSort
  let : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun x y => Subtype.ext (hs.2.2 x x.property y y.property) }
  let f : Additive H → G := fun a => a.toMul.val
  have hf : ∀ a, f a = 1 ↔ a = 0 := fun _ => ⟨fun h =>
    congrArg Additive.ofMul (show _ = (1 : H) from Subtype.ext h), fun h => h ▸ rfl⟩
  have hk (l : IrrepLabel G) : kills l f ↔ l.dim = 1 := by
    constructor
    · intro h
      have hr (g : G) : radical l g := fun x => h (Additive.ofMul ⟨_, hc x g⟩)
      have hd := degree_radical l (fun x y => hz _ (hc x y))
      rw [show (univ.filter (radical l)) = univ by simp [hr], card_univ] at hd
      have hh := Nat.eq_of_mul_eq_mul_left Fintype.card_pos (hd.trans (mul_one _).symm)
      nlinarith
    · intro h z
      obtain ⟨x, y, hxy⟩ := he (f z) z.toMul.property
      have hm (A B : Matrix (Fin l.dim) (Fin l.dim) ℂ) : A * B = B * A := by
        revert A B
        rw [h]
        intro A B
        ext i j
        fin_cases i
        fin_cases j
        simp [Matrix.mul_apply, mul_comm]
      rw [← hxy, map_mul, map_mul, map_mul, hm (act l x), ← map_mul, ← map_mul,
        ← map_mul, mul_inv_cancel_right, mul_inv_cancel, map_one]
  have h := central_mass f (fun _ _ => rfl) hf (fun a => hz (f a) a.toMul.property)
  simp_rw [hk] at h
  rw [Fintype.card_additive, show Fintype.card H = Z.card from Fintype.card_coe _] at h
  exact h

end TNLean.PEPS.RegularBoundary
