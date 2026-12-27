/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundarySpread

/-!
# Heisenberg groups and their central quotients

Use the usual upper unitriangular product with the central coordinate pushed
through a surjective additive map `φ : K →+ A`. The lines in the affine
plane through the origin give an abelian cover. Taking a nonzero linear
functional to the prime field gives the extraspecial examples, with no
choice of symplectic basis required in the statements.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 6.9 (virtual boundary).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

open Finset

namespace TNLean.PEPS.RegularBoundary

section Ring

variable {K A : Type*} [CommRing K] [AddCommGroup A]

/-- The order-`|A| |K|²` central extension with cocycle `φ(x y')`. -/
@[ext]
structure Heisenberg (φ : K →+ A) where
  x : K
  y : K
  z : A
  deriving DecidableEq

namespace Heisenberg

variable {φ : K →+ A}

instance : One (Heisenberg φ) where
  one := ⟨0, 0, 0⟩

instance : Mul (Heisenberg φ) where
  mul g h := ⟨g.x + h.x, g.y + h.y, g.z + h.z + φ (g.x * h.y)⟩

instance : Inv (Heisenberg φ) where
  inv g := ⟨-g.x, -g.y, -g.z + φ (g.x * g.y)⟩

theorem mul_def (g h : Heisenberg φ) :
    g * h = ⟨g.x + h.x, g.y + h.y, g.z + h.z + φ (g.x * h.y)⟩ := rfl

theorem inv_def (g : Heisenberg φ) : g⁻¹ = ⟨-g.x, -g.y, -g.z + φ (g.x * g.y)⟩ := rfl

theorem one_def : (1 : Heisenberg φ) = ⟨0, 0, 0⟩ := rfl

instance : Group (Heisenberg φ) where
  one_mul g := by simp [mul_def, one_def]
  mul_one g := by simp [mul_def, one_def]
  mul_assoc g h k := by simp [mul_def, add_mul, mul_add, add_assoc, add_comm, add_left_comm]
  inv_mul_cancel g := by simp [mul_def, one_def, inv_def, add_comm]

/-- The central coordinate of the commutator is the image of the determinant. -/
theorem commutator (g h : Heisenberg φ) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, 0, φ (g.x * h.y - h.x * g.y)⟩ := by
  ext <;> simp [mul_def, inv_def, add_mul]
  abel

variable [Fintype K] [Fintype A]

instance (φ : K →+ A) : Fintype (Heisenberg φ) :=
  Fintype.ofEquiv (K × K × A) ⟨fun g => ⟨g.1, g.2.1, g.2.2⟩, fun g => (g.x, g.y, g.z),
    fun _ => rfl, fun _ => rfl⟩

theorem card (φ : K →+ A) :
    Fintype.card (Heisenberg φ) = Fintype.card A * Fintype.card K ^ 2 := by
  rw [Fintype.card_congr (show Heisenberg φ ≃ K × K × A from
    ⟨fun g => (g.x, g.y, g.z), fun g => ⟨g.1, g.2.1, g.2.2⟩, fun _ => rfl, fun _ => rfl⟩)]
  simp [Fintype.card_prod]
  ring

end Heisenberg

end Ring

namespace Heisenberg

variable {K A : Type*} [Field K] [AddCommGroup A] {φ : K →+ A}
    [Fintype K] [Fintype A] [DecidableEq K]

private def axis (φ : K →+ A) : Finset (Heisenberg φ) :=
  univ.filter fun g => g.x = 0 ∧ g.y = 0

private def pencil (φ : K →+ A) (i : Option K) : Finset (Heisenberg φ) :=
  match i with
  | none => univ.filter fun g => g.x = 0
  | some m => univ.filter fun g => g.y = m * g.x

private theorem card_axis (φ : K →+ A) : (axis φ).card = Fintype.card A := by
  rw [← card_univ]
  refine Finset.card_bij' (fun g _ => g.z) (fun z _ => ⟨0, 0, z⟩)
    (fun _ _ => mem_univ _) (fun z _ => by simp [axis]) ?_ (fun _ _ => rfl)
  intro g hg
  simp only [axis, mem_filter, mem_univ, true_and] at hg
  ext <;> simp [hg.1, hg.2]

omit [Fintype K] [Fintype A] [DecidableEq K] in
private theorem commute_iff (g h : Heisenberg φ) (he : g.x * h.y = h.x * g.y) :
    g * h = h * g := by
  simp [mul_def, he, add_comm]

private theorem pencil_abelian (i : Option K) : AbelianSet (pencil φ i) := by
  cases i with
  | none =>
    simp only [AbelianSet, pencil, mem_filter, mem_univ, true_and]
    refine ⟨rfl, fun x hx y hy => ?_, fun x hx y hy => commute_iff x y (by simp [hx, hy])⟩
    change x.x + -y.x = 0
    simp [hx, hy]
  | some m =>
    simp only [AbelianSet, pencil, mem_filter, mem_univ, true_and]
    refine ⟨(mul_zero m).symm, fun x hx y hy => ?_, fun x hx y hy => commute_iff x y ?_⟩
    · change x.y + -y.y = m * (x.x + -y.x)
      simp [hx, hy, mul_add]
    · rw [hx, hy]
      ring

variable [DecidableEq A]

private theorem pencil_count (g : Heisenberg φ) :
    (∑ i, if g ∈ pencil φ i then 1 else 0 : ℕ) =
      1 + if g ∈ axis φ then Fintype.card K else 0 := by
  rw [Fintype.sum_option]
  simp only [pencil, axis, mem_filter, mem_univ, true_and]
  by_cases hx : g.x = 0
  · by_cases hy : g.y = 0 <;> simp [hx, hy]
  · have h (m : K) : g.y = m * g.x ↔ g.y / g.x = m := (div_eq_iff hx).symm
    simp [hx, h]

variable [Nontrivial A]

/-- Projective lines lift to abelian subgroups with common central overlap. -/
private def cover (hφ : Function.Surjective φ) :
    CentralCover (Heisenberg φ) (Option K) (Fintype.card K) where
  Z := axis φ
  S := pencil φ
  large := Fintype.one_lt_card
  nontrivial := by rw [card_axis]; exact Fintype.one_lt_card
  order := by rw [card_axis, card]
  central := by
    intro g hg h
    simp only [axis, mem_filter, mem_univ, true_and] at hg
    exact commute_iff g h (by simp [hg.1, hg.2])
  commutators := by
    intro g
    simp only [axis, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨z, hz⟩ := hφ g.z
      refine ⟨⟨1, 0, 0⟩, ⟨0, z, 0⟩, ?_⟩
      rw [commutator]
      ext <;> simp [hx, hy, hz]
    · rintro ⟨x, y, rfl⟩
      simp [commutator]
  subgroup := by
    simp only [AbelianSet, axis, mem_filter, mem_univ, true_and]
    refine ⟨⟨rfl, rfl⟩, fun x hx y hy => ?_, fun x hx y _ => commute_iff x y ?_⟩
    · change x.x + -y.x = 0 ∧ x.y + -y.y = 0
      simp [hx.1, hx.2, hy.1, hy.2]
    · simp [hx.1, hx.2]
  abelian := pencil_abelian
  overlap := pencil_count

/-- At every length of at least two the full-separability interval reaches the grouped PPT
bound. -/
theorem fullySeparable_iff (hφ : Function.Surjective φ) (n : ℕ) {v : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ 1) :
    FullySeparable (noisy v (regularBoundaryDensity (G := Heisenberg φ) (n + 1))) ↔
      v ≤ 1 / (1 + Fintype.card K * (Fintype.card A : ℝ)) := by
  rw [(cover hφ).fullySeparable_iff n hv hv', show (cover hφ).Z.card = _ from card_axis φ]

/-- The central quotient has one nonlinear contribution per nontrivial central character. -/
theorem negativity_eq (hφ : Function.Surjective φ) {a b n : ℕ}
    (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1)) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    negativity (noisy v (cut (Heisenberg φ) e)) =
      ((Fintype.card A - 1 : ℕ) : ℝ) *
        contribution (Fintype.card A * Fintype.card K ^ 2) (Fintype.card K) v := by
  rw [(cover hφ).negativity_cut_eq e hv hv', show (cover hφ).Z.card = _ from card_axis φ, card]

end Heisenberg

end TNLean.PEPS.RegularBoundary
