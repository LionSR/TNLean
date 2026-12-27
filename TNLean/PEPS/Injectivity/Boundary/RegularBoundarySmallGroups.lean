/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundarySeparable
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import QICLean.Representation.Character.IrrepLabelCount

/-!
# The triangle, square and quaternion curves

A group with three more elements than conjugacy classes has one degree two
and otherwise only linear characters. This determines all three curves from
the class count alone. We use the triangle group `DihedralGroup 3` for `S₃`
and `DihedralGroup 4` for the order-eight group `D₄`.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 6.9 (virtual boundary).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] {a b n : ℕ}

/-- Three more elements than classes force precisely one degree-two label and no higher degree. -/
theorem unique_degree_two (h : Fintype.card G = Nat.card (ConjClasses G) + 3) :
    ∃ k : IrrepLabel G, k.dim = 2 ∧ ∀ l : IrrepLabel G, l ≠ k → l.dim = 1 := by
  classical
  let : Fintype (ConjClasses G) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← IrrepLabel.card_eq_card_conjClasses] at h
  let f := fun l : IrrepLabel G => l.dim ^ 2 - 1
  have he : ∑ l : IrrepLabel G, f l = 3 := by
    have hh : ∑ l : IrrepLabel G, (f l + 1) = Fintype.card G := by
      rw [← IrrepLabel.sum_dim_sq G]
      exact sum_congr rfl fun l _ => Nat.sub_add_cancel (Nat.one_le_pow _ _ l.dim_pos)
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at hh
    omega
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ l, f l ≠ 0 by omega)
  have hl := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ k)
  have hk2 : k.dim = 2 := by
    have := k.dim_pos
    unfold f at hk hl
    rw [he] at hl
    have hh : 1 < k.dim ^ 2 := by omega
    have hb : k.dim ^ 2 ≤ 4 := by omega
    nlinarith
  refine ⟨k, hk2, fun l hne => ?_⟩
  have hs := sum_erase_add _ f (mem_univ k)
  rw [he, show f k = 3 by simp [f, hk2]] at hs
  have hb := single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hne, mem_univ l⟩)
  have hz : f l = 0 := by omega
  have := l.dim_pos
  unfold f at hz
  nlinarith [Nat.sub_eq_zero_iff_le.mp hz]

theorem negativity_of_three_extra [DecidableEq G]
    (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1))
    (h : Fintype.card G = Nat.card (ConjClasses G) + 3)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    negativity (noisy v (cut G e)) = contribution (Fintype.card G) 2 v := by
  obtain ⟨k, hk, hl⟩ := unique_degree_two h
  rw [negativity_noisy_cut e hv hv', sum_eq_single k, hk]
  · intro l _ hne
    simp [hl l hne, contribution]
  · simp

private theorem classes_of_commuting_pairs [DecidableEq G]
    (h : Fintype.card {p : G × G // p.1 * p.2 = p.2 * p.1} = 40)
    (hc : Fintype.card G = 8) : Fintype.card G = Nat.card (ConjClasses G) + 3 := by
  have ht := card_comm_eq_card_conjClasses_mul_card G
  change Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = _ at ht
  rw [Nat.card_eq_fintype_card, h, Nat.card_eq_fintype_card (α := G), hc] at ht
  omega

variable (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1)) {v : ℝ}

/-- The triangle symmetry group has a single threshold at one quarter. -/
theorem negativity_triangle (hv : 0 ≤ v) (hv' : v ≤ 1) :
    negativity (noisy v (cut (DihedralGroup 3) e)) = max 0 (4 * v - 1) / 9 := by
  rw [negativity_of_three_extra e _ hv hv', DihedralGroup.card, contribution]
  · norm_num
    ring_nf
  · rw [DihedralGroup.card, DihedralGroup.card_conjClasses_odd (by decide)]

/-- The square group has a single threshold at one fifth. -/
theorem negativity_square (hv : 0 ≤ v) (hv' : v ≤ 1) :
    negativity (noisy v (cut (DihedralGroup 4) e)) = max 0 (5 * v - 1) / 16 := by
  rw [negativity_of_three_extra e (classes_of_commuting_pairs (by decide)
    (by rw [DihedralGroup.card])) hv hv', DihedralGroup.card, contribution]
  norm_num
  ring_nf

/-- The quaternion group has the same curve as the square group. -/
theorem negativity_quaternion (hv : 0 ≤ v) (hv' : v ≤ 1) :
    negativity (noisy v (cut (QuaternionGroup 2) e)) = max 0 (5 * v - 1) / 16 := by
  rw [negativity_of_three_extra e (classes_of_commuting_pairs (by decide)
    (by rw [QuaternionGroup.card])) hv hv', QuaternionGroup.card, contribution]
  norm_num
  ring_nf

end TNLean.PEPS.RegularBoundary
