/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Index
public import TNLean.Algebra.ChargeCircle
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.Tactic.Ring

/-!
# One charge tests a family of rectangular sublattices

A subgroup of the charge plane covered by a finite union of rectangular
sublattices must be contained in one of them. Construct a single charge
whose membership in each rectangle is equivalent to containment of the
whole subgroup. A modulus divisible by the two side lengths of every
rectangle controls the construction. For an irrational source radius
the charge can also be required to be regular.

See the size theorem for common circle fields in TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum.Circle

private theorem adjust (e c : ℤ) (M : ℕ) (pos : M ≠ 0) :
    ∃ u : ℤ, M.Coprime (e + u * (1 - e * c)).natAbs := by
  let S := M.primeFactors.filter fun p ↦ ¬ p ∣ e.natAbs
  let u := ∏ p ∈ S, p
  refine ⟨u, Nat.coprime_of_dvd ?_⟩
  intro p hp pm bad
  rw [← Int.natCast_dvd] at bad
  by_cases pe : p ∣ e.natAbs
  · have cop : p.Coprime u := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      obtain ⟨mem, no⟩ := Finset.mem_filter.mp hq
      exact (Nat.coprime_primes hp (Nat.mem_primeFactors.mp mem).1).mpr
        (fun eq ↦ no (eq ▸ pe))
    have he := Int.natCast_dvd.mpr pe
    have pu : (p : ℤ) ∣ (u : ℤ) := by
      convert dvd_sub bad (dvd_mul_of_dvd_left he (1 - (u : ℤ) * c)) using 1
      ring
    exact (hp.coprime_iff_not_dvd.mp cop) (Int.natCast_dvd_natCast.mp pu)
  · have mem : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, pm, pos⟩, pe⟩
    have pu : p ∣ u := Finset.dvd_prod_of_mem id mem
    have pu' := Int.natCast_dvd_natCast.mpr pu
    have he := dvd_sub bad (dvd_mul_of_dvd_left pu' (1 - e * c))
    rw [add_sub_cancel_right] at he
    exact pe (Int.natCast_dvd.mp he)

private theorem divides_image {L : Type*} [AddCommGroup L] (f : L →+ ℤ) :
    ∃ x, ∀ y, f x ∣ f y := by
  obtain ⟨a, ha⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp
    (inferInstance : IsAddCyclic f.range)
  obtain ⟨x, hx⟩ := a.property
  refine ⟨x, fun y ↦ ?_⟩
  have hy : (⟨f y, y, rfl⟩ : f.range) ∈ AddSubgroup.zmultiples a := by simp [ha]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  refine ⟨k, ?_⟩
  have eq : k • a.val = f y := congrArg Subtype.val hk
  simpa [hx, zsmul_eq_mul, mul_comm] using eq.symm

/-- Two arbitrary integral readings on an abelian group. A single
element tests all divisibilities by factors of the chosen modulus. -/
theorem exists_simultaneous_witness {L : Type*} [AddCommGroup L]
    (f g : L →+ ℤ) {M : ℕ} (pos : M ≠ 0) :
    ∃ z, (∀ i : ℕ, i ∣ M → (i : ℤ) ∣ f z → ∀ y, (i : ℤ) ∣ f y) ∧
      (∀ j : ℕ, j ∣ M → (j : ℤ) ∣ g z → ∀ y, (j : ℤ) ∣ g y) := by
  obtain ⟨x, hx⟩ := divides_image f
  obtain ⟨y, hy⟩ := divides_image g
  obtain ⟨c, hc⟩ := hx y
  obtain ⟨e, he⟩ := hy x
  obtain ⟨u, hu⟩ := adjust e c M pos
  let z := x + u • (y - c • x)
  have fz : f z = f x := by
    simp only [z, map_add, map_zsmul, map_sub, zsmul_eq_mul, Int.cast_id, hc]
    ring
  have gz : g z = g y * (e + u * (1 - e * c)) := by
    simp only [z, map_add, map_zsmul, map_sub, zsmul_eq_mul, Int.cast_id, he]
    ring
  refine ⟨z, ?_, ?_⟩
  · intro i _ div a
    rw [fz] at div
    exact div.trans (hx a)
  · intro j jm div a
    rw [gz, Int.natCast_dvd, Int.natAbs_mul] at div
    have h := (hu.coprime_dvd_left jm).dvd_of_dvd_mul_right div
    exact (Int.natCast_dvd.mpr h).trans (hy a)

/-- A rectangular subgroup specified by side lengths dividing one
common modulus. -/
def RectangularAt (M : ℕ) (K : AddSubgroup (ℤ × ℤ)) : Prop :=
  ∃ i j : ℕ, i ∣ M ∧ j ∣ M ∧
    ∀ x : ℤ × ℤ, x ∈ K ↔ (i : ℤ) ∣ x.1 ∧ (j : ℤ) ∣ x.2

/-- A full-rank charge lattice admits a single witness for every
rectangle of bounded modulus. If the radius is irrational, the same
charge can avoid all exceptional Virasoro weights. -/
theorem exists_charge_witness (R : ℝ) (L : AddSubgroup (ℤ × ℤ)) [L.FiniteIndex]
    {M : ℕ} (pos : M ≠ 0) :
    ∃ z ∈ L, (Irrational R → Regular R z) ∧
      ∀ K : AddSubgroup (ℤ × ℤ), RectangularAt M K → z ∈ K → L ≤ K := by
  let f : L →+ ℤ := (AddMonoidHom.fst ℤ ℤ).comp L.subtype
  let g : L →+ ℤ := (AddMonoidHom.snd ℤ ℤ).comp L.subtype
  obtain ⟨x, hx, hy⟩ := exists_simultaneous_witness f g pos
  let k := (L.index : ℤ) * M
  have hk : 0 < k :=
    mul_pos (by exact_mod_cast (AddSubgroup.index_pos (H := L)))
      (by exact_mod_cast (Nat.pos_of_ne_zero pos))
  have pick : ∃ t : ℤ, Irrational R → Regular R (f x + k * t, g x) := by
    by_cases h : Irrational R
    · obtain ⟨u, v, rest⟩ := regular_except_two h (g x)
      suffices ∃ t : ℤ, f x + k * t ≠ u ∧ f x + k * t ≠ v by
        obtain ⟨t, hu, hv⟩ := this
        exact ⟨t, fun _ ↦ rest _ hu hv⟩
      by_contra! none
      have h₀ := none 0
      have h₁ := none 1
      have h₂ := none 2
      simp only [mul_zero, mul_one] at h₀ h₁
      omega
    exact ⟨0, fun h' ↦ (h h').elim⟩
  obtain ⟨t, reg⟩ := pick
  have step : (k * t, (0 : ℤ)) ∈ L := by
    convert L.nsmul_index_mem ((M : ℤ) * t, (0 : ℤ)) using 1
    ext <;> simp [k, mul_assoc]
  have mem : (f x + k * t, g x) ∈ L := by
    convert L.add_mem x.property step using 1
    ext <;> simp [f, g]
  refine ⟨_, mem, reg, ?_⟩
  rintro K ⟨i, j, hi, hj, tests⟩ hz y hL
  obtain ⟨h₁, h₂⟩ := (tests _).mp hz
  have hit : (i : ℤ) ∣ k * t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hi) _) _
  have fix : (i : ℤ) ∣ f x := (dvd_add_left hit).mp h₁
  exact (tests y).mpr ⟨hx i hi fix ⟨y, hL⟩, hy j hj h₂ ⟨y, hL⟩⟩

/-- If the regular sector is covered by rectangles, one of their indices
divides the lattice index. For a rational radius include the exceptional
rectangle in the cover, so only the unconditional cover is needed. -/
theorem index_dvd_of_rectangular_cover {R : ℝ} {L : AddSubgroup (ℤ × ℤ)} [L.FiniteIndex]
    {ι : Type*} (K : ι → AddSubgroup (ℤ × ℤ)) {M : ℕ} (pos : M ≠ 0)
    (rect : ∀ i, RectangularAt M (K i))
    (cover : ∀ x ∈ L, (Irrational R → Regular R x) → ∃ i, x ∈ K i) :
    ∃ i, L ≤ K i ∧ (K i).index ∣ L.index := by
  obtain ⟨x, hx, reg, witness⟩ := exists_charge_witness R L pos
  obtain ⟨i, hi⟩ := cover x hx reg
  have sub := witness (K i) (rect i) hi
  exact ⟨i, sub, AddSubgroup.index_dvd_of_le sub⟩

end ChargeSpectrum.Circle
