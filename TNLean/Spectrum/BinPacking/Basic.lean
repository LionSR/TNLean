/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.PNat.Basic

/-!
# The Dirichlet semiring of sector profiles and the bin-packing preorder

A state with finitely many ergodic sectors is abstracted by the finite multiset of the bond
dimensions of its sectors, a `Multiset ℕ+`.  Direct sums of states add the multisets and tensor
products multiply them sectorwise, so that the multisets form a commutative semiring, the
semiring of Dirichlet polynomials with natural coefficients.  A profile `b` *packs into* a
profile `a` when the sectors of `b` can be distributed among the sectors of `a`, used as bins,
so that the dimensions placed in a bin add up to at most the dimension of the bin.

## Main definitions

* `BinPacking.instCommSemiring` : the commutative semiring structure on `Multiset ℕ+`, a scoped
  instance, whose sum is the sum of multisets and whose product is the multiset of all pairwise
  products.
* `BinPacking.weight` : the total dimension of a profile, a semiring homomorphism to `ℕ`.
* `BinPacking.Packs` : the bin-packing relation, `Packs a b` when `b` packs into `a`.

## Main results

* `BinPacking.Packs.refl`, `BinPacking.Packs.trans` : packing is a preorder.
* `BinPacking.Packs.add`, `BinPacking.Packs.mul` : packing is compatible with sums and products.
* `BinPacking.packs_singleton_iff` : a profile packs into one bin exactly when its weight is at
  most the size of the bin.
* `BinPacking.packs_add_left_iff` : a profile packs into a sum exactly when it splits into two
  parts that pack into the two summands.
* `BinPacking.Packs.weight_le` : packing does not increase the weight.
-/

@[expose] public section

namespace BinPacking

/-! ### The semiring structure -/

/-- The product of two profiles: the multiset of all products of a sector of the first with a
sector of the second, with multiplicity. -/
def mul (a b : Multiset ℕ+) : Multiset ℕ+ :=
  a.bind fun x ↦ b.map fun y ↦ x * y

/-- The product of profiles is commutative. -/
theorem mul_comm' (a b : Multiset ℕ+) : mul a b = mul b a := by
  unfold mul
  rw [Multiset.bind_map_comm]
  simp only [mul_comm]

/-- The product of profiles distributes over sums in the first factor. -/
theorem add_mul' (a b c : Multiset ℕ+) : mul (a + b) c = mul a c + mul b c :=
  Multiset.add_bind ..

/-- Scaling the first factor by `x` scales the product by `x`. -/
theorem map_mul' (x : ℕ+) (b c : Multiset ℕ+) :
    mul (b.map fun y ↦ x * y) c = (mul b c).map fun y ↦ x * y := by
  simp only [mul, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def,
    mul_assoc]

/-- The product of profiles is associative. -/
theorem mul_assoc' (a b c : Multiset ℕ+) : mul (mul a b) c = mul a (mul b c) := by
  induction a using Multiset.induction with
  | empty => simp [mul]
  | cons x a ih =>
    rw [← Multiset.singleton_add, add_mul', add_mul', add_mul', ih]
    congr 1
    simp only [mul, Multiset.singleton_bind]
    exact map_mul' x b c

/-- The commutative semiring of sector profiles: the sum is the sum of multisets, the product
is the multiset of pairwise products, and the unit is the profile `{1}`. -/
scoped instance instCommSemiring : CommSemiring (Multiset ℕ+) where
  __ := (inferInstance : AddCommMonoid (Multiset ℕ+))
  mul := mul
  one := {1}
  left_distrib a b c := by
    change mul a (b + c) = mul a b + mul a c
    rw [mul_comm', add_mul', mul_comm' b, mul_comm' c]
  right_distrib := add_mul'
  zero_mul a := by change mul 0 a = 0; exact Multiset.zero_bind _
  mul_zero a := by change mul a 0 = 0; rw [mul_comm']; exact Multiset.zero_bind _
  mul_assoc := mul_assoc'
  one_mul a := by change mul {1} a = a; simp [mul]
  mul_one a := by
    change mul a {1} = a
    simpa [mul] using Multiset.bind_singleton (s := a) fun x ↦ x
  mul_comm := mul_comm'

theorem mul_def (a b : Multiset ℕ+) : a * b = a.bind fun x ↦ b.map fun y ↦ x * y := rfl

theorem one_def : (1 : Multiset ℕ+) = {1} := rfl

/-- Multiplying by a profile with one sector multiplies every sector. -/
theorem singleton_mul (x : ℕ+) (b : Multiset ℕ+) : {x} * b = b.map fun y ↦ x * y := by
  simp [mul_def]

/-- Multiplying by a profile with one sector multiplies every sector. -/
theorem mul_singleton (a : Multiset ℕ+) (y : ℕ+) : a * {y} = a.map fun x ↦ x * y := by
  simp [mul_def, Multiset.bind_singleton]

@[simp]
theorem singleton_mul_singleton (x y : ℕ+) : ({x} : Multiset ℕ+) * {y} = {x * y} := by
  simp [singleton_mul]

@[simp]
theorem singleton_pow (x : ℕ+) (n : ℕ) : ({x} : Multiset ℕ+) ^ n = {x ^ n} := by
  induction n with
  | zero => simp [one_def]
  | succ n ih => rw [pow_succ, ih, singleton_mul_singleton, pow_succ]

/-! ### The weight -/

/-- The weight of a profile: the sum of the dimensions of its sectors.  It is a semiring
homomorphism to the natural numbers. -/
def weight : Multiset ℕ+ →+* ℕ where
  toFun a := (a.map fun x : ℕ+ ↦ (x : ℕ)).sum
  map_zero' := by simp
  map_add' a b := by simp
  map_one' := by simp [one_def]
  map_mul' a b := by
    induction a using Multiset.induction with
    | empty => simp
    | cons x a ih =>
      rw [← Multiset.singleton_add, add_mul, Multiset.map_add, Multiset.sum_add, ih,
        singleton_mul, Multiset.map_map, Multiset.map_add, Multiset.sum_add, add_mul]
      simp [Function.comp_def, Multiset.sum_map_mul_left]

theorem weight_apply (a : Multiset ℕ+) : weight a = (a.map fun x : ℕ+ ↦ (x : ℕ)).sum := rfl

@[simp]
theorem weight_singleton (x : ℕ+) : weight {x} = x := by simp [weight_apply]

@[simp]
theorem weight_cons (x : ℕ+) (a : Multiset ℕ+) : weight (x ::ₘ a) = x + weight a := by
  simp [weight_apply]

/-- The weight of a sum of profiles is the sum of the weights. -/
theorem weight_sum (s : Multiset (Multiset ℕ+)) : weight s.sum = (s.map weight).sum :=
  map_multiset_sum weight s

/-- A profile of weight zero is empty. -/
theorem weight_eq_zero_iff {a : Multiset ℕ+} : weight a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  induction a using Multiset.induction with
  | empty => rfl
  | cons x a _ =>
    rw [weight_cons] at h
    exact absurd h (by have := x.pos; omega)

/-! ### The bin-packing relation -/

/-- A multiset whose image is a sum splits into two parts with the two summands as images. -/
theorem exists_add_of_map_eq_add {α β : Type*} {f : α → β} {g : Multiset α} {s t : Multiset β}
    (h : g.map f = s + t) : ∃ g₁ g₂, g = g₁ + g₂ ∧ g₁.map f = s ∧ g₂.map f = t := by
  classical
  induction s using Multiset.induction generalizing g with
  | empty => exact ⟨0, g, by simp, by simp, by simpa using h⟩
  | cons b s ih =>
    rw [Multiset.cons_add] at h
    obtain ⟨x, hx, rfl, hx'⟩ := (Multiset.map_eq_cons f g (s + t) b).mpr h
    obtain ⟨g₁, g₂, hg, rfl, rfl⟩ := ih hx'
    refine ⟨x ::ₘ g₁, g₂, ?_, by simp, rfl⟩
    rw [Multiset.cons_add, ← hg, Multiset.cons_erase hx]

/-- `Packs a b` says that the profile `b` packs into the profile `a`: the sectors of `b` can be
distributed among the sectors of `a` so that the dimensions placed in a sector of `a` add up to
at most its dimension.  The witness lists, for every bin of `a`, the multiset of items placed
in it; a bin may stay empty. -/
def Packs (a b : Multiset ℕ+) : Prop :=
  ∃ g : Multiset (ℕ+ × Multiset ℕ+),
    g.map Prod.fst = a ∧ (g.map Prod.snd).sum = b ∧ ∀ p ∈ g, weight p.2 ≤ p.1

/-- Every profile packs into itself. -/
@[refl]
theorem Packs.refl (a : Multiset ℕ+) : Packs a a :=
  ⟨a.map fun x ↦ (x, {x}), by simp, by simp [Multiset.sum_map_singleton],
    by simp⟩

/-- The empty profile packs into every profile. -/
theorem packs_zero (a : Multiset ℕ+) : Packs a 0 :=
  ⟨a.map fun x ↦ (x, 0), by simp, by simp, by simp⟩

/-- Packing is compatible with sums. -/
theorem Packs.add {a b c d : Multiset ℕ+} (hab : Packs a b) (hcd : Packs c d) :
    Packs (a + c) (b + d) := by
  obtain ⟨g, rfl, rfl, hg⟩ := hab
  obtain ⟨g', rfl, rfl, hg'⟩ := hcd
  refine ⟨g + g', by simp, by simp, fun p hp ↦ ?_⟩
  rcases Multiset.mem_add.mp hp with hp | hp
  exacts [hg p hp, hg' p hp]

/-- Adding the same profile on both sides preserves packing. -/
theorem Packs.add_right {a b : Multiset ℕ+} (hab : Packs a b) (c : Multiset ℕ+) :
    Packs (a + c) (b + c) :=
  hab.add (Packs.refl c)

/-- Adding bins preserves packing. -/
theorem Packs.add_bins {a b : Multiset ℕ+} (hab : Packs a b) (c : Multiset ℕ+) :
    Packs (a + c) b := by
  simpa using hab.add (packs_zero c)

/-- A profile packs into one bin exactly when its weight is at most the size of the bin. -/
theorem packs_singleton_iff {D : ℕ+} {b : Multiset ℕ+} : Packs {D} b ↔ weight b ≤ D := by
  constructor
  · rintro ⟨g, hg, rfl, h⟩
    obtain ⟨p, rfl, rfl⟩ := Multiset.map_eq_singleton.mp hg
    simpa using h p
  · intro h
    exact ⟨{(D, b)}, by simp, by simp, by simpa using h⟩

/-- One sector packs into one bin exactly when it is not larger. -/
theorem packs_singleton_singleton_iff {D E : ℕ+} : Packs {D} {E} ↔ E ≤ D := by
  rw [packs_singleton_iff, weight_singleton, PNat.coe_le_coe]

/-- Only the empty profile packs into the empty profile. -/
theorem packs_zero_left_iff {b : Multiset ℕ+} : Packs 0 b ↔ b = 0 := by
  refine ⟨?_, fun h ↦ h ▸ packs_zero 0⟩
  rintro ⟨g, hg, rfl, -⟩
  rw [Multiset.map_eq_zero] at hg
  simp [hg]

/-- A profile packs into a sum exactly when it splits into two parts packing into the two
summands. -/
theorem packs_add_left_iff {a₁ a₂ c : Multiset ℕ+} :
    Packs (a₁ + a₂) c ↔ ∃ c₁ c₂, c = c₁ + c₂ ∧ Packs a₁ c₁ ∧ Packs a₂ c₂ := by
  constructor
  · rintro ⟨g, hg, rfl, h⟩
    obtain ⟨g₁, g₂, rfl, rfl, rfl⟩ := exists_add_of_map_eq_add hg
    exact ⟨(g₁.map Prod.snd).sum, (g₂.map Prod.snd).sum, by simp,
      ⟨g₁, rfl, rfl, fun p hp ↦ h p (Multiset.mem_add.mpr (.inl hp))⟩,
      ⟨g₂, rfl, rfl, fun p hp ↦ h p (Multiset.mem_add.mpr (.inr hp))⟩⟩
  · rintro ⟨c₁, c₂, rfl, h₁, h₂⟩
    exact h₁.add h₂

/-- A profile packs into `D ::ₘ a` exactly when it splits into a part of weight at most `D` and
a part packing into `a`. -/
theorem packs_cons_iff {D : ℕ+} {a c : Multiset ℕ+} :
    Packs (D ::ₘ a) c ↔ ∃ c₁ c₂, c = c₁ + c₂ ∧ weight c₁ ≤ D ∧ Packs a c₂ := by
  rw [← Multiset.singleton_add, packs_add_left_iff]
  simp only [packs_singleton_iff]

/-- Packing does not increase the weight. -/
theorem Packs.weight_le {a b : Multiset ℕ+} (hab : Packs a b) : weight b ≤ weight a := by
  induction a using Multiset.induction generalizing b with
  | empty => rw [packs_zero_left_iff.mp hab]
  | cons D a ih =>
    obtain ⟨c₁, c₂, rfl, h₁, h₂⟩ := packs_cons_iff.mp hab
    rw [map_add, weight_cons]
    exact add_le_add h₁ (ih h₂)

/-- Packing is transitive. -/
@[trans]
theorem Packs.trans {a b c : Multiset ℕ+} (hab : Packs a b) (hbc : Packs b c) : Packs a c := by
  induction a using Multiset.induction generalizing b c with
  | empty => rwa [packs_zero_left_iff.mp hab] at hbc
  | cons D a ih =>
    obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := packs_cons_iff.mp hab
    obtain ⟨c₁, c₂, rfl, hc₁, hc₂⟩ := packs_add_left_iff.mp hbc
    exact packs_cons_iff.mpr ⟨c₁, c₂, rfl, hc₁.weight_le.trans h₁, ih h₂ hc₂⟩

/-- Multiplying both sides by a profile with one sector preserves packing. -/
theorem Packs.mul_singleton {a b : Multiset ℕ+} (hab : Packs a b) (z : ℕ+) :
    Packs (a * {z}) (b * {z}) := by
  induction a using Multiset.induction generalizing b with
  | empty => rw [packs_zero_left_iff.mp hab, zero_mul]
  | cons D a ih =>
    obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := packs_cons_iff.mp hab
    rw [← Multiset.singleton_add, add_mul, add_mul, singleton_mul_singleton]
    refine Packs.add (packs_singleton_iff.mpr ?_) (ih h₂)
    rw [map_mul, weight_singleton, PNat.mul_coe]
    exact Nat.mul_le_mul_right _ h₁

/-- Multiplying both sides by the same profile preserves packing. -/
theorem Packs.mul_right {a b : Multiset ℕ+} (hab : Packs a b) (c : Multiset ℕ+) :
    Packs (a * c) (b * c) := by
  induction c using Multiset.induction with
  | empty => simpa using packs_zero 0
  | cons z c ih =>
    rw [← Multiset.singleton_add, mul_add, mul_add]
    exact (hab.mul_singleton z).add ih

/-- Multiplying both sides by the same profile preserves packing. -/
theorem Packs.mul_left {a b : Multiset ℕ+} (hab : Packs a b) (c : Multiset ℕ+) :
    Packs (c * a) (c * b) := by
  simpa [mul_comm] using hab.mul_right c

/-- Packing is compatible with products. -/
theorem Packs.mul {a b c d : Multiset ℕ+} (hab : Packs a b) (hcd : Packs c d) :
    Packs (a * c) (b * d) :=
  (hab.mul_right c).trans (hcd.mul_left b)

/-- Packing is compatible with powers. -/
theorem Packs.pow {a b : Multiset ℕ+} (hab : Packs a b) (n : ℕ) : Packs (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using Packs.refl 1
  | succ n ih => simpa [pow_succ] using ih.mul hab

/-- Every sector of a profile is at most the weight of the profile. -/
theorem le_weight_of_mem {b : Multiset ℕ+} {x : ℕ+} (hx : x ∈ b) : (x : ℕ) ≤ weight b := by
  obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hx
  simp

end BinPacking
