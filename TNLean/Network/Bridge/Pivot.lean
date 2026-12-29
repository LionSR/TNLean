/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum

/-!
# Changing one side of the bridge

In the reflection of the dimensions in arXiv:2212.09794v2, Theorem 1.5,
one must replace the image of a matrix by the kernel of another.
A single slice containing an identity minor makes the construction
integral, with entries still in `{0,1,-1}`.
-/

@[expose] public section

open Matrix Finset
namespace TNLean.Network.Bridge

variable {X Y Z : Type*} {R : Type*} [CommRing R]

/-- Insert along the indicated coordinates. -/
def insertAt (R : Type*) [CommRing R] [DecidableEq Y] (f : X → Y) : Matrix Y X R :=
  of fun y x ↦ if y = f x then 1 else 0

section
variable [Fintype Y] [DecidableEq Y]

theorem mul_insertAt (f : X → Y) (A : Matrix Z Y R) (z : Z) (x : X) :
    (A * insertAt R f) z x = A z (f x) := by
  simp [Matrix.mul_apply, insertAt]

theorem extract_mul (f : X → Y) (A : Matrix Y Z R) (x : X) (z : Z) :
    ((insertAt R f)ᵀ * A) x z = A (f x) z := by
  simp [Matrix.mul_apply, insertAt]

theorem extract_insert [DecidableEq X] (f : X → Y) (hf : Function.Injective f) :
    (insertAt R f)ᵀ * insertAt R f = 1 := by
  ext i j
  rw [extract_mul]
  simp [insertAt, hf.eq_iff, Matrix.one_apply]

theorem extract_disjoint (f : X → Y) (g : Z → Y) (hd : ∀ i j, f i ≠ g j) :
    (insertAt R f)ᵀ * insertAt R g = 0 := by
  ext i j
  rw [extract_mul]
  simp [insertAt, hd]

omit [Fintype Y] in
theorem insert_extract [Fintype X] (f : X → Y) (hf : Function.Injective f)
    (x : X) (y : Y) :
    (insertAt R f * (insertAt R f)ᵀ) (f x) y = if f x = y then 1 else 0 := by
  rw [Matrix.mul_apply, sum_eq_single x]
  · simp [insertAt, eq_comm]
  · intro j _ hj
    simp [insertAt, hf.eq_iff, Ne.symm hj]
  · simp

omit [Fintype Y] in
theorem insert_extract_zero [Fintype X] (f : X → Y) (y z : Y) (h : ∀ i, y ≠ f i) :
    (insertAt R f * (insertAt R f)ᵀ) y z = 0 := by
  simp [Matrix.mul_apply, insertAt, h]

end

/-- An operation with one index of size `r`. -/
abbrev Slices (R : Type*) (r m n : ℕ) := Fin r → Matrix (Fin m) (Fin n) R

variable {r m n p : ℕ}

/-- One tensor has entries in `{0,1,-1}` and a whole identity matrix
in the columns of one of its slices. -/
def IsBasic (A : Slices R r m n) : Prop :=
  (∀ l i j, A l i j = 0 ∨ A l i j = 1 ∨ A l i j = -1) ∧
  ∃ (l : Fin r) (f : Fin m ↪ Fin n), ∀ i j, A l i (f j) = (1 : Matrix (Fin m) (Fin m) R) i j

/-- Put the slices side by side. -/
def horizontal (A : Slices R r m n) : Matrix (Fin m) (Fin r × Fin n) R :=
  of fun i v ↦ A v.1 i v.2

/-- Stack the slices. -/
def vertical (A : Slices R r m n) : Matrix (Fin r × Fin m) (Fin n) R :=
  of fun v j ↦ A v.1 v.2 j

private theorem complement (f : Fin m → Fin r × Fin n) (hf : Function.Injective f)
    (hp : p + m = r * n) :
    ∃ g : Fin p ↪ Fin r × Fin n,
      (∀ j i, g j ≠ f i) ∧ (∀ v, v ∈ Set.range f ∨ v ∈ Set.range g) := by
  classical
  have hcard : Fintype.card (Fin p) = Fintype.card ↥(Set.range f)ᶜ := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr (Equiv.ofInjective f hf)]
    simp only [Fintype.card_fin, Fintype.card_prod]
    omega
  let e := Fintype.equivOfCardEq hcard
  let g : Fin p ↪ Fin r × Fin n :=
    ⟨fun j ↦ (e j).val, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  refine ⟨g, fun j i h ↦ (e j).property ⟨i, h.symm⟩, ?_⟩
  intro v
  by_cases hv : v ∈ Set.range f
  · exact .inl hv
  · obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
    exact .inr ⟨j, congrArg Subtype.val hj⟩

private theorem complementary (f : Fin m → Fin r × Fin n) (hf : Function.Injective f)
    (g : Fin p ↪ Fin r × Fin n) (hd : ∀ j i, g j ≠ f i)
    (hc : ∀ v, v ∈ Set.range f ∨ v ∈ Set.range g) :
    insertAt R g * (insertAt R g)ᵀ + insertAt R f * (insertAt R f)ᵀ = 1 := by
  ext i j
  rw [Matrix.add_apply, Matrix.one_apply]
  rcases hc i with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [insert_extract f hf, insert_extract_zero g _ _ (fun y ↦ (hd y x).symm), zero_add]
  · rw [insert_extract g g.injective, insert_extract_zero f _ _ (hd x), add_zero]

private theorem split (A : Matrix (Fin m) (Fin r × Fin n) R)
    (f : Fin m → Fin r × Fin n) (hf : Function.Injective f)
    (g : Fin p ↪ Fin r × Fin n) (hd : ∀ j i, g j ≠ f i)
    (hc : ∀ v, v ∈ Set.range f ∨ v ∈ Set.range g) (ha : A * insertAt R f = 1) :
    let F := insertAt R f
    let G := insertAt R g
    let B : Matrix (Fin r × Fin n) (Fin p) R := (1 - F * A) * G
    A * B = (0 : Matrix (Fin m) (Fin p) R) ∧
      Gᵀ * B = (1 : Matrix (Fin p) (Fin p) R) ∧ B * Gᵀ + F * A = 1 := by
  dsimp only
  constructor
  · rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc, ha,
        Matrix.one_mul, Matrix.mul_one, sub_self, Matrix.zero_mul]
  constructor
  · rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc, extract_disjoint _ _ hd,
        Matrix.mul_one, Matrix.zero_mul, sub_zero, extract_insert g g.injective]
  · have eq := complementary (R := R) f hf g hd hc
    have H := congrArg (fun M ↦ (1 - insertAt R f * A) * M) eq
    rw [Matrix.mul_add, Matrix.mul_one] at H
    have hz : (1 - insertAt R f * A) * insertAt R f = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ha, Matrix.mul_one, sub_self]
    rw [← Matrix.mul_assoc _ (insertAt R f), hz, Matrix.zero_mul, add_zero] at H
    rw [Matrix.mul_assoc, H, sub_add_cancel]

private theorem new_rows (A : Matrix (Fin m) (Fin r × Fin n) R)
    (f : Fin m → Fin r × Fin n) (hf : Function.Injective f)
    (g : Fin p ↪ Fin r × Fin n) (hd : ∀ j i, g j ≠ f i)
    (B : Matrix (Fin r × Fin n) (Fin p) R)
    (hb : B = (1 - insertAt R f * A) * insertAt R g) :
    (∀ i j, B (f i) j = - A i (g j)) ∧ (∀ i j, B (g i) j = if i = j then 1 else 0) := by
  constructor
  · intro i j
    rw [hb, mul_insertAt, Matrix.sub_apply, Matrix.one_apply, ite_eq_right (hd j i).symm,
      Matrix.mul_apply, sum_eq_single i]
    · simp [insertAt]
    · intro k _ hne
      simp [insertAt, hf.eq_iff, Ne.symm hne]
    · simp
  · intro i j
    rw [hb, mul_insertAt, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
    simp [insertAt, hd, g.injective.eq_iff]

/-- Reflection of one tensor. The horizontal matrix of the old slices
and the vertical matrix of the new slices give a split exact sequence.
This version keeps a pivot for the next reflection. -/
theorem reflect_slices (A : Slices R r m n) (ha : IsBasic A)
    (hp : p + m = r * n) (hr : 2 ≤ r) :
    ∃ (B : Slices R r n p) (L : Matrix (Fin p) (Fin r × Fin n) R)
      (F : Matrix (Fin r × Fin n) (Fin m) R),
      IsBasic B ∧ horizontal A * vertical B = (0 : Matrix (Fin m) (Fin p) R) ∧
      L * vertical B = (1 : Matrix (Fin p) (Fin p) R) ∧
      vertical B * L + F * horizontal A = 1 := by
  obtain ⟨hb, l, e, he⟩ := ha
  let f (i : Fin m) : Fin r × Fin n := (l, e i)
  have hf : Function.Injective f := fun _ _ h ↦ e.injective (congrArg Prod.snd h)
  obtain ⟨g, hd, hc⟩ := complement f hf hp
  have ha : horizontal A * insertAt R f = 1 := by
    ext i j
    rw [mul_insertAt]
    exact he _ _
  let M : Matrix (Fin r × Fin n) (Fin p) R := (1 - insertAt R f * horizontal A) * insertAt R g
  let B : Slices R r n p := fun d ↦ of fun x i ↦ M (d,x) i
  obtain ⟨hz, hl, hsum⟩ := split (horizontal A) f hf g hd hc ha
  obtain ⟨h₁, h₂⟩ := new_rows (horizontal A) f hf g hd M rfl
  refine ⟨B, (insertAt R g)ᵀ, insertAt R f, ⟨?_, ?_⟩, hz, hl, hsum⟩
  · intro t i j
    change M (t,i) j = 0 ∨ M (t,i) j = 1 ∨ M (t,i) j = -1
    rcases hc (t,i) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk, h₁]
      simp only [horizontal, of_apply]
      rcases hb (g j).1 k (g j).2 with h | h | h <;> simp [h]
    · rw [← hk, h₂]
      split <;> simp
  · obtain ⟨d, hne⟩ : ∃ d : Fin r, d ≠ l := by
      by_cases h : l.val = 0
      · exact ⟨⟨1, by omega⟩, fun hh ↦ by have := congrArg Fin.val hh; simp [h] at this⟩
      · exact ⟨⟨0, by omega⟩, fun hh ↦ h (congrArg Fin.val hh.symm)⟩
    have H (i : Fin n) : ∃ j : Fin p, g j = (d,i) := by
      rcases hc (d,i) with ⟨k, hk⟩ | hk
      · exact (hne (congrArg Prod.fst hk.symm)).elim
      · exact hk
    choose t ht using H
    have ht' : Function.Injective t := by
      intro i j h
      have hh := ht i
      rw [h, ht j] at hh
      exact congrArg Prod.snd hh.symm
    refine ⟨d, ⟨t, ht'⟩, fun i j ↦ ?_⟩
    change M (d,i) (t j) = _
    rw [← ht, h₂, Matrix.one_apply]
    simp only [ht'.eq_iff]

end TNLean.Network.Bridge
