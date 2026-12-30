/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Assembly

/-!
# Cyclic projections for exact word spans

The powers of a periodic tuple need not exhaust the algebra at any one
length. Instead, power `n` eventually fills the component picked out by
`proj n`. Multiplication on the left by a word shifts the component.
We retain the actual period in the dimension count.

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

/-- A compatible periodic family of projections onto the eventual
exact-length spaces. Only orthogonality on word powers is needed. -/
structure Resolution (S : Submodule F (End F V)) (m : ℕ) where
  /-- Extract the component of degree `n` modulo `m`. -/
  proj : ℕ → End F (End F V)
  /-- The period is positive. -/
  pos : 0 < m
  /-- The degree depends only on the residue class. -/
  periodic : ∀ n, proj (n + m) = proj n
  /-- The identity has degree zero. -/
  unit : proj 0 1 = 1
  /-- Left multiplication by a homogeneous element shifts the projection. -/
  shift : ∀ {i} {X}, X ∈ S ^ i → ∀ n Y, proj (i + n) (X * Y) = X * proj n Y
  /-- Distinct degrees in one period do not mix. -/
  separate : ∀ {i j}, i < j → j < i + m → ∀ {Y}, Y ∈ S ^ i → proj j Y = 0
  /-- Long word powers exhaust the corresponding components. -/
  eventual : ∃ N, ∀ n ≥ N, S ^ n = range (proj n)

namespace Resolution

variable (r : Resolution S m)

omit [Module.Finite F V] in
/-- Every exact-length word combination has the required degree. -/
theorem fixed {X} (hx : X ∈ S ^ n) : r.proj n X = X := by
  simpa only [add_zero, mul_one, r.unit] using r.shift hx 0 1

omit [Module.Finite F V] in
/-- Inclusion in the eventual span holds even before stabilization. -/
theorem le_range (n) : S ^ n ≤ range (r.proj n) :=
  fun X hx ↦ ⟨X, r.fixed hx⟩

omit [Module.Finite F V] in
/-- Each component recurs at arbitrarily large lengths, with full span. -/
theorem later (j l : ℕ) :
    ∃ n ≥ l, r.proj n = r.proj j ∧ S ^ n = range (r.proj j) := by
  obtain ⟨N, hN⟩ := r.eventual
  have hp (k : ℕ) : r.proj (j + k * m) = r.proj j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, r.periodic, ih]
  have hle := Nat.le_mul_of_pos_right (N + l) r.pos
  refine ⟨j + (N + l) * m, by omega, hp _, ?_⟩
  rw [hN _ (by omega), hp]

omit [Module.Finite F V] in
/-- The cyclic projections are idempotent. -/
theorem idempotent (n) (Y) : r.proj n (r.proj n Y) = r.proj n Y := by
  obtain ⟨k, _, hk, he⟩ := r.later n 0
  have ht : r.proj n Y ∈ S ^ k := he.ge (mem_range_self _ _)
  simpa only [hk] using r.fixed ht

include r

omit [Module.Finite F V] in
/-- Arbitrarily long words linearly generate the identity at some length. -/
theorem identity_after (l : ℕ) : ∃ n ≥ l, 1 ∈ S ^ n := by
  obtain ⟨n, hn, _, he⟩ := r.later 0 l
  exact ⟨n, hn, he.ge ⟨1, r.unit⟩⟩

omit [Module.Finite F V] in
/-- Products of length `h` generate the whole algebra as a right ideal. -/
theorem pow_mul_top (h : ℕ) : S ^ h * ⊤ = ⊤ := by
  obtain ⟨n, hn, he⟩ := r.identity_after h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add] at he
  apply top_unique
  intro Y _
  suffices (1 : End F V) * Y ∈ S ^ h * ⊤ by rwa [one_mul] at this
  refine Submodule.mul_induction_on he (C := fun X ↦ X * Y ∈ S ^ h * ⊤) ?_ ?_
  · intro X hx Z _
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hx Submodule.mem_top
  · intro X Z hx hz
    rw [add_mul]
    exact Submodule.add_mem _ hx hz

end Resolution

end MPSTensor.WordGrowth.Graded
