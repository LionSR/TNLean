/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Product
public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.SmallDimension
public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Normalized
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Symmetry
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# A square-zero generator is forced

At a failure of exact spanning the two-dimensional generator space
must have a square-zero direction. Its rank is at least four, so
the dimension is at least eight.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Long

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Regular Pencil

variable {B : (End F V)ˣ} {D : ℕ}

omit [Module.Finite F V] in
/-- Translation by a scalar preserves three distinct eigenvalues. -/
theorem translate_three (ht : HasThree X) (t : F) : HasThree (X - t • 1) := by
  have shift (a : F) (ha : X.HasEigenvalue a) : (X - t • 1).HasEigenvalue (a - t) := by
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    apply End.hasEigenvalue_iff.mpr
    intro he
    apply hv.2
    change v ∈ (⊥ : Submodule F V)
    rw [← he, End.mem_eigenspace_iff, LinearMap.sub_apply, hv.apply_eq_smul,
      LinearMap.smul_apply, one_apply_eq_self, sub_smul]
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩ := ht
  exact ⟨_, _, _, shift _ ha, shift _ hb, shift _ hc, by simpa using hab,
    by simpa using hbc, by simpa using hac⟩

/-- Every independent letter has a square-zero translate. -/
theorem square_zero [IsAlgClosed F] (h : Separated S B D N) (hx : X ∈ S)
    (hi : ∀ a : F, X ≠ a • B.val) :
    ∃ a : F, (X - a • B.val) * (X - a • B.val) = 0 := by
  obtain ⟨a, b, c, he⟩ := factor h hx hi
  have hm (t : F) := S.sub_mem hx (S.smul_mem t h.letter)
  have hn (t : F) := sub_ne_zero.mpr (hi t)
  have hi' (t : F) : X - a • B.val ≠ t • B.val := by
    intro hh
    exact hi (t + a) (by rw [add_smul]; exact sub_eq_iff_eq_add.mp hh)
  have hz := zero_scalar h (hm a) hi' (hm b) he
  rw [hz, zero_smul] at he
  obtain ⟨t, ht⟩ := dependent_of_zero (two h) h.full (hm a) (hn a) (hm b) (hn b) he
  rw [ht, mul_smul_comm] at he
  exact ⟨a, (smul_eq_zero.mp he).resolve_left fun hh ↦ hn b (by rw [ht, hh, zero_smul])⟩

/-- A relative letter which is square-zero before division, with its
separation and rank data. -/
structure Pair (S : Submodule F (End F V)) (B : (End F V)ˣ) (X : End F V)
    (D N : ℕ) : Prop extends Separated S B D N where
  mem : X ∈ layer S B 1
  three : HasThree X
  high : 4 ≤ finrank F (range X)
  square : (B.val * X) * (B.val * X) = 0

/-- A putative failure gives a square-zero generator with at least
three relative spectral values. -/
theorem pair [IsAlgClosed F] [CharZero F] (h : Failure S D N) :
    ∃ (B : (End F V)ˣ) (X : End F V), Pair S B X D N := by
  obtain ⟨B, hs, _⟩ := h.cyclic_difference
  obtain ⟨X, hx, ht⟩ := h.exists_three hs.letter
  have hi (a : F) : B.val * X ≠ a • B.val := by
    intro he
    have hh := h.rank_shift hs.letter hx ht a
    have hz : X - a • 1 = 0 := sub_eq_zero.mpr (B.isUnit.mul_left_cancel (by
      rw [mul_smul_comm, mul_one, he]))
    rw [hz, range_zero, finrank_bot] at hh
    omega
  obtain ⟨a, ha⟩ := square_zero hs (mem_one.mp hx) hi
  refine ⟨B, X - a • 1, hs, Submodule.sub_mem _ hx
    (Submodule.smul_mem _ _ (identity_mem hs.letter 1)), translate_three ht a,
    h.rank_shift hs.letter hx ht a, ?_⟩
  rwa [mul_sub, mul_smul_comm, mul_one]

namespace Pair

variable (p : Pair S B X D N)
include p

omit [Module.Finite F V] in
/-- The relative letter is nonzero. -/
theorem nonzero : X ≠ 0 := by
  intro he
  have hh := p.high
  rw [he, range_zero, finrank_bot] at hh
  omega

/-- The square-zero generator forces the ambient dimension to be at
least twice its rank. -/
theorem double : 2 * finrank F (range X) ≤ D := by
  let Y := B.val * X
  have hl : range Y ≤ ker Y := by
    rintro _ ⟨v, rfl⟩
    exact mem_ker.mpr (LinearMap.congr_fun p.square v)
  rw [p.dim, ← Y.finrank_range_add_finrank_ker, two_mul]
  have hr : finrank F (range Y) = finrank F (range X) := rank_mul_unit B.isUnit X
  exact Nat.add_le_add hr.ge (hr.ge.trans (Submodule.finrank_mono hl))

/-- The dimension is at least eight. -/
theorem eight : 8 ≤ D :=
  (Nat.mul_le_mul_left 2 p.high).trans p.double

end Pair

end MPSTensor.WordGrowth.Long
