/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Interior
import QICLean.Spectral.Jordan.FittingDecomposition
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Excluding the last possible failure of the companion bound

A third relative eigenvalue gives a singular letter whose amplitude
is nonzero throughout the open interval. Such a letter would have a
nonzero `(D - 1)`st power, although it is nilpotent with nullity at
least two.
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

variable {B : (End F V)ˣ} {D i j k m : ℕ}

/-- Restriction to the image bounds the nilpotency index by rank plus one. -/
theorem nilpotent_power (hn : IsNilpotent X) : X ^ (finrank F (range X) + 1) = 0 := by
  have hp : ∀ v ∈ range X, X v ∈ range X := fun v _ ↦ mem_range_self _ v
  have hz := Wielandt.nilpotent_pow_eq_zero_of_finrank (X.restrict hp)
    (End.isNilpotent.restrict hp hn)
  rw [End.pow_restrict] at hz
  ext v
  rw [pow_succ, mul_apply_eq_comp]
  exact congrArg Subtype.val (LinearMap.congr_fun hz ⟨X v, mem_range_self _ v⟩)

variable [IsAlgClosed F] [CharZero F]

/-- In a putative failure each relative eigenvalue determines a letter
annihilated by the `(D - 1)`st power. -/
theorem eigen_power (h : Failure S D N) (hb : B.val ∈ S) (hx : X ∈ layer S B 1)
    {r : F} (hr : X.HasEigenvalue r) : (B.val * X - r • B.val) ^ (D - 1) = 0 := by
  let Y := B.val * X - r • B.val
  have hy : Y ∈ S := S.sub_mem (mem_one.mp hx) (S.smul_mem _ hb)
  have hk : ker Y = X.eigenspace r := by
    change ker (B.val * X - r • B.val) = _
    rw [show B.val * X - r • B.val = B.val * (X - r • 1) by
      rw [mul_sub, mul_smul_comm, mul_one]]
    change ker (B.val.comp (X - r • 1)) = X.genEigenspace r 1
    rw [ker_comp, (isUnit_iff_ker_eq_bot _).mp B.isUnit, Submodule.comap_bot,
      End.genEigenspace_one]
  have hn : IsNilpotent Y := nilpotent_of_failure h.two h.active h.full (by rw [h.dim])
    h.proper hy (by rw [isUnit_iff_ker_eq_bot, hk]; exact End.hasEigenvalue_iff.mp hr)
  apply pow_eq_zero_of_le _ (nilpotent_power hn)
  have hg := Y.finrank_range_add_finrank_ker
  rw [hk, ← h.dim] at hg
  have := h.multiplicity hb hx hr
  omega

/-- **No obstruction at the companion length.** The single-insertion
constraints exclude every possible final trace hyperplane. -/
theorem no_failure (h : Failure S D N) : False := by
  obtain ⟨B, X, hp⟩ := pair h
  obtain ⟨m, hm⟩ := hp.first
  obtain ⟨a, h₁, h₂⟩ := increments h hp.letter
  obtain ⟨f, g, p⟩ := product_rule hp.letter h₁ h₂
  obtain ⟨c, b, hw⟩ := hm.window p
  obtain ⟨r, hr, hr₀, hr'⟩ := choose_value hp.three 0 (-c / b 1)
  have hb : c + b 1 * r ≠ 0 := by
    intro he
    have hn : b 1 ≠ 0 := fun hz ↦ hw.reference (by simpa only [hz, zero_mul, add_zero] using he)
    exact hr' ((eq_div_iff hn).mpr (by linear_combination he))
  have hz := p.obstruction (S.sub_mem (mem_one.mp hp.mem) (S.smul_mem r hp.letter))
    (i := 1) (by omega) (eigen_power h hp.letter hp.mem hr)
  simp only [map_sub, map_smul, smul_eq_mul] at hz
  exact hw.avoid hr₀ hb hz

end MPSTensor.WordGrowth.Long
