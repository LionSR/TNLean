/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Orbit
public import Mathlib.LinearAlgebra.Trace
import TNLean.MPS.Transfer.Primitivity.Growth.StableRank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# A trace test for nilpotence in characteristic zero

Pass to the stable image of a power. There the power acts invertibly,
so its positive powers span the identity. Their traces equal the
corresponding traces on the original space. This argument needs no
splitting field or formula for the coefficients of the characteristic
polynomial.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Regular

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

/-- The inverse image of a finite invariant subspace under an
injective transformation is the same subspace. -/
theorem mem_of_apply_mem {U : Submodule F V} (hx : Function.Injective X)
    (hu : ∀ w ∈ U, X w ∈ U) {v : V} (hv : X v ∈ U) : v ∈ U := by
  have hi : Function.Injective (X.restrict hu) := fun _ _ he ↦
    Subtype.ext (hx (congrArg Subtype.val he))
  obtain ⟨w, hw⟩ := injective_iff_surjective.mp hi ⟨X v, hv⟩
  exact hx (show X w.val = X v from congrArg Subtype.val hw) ▸ w.property

private theorem trace_one_zero (hu : IsUnit X)
    (ht : ∀ n : ℕ, 0 < n → trace F V (X ^ n) = 0) : trace F V 1 = 0 := by
  let T := mulLeft F X
  have hs : orbit T X ≤ ker (trace F V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    have he : (T ^ n) X = X ^ (n + 1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih]; exact (pow_succ' X (n + 1)).symm
    exact mem_ker.mpr ((congrArg (trace F V) he).trans (ht (n + 1) (Nat.succ_pos n)))
  apply mem_ker.mp
  apply hs
  apply mem_of_apply_mem (X := T) (fun _ _ h ↦ hu.mul_left_cancel h)
    (fun _ hw ↦ apply_mem_orbit hw)
  simpa [T] using mem_orbit T X

/-- In characteristic zero vanishing of all positive power traces
forces nilpotence. -/
theorem nilpotent_of_traces [CharZero F]
    (ht : ∀ n : ℕ, 0 < n → trace F V (X ^ n) = 0) : IsNilpotent X := by
  obtain ⟨m, hm, _, he⟩ := exists_stable_power X
  let U := range (X ^ m)
  have hus : U.map X = U := by
    rw [show U = range (X ^ m) from rfl, ← range_comp]
    rwa [pow_succ'] at he
  have hus' (n : ℕ) : U.map (X ^ n) = U := by
    induction n with
    | zero => rw [pow_zero]; exact Submodule.map_id _
    | succ n ih =>
      rw [pow_succ']
      change U.map (X.comp (X ^ n)) = _
      rw [Submodule.map_comp, ih, hus]
  let P := (X ^ m).rangeRestrict
  let R := P.comp U.subtype
  have hu : IsUnit R := by
    apply (isUnit_iff_range_eq_top _).mpr
    apply top_unique
    intro y _
    obtain ⟨w, hw, heq⟩ := (show y.val ∈ U.map (X ^ m) by rw [hus']; exact y.property)
    exact ⟨⟨w, hw⟩, Subtype.ext heq⟩
  have ht' (n : ℕ) : trace F U (R ^ (n + 1)) = 0 := by
    have hr : (X ^ m) ^ (n + 1) = U.subtype.comp ((R ^ n).comp P) := by
      induction n with
      | zero => rw [pow_one, pow_zero]; rfl
      | succ n ih =>
        rw [pow_succ', ih, pow_succ']
        rfl
    have hh := ht (m * (n + 1)) (Nat.mul_pos hm (Nat.succ_pos _))
    rw [pow_mul, hr, trace_comp_comm', LinearMap.comp_assoc] at hh
    rw [pow_succ]
    exact hh
  have hz := trace_one_zero hu (by
    rintro (_ | n) hn
    · omega
    exact ht' n)
  rw [trace_one, Nat.cast_eq_zero] at hz
  exact ⟨m, range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)⟩

end MPSTensor.WordGrowth.Regular
