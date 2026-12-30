/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Words
public import TNLean.MPS.Transfer.Primitivity.Growth.Normalizer
import TNLean.MPS.Transfer.Primitivity.Growth.MaxRank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Relative powers in a Lie normalizer

For a unit letter `B` and a relative letter `X`, the operator
`(tI−X)⁻¹` belongs to the Lie normalizer of every normalized
space, whenever it exists. A finite exceptional set argument
recovers every power of `X` inside the same linear subspace.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Pencil

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Regular

variable {B : (End F V)ˣ}

/-- Containment of a resolvent off the spectrum implies containment
of all powers of the operator over an infinite field. -/
theorem powers_of_resolvent [Infinite F]
    (h : ∀ t : F, ∀ U : (End F V)ˣ, U.val = t • 1 - X → (U⁻¹).val ∈ T)
    (n : ℕ) : X ^ n ∈ T := by
  have hh (i : ℕ) : X ^ i ∈ T ∧ ∀ t : F, ∀ U : (End F V)ˣ, U.val = t • 1 - X →
      (U⁻¹).val * X ^ i ∈ T := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hm (t : F) (U : (End F V)ˣ) (he : U.val = t • 1 - X) :
          (U⁻¹).val * X ^ i ∈ T := by
        cases i with
        | zero => rw [pow_zero, mul_one]; exact h t U he
        | succ j =>
          have he' : (U⁻¹).val * X = t • (U⁻¹).val - 1 := by
            have hu := U.inv_mul
            rw [he, mul_sub, mul_smul_comm, mul_one] at hu
            rw [← hu, sub_sub_cancel]
          obtain ⟨hp, hr⟩ := ih j (Nat.lt_succ_self _)
          rw [pow_succ', ← mul_assoc, he', sub_mul, smul_mul_assoc, one_mul]
          exact T.sub_mem (T.smul_mem _ (hr t U he)) hp
      refine ⟨?_, hm⟩
      by_contra hc
      have hn : X ^ i ∉ range T.subtype := by rwa [Submodule.range_subtype]
      let g := (mulLeft F X).comp T.subtype
      obtain ⟨t, ht⟩ := ((finite_mem_range_pencil T.subtype_injective g hn).union
        (finite_not_isUnit isUnit_one X)).exists_notMem
      have hu : IsUnit (t • (1 : End F V) - X) := not_not.mp fun hh ↦ ht (.inr hh)
      let U := hu.unit
      refine ht (.inl ⟨⟨_, hm t U hu.unit_spec⟩, ?_⟩)
      change t • ((U⁻¹).val * X ^ i) - X * ((U⁻¹).val * X ^ i) = X ^ i
      have heq := U.mul_inv_cancel_left (X ^ i)
      rwa [show U.val = _ from hu.unit_spec, sub_mul, smul_mul_assoc, one_mul] at heq
  exact (hh n).1

/-- Powers and thus all polynomials in a relative letter lie in
the normalizer of a space invariant under the unit letters. -/
theorem relative_powers [Infinite F] (h : IsNormalizedBy T S)
    (hb : B.val ∈ S) (hx : X ∈ layer S B 1) (n : ℕ) : X ^ n ∈ lieNormalizer T := by
  apply powers_of_resolvent
  intro t U hu
  have hm : (B * U).val ∈ S := by
    rw [Units.val_mul, hu, mul_sub, mul_smul_comm, mul_one]
    exact S.sub_mem (S.smul_mem _ hb) (mem_one.mp hx)
  simpa only [mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    using h.relative_mem hm hb

end MPSTensor.WordGrowth.Pencil
