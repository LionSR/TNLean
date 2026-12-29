/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Orbit
public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Words
public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Nullity
import TNLean.MPS.Transfer.Primitivity.Growth.Corank.SmallCommutators
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# A complete flag of commutators

Separation gives a strict increase at every step. Zero trace at the
companion length bounds the increments from above in aggregate. The
resulting flag has one-dimensional successive quotients and starts
with successive translates of a single difference.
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

variable {B : (End F V)ˣ} {i j D t : ℕ}

omit [Module.Finite F V] in
/-- Divided words are nested as the length increases. -/
theorem layer_mono (hb : B.val ∈ S) : Monotone (layer S B) :=
  monotone_nat_of_le_succ (layer_step hb)

omit [Module.Finite F V] in
/-- Their differences are nested as well. -/
theorem flag_mono (hb : B.val ∈ S) : Monotone (flag S B) :=
  fun _ _ h ↦ Submodule.map_mono (layer_mono hb h)

/-- Conditions at a putative trace obstruction. We keep the dimension
and a full length explicit for working with complementary word lengths. -/
structure Separated (S : Submodule F (End F V)) (B : (End F V)ˣ) (D N : ℕ) : Prop where
  dim : D = finrank F V
  pos : 5 ≤ D
  active : 0 < N
  full : S ^ N = ⊤
  letter : B.val ∈ S
  zero : trace F V B.val = 0
  vanish : S ^ (D * (D - 1) + 1) ≤ ker (trace F V)
  shift : ∀ j, 0 < j → j ≤ D * (D - 1) → Separates S B.val B.val j

namespace Separated

variable (h : Separated S B D N)

include h

/-- Dimension of the difference flag at each length up to the
commutator bound. -/
theorem dimension [Infinite F] (hj : j ≤ D * (D - 1)) : finrank F (flag S B j) = j := by
  apply le_antisymm
  · have ht := Corank.small_commutators_of_trace h.letter h.letter B.isUnit
      (by rw [h.dim]) h.vanish (fun i hi hi' ↦ ⟨_, h.letter, B.isUnit, h.shift i hi
        (Nat.le_of_lt_succ hi')⟩) j
    rw [← finrank_map_mulLeft _ (B.isUnit.pow (j + 1))]
    refine (Submodule.finrank_mono ?_).trans ht
    rintro _ ⟨_, ⟨Y, hy, rfl⟩, rfl⟩
    refine ⟨-(B.val ^ j * Y), Submodule.neg_mem _ (mem_layer.mp hy), ?_⟩
    have hh : B.val * turn B Y = Y * B.val := by simpa using slide B 1 Y
    rw [sylvester_apply, mulLeft_apply, diff_apply, mul_sub, pow_succ,
      mul_assoc (B.val ^ j) B.val, hh, ← mul_assoc _ Y, mul_neg, neg_mul, neg_sub_neg,
      ← mul_assoc, ← pow_succ', ← pow_succ]
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hh : flag S B j < flag S B (j + 1) := by
      refine lt_of_le_of_ne (flag_mono h.letter (Nat.le_succ _)) fun he ↦ ?_
      exact flag_not_le (h.shift _ (Nat.succ_pos _) hj) (he ▸ flag_le h.letter j)
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
      (Submodule.finrank_lt_finrank_of_lt hh))

/-- The reference unit is regular. -/
theorem regular [Infinite F] : IsRegular B.val := by
  rw [IsRegular, ← range_diff, ← h.dim, ← h.dimension le_rfl]
  exact Submodule.finrank_mono map_le_range

/-- The last flag space is the full commutator image. -/
theorem last [Infinite F] : flag S B (D * (D - 1)) = range (diff B) := by
  apply Submodule.eq_of_le_of_finrank_le (show flag S B (D * (D - 1)) ≤ _ from map_le_range)
  rw [range_diff, h.dimension le_rfl, h.dim]
  exact finrank_commutator_le _

omit [Module.Finite F V] in
/-- Every separation starts with a nonzero relative difference. -/
theorem exists_start : ∃ X ∈ layer S B 1, diff B X ≠ 0 := by
  have hd := h.pos
  have hh := Nat.mul_le_mul (show 5 ≤ D from hd) (show 4 ≤ D - 1 by omega)
  by_contra! hc
  apply flag_not_le (h.shift 1 Nat.zero_lt_one (by omega))
  rintro _ ⟨X, hx, rfl⟩
  rw [hc _ hx]
  exact Submodule.zero_mem _

omit [Module.Finite F V] in
/-- Each translate of a letter is available in the corresponding layer. -/
theorem translate (hx : X ∈ layer S B 1) (i : ℕ) : (turn B ^ i) X ∈ layer S B (i + 1) := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact turn_mem h.letter ih

/-- Every orbit of a letter difference lies in the commutator image,
whose dimension is the maximal possible one here. -/
theorem orbit_le_max [Infinite F] (X : End F V) :
    finrank F (orbit (turn B) (diff B X)) ≤ D * (D - 1) := by
  have hl : orbit (turn B) (diff B X) ≤ range (diff B) := by
    refine orbit_le (mem_range_self _ _) ?_
    rintro _ ⟨Y, rfl⟩
    exact ⟨turn B Y, diff_turn _ _⟩
  have hh := Submodule.finrank_mono hl
  rwa [← h.last, h.dimension le_rfl] at hh

/-- Up to the cyclic dimension, successive translates give the whole flag. -/
theorem flag_eq [Infinite F] (hx : X ∈ layer S B 1)
    (hj : j ≤ finrank F (orbit (turn B) (diff B X))) :
    flag S B j = initial (turn B) (diff B X) j := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · refine initial_le.mpr fun i hi ↦ ?_
    have he : (turn B ^ i) (diff B X) = diff B ((turn B ^ i) X) := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih (by omega), diff_turn]
    rw [he]
    exact Submodule.mem_map_of_mem (layer_mono h.letter hi (h.translate hx i))
  rw [finrank_initial hj, h.dimension (hj.trans (h.orbit_le_max X))]

/-- The first invariant segment of a cyclic sequence is a flag space. -/
theorem flag_eq_orbit [Infinite F] (hx : X ∈ layer S B 1)
    (ht : finrank F (orbit (turn B) (diff B X)) = t) :
    flag S B t = orbit (turn B) (diff B X) := by
  rw [h.flag_eq hx ht.ge, initial_eq_orbit ht]

end Separated

end MPSTensor.WordGrowth.Regular
