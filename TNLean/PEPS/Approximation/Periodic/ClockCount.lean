/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Periodic.Clock
import Mathlib.Algebra.BigOperators.Fin

/-!
# Frequencies of regular phases

Every regular phase occurs once per start. The extra phase occurs
at most once per start. These facts bound both the density of visible
records and the number of exceptional lines.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

namespace Clock

variable {b n : ℕ}

/-- Exactly one occurrence of each regular phase in every interval. -/
def phaseEquiv (c : Clock b n) (i : Fin b) :
    c.Start ≃ {x // c.phase x = i.castSucc} where
  toFun a := ⟨c.atOffset a i, Fin.ext (c.phase_atOffset a i)⟩
  invFun x := ⟨x.val - (i.val : ZMod n), by simpa [x.property] using c.rewind x.val⟩
  left_inv a := Subtype.ext (add_sub_cancel_right _ _)
  right_inv x := Subtype.ext (sub_add_cancel _ _)

variable [NeZero n]

/-- Number of regular intervals. -/
def count (c : Clock b n) : ℕ := Fintype.card c.Start

/-- Number of extra lines, one at most in each interval. -/
def extra (c : Clock b n) : ℕ := Fintype.card {x // c.phase x = Fin.last b}

@[simp]
theorem card_regular (c : Clock b n) (i : Fin b) :
    Fintype.card {x // c.phase x = i.castSucc} = c.count :=
  Fintype.card_congr (c.phaseEquiv i).symm

theorem length_eq (c : Clock b n) : b * c.count + c.extra = n := by
  have h := Fintype.sum_fiberwise c.phase (fun _ ↦ (1 : ℕ))
  rw [Fin.sum_univ_castSucc] at h
  simpa [ZMod.card, extra] using h

theorem extra_le (c : Clock b n) : c.extra ≤ c.count := by
  let f : {x // c.phase x = Fin.last b} → c.Start :=
    fun x ↦ ⟨x.val - (b : ZMod n), by simpa [x.property] using c.rewind x.val⟩
  exact Fintype.card_le_of_injective f fun _ _ h ↦
    Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))

theorem many_starts (c : Clock b n) {d : ℕ} (hd : (b + 1) * d < n) :
    d < c.count := by
  by_contra! he
  have h := Nat.mul_le_mul_left (b + 1) he
  rw [add_mul, one_mul, add_mul, one_mul] at h
  have := c.extra_le
  rw [← c.length_eq, add_mul, one_mul] at hd
  omega

theorem mod_eq (c : Clock b n) : n % b = c.extra % b := by
  conv_lhs => rw [← c.length_eq, add_comm, Nat.add_mul_mod_self_left]

theorem min_extra (c : Clock b n) : n % b ≤ c.extra :=
  c.mod_eq.trans_le (Nat.mod_le _ _)

/-- Translation of a clock preserves its extra-line count. -/
def shift (z : ZMod n) : Equiv.Perm (Clock b n) where
  toFun c := ⟨fun x ↦ c.phase (x + z), fun x ↦ by
    simpa only [add_right_comm x 1 z] using c.step (x + z)⟩
  invFun c := ⟨fun x ↦ c.phase (x - z), fun x ↦ by
    simpa only [add_sub_right_comm] using c.step (x - z)⟩
  left_inv c := Clock.ext (by funext x; simp)
  right_inv c := Clock.ext (by funext x; simp)

omit [NeZero n] in
theorem shift_phase (c : Clock b n) (z x : ZMod n) :
    (shift z c).phase x = c.phase (x + z) := rfl

@[simp]
theorem shift_extra (c : Clock b n) (z : ZMod n) : (shift z c).extra = c.extra :=
  Fintype.card_congr (Equiv.subtypeEquiv (Equiv.addRight z) (fun _ ↦ Iff.rfl))

end Clock

end TNLean.PEPS.Approximation.Periodic
