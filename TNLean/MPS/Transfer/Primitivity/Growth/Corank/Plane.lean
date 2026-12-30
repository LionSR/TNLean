/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.ShiftEntries

/-!
# Rigidity of the letter space

Once the commutator dimensions at lengths one and two are minimal,
a letter commuting with `X` must be proportional to `X`. This reduces
the entire alphabet to the shift and the closing letter.
-/
@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corank.Chain

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}
variable {D : ℕ} (c : Chain S X Y D) {A H : End F V}

/-- The kernel of the shift consists of multiples of the last vector. -/
theorem kernel {z : V} (hz : X z = 0) : z = c.p (D - 1) z • c.e (D - 1) := by
  apply c.ext_coords
  intro i hi
  rw [map_smul, c.coord hi]
  by_cases h : i = D - 1
  · rw [ite_eq_left h, h, smul_eq_mul, mul_one]
  rw [ite_eq_right h, smul_zero]
  have he := c.coord_shift (i := i + 1) (a := 1) (by omega) (by omega) z
  rw [pow_one, hz, map_zero, Nat.add_sub_cancel] at he
  exact he.symm

/-- The commutator does not kill the last vector. -/
theorem commutator_last : (X * Y - Y * X) (c.e (D - 1)) = c.e 1 := by
  have hx := c.shift_last (by decide : 0 < 1)
  rw [pow_one] at hx
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx, map_zero,
    sub_zero, c.reset, c.step]

include c in
/-- A shift-invariant image killed by the commutator must vanish. -/
theorem zero_of_commutator (hh : Commute X H) (hz : (X * Y - Y * X) * H = 0) : H = 0 := by
  have hd := c.hd
  have he {i : ℕ} (hi : i ≤ D) : H (c.e i) = 0 := by
    induction hi using Nat.decreasingInduction with
    | self => rw [c.vanish le_rfl, map_zero]
    | of_succ i hi ih =>
      have hx : X (H (c.e i)) = 0 := by
        rw [← mul_apply_eq_comp, hh.eq, mul_apply_eq_comp, c.step, ih]
      have ha := LinearMap.congr_fun hz (c.e i)
      rw [mul_apply_eq_comp, c.kernel hx, map_smul, c.commutator_last,
        LinearMap.zero_apply] at ha
      have ha' := (smul_eq_zero.mp ha).resolve_right (c.e_ne_zero (by omega))
      rw [c.kernel hx, ha', zero_smul]
  exact c.ext_maps fun i hi ↦ he hi.le

include c in
private theorem products (ha : A ∈ S ^ 2) :
    ∃ a b : F, X * A - A * X =
      a • ((X * Y - Y * X) * X) + b • (X * (X * Y - Y * X)) := by
  have hd := c.hd
  obtain ⟨H, f, hh, rfl⟩ := c.decompose (by omega) ha
  refine ⟨f 0, f 1, ?_⟩
  change sylvester (F := F) X X _ = _
  rw [map_add, Fin.sum_univ_two, map_add, map_smul, map_smul, sylvester_apply, hh.eq,
    sub_self, zero_add]
  simp [singleWord, sylvester_apply, sub_mul, mul_sub, mul_assoc]

include c in
/-- Each letter in the centralizer is a scalar multiple of the shift. -/
theorem proportional (hh : Commute X H) (hm : H ∈ S) : ∃ a : F, H = a • X := by
  have hd := c.hd
  have ha : Y * H ∈ S ^ 2 := by rw [sq]; exact Submodule.mul_mem_mul c.hy hm
  obtain ⟨a, b, hb⟩ := c.products ha
  rw [← mul_assoc, mul_assoc Y H X, ← hh.eq, ← mul_assoc Y X H, ← sub_mul] at hb
  obtain ⟨d, hd', _⟩ := c.endpoints hh
  have hx := c.shift_last (by decide : 0 < 1)
  rw [pow_one] at hx
  have h := LinearMap.congr_fun hb (c.e (D - 1))
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, hd', hx, map_zero, smul_zero, zero_add, map_smul,
    c.commutator_last, c.step] at h
  have hz : b = 0 := by
    simpa [c.coord (by omega : 2 < D)] using (congrArg (c.p 2) h).symm
  refine ⟨a, sub_eq_zero.mp (c.zero_of_commutator ?_ ?_)⟩
  · change X * (H - a • X) = (H - a • X) * X
    rw [mul_sub, sub_mul, hh.eq, mul_smul_comm, smul_mul_assoc]
  rw [mul_sub, hb, hz, zero_smul, add_zero, mul_smul_comm, sub_self]

include c in
/-- Every letter is a linear combination of the two distinguished ones. -/
theorem plane (ha : A ∈ S) : ∃ a b : F, A = a • X + b • Y := by
  have hd := c.hd
  obtain ⟨H, f, hh, he⟩ := c.decompose (n := 1) (by omega) (by rwa [pow_one])
  have he : A = H + f 0 • Y := by simpa [singleWord] using he
  have hm : H ∈ S := by
    rw [← add_sub_cancel_right H (f 0 • Y), ← he]
    exact S.sub_mem ha (S.smul_mem _ c.hy)
  obtain ⟨a, rfl⟩ := c.proportional hh hm
  exact ⟨a, f 0, he⟩

end MPSTensor.WordGrowth.Corank.Chain
