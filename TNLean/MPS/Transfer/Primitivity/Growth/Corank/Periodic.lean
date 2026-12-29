/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.Plane
public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.Returns
public import Mathlib.Data.Nat.ModEq

/-!
# Periodicity forced by vanishing trace

The two possible displacements are `1` and `1−D`. The only extra
displacement `3−D`, from the penultimate column to the second vector,
requires even dimension. Every word therefore shifts degrees by its
length, modulo `D` in odd dimension and modulo two in even dimension.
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

variable (hz : S ^ (D * (D - 1) + 1) ≤ ker (trace F V)) {p : ℕ}

include hz

/-- Every letter advances the same residue class. The functional
form makes the statement stable under linear combinations. -/
theorem advance (hp : p ∣ D) (hp' : p = 2 ∨ Odd D)
    (ha : A ∈ S) {i : ℕ} (hi : i < D) (f : Dual F V)
    (hf : ∀ j < D, j ≡ i + 1 [MOD p] → f (c.e j) = 0) : f (A (c.e i)) = 0 := by
  have hd := c.hd
  have hs : f (c.e (i + 1)) = 0 := by
    by_cases h : i + 1 < D
    · exact hf _ h (Nat.ModEq.refl _)
    rw [c.vanish (by omega : D ≤ i + 1), map_zero]
  have hy : f (Y (c.e i)) = 0 := by
    by_cases h : i + 2 < D
    · obtain ⟨a, he⟩ := c.weighted_step hz h
      rw [he, map_smul, hs, smul_zero]
    rcases show i = D - 1 ∨ i = D - 2 by omega with hi' | hi'
    · rw [hi', c.reset]
      exact hf 0 (by omega) (by rw [show i + 1 = D by omega]
                                exact (Nat.modEq_zero_iff_dvd.mpr hp).symm)
    have he : i + 1 = D - 1 := by omega
    rw [hi', ← w, c.last_pair hz, map_add, map_smul, map_smul, ← he, hs, smul_zero, add_zero]
    rcases hp' with rfl | ho
    · have h : 1 ≡ i + 1 [MOD 2] := by
        unfold Nat.ModEq
        have := Nat.mod_eq_zero_of_dvd hp
        omega
      rw [hf 1 (by omega) h, smul_zero]
    rw [c.second_zero_of_odd hz ho, zero_smul]
  obtain ⟨a, b, rfl⟩ := c.plane ha
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, c.step, map_add,
    map_smul, map_smul, hs, hy, smul_zero, smul_zero, add_zero]

/-- The residue obstruction at any word length. -/
theorem degree (hp : p ∣ D) (hp' : p = 2 ∨ Odd D)
    (ha : A ∈ S ^ n) {i j : ℕ} (hi : i < D) (hj : j < D)
    (hne : ¬ j ≡ i + n [MOD p]) : c.p j (A (c.e i)) = 0 := by
  induction n generalizing i A with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span] at ha
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have h : j ≠ i := fun he ↦ hne (by rw [he, add_zero])
    rw [LinearMap.smul_apply, one_apply_eq_self, map_smul, c.coord hj, ite_eq_right h,
      smul_zero]
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun B hb C hc ↦ ?_) ?_
    · apply c.advance hz hp hp' hc hi ((c.p j).comp B)
      intro k hk he
      apply ih hb hk
      intro h
      apply hne
      rw [show i + (n + 1) = i + 1 + n by omega]
      exact h.trans (he.add_right _)
    · intro B C hb hc
      rw [LinearMap.add_apply, map_add, hb, hc, add_zero]

include c in
/-- Vanishing trace at the target length contradicts a full power. -/
theorem not_full (n : ℕ) : S ^ n ≠ ⊤ := by
  intro he
  have hd := c.hd
  obtain ⟨p, hp, hp', h2⟩ : ∃ p, p ∣ D ∧ (p = 2 ∨ Odd D) ∧ 2 ≤ p := by
    rcases Nat.even_or_odd D with hev | ho
    · exact ⟨2, even_iff_two_dvd.mp hev, .inl rfl, le_rfl⟩
    exact ⟨D, dvd_refl _, .inr ho, by omega⟩
  have hall (j : ℕ) (hj : j < D) : j ≡ 0 + n [MOD p] := by
    by_contra hn
    have hm : (c.p 0).smulRight (c.e j) ∈ S ^ n := by rw [he]; exact Submodule.mem_top
    have ht := c.degree hz hp hp' hm (by omega) hj hn
    simp [smulRight_apply, c.coord (by omega : 0 < D), c.coord hj] at ht
  have h := (hall 0 (by omega)).trans (hall 1 (by omega)).symm
  exact Nat.zero_ne_one (h.eq_of_lt_of_lt (by omega) (by omega))

end MPSTensor.WordGrowth.Corank.Chain
