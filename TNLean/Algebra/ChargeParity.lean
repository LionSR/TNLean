/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeSpin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# What spin parity leaves undetermined

For fixed discrete positive energy, two perfect self-dual spin forms have the
same parity precisely when one is obtained by reversing the sign of the other
on an orthogonal integral summand. The summand may be the whole lattice or zero.
The proof factors an isometry congruent to the identity modulo two using rigidity
at level four. This is the residual ambiguity in the shift problem of TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

variable {L : Type*} [AddCommGroup L] {Q : QuadraticMap ℤ L ℝ} {s t : QuadraticMap ℤ L ℤ}

/-- An integral direct sum orthogonal for both the energy and the spin,
with the second spin negated precisely on the second summand. -/
def IsPartialFlip (Q : QuadraticMap ℤ L ℝ) (s t : QuadraticMap ℤ L ℤ) : Prop :=
  ∃ P N : AddSubgroup L, IsCompl P N ∧ ∀ x ∈ P, ∀ y ∈ N,
    Q (x + y) = Q x + Q y ∧ s (x + y) = s x + s y ∧ t (x + y) = s x - s y

/-- A discrete energy isometry acting trivially modulo two squares to the identity. -/
theorem involutive_of_even (hpos : Q.PosDef) (hw : WellFounded fun x y ↦ Q x < Q y)
    (e : L →+ L) (he : ∀ x, Q x = Q (e x)) (hc : ∀ x, ∃ z, e x - x = 2 • z) :
    Function.Involutive e := by
  refine IsLevelSpectrum.fixed_of_congruent (n := 4) (by decide) hpos hw (e.comp e)
    (fun x ↦ (he x).trans (he _)) ?_
  intro x
  obtain ⟨z, hz⟩ := hc x
  obtain ⟨u, hu⟩ := hc z
  refine ⟨z + u, ?_⟩
  change e (e x) - x = 4 • (z + u)
  rw [sub_eq_iff_eq_add.mp hz, map_add, map_nsmul, sub_eq_iff_eq_add.mp hz,
    sub_eq_iff_eq_add.mp hu]
  abel

private theorem twice_eq_zero (hpos : Q.PosDef) {x : L} (hx : x + x = 0) : x = 0 := by
  apply hpos.anisotropic
  apply (nsmul_right_inj (by decide : 4 ≠ 0)).mp
  rw [← Q.map_add_self, hx, map_zero, smul_zero]

private theorem isCompl_of_even (hpos : Q.PosDef) (e : L →+ L) (hi : Function.Involutive e)
    (hc : ∀ x, ∃ z, e x - x = 2 • z) :
    IsCompl (e.eqLocus (AddMonoidHom.id L)) (e.eqLocus (-AddMonoidHom.id L)) := by
  refine ⟨AddSubgroup.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro x hx hy
    change e x = x at hx
    change e x = -x at hy
    exact twice_eq_zero hpos (add_eq_zero_iff_eq_neg.mpr (hx.symm.trans hy))
  · rw [AddSubgroup.eq_top_iff']
    intro x
    obtain ⟨z, hz⟩ := hc x
    have hz' : e z = -z := by
      rw [← add_eq_zero_iff_eq_neg]
      apply twice_eq_zero hpos
      rw [← two_nsmul, smul_add, ← map_nsmul, ← hz, map_sub, hi x]
      abel
    refine AddSubgroup.mem_sup.mpr ⟨x + z, ?_, -z, ?_, add_neg_cancel_right x z⟩
    · change e (x + z) = x + z
      rw [map_add, hz', sub_eq_iff_eq_add.mp hz, two_nsmul]
      abel
    · change e (-z) = - -z
      rw [map_neg, hz']

private theorem split_spin (e : L →+ L)
    (hb : ∀ x y, s.polarBilin (e x) y = t.polarBilin x y)
    {x y : L} (hx : e x = x) (hy : e y = -y) :
    s (x + y) = s x + s y ∧ t (x + y) = s x - s y := by
  have h₁ := hb x y
  have h₂ := hb y x
  have h₃ := hb x x
  have h₄ := hb y y
  simp only [hx, hy, QuadraticMap.polarBilin_apply_apply, s.polar_neg_left,
    QuadraticMap.polar_comm s y x, QuadraticMap.polar_comm t y x, s.polar_self,
    t.polar_self, two_nsmul] at h₁ h₂ h₃ h₄
  rw [QuadraticMap.map_add s, QuadraticMap.map_add t]
  omega

/-- The ambiguity of spin parity for a fixed energy lattice is exactly a sign
change on an orthogonally split integral factor. -/
theorem isPartialFlip_iff (hpos : Q.PosDef) (hw : WellFounded fun x y ↦ Q x < Q y)
    [s.polarBilin.IsPerfPair] [t.polarBilin.IsPerfPair]
    (hs : IsSelfDual Q s) (ht : IsSelfDual Q t) :
    IsPartialFlip Q s t ↔ ∀ x, (s x : ZMod 2) = t x := by
  constructor
  · rintro ⟨P, N, hc, hf⟩ z
    have hz : z ∈ P ⊔ N := hc.sup_eq_top.symm ▸ AddSubgroup.mem_top z
    obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.mp hz
    obtain ⟨_, h₁, h₂⟩ := hf x hx y hy
    rw [h₁, h₂, ← sub_eq_zero, ← Int.cast_sub]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
    exact ⟨s y, by simp; omega⟩
  intro h
  let e := (dualTransport t s (AddEquiv.refl L)).toAddEquiv.toAddMonoidHom
  have hb (x y : L) : s.polarBilin (e x) y = t.polarBilin x y :=
    polar_dualTransport t s (AddEquiv.refl L) x y
  have he (x : L) : Q x = Q (e x) :=
    ht.energy_eq hs (AddEquiv.refl L) (fun _ ↦ rfl) (hb x)
  have hc (x : L) : ∃ z, e x - x = 2 • z := by
    apply sub_eq_nsmul_of_polar_eq (n := 2) (s := s) (by decide)
    intro y
    rw [hb]
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Int.cast_sub, h]
  refine ⟨_, _, isCompl_of_even hpos e (involutive_of_even hpos hw e he hc) hc, ?_⟩
  intro x hx y hy
  change e x = x at hx
  change e y = -y at hy
  refine ⟨?_, split_spin e hb hx hy⟩
  have eq := he (x + y)
  rw [map_add e, hx, hy, QuadraticMap.map_add Q x y, QuadraticMap.map_add Q x (-y),
    Q.map_neg, Q.polar_neg_right] at eq
  rw [QuadraticMap.map_add Q x y]
  linarith

end ChargeSpectrum
