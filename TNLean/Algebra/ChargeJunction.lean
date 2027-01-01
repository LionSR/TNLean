/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeBulk
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Projective characters at an open shift junction

An endpoint of a product of two interval shifts carries the addition
carry. Commuting a third shift past it yields an associator. The irreducible
centralizer labels are then projective characters. This file calculates the
whole list, the twists and the mutual braiding in additive exponents with
denominator `n²`. For the physical patch and the centre interpretation see
the finite shift notes for TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

open LinearMap (BilinMap)

variable {L : Type*} [AddCommGroup L] {n : ℕ}

/-- A choice of representatives of the flux group, used to locate the carries. -/
structure FluxSection (n : ℕ) (L : Type*) [AddCommGroup L] where
  rep : Residues n L → L
  right_inv : ∀ a, residue n (rep a) = a
  zero : rep 0 = 0

namespace FluxSection

variable (σ : FluxSection n L) (c : BilinMap ℤ L ℤ)

/-- This is `n` times the carry, with no choice of division. -/
def jump (a b : Residues n L) : L := σ.rep a + σ.rep b - σ.rep (a + b)

theorem residue_jump (a b : Residues n L) : residue n (σ.jump a b) = 0 := by
  rw [jump, map_sub, map_add, σ.right_inv, σ.right_inv, σ.right_inv, sub_self]

private theorem pair_zero {x y : L} (hx : residue n x = 0) (hy : residue n y = 0) :
    (c x y : ZMod (n * n)) = 0 := by
  obtain ⟨u, rfl⟩ := (residue_eq_zero_iff n x).mp hx
  obtain ⟨v, rfl⟩ := (residue_eq_zero_iff n y).mp hy
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  refine ⟨c u v, ?_⟩
  rw [map_nsmul c, LinearMap.smul_apply, map_nsmul, ← mul_smul, nsmul_eq_mul]

/-- Associator read on the right end of a patch. In coordinates one uses
`c x y = x.winding · y.momentum`. -/
def associator (a b d : Residues n L) : ZMod (n * n) := c (σ.rep a) (σ.jump b d)

/-- The endpoint phase obeys the pentagon equation in additive notation. -/
theorem cocycle (a b d e : Residues n L) :
    σ.associator c a b d + σ.associator c a (b + d) e + σ.associator c b d e =
      σ.associator c (a + b) d e + σ.associator c a b (d + e) := by
  have h := pair_zero c (σ.residue_jump a b) (σ.residue_jump d e)
  rw [jump, map_sub c, map_add c, LinearMap.sub_apply, LinearMap.add_apply,
    Int.cast_sub, Int.cast_add, sub_eq_zero] at h
  unfold associator
  rw [← h]
  simp only [jump, map_sub, map_add, Int.cast_sub, Int.cast_add, add_assoc]
  ring

/-- With this symmetric carry the projective centralizer multiplier at flux
`a` is exactly the associator with first argument `a`. -/
def IsProjective (a : Residues n L) (χ : Residues n L → ZMod (n * n)) : Prop :=
  ∀ b d, χ b + χ d = χ (b + d) + σ.associator c a b d

/-- The projective character of the flux of `x`. Its argument is a time insertion. -/
def character (x : L) (b : Residues n L) : ZMod (n * n) :=
  (c.toQuadraticMap.polarBilin x (σ.rep b) : ZMod (n * n)) -
    c (σ.rep b) (σ.rep (residue n x))

private theorem reduced (x : L) : residue n (x - σ.rep (residue n x)) = 0 := by
  rw [map_sub, σ.right_inv, sub_self]

theorem isProjective_character (x : L) :
    σ.IsProjective c (residue n x) (σ.character c x) := by
  intro b d
  have he := pair_zero c.toQuadraticMap.polarBilin (σ.reduced x) (σ.residue_jump b d)
  simp only [character, associator, jump, map_sub, LinearMap.sub_apply,
    QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap, map_add,
    Int.cast_sub, Int.cast_add] at he ⊢
  linear_combination he

/-- The twist of this label is its diagonal projective character value. -/
theorem twist (x : L) :
    σ.character c x (residue n x) = (c.toQuadraticMap x : ZMod (n * n)) := by
  have he := pair_zero c (σ.reduced x) (σ.reduced x)
  simp only [character, map_sub, LinearMap.sub_apply, QuadraticMap.polarBilin_apply_apply,
    LinearMap.BilinMap.polar_toQuadraticMap, LinearMap.BilinMap.toQuadraticMap_apply,
    Int.cast_add, Int.cast_sub] at he ⊢
  linear_combination -he

/-- The product of the two character evaluations is the bulk pairing. -/
theorem mutual_phase (x y : L) :
    σ.character c x (residue n y) + σ.character c y (residue n x) =
      (c.toQuadraticMap.polarBilin x y : ZMod (n * n)) := by
  have he := pair_zero c.toQuadraticMap.polarBilin (σ.reduced x) (σ.reduced y)
  simp only [character, map_sub, LinearMap.sub_apply, QuadraticMap.polarBilin_apply_apply,
    LinearMap.BilinMap.polar_toQuadraticMap, Int.cast_add, Int.cast_sub] at he ⊢
  linear_combination -he

variable [c.toQuadraticMap.polarBilin.IsPerfPair]

/-- The flux and the projective character distinguish exactly the classes
modulo the square of the level. -/
theorem character_eq_iff (hn : n ≠ 0) (x y : L) :
    (residue n x = residue n y ∧ σ.character c x = σ.character c y) ↔
      residue (n * n) x = residue (n * n) y := by
  constructor
  · rintro ⟨hp, hc⟩
    have he (z : L) : (c.toQuadraticMap.polarBilin x z : ZMod (n * n)) =
        c.toQuadraticMap.polarBilin y z := by
      rw [← σ.mutual_phase, ← σ.mutual_phase, hp, hc]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact sub_eq_nsmul_of_polar_eq (by exact_mod_cast mul_ne_zero hn hn) he
  · intro h
    obtain ⟨z, rfl⟩ := (residue_eq_iff _ _ _).mp h
    have h₁ : residue n (y + (n * n) • z) = residue n y :=
      (residue_eq_iff _ _ _).mpr ⟨n • z, by rw [mul_smul]⟩
    refine ⟨h₁, funext fun b ↦ ?_⟩
    simp only [character, h₁, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply,
      nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero]

private theorem ordinary [Module.Free ℤ L] (hn : n ≠ 0)
    (f : Residues n L →+ ZMod (n * n)) :
    ∃ w, residue n w = 0 ∧
      ∀ z, (c.toQuadraticMap.polarBilin w z : ZMod (n * n)) = f (residue n z) := by
  let k := Int.castAddHom (ZMod (n * n))
  obtain ⟨v, hv⟩ := Module.projective_lifting_property k.toIntLinearMap
    (f.comp (residue n)).toIntLinearMap ZMod.intCast_surjective
  obtain ⟨w, hw⟩ := c.toQuadraticMap.polarBilin.toPerfPair.surjective v
  have he (z : L) : (c.toQuadraticMap.polarBilin w z : ZMod (n * n)) = f (residue n z) := by
    have hw' : c.toQuadraticMap.polarBilin w = v := hw
    rw [hw']
    exact LinearMap.congr_fun hv z
  refine ⟨w, ?_, he⟩
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hzero (z : L) : (c.toQuadraticMap.polarBilin w z : ZMod n) =
      c.toQuadraticMap.polarBilin 0 z := by
    have h := he (n • z)
    rw [(residue_eq_zero_iff _ _).mpr ⟨z, rfl⟩, map_zero f, map_nsmul, nsmul_eq_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul] at h
    rw [map_zero, LinearMap.zero_apply, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_mul_dvd_mul_left hn' h
  have h := sub_eq_nsmul_of_polar_eq hn' hzero
  rw [sub_zero] at h
  exact (residue_eq_zero_iff _ _).mpr h

/-- Every projective character at a specified flux comes from exactly one
bulk class. In particular there is no choice of extension data left to
recover the twists and pairings from the measured junction. -/
theorem existsUnique_bulk [Module.Free ℤ L] (hn : n ≠ 0) (a : Residues n L)
    (χ : Residues n L → ZMod (n * n)) (hχ : σ.IsProjective c a χ) :
    ∃! d : Residues (n * n) L, ∃ x, residue (n * n) x = d ∧
      residue n x = a ∧ σ.character c x = χ := by
  have hs := σ.isProjective_character c (σ.rep a)
  rw [σ.right_inv] at hs
  let f := AddMonoidHom.mk' (fun b ↦ χ b - σ.character c (σ.rep a) b) (by
    intro b d
    rw [sub_add_sub_comm, hχ b d, hs b d, add_sub_add_right_eq_sub])
  obtain ⟨w, hw, he⟩ := ordinary c hn f
  have hp : residue n (σ.rep a + w) = a := by rw [map_add, hw, σ.right_inv, add_zero]
  have hc : σ.character c (σ.rep a + w) = χ := by
    funext b
    have hb := he (σ.rep b)
    rw [σ.right_inv] at hb
    change _ = χ b - σ.character c (σ.rep a) b at hb
    rw [character, map_add, LinearMap.add_apply, Int.cast_add, hb, hp, character, σ.right_inv]
    ring
  refine ⟨_, ⟨_, rfl, hp, hc⟩, ?_⟩
  rintro _ ⟨y, rfl, hy, he'⟩
  exact (σ.character_eq_iff c hn _ _).mp ⟨hy.trans hp.symm, he'.trans hc.symm⟩

end FluxSection

end ChargeSpectrum
