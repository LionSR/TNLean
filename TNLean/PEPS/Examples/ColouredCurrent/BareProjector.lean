/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Characters
public import TNLean.PEPS.Injectivity.SemiRegular.TorusSemiRegularStateNorm
import TNLean.PEPS.Injectivity.GInjective.GIsometricSupportCoordinates
import QICLean.Representation.Character.SemiRegularGroupAlgebra

/-!
# Bare cyclic group projectors

Schuch, Pérez-García and Cirac, arXiv:1010.3732v3, Eq. (20) and Section III.C.2.
Only the averaging normalization is included. Repeated charges survive as
distinct physical records. No multiplicity-dependent filters occur on the legs.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace TNLean.PEPS.ColouredCurrent

variable {q : ℕ} [NeZero q] {V : Type*} [Fintype V] [DecidableEq V]
  (a : V → ZMod q)

/-- Four leg labels in top, right, bottom, left order. -/
abbrev Legs (V : Type*) := V × V × V × V

/-- The oriented charge in the torus leg representation. -/
def divergence (c : Legs V) : ZMod q := a c.1 - a c.2.1 - a c.2.2.1 + a c.2.2.2

/-- Having a label of every charge is sufficient for semi-regularity. -/
theorem semiRegular (ha : Function.Surjective a) :
    Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (bondRep a)) := by
  apply Representation.isSemiRegular_of_linearIndependent
  let E : Matrix V V ℂ ≃ₐ[ℂ] Module.End ℂ (V → ℂ) := Matrix.toLinAlgEquiv'
  exact (linearIndependent_bondRep a ha).map' E.toLinearEquiv.toLinearMap E.toLinearEquiv.ker

theorem leg_action (g : Cyclic q) (c d : Legs V) :
    torusLegMatrix (bondRep a) g c d =
      if c = d then phase g (divergence a c) else 0 := by
  obtain ⟨t,r,b,l⟩ := c
  obtain ⟨t',r',b',l'⟩ := d
  change torusLegKernel _ _ _ _ = _
  rw [torusLegKernel_apply]
  simp only [bondRep_apply, diagonal_apply, Prod.mk.injEq, divergence, sub_eq_add_neg,
    phase_add, phase_inv]
  split_ifs <;> simp_all

theorem averagingSite_entry (c d : Legs V) :
    averagingSite (bondRep a) c.1 c.2.1 c.2.2.1 c.2.2.2 d =
      if divergence a c = 0 ∧ c = d then 1 else 0 := by
  rw [averagingSite_apply]
  simp only [leg_action]
  by_cases h : d = c
  · subst d
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hcard : Fintype.card (Cyclic q) = q :=
      (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card _)
    simp [sum_phase, hcard, hq, mul_ite]
  · simp [h, Ne.symm h]

variable {d : ℕ} (e : Legs V ≃ Fin d)

/-- The native averaging tensor in numbered physical coordinates. -/
def site (t r b l : V) (i : Fin d) : ℂ :=
  averagingSite (bondRep a) t r b l (e.symm i)

theorem site_apply (c : Legs V) (i : Fin d) :
    site a e c.1 c.2.1 c.2.2.1 c.2.2.2 i =
      if divergence a c = 0 ∧ e c = i then 1 else 0 := by
  simp only [site, averagingSite_entry, Equiv.eq_symm_apply]

/-- The bare projector is isometric on the invariant virtual subspace. -/
theorem isGIsometric_site :
    IsGIsometric (torusLegRep (bondRep a)) (siteMap (site a e)) :=
  (isGIsometric_averagingSite (bondRep a)).of_coordinateEquiv
    (Equiv.refl _) e.symm (fun _ _ ↦ rfl) fun x ↦ by ext s; simp [siteMap_apply, site]

/-- The rank is exactly the number of permitted four-leg records. -/
theorem rank_average :
    (LinearMap.toMatrix' (siteMap (averagingSite (bondRep a)))).rank =
      Fintype.card {c : Legs V // divergence a c = 0} := by
  classical
  have he : LinearMap.toMatrix' (siteMap (averagingSite (bondRep a))) =
      diagonal (fun c ↦ if divergence a c = 0 then (1 : ℂ) else 0) := by
    ext i j
    rw [toMatrix_siteMap_regular]
    change averagingSite (bondRep a) j.1 j.2.1 j.2.2.1 j.2.2.2 i = _
    rw [averagingSite_entry, diagonal_apply]
    split_ifs <;> grind
  rw [he, Matrix.rank_diagonal]
  simp [Fintype.card_subtype]

end TNLean.PEPS.ColouredCurrent
