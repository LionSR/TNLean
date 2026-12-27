/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.BareProjector
public import TNLean.PEPS.Examples.ColouredCurrent.Periods
public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledNonuniformParent

/-!
# Anisotropic bare sign representations

The two multiplicity pairs in the critical example for Schuch, Pérez-García
and Cirac, arXiv:1010.3732v3, Eq. (20) and Section III.C.2. These are
the actual edge-dependent alphabets of the labelled plaquette parent.
-/

@[expose] public section

noncomputable section

open Matrix TNLean.Network.DependentBondNetwork TNLean.PEPS.DependentBondNetwork

namespace TNLean.PEPS.ColouredCurrent.Anisotropic

/-- Horizontal multiplicities. The vertical ones are their sum and difference. -/
structure Weights where
  m : ℕ
  n : ℕ
  pos : 0 < n
  lt : n < m

variable (p : Weights) {L : ℕ} [NeZero L]

local notation "T" => TorusVertex L L
local notation "B" => TorusLabelledBond L L
local notation "tail" => torusLabelledBondTail (width := L) (height := L)
local notation "head" => torusLabelledBondHead (width := L) (height := L)

namespace Weights

/-- The vertical direction is `true`. -/
def even (d : Bool) : ℕ := if d then p.m + p.n else p.m

def odd (d : Bool) : ℕ := if d then p.m - p.n else p.n

theorem even_pos (d : Bool) : 0 < p.even d := by
  have := p.lt
  unfold even
  split <;> omega

theorem odd_pos (d : Bool) : 0 < p.odd d := by
  have := p.lt
  have := p.pos
  unfold odd
  split <;> omega

abbrev Letter (d : Bool) := Fin (p.even d) ⊕ Fin (p.odd d)

abbrev D (e : B) := p.Letter e.2

def parity (d : Bool) : p.Letter d → ZMod 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

theorem parity_onto (d : Bool) : Function.Surjective (p.parity d) := by
  intro i
  fin_cases i
  · exact ⟨Sum.inl ⟨0, p.even_pos d⟩, rfl⟩
  · exact ⟨Sum.inr ⟨0, p.odd_pos d⟩, rfl⟩

/-- The two diagonal character representations, one for each direction. -/
def U (e : B) : Cyclic 2 →* Matrix (p.D e) (p.D e) ℂ := bondRep (p.parity e.2)

omit [NeZero L] in
theorem semiRegular_U (e : B) :
    Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp (p.U e)) :=
  semiRegular _ (p.parity_onto e.2)

abbrev Phys (u : T) := LocalConfig tail head p.D u

/-- The bare average with the native physical incidence basis. -/
abbrev tensor (u : T) : p.Phys u → p.Phys u → ℂ :=
  DependentBondNetwork.averagingSite tail head p.D p.U u

theorem isGIsometric_tensor (u : T) :
    IsGIsometric (incidentRepresentation tail head p.D p.U u)
      (localSiteMap tail head p.D p.tensor u) := by
  refine ⟨DependentBondNetwork.isGInjective_averagingSite _ _ _ _ _, 1, zero_lt_one, ?_⟩
  intro x hx y hy
  let ρ := incidentRepresentation tail head p.D p.U u
  rw [show localSiteMap tail head p.D p.tensor u = ρ.averageMap from
    localSiteMap_averagingSite _ _ _ _ _, ρ.averageMap_id x hx, ρ.averageMap_id y hy]
  simp

/-- The record at one site in top, right, bottom, left order. -/
def tuple (u : T) :
    p.Phys u ≃ p.Letter true × p.Letter false × p.Letter true × p.Letter false where
  toFun x := (x (torusIncidentEndpoint u (true,true)), x (torusIncidentEndpoint u (false,false)),
    x (torusIncidentEndpoint u (true,false)), x (torusIncidentEndpoint u (false,true)))
  invFun z i :=
    (match i.val.1.2, i.val.2 with
     | true, true => z.1
     | false, false => z.2.1
     | true, false => z.2.2.1
     | false, true => z.2.2.2 : p.Letter i.val.1.2)
  left_inv x := by
    funext i
    obtain ⟨⟨d,b⟩,rfl⟩ := (torusIncidentEndpointEquiv u).symm.surjective i
    cases d <;> cases b <;> rfl
  right_inv _ := rfl

def flux (u : T) (x : p.Phys u) : ZMod 2 :=
  let z := p.tuple u x
  p.parity true z.1 - p.parity false z.2.1 - p.parity true z.2.2.1 + p.parity false z.2.2.2

private theorem action (u : T) (g : Cyclic 2) (x y : p.Phys u) :
    incidentMatrix tail head p.D p.U u g x y =
      if x = y then phase g (p.flux u x) else 0 := by
  have entry (e : B) (g : Cyclic 2) (i j : p.D e) :
      p.U e g i j = if i = j then phase g (p.parity e.2 i) else 0 := by
    rw [U, bondRep_apply, diagonal_apply]
  rw [incidentMatrix]
  by_cases h : x = y
  · subst y
    simp only [entry, ite_true]
    rw [← Equiv.prod_comp (torusIncidentEndpointEquiv u).symm, Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, torusIncidentEndpointEquiv, Equiv.coe_fn_symm_mk,
      torusIncidentEndpoint, phase_inv, flux, tuple, Equiv.coe_fn_mk,
      sub_eq_add_neg, phase_add, ite_true, Bool.false_eq_true, ite_false]
    ring
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [entry, hi, Ne.symm hi])

/-- The physical site projector retains exactly the even records. -/
theorem tensor_apply (u : T) (x y : p.Phys u) :
    p.tensor u x y = if p.flux u y = 0 ∧ x = y then 1 else 0 := by
  rw [tensor, DependentBondNetwork.averagingSite_apply]
  simp only [action]
  by_cases h : x = y
  · subst y
    have hc : Fintype.card (Cyclic 2) = 2 :=
      (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card _)
    norm_num [sum_phase, hc, mul_ite]
  · simp [h, Ne.symm h]

/-- The smallest positive horizontal multiplicities with unequal parity counts. -/
def smallest : Weights := ⟨2, 1, by decide, by decide⟩

/-- Projector rank in the actual incidence basis. -/
theorem rank_tensor (u : T) :
    (LinearMap.toMatrix' (localSiteMap tail head p.D p.tensor u)).rank =
      Fintype.card {x : p.Phys u // p.flux u x = 0} := by
  classical
  have hd : LinearMap.toMatrix' (localSiteMap tail head p.D p.tensor u) =
      diagonal (fun x ↦ if p.flux u x = 0 then (1 : ℂ) else 0) := by
    change LinearMap.toMatrix' (Matrix.mulVecLin (Matrix.of fun s η ↦ p.tensor u η s)) = _
    rw [Matrix.toMatrix'_mulVecLin]
    ext i j
    rw [Matrix.of_apply, tensor_apply, diagonal_apply]
    split_ifs <;> grind
  rw [hd, Matrix.rank_diagonal]
  simp [Fintype.card_subtype]

/-- The physical rank is 74 inside a basis of 144 records. -/
theorem rank_smallest (u : T) :
    (LinearMap.toMatrix' (localSiteMap tail head smallest.D smallest.tensor u)).rank = 74 := by
  let P (z : smallest.Letter true × smallest.Letter false ×
      smallest.Letter true × smallest.Letter false) : Prop :=
    smallest.parity true z.1 - smallest.parity false z.2.1 -
      smallest.parity true z.2.2.1 + smallest.parity false z.2.2.2 = 0
  rw [rank_tensor, Fintype.card_congr ((smallest.tuple u).subtypeEquiv
    (p := fun x ↦ smallest.flux u x = 0) (q := P) (fun _ ↦ Iff.rfl))]
  decide

end Weights
end TNLean.PEPS.ColouredCurrent.Anisotropic
