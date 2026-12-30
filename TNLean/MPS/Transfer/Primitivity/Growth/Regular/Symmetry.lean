/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Conjugation
public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.PowerBasis
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Nilpotent
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# High-rank eigenmodes of conjugation

For a regular traceless unit, a conjugation eigenvector of rank
at least `D−1` comes from a scaling symmetry of the spectrum. Its
eigenvalue is a `D`th root of unity and it has no predecessor in
a generalized eigenvector chain.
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

variable {B H : (End F V)ˣ} {μ : F}

omit [Module.Finite F V] in
/-- Conjugation has no eigenvectors of eigenvalue zero. -/
theorem eigen_ne_zero (hx : X ≠ 0) (he : turn B X = μ • X) : μ ≠ 0 := by
  intro h
  exact hx (turn_injective B (by rw [he, h, zero_smul, map_zero]))

omit [Module.Finite F V] in
/-- Ranks are unchanged by an invertible left factor. -/
theorem rank_mul_unit (hu : IsUnit Y) (X : End F V) :
    finrank F (range (Y * X)) = finrank F (range X) := by
  have hi := (End.isUnit_iff Y).mp hu |>.1
  have hr := finrank_range_of_inj (f := Y.comp (range X).subtype)
    (fun _ _ h ↦ Subtype.ext (hi h))
  rw [range_comp, Submodule.range_subtype, ← range_comp] at hr
  exact hr

omit [Module.Finite F V] in
private theorem translate_mode (hh : turn B H.val = μ • H.val) (Z : End F V) :
    (H⁻¹).val * (turn B Z - μ • Z) = μ • diff B ((H⁻¹).val * Z) := by
  apply H.isUnit.mul_left_cancel
  rw [Units.mul_inv_cancel_left, mul_smul_comm, diff_apply, mul_sub,
    Units.mul_inv_cancel_left]
  have hh' := turn_mul B H.val ((H⁻¹).val * Z)
  rw [Units.mul_inv_cancel_left, hh, smul_mul_assoc] at hh'
  rw [smul_sub, ← hh']

/-- A high-rank eigenvector of conjugation for a regular traceless
unit has a root-of-unity eigenvalue and cannot be a shifted difference
at that eigenvalue. -/
theorem eigenmode [IsAlgClosed F] [CharZero F] (hd : 0 < finrank F V)
    (hb : IsRegular B.val) (ht : trace F V B.val = 0)
    (hx : X ≠ 0) (he : turn B X = μ • X) (hr : finrank F V - 1 ≤ finrank F (range X)) :
    μ ^ finrank F V = 1 ∧ X ∉ range (turn B - μ • 1) := by
  have hm := eigen_ne_zero hx he
  obtain ⟨v, hv⟩ := hb.cyclic
  obtain ⟨H, hh⟩ := hv.similarity hd rfl ht ((turn_eq_smul _).mp he) hm hr
  refine ⟨root_of_similarity B.isUnit H.isUnit hh, ?_⟩
  rintro ⟨Z, hz⟩
  have hh' := (turn_eq_smul B).mpr hh
  have hc : Commute ((H⁻¹).val * X) B.val := by
    have h := translate_mode hh' X
    rw [he, sub_self, mul_zero, eq_comm, smul_eq_zero] at h
    exact diff_eq_zero B |>.mp (h.resolve_left hm)
  have him : (H⁻¹).val * X ∈ range (sylvester (F := F) B.val B.val) := by
    rw [← range_diff]
    have h := translate_mode hh' Z
    change turn B Z - μ • Z = X at hz
    rw [hz] at h
    rw [h]
    exact Submodule.smul_mem _ _ (mem_range_self _ _)
  have hl := rank_loss_of_nilpotent hd B.isUnit ht hc (nilpotent_of_commutator hc him)
  rw [rank_mul_unit (H⁻¹).isUnit] at hl
  exact hl.not_ge hr

end MPSTensor.WordGrowth.Regular
