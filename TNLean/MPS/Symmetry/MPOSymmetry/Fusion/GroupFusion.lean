/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.Associator
public import TNLean.MPS.Operator.Fusion.MPOSymmetry
public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.GroupFusionAlgebra

/-!
# Group fusion algebras from exact group representations

A family of matrix product operator tensors indexed by a finite group whose periodic operators
multiply as the group, `O_g O_h = O_{gh}` at every positive length, is a fusion algebra with the
group fusion rule `N_{gh}^k = δ_{k, gh}`, and every label is invertible with inverse `g⁻¹`.
Only the operator law is used; normality of the tensors, the other clause of
`MPOTensor.GroupFamily.IsNormalRepresentation`, is not needed. When the unit operator is the
identity at a positive length `L`, the periodic operators extend canonically to unital ring
homomorphisms from Mathlib's `MonoidAlgebra ℤ G` and from `(groupFusionRing G).Carrier`.

## Main statements

* `MPOTensor.GroupFamily.isMPOFusionAlgebra`: the group fusion rules from the operator law.
* `MPOTensor.GroupFamily.IsNormalRepresentation.isMPOFusionAlgebra`: the same for a normal
  representation.
* `MPOTensor.GroupFamily.mpoMonoidAlgebraHom`, `MPOTensor.GroupFamily.mpoFusionRingHom`:
  periodic operator homomorphisms from `MonoidAlgebra ℤ G` and `(groupFusionRing G).Carrier`
  when `O_1 = 1`.

## References

* J. Garre-Rubio, L. Lootens, A. Molnár, *Classifying phases protected by matrix product
  operator symmetries using matrix product states*, arXiv:2203.12563, `REsubmission.tex`,
  line 660 (the fusion ring of a group, `O_g O_h = O_{gh}`).
-/

@[expose] public section

namespace MPOTensor.GroupFamily

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- **The group fusion rules.** A group family whose periodic operators satisfy
`O_g O_h = O_{gh}` at every positive length is a fusion algebra with structure constants
`N_{gh}^k = δ_{k, gh}`.

Source: arXiv:2203.12563, line 660 (the fusion ring of a group). -/
theorem isMPOFusionAlgebra (F : GroupFamily G (Fin d))
    (hmul : ∀ g h N, 0 < N →
      mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N) :
    IsMPOFusionAlgebra F.tensor fun a b c ↦ if c = a * b then 1 else 0 := by
  intro a b L hL
  rw [hmul a b L hL]
  simp [ite_smul]

/-- A normal representation of a finite group satisfies the group fusion rules.

Source: arXiv:2203.12563, line 660. -/
theorem IsNormalRepresentation.isMPOFusionAlgebra {F : GroupFamily G (Fin d)}
    (hF : F.IsNormalRepresentation) :
    IsMPOFusionAlgebra F.tensor fun a b c ↦ if c = a * b then 1 else 0 :=
  F.isMPOFusionAlgebra hF.operator_mul

omit [Fintype G] [DecidableEq G] in
/-- When the periodic operators of a group family satisfy `O_g O_h = O_{gh}` and `O_1 = 1` at a
positive chain length `L`, they extend canonically to a unital ring homomorphism from Mathlib's
group ring `MonoidAlgebra ℤ G`. Source: arXiv:2203.12563, line 660. -/
noncomputable def mpoMonoidAlgebraHom (F : GroupFamily G (Fin d))
    (hmul : ∀ g h N, 0 < N →
      mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N)
    {L : ℕ} (hL : 0 < L) (h1 : mpo (F.tensor 1) L = 1) :
    MonoidAlgebra ℤ G →+* Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ :=
  (monoidAlgebraRingHomEquivMonoidHom G _).symm
    { toFun := fun g ↦ mpo (F.tensor g) L
      map_one' := h1
      map_mul' := fun g h ↦ (hmul g h L hL).symm }

omit [Fintype G] [DecidableEq G] in
@[simp]
theorem mpoMonoidAlgebraHom_single_one (F : GroupFamily G (Fin d))
    (hmul : ∀ g h N, 0 < N →
      mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N)
    {L : ℕ} (hL : 0 < L) (h1 : mpo (F.tensor 1) L = 1) (g : G) :
    F.mpoMonoidAlgebraHom hmul hL h1 (MonoidAlgebra.single g 1) = mpo (F.tensor g) L := by
  simp [mpoMonoidAlgebraHom, monoidAlgebraRingHomEquivMonoidHom]

/-- Periodic operator ring homomorphism out of the integer group fusion ring
`(groupFusionRing G).Carrier`, factoring through `groupFusionRingEquiv G` and
`mpoMonoidAlgebraHom`. Source: arXiv:2203.12563, line 660. -/
noncomputable def mpoFusionRingHom (F : GroupFamily G (Fin d))
    (hmul : ∀ g h N, 0 < N →
      mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N)
    {L : ℕ} (hL : 0 < L) (h1 : mpo (F.tensor 1) L = 1) :
    (groupFusionRing G).Carrier →+* Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ :=
  (F.mpoMonoidAlgebraHom hmul hL h1).comp (groupFusionRingEquiv G).toRingHom

@[simp]
theorem mpoFusionRingHom_basis (F : GroupFamily G (Fin d))
    (hmul : ∀ g h N, 0 < N →
      mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N)
    {L : ℕ} (hL : 0 < L) (h1 : mpo (F.tensor 1) L = 1) (g : G) :
    F.mpoFusionRingHom hmul hL h1 ((groupFusionRing G).basis g) = mpo (F.tensor g) L := by
  simp [mpoFusionRingHom]

end MPOTensor.GroupFamily
