/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Representation.SO3ProjectiveCohomology
public import TNLean.MPS.Examples.AKLT.AKLTRotation

/-!
# Continuous `SO(3)` projective representation and SPT phase of the AKLT tensor

This module applies the generic `SU(2) → SO(3)` and `SU(D) → PU(D)` covering-space lifting and
projective-sign theory from `QICLean.Representation.SO3ProjectiveCohomology` to the spin-1 AKLT
tensor (`akltCartesian`, arXiv:2011.12127, Section III.A, line 1159).

The virtual spin-`½` action `akltVirtualSO3Rep : SO(3) →* PU(2)` sending `R(U) ↦ [U]` is
continuous, intertwines the defining physical `SO(3)` action on `akltCartesian` uniquely up to a
scalar phase, lifts to `id : SU(2) →* SU(2)`, and carries the unique nontrivial topological
lifting-obstruction sign `ε(akltVirtualSO3Rep) = -1`. Consequently, it admits no continuous linear
lift `SO(3) →* U(2)`, whereas `akltVirtualSO3Rep ⊗ akltVirtualSO3Rep` has sign `+1` and lifts
continuously to `SO(3) →* U(4)`.

## Main definitions

* `MPSTensor.akltVirtualSO3Rep`: continuous virtual spin-`½` projective representation
  `SO(3) →* PU(2)` of the AKLT tensor (`R(U) ↦ [U]`).

## Main statements

* `MPSTensor.akltVirtualSO3Rep_intertwines` and `MPSTensor.eq_akltVirtualSO3Rep_of_intertwines`:
  every representative `V ∈ U(2)` of `akltVirtualSO3Rep R` intertwines `so3DefiningRep R` on
  `akltCartesian`, and conversely.
* `MPSTensor.so3ProjectiveSign_akltVirtualSO3Rep`: the AKLT virtual spin-`½` representation has
  topological lifting sign `-1`.
* `MPSTensor.akltVirtualSO3Rep_not_continuous_linearizable`: `akltVirtualSO3Rep` does not lift
  continuously to `SO(3) →* U(2)`.
* `MPSTensor.akltVirtualSO3Rep_order_two`: `akltVirtualSO3Rep ⊗ akltVirtualSO3Rep` has sign `+1`
  and lifts continuously to `SO(3) →* U(4)`.

## References

* J. I. Cirac, D. Pérez-García, N. Schuch, F. Verstraete, *Matrix product states and projected
  entangled pair states: Concepts, symmetries, theorems*, arXiv:2011.12127, Section III.A,
  lines 1158–1160.
-/

@[expose] public section

noncomputable section

open SpinCover

namespace MPSTensor

local notation "SU" D:max => Matrix.specialUnitaryGroup (Fin D) ℂ
local notation "UGroup" D:max => Matrix.unitaryGroup (Fin D) ℂ
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "PU" D:max => SpinCover.ProjectiveUnitaryGroup D

/-! ### The AKLT virtual spin-`½` representation and its nontrivial `SO(3)` phase -/

/-- The virtual spin-`½` projective representation `SO(3) →* PU(2)` of `akltCartesian`, sending
`R(U) ↦ [U]` (arXiv:2011.12127, Section III.A, line 1159). -/
def akltVirtualSO3Rep : SO3 →* PU 2 := descendFromSU2 (suToPU 2)
  ((mem_ker_suToPU_iff negOneSU2).mpr ⟨-1, by simp [negOneSU2], by norm_num⟩)

/-- Evaluating `akltVirtualSO3Rep` on `R(U)` recovers `[U] ∈ PU(2)`. -/
theorem akltVirtualSO3Rep_spinHalfCoverSO3 (U : SU 2) :
    akltVirtualSO3Rep (SpinCover.spinHalfCoverSO3 U) = suToPU 2 U := descendFromSU2_comp _ _ U

/-- `akltVirtualSO3Rep : SO(3) →* PU(2)` is continuous. -/
theorem continuous_akltVirtualSO3Rep : Continuous akltVirtualSO3Rep :=
  continuous_descendFromSU2 _ _ (continuous_suToPU 2)

/-- Every representative `V ∈ U(2)` of `akltVirtualSO3Rep R` intertwines `so3DefiningRep R` on
`akltCartesian`: `∑_j R_{ij} σ_j = Vᴴ σ_i V` (arXiv:2011.12127, Section III.A, line 1159). -/
theorem akltVirtualSO3Rep_intertwines (R : SO3) (V : UGroup 2)
    (hV : QuotientGroup.mk V = akltVirtualSO3Rep R) (i : Fin 3) :
    twistedTensor akltCartesian so3DefiningRep R i =
      star (V : Matrix (Fin 2) (Fin 2) ℂ) * akltCartesian i * (V : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨U, rfl⟩ := SpinCover.spinHalfCoverSO3_surjective R
  obtain ⟨c, hVU⟩ := exists_circle_smul_of_quotient_eq (U := suToU 2 U) (V := V)
    ((akltVirtualSO3Rep_spinHalfCoverSO3 U).symm.trans hV.symm)
  have hU_eq : twistedTensor akltCartesian so3DefiningRep (SpinCover.spinHalfCoverSO3 U) i =
      star U.val * akltCartesian i * U.val := by
    simp only [twistedTensor, so3DefiningRep_apply, SpinCover.spinHalfCoverSO3_coe_map,
      akltCartesian_apply]
    have hc' := SpinCover.pauli_conj_eq (SpinCover.su2ToGL U.val U.property)⁻¹ i
    rw [su2ToGL_inv_eq_star, inv_inv, SpinCover.su2ToGL_coe] at hc'; rw [hc']
    exact Finset.sum_congr rfl fun j _ => by rw [SpinCover.pauliConjAd_swap]
  rw [hU_eq, show (V : Matrix (Fin 2) (Fin 2) ℂ) = (c : ℂ) • U.val from hVU, star_smul,
    Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero c), one_smul]

/-- Uniqueness: any unitary `V ∈ U(2)` intertwining `so3DefiningRep R` on `akltCartesian` lies in
`akltVirtualSO3Rep R`. -/
theorem eq_akltVirtualSO3Rep_of_intertwines (R : SO3) (V : UGroup 2)
    (hV : ∀ i : Fin 3, twistedTensor akltCartesian so3DefiningRep R i =
      star (V : Matrix (Fin 2) (Fin 2) ℂ) * akltCartesian i * (V : Matrix (Fin 2) (Fin 2) ℂ)) :
    QuotientGroup.mk V = akltVirtualSO3Rep R := by
  obtain ⟨U, rfl⟩ := SpinCover.spinHalfCoverSO3_surjective R
  rw [akltVirtualSO3Rep_spinHalfCoverSO3]
  have hU := akltVirtualSO3Rep_intertwines (SpinCover.spinHalfCoverSO3 U) (suToU 2 U)
    (akltVirtualSO3Rep_spinHalfCoverSO3 U).symm
  have hsc : (V * (suToU 2 U)⁻¹).val = (V * (suToU 2 U)⁻¹).val 0 0 • 1 :=
    commutes_pauli_imp_scalar fun i : Fin 3 => by
      have hi : star V.val * SpinCover.pauli i * V.val = star U.val * SpinCover.pauli i * U.val :=
          by
        simpa [akltCartesian, suToU] using (hV i).symm.trans (hU i)
      have h1 := congrArg (V.val * · * star U.val) hi
      rw [← Matrix.mul_assoc V.val, ← Matrix.mul_assoc V.val, V.property.2, Matrix.one_mul] at h1
      change (V.val * star U.val) * SpinCover.pauli i = SpinCover.pauli i * (V.val * star U.val)
      simpa only [Matrix.mul_assoc, U.property.1.2, Matrix.mul_one] using h1.symm
  exact (QuotientGroup.eq.mpr ((mem_center_unitaryGroup_iff _).mpr
    ⟨⟨(V * (suToU 2 U)⁻¹).val 0 0, mem_sphere_zero_iff_norm.mpr (unitary_smul_one_norm hsc)⟩, by
      have hVeq : V.val = (V * (suToU 2 U)⁻¹).val 0 0 • U.val := by
        simpa [suToU, Matrix.mul_assoc, U.property.1.1] using congrArg (· * U.val) hsc
      change star U.val * V.val = _; rw [hVeq, Matrix.mul_smul, U.property.1.1]⟩)).symm

/-- The unique continuous `SU(2)` lift of `akltVirtualSO3Rep` is `id : SU(2) →* SU(2)`. -/
theorem so3ProjectiveLift_akltVirtualSO3Rep :
    so3ProjectiveLift akltVirtualSO3Rep continuous_akltVirtualSO3Rep = MonoidHom.id (SU 2) :=
  (so3ProjectiveLift_unique akltVirtualSO3Rep continuous_akltVirtualSO3Rep continuous_id
    fun U => (akltVirtualSO3Rep_spinHalfCoverSO3 U).symm).symm

/-- The AKLT virtual spin-`½` representation carries the unique nontrivial topological sign `-1`
(arXiv:2011.12127, Section III.A, line 1159). -/
theorem so3ProjectiveSign_akltVirtualSO3Rep :
    so3ProjectiveSign akltVirtualSO3Rep continuous_akltVirtualSO3Rep = -1 :=
  so3ProjectiveSign_eq_of_lift_negOne _ _ (-1)
    (by rw [so3ProjectiveLift_akltVirtualSO3Rep]; simp [negOneSU2])

/-- The AKLT virtual spin-`½` representation does not lift continuously to `SO(3) →* U(2)`. -/
theorem akltVirtualSO3Rep_not_continuous_linearizable :
    ¬ ∃ τ : SO3 →* UGroup 2, Continuous τ ∧ ∀ R, QuotientGroup.mk (τ R) = akltVirtualSO3Rep R := by
  rw [← so3ProjectiveSign_eq_one_iff_exists_continuous_unitary_lift
    akltVirtualSO3Rep continuous_akltVirtualSO3Rep, so3ProjectiveSign_akltVirtualSO3Rep]; decide

/-- The nontrivial AKLT class has order two: `akltVirtualSO3Rep ⊗ akltVirtualSO3Rep` has sign `+1`
and lifts continuously to `SO(3) →* U(4)`. -/
theorem akltVirtualSO3Rep_order_two :
    so3ProjectiveSign (puTensorProduct akltVirtualSO3Rep akltVirtualSO3Rep)
      (continuous_puTensorProduct continuous_akltVirtualSO3Rep
        continuous_akltVirtualSO3Rep) = 1 := by
  rw [so3ProjectiveSign_puTensorProduct akltVirtualSO3Rep continuous_akltVirtualSO3Rep
    akltVirtualSO3Rep continuous_akltVirtualSO3Rep, so3ProjectiveSign_akltVirtualSO3Rep]; decide

end MPSTensor

end
