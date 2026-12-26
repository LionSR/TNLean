/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.AKLT.AKLTRotation
public import TNLean.MPS.Symmetry.SPTClassification.PhaseOfCopies
import TNLean.MPS.Examples.AKLT.AKLTRotationCohomology
import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness

/-!
# The phase of the AKLT state under `SO(3)` and under `SU(2)`

The bonds of the AKLT state carry spin `1/2`. This is only a projective representation of the
rotation group: the rotations by `π` about two orthogonal axes commute, but their actions on a bond
anticommute. Hence under `SO(3)` the AKLT state is not in the phase of a product state. Spin `1/2`
is a representation of the double cover `SU(2)`. If only `SU(2)` is imposed, and half-integer spins
are allowed along the path, the AKLT state is in the phase of a product state of spin zero.

## Main results

* `MPSTensor.aklt_not_isSameSymmetricGappedPhase_productTensor_of_SO3`
* `MPSTensor.aklt_isSameSymmetricGappedPhase_productTensor_of_SU2`

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 2246–2284 and 2302–2340.
-/

public section

open Matrix MPTensor
open scoped ScalarCohomology

namespace MPSTensor

/-- The AKLT tensor of Pauli matrices is normal: words of two letters span all matrices. -/
theorem akltCartesian_isNormal : Kraus.IsNormal akltCartesian := by
  refine ⟨2, two_pos, eq_top_iff.mpr fun X _ ↦ ?_⟩
  have h (i j : Fin 3) :
      SpinCover.pauli i * SpinCover.pauli j ∈ Kraus.wordSpan akltCartesian 2 := by
    simpa using Kraus.evalWord_mem_wordSpan akltCartesian [i, j]
  have hX : X = ((X 0 0 + X 1 1) / 2) • (SpinCover.pauli 0 * SpinCover.pauli 0) +
      (-Complex.I * (X 0 1 + X 1 0) / 2) • (SpinCover.pauli 1 * SpinCover.pauli 2) +
      ((X 0 1 - X 1 0) / 2) • (SpinCover.pauli 2 * SpinCover.pauli 0) +
      (-Complex.I * (X 0 0 - X 1 1) / 2) • (SpinCover.pauli 0 * SpinCover.pauli 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind [Complex.I_mul_I]
  rw [hX]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (h 0 0)) (Submodule.smul_mem _ _ (h 1 2)))
    (Submodule.smul_mem _ _ (h 2 0))) (Submodule.smul_mem _ _ (h 0 1))

/-- The spin-`1` representation of `SO(3)` as a unitary representation. -/
noncomputable def so3Unitary : specialOrthogonalGroup (Fin 3) ℝ →* unitaryGroup (Fin 3) ℂ :=
  so3DefiningRep.codRestrict _ fun R ↦ by
    have h := (mem_orthogonalGroup_iff _ _).mp R.property.1
    rw [mem_unitaryGroup_iff, so3DefiningRep_apply]
    generalize R.val = M at h ⊢
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, star_eq_conjTranspose, apply_ite] using
      congrArg (Complex.ofReal) (congrFun₂ h i j)

/-- The spin-`1` representation of `SU(2)`. -/
noncomputable def spinOneSU2 : specialUnitaryGroup (Fin 2) ℂ →* unitaryGroup (Fin 3) ℂ :=
  so3Unitary.comp SpinCover.spinHalfCoverSO3

private theorem akltCartesian_twistedTensor_cover (U : specialUnitaryGroup (Fin 2) ℂ) (i : Fin 3) :
    twistedTensor akltCartesian so3DefiningRep (SpinCover.spinHalfCoverSO3 U) i =
      star U.val * akltCartesian i * U.val :=
  akltVirtualSO3Rep_intertwines (SpinCover.spinHalfCoverSO3 U) (SpinCover.suToU 2 U)
    (akltVirtualSO3Rep_spinHalfCoverSO3 U).symm i

/-- The rotations by `π` about two orthogonal axes, in `SU(2)`. -/
private def piRotationX : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, Complex.I; Complex.I, 0], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, star_eq_conjTranspose]
    · simp [Matrix.det_fin_two]⟩

private def piRotationZ : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, star_eq_conjTranspose]
    · simp [Matrix.det_fin_two]⟩

private theorem piRotation_anticomm :
    piRotationX.val * piRotationZ.val = -(piRotationZ.val * piRotationX.val) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [piRotationX, piRotationZ, Matrix.mul_apply]

private theorem piRotation_comm_SO3 :
    SpinCover.spinHalfCoverSO3 piRotationX * SpinCover.spinHalfCoverSO3 piRotationZ =
      SpinCover.spinHalfCoverSO3 piRotationZ * SpinCover.spinHalfCoverSO3 piRotationX := by
  have h : piRotationX * piRotationZ = SpinCover.negOneSU2 * (piRotationZ * piRotationX) :=
    Subtype.ext (piRotation_anticomm.trans (neg_one_mul _).symm)
  rw [← map_mul, h, map_mul, MonoidHom.mem_ker.mp
    ((SpinCover.mem_ker_spinHalfCoverSO3_iff _).mpr (Or.inr rfl)), one_mul, map_mul]

/-- The factor system of the bonds of the AKLT state under rotations is not a coboundary. -/
private theorem not_isMulCoboundary₂_of_akltCartesian
    {ω : ScalarCocycle (specialOrthogonalGroup (Fin 3) ℝ)} (ρ : ProjectiveRepresentation (D := 2) ω)
    (hρ : ∀ g i, twistedTensor akltCartesian so3DefiningRep g i =
      (ρ.X (g⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * akltCartesian i * invMat (ρ.X (g⁻¹))) :
    ¬ groupCohomology.IsMulCoboundary₂ ω := by
  rintro ⟨b, hb⟩
  -- On the bonds a rotation acts by a multiple of the corresponding matrix of `SU(2)`.
  have hV (U : specialUnitaryGroup (Fin 2) ℂ) : ∃ c : ℂˣ,
      (ρ.X (SpinCover.spinHalfCoverSO3 U) : Matrix (Fin 2) (Fin 2) ℂ) = (c : ℂ) • U.val := by
    obtain ⟨c, hc⟩ := gauge_unique_up_to_scalar akltCartesian_isNormal
      (B := twistedTensor akltCartesian so3DefiningRep (SpinCover.spinHalfCoverSO3 U⁻¹))
      (X := SpinCover.su2ToGL U.val U.property) (Y := ρ.X (SpinCover.spinHalfCoverSO3 U))
      (fun i ↦ by
        rw [akltCartesian_twistedTensor_cover, SpinCover.su2ToGL_inv_eq_star,
          SpinCover.su2ToGL_coe]
        exact congrArg (· * akltCartesian i * star U.val) (star_star U.val))
      (fun i ↦ by rw [hρ, ← map_inv, inv_inv])
    exact ⟨c, by rw [hc, SpinCover.su2ToGL_coe]⟩
  obtain ⟨c, hc⟩ := hV piRotationX
  obtain ⟨c', hc'⟩ := hV piRotationZ
  have h1 := ρ.map_mul (SpinCover.spinHalfCoverSO3 piRotationX)
    (SpinCover.spinHalfCoverSO3 piRotationZ)
  have h2 := ρ.map_mul (SpinCover.spinHalfCoverSO3 piRotationZ)
    (SpinCover.spinHalfCoverSO3 piRotationX)
  have hω : ω (SpinCover.spinHalfCoverSO3 piRotationX, SpinCover.spinHalfCoverSO3 piRotationZ) =
      ω (SpinCover.spinHalfCoverSO3 piRotationZ, SpinCover.spinHalfCoverSO3 piRotationX) := by
    rw [← hb, ← hb, piRotation_comm_SO3]
    change b _ / _ * b _ = b _ / _ * b _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  rw [hω, piRotation_comm_SO3, ← h2, hc, hc', smul_mul_smul_comm, smul_mul_smul_comm,
    piRotation_anticomm, mul_comm (c' : ℂ)] at h1
  have h3 : (c : ℂ) * c' = -(c * c') := by
    simpa [piRotationX, piRotationZ] using congrFun₂ h1 0 1
  exact mul_ne_zero c.ne_zero c'.ne_zero (self_eq_neg.mp h3)

/-- **With symmetry `SO(3)` the AKLT state is not in the trivial phase.** Let `SO(3)` act by spin
`1` on the AKLT chain and by a unitary representation which multiplies the nonzero vector `v` by a
character on another chain. Then the AKLT state and the product state of `v` are not in the same
symmetric gapped phase. Source: arXiv:1010.3732, lines 2246–2284. -/
theorem aklt_not_isSameSymmetricGappedPhase_productTensor_of_SO3 {d : ℕ}
    {U : specialOrthogonalGroup (Fin 3) ℝ →* unitaryGroup (Fin d) ℂ}
    (κ : specialOrthogonalGroup (Fin 3) ℝ →* ℂ) (hκ : ∀ g, ‖κ g‖ = 1)
    {v : EuclideanSpace ℂ (Fin d)} (hv : v ≠ 0)
    (hvκ : ∀ g, (U g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v.ofLp = κ g • v.ofLp) :
    ¬ IsSameSymmetricGappedPhase akltCartesian (productTensor v) so3Unitary U := by
  obtain ⟨ω, ρ, hρ⟩ :=
    exists_projectiveRepresentation_of_isOnSiteSymmetric akltCartesian_isNormal
      aklt_isOnSiteSymmetric_SO3
  exact not_isSameSymmetricGappedPhase_productTensor akltCartesian_isNormal ρ 1 κ (by simp) hκ
    (fun g i ↦ (hρ g i).trans (one_smul ℂ _).symm)
    (fun h ↦ not_isMulCoboundary₂_of_akltCartesian ρ hρ
      ((ScalarCohomology.H2π_eq_zero_iff_isMulCoboundary₂ _).mp h)) hv hvκ

/-- The spin-`1/2` representation of `SU(2)` on the bonds. -/
private noncomputable def spinHalfSU2 :
    ProjectiveRepresentation (D := 2) (1 : ScalarCocycle (specialUnitaryGroup (Fin 2) ℂ)) where
  X U := SpinCover.su2ToGL U.val U.property
  map_mul' U V := by simp

private theorem akltCartesian_twistedTensor (U : specialUnitaryGroup (Fin 2) ℂ) (i : Fin 3) :
    twistedTensor akltCartesian ((unitaryGroup (Fin 3) ℂ).subtype.comp spinOneSU2) U i =
      (1 : specialUnitaryGroup (Fin 2) ℂ →* ℂ) U •
        ((spinHalfSU2.X (U⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * akltCartesian i *
          invMat (spinHalfSU2.X (U⁻¹))) := by
  have hinv : invMat (spinHalfSU2.X (U⁻¹)) = U.val :=
    (SpinCover.su2ToGL_inv_eq_star U⁻¹).trans (star_star U.val)
  rw [hinv, MonoidHom.one_apply, one_smul]
  exact akltCartesian_twistedTensor_cover U i

/-- **With symmetry `SU(2)` the AKLT state is in the trivial phase.** Let `SU(2)` act by spin `1` on
the AKLT chain and by a unitary representation fixing the nonzero vector `v` on another chain. Then
the AKLT state and the product state of `v` are in the same symmetric gapped phase. Source:
arXiv:1010.3732, lines 2302–2331. -/
theorem aklt_isSameSymmetricGappedPhase_productTensor_of_SU2 {d : ℕ}
    {U : specialUnitaryGroup (Fin 2) ℂ →* unitaryGroup (Fin d) ℂ} {v : EuclideanSpace ℂ (Fin d)}
    (hv : v ≠ 0) (hUv : ∀ g, (U g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v.ofLp = v.ofLp) :
    IsSameSymmetricGappedPhase akltCartesian (productTensor v) spinOneSU2 U :=
  isSameSymmetricGappedPhase_of_isMulCoboundary₂ akltCartesian_isNormal
    (isInjective_productTensor hv).isNormal spinHalfSU2 (trivialProjectiveRepresentation _) 1 1
    akltCartesian_twistedTensor (twistedTensor_productTensor fun g ↦ by simpa using hUv g)
    ⟨1, by simp⟩ ⟨1, by simp⟩

end MPSTensor
