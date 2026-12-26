/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.DirectSum.SectorDecomposition
public import TNLean.MPS.CanonicalForm.BNT.PhaseCover
public import TNLean.MPS.CanonicalForm.Definitions
public import QICLean.Analysis.Order.ComplexPhasePositivity
import TNLean.MPS.CanonicalForm.BNTPresentation.Characterization
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Transfer.Spectrum.GaugePhase

/-!
# BNT refinements of CPSV canonical form

The blocks of a literal CPSV canonical form are partitioned into MPV phase classes. Every block
is a gauged unit-phase multiple of the chosen representative of its class, and the representatives
are a basis of normal tensors. The tensor is presented by the sector decomposition with these
representatives, in which a copy has its original weight times its phase.

The phase classes follow arXiv:1606.00608, lines 265--301 and 1135--1146; the gauge witnesses
follow lines 1080--1117.
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ} {A : MPTensor α (Fin D)}

/-- A presentation by a basis of normal tensors with sector data.

The tensor is represented at every positive length by a nonempty sector decomposition.  Every
representative is normal, the representative matrix-product vectors are eventually linearly
independent, every representative has a positive number of copies, and every displayed copy
has nonzero weight by the definition of `SectorDecomposition`.

This records the canonical-form construction in which only nonzero summands are retained.  It
does not impose the separate modulus normalization of line 246.

Source: arXiv:1606.00608, lines 217--246, 265--301, and 1135--1148. -/
structure IsBNTSectorPresentation {α : Type*} [Fintype α] {D' : ℕ} (A : MPTensor α (Fin D'))
    (P : SectorDecomposition α) : Prop where
  /-- At least one normal representative occurs.

  **Boundary condition (nonzero family):** This retains only the nonemptiness implied by the
  paper's convention that at least one canonical weight has modulus one; no modulus
  normalization is imposed here.

  Source: arXiv:1606.00608, lines 217--246. -/
  basisCount_pos : 0 < P.basisCount
  /-- The sector presentation gives the same positive-length matrix-product vectors.

  Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--244, and lines 265--301. -/
  sameMPV₂Pos : SameMPV₂Pos A P.toTensor
  /-- Every representative is a normal tensor.

  Source: arXiv:1606.00608, lines 224--235 and 271--274. -/
  basis_normal : ∀ j, IsNormalTensor (P.basis j)
  /-- The representative matrix-product vectors are eventually linearly independent.

  Source: arXiv:1606.00608, lines 271--274 and 1135--1148. -/
  eventually_li : HasBNTSectorData P

namespace IsBNTSectorPresentation

variable {D' : ℕ} {P : SectorDecomposition (α)}

/-- Forgetting the sector data gives the literal CPSV basis-of-normal-tensors predicate.

Source: arXiv:1606.00608, lines 271--274. -/
theorem isBasisOfNormalTensors (h : IsBNTSectorPresentation A P) :
    IsBasisOfNormalTensors A (fun j => ⟨P.basisDim j, P.basis j⟩) := by
  refine ⟨h.basis_normal, ?_, h.eventually_li⟩
  intro N hN
  refine ⟨P.coeff N, fun σ => ?_⟩
  exact (h.sameMPV₂Pos N hN σ).trans (P.mpv_toTensor_eq_sum_coeff σ)

/-- Distinct representatives in a presentation are not gauge-phase equivalent.

Source: arXiv:1606.00608, Proposition 2.7, lines 1135--1148. -/
theorem blocks_not_gaugePhaseEquiv {α : Type*} [Fintype α] {D₀ : ℕ} {A₀ : MPTensor α (Fin D₀)}
    {Q : SectorDecomposition α} (h : IsBNTSectorPresentation A₀ Q) :
    BlocksNotGaugePhaseEquiv Q.basis := by
  rintro j k hjk hdim ⟨X, ζ, -, hConj⟩
  obtain ⟨N₀, hLI⟩ := h.eventually_li
  have hN := hLI (N₀ + 1) (by omega)
  refine (linearIndepOn_pair_iff _ hjk (hN.ne_zero j)).mp (hN.linearIndepOn {j, k})
    (ζ ^ (N₀ + 1)) ?_
  rw [← map_smul]
  congr 1
  funext σ
  rw [Pi.smul_apply, smul_eq_mul, mpv_eq_pow_mul_of_cast_gaugePhase hdim hConj]

/-- Transport a presentation along equality of all positive-length matrix-product vectors.

Source: arXiv:1606.00608, lines 217--246 and 271--274. -/
theorem of_sameMPV₂Pos {D₂ : ℕ} {B : MPTensor α (Fin D₂)}
    (h : IsBNTSectorPresentation A P) (hBA : SameMPV₂Pos B A) :
    IsBNTSectorPresentation B P :=
  ⟨h.basisCount_pos, hBA.trans h.sameMPV₂Pos, h.basis_normal, h.eventually_li⟩

/-- A presentation has a nonzero matrix-product vector at some positive length.

Nonzero copy weights make each sector power sum non-eventually-zero, while eventual linear
independence prevents a nonzero sector coefficient from cancelling against the other
representatives.

Source: arXiv:1606.00608, lines 217--246 and Appendix A, lines 1182--1188. -/
theorem exists_pos_mpvState_ne_zero (h : IsBNTSectorPresentation A P) :
    ∃ N : ℕ, 0 < N ∧ mpvState A N ≠ 0 := by
  classical
  obtain ⟨N₀, hLI⟩ := h.eventually_li
  let j : Fin P.basisCount := ⟨0, h.basisCount_pos⟩
  have hCoeff : ∃ N : ℕ, N₀ < N ∧ P.coeff N j ≠ 0 := by
    by_contra hEventuallyZero
    push Not at hEventuallyZero
    apply P.coeff_not_eventually_zero j
    rw [Filter.eventually_atTop]
    exact ⟨N₀ + 1, fun N hN => hEventuallyZero N (by omega)⟩
  obtain ⟨N, hN, hCoeffN⟩ := hCoeff
  have hStateExpansion :
      mpvState A N =
        ∑ k : Fin P.basisCount, P.coeff N k • mpvState (P.basis k) N := by
    refine mpvState_eq_sum_of_decomp A P.basis (P.coeff N) ?_
    intro σ
    calc
      mpv A σ = mpv P.toTensor σ := h.sameMPV₂Pos N (by omega) σ
      _ = ∑ k : Fin P.basisCount, P.coeff N k * mpv (P.basis k) σ :=
        P.mpv_toTensor_eq_sum_coeff σ
  refine ⟨N, by omega, ?_⟩
  rw [hStateExpansion]
  intro hZero
  exact hCoeffN ((Fintype.linearIndependent_iff.mp (hLI N hN)) _ hZero j)

end IsBNTSectorPresentation

section CanonicalFormData

open MPTensor.CanonicalFormData

/-- MPV phase classes of the canonical-form blocks. -/
noncomputable def _root_.MPTensor.CanonicalFormData.phaseClasses
    (data : CanonicalFormData A) :
    MPVPhaseClassData data.blocks :=
  mpvPhaseClassData data.blocks

/-- Equivalence between phase-class copies and the original displayed blocks.

This is the explicit retained-index identification used in the copy enumeration at
arXiv:1606.00608, lines 265--301 and 1135--1146. -/
noncomputable def _root_.MPTensor.CanonicalFormData.classCopyEquiv
    (data : CanonicalFormData A) :
    (Σ j : Fin data.phaseClasses.g, Fin (data.phaseClasses.copies j)) ≃ Fin data.r :=
  data.phaseClasses.enumEquiv

/-- The original displayed index of the representative of a phase class. -/
noncomputable def _root_.MPTensor.CanonicalFormData.representativeIndex
    (data : CanonicalFormData A)
    (j : Fin data.phaseClasses.g) : Fin data.r :=
  data.phaseClasses.repr j

/-- The phase-class copy coordinate of an original displayed index. -/
noncomputable def _root_.MPTensor.CanonicalFormData.classCopy (data : CanonicalFormData A)
    (k : Fin data.r) :
    Σ j : Fin data.phaseClasses.g, Fin (data.phaseClasses.copies j) :=
  data.classCopyEquiv.symm k

theorem _root_.MPTensor.CanonicalFormData.classCopy_classCopyEquiv
    (data : CanonicalFormData A)
    (j : Fin data.phaseClasses.g) (q : Fin (data.phaseClasses.copies j)) :
    data.classCopy (data.classCopyEquiv ⟨j, q⟩) = ⟨j, q⟩ :=
  data.classCopyEquiv.symm_apply_apply ⟨j, q⟩

/-- Every block of a canonical form is a gauged unit-phase multiple of the representative of its
phase class.

Source: arXiv:1606.00608, lines 265--301, and the normal-tensor gauge theorem at
lines 1080--1117. -/
theorem _root_.MPTensor.CanonicalFormData.exists_gaugePhase_representative
    (data : CanonicalFormData A) (k : Fin data.r) :
    ∃ hdim : data.dim (data.representativeIndex (data.classCopy k).1) = data.dim k,
    ∃ X : GL (Fin (data.dim k)) ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      ∀ i, data.blocks k i = ζ • ((X : Matrix _ _ ℂ) *
        (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim)
          (data.blocks (data.representativeIndex (data.classCopy k).1))) i *
        (↑(X⁻¹) : Matrix _ _ ℂ)) := by
  have henum : data.phaseClasses.enum (data.classCopy k).1 (data.classCopy k).2 = k :=
    data.classCopyEquiv.apply_symm_apply k
  have h := data.phaseClasses.enum_phase (data.classCopy k).1 (data.classCopy k).2
  rw [henum] at h
  obtain ⟨hdim, X, ζ, _, hrel⟩ := h.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
    (data.blocks_normal (data.representativeIndex (data.classCopy k).1)) (data.blocks_normal k)
  exact ⟨hdim, X, ζ, norm_eq_one_of_gaugePhase_cast_of_isNormalTensor
    (data.blocks_normal _) (data.blocks_normal k) hdim hrel, hrel⟩

/-- The representatives of the phase classes of the blocks of a canonical form are a basis of
normal tensors.

Source: arXiv:1606.00608, lines 265--280 and 1135--1146. -/
theorem _root_.MPTensor.CanonicalFormData.isBasisOfNormalTensors_representatives
    (data : CanonicalFormData A) :
    IsBasisOfNormalTensors A (fun j ↦ ⟨data.dim (data.representativeIndex j),
      data.blocks (data.representativeIndex j)⟩) := by
  have : ∀ j, NeZero (data.dim (data.representativeIndex j)) :=
    fun _ ↦ ⟨(data.dim_pos _).ne'⟩
  refine (data.isBasisOfNormalTensors_iff_covered_and_minimal
    fun j ↦ data.blocks (data.representativeIndex j)).2
    ⟨fun j ↦ data.blocks_normal _, fun k ↦ ?_, fun j k hjk hdim hUnit ↦ ?_⟩
  · exact ⟨(data.classCopy k).1, data.exists_gaugePhase_representative k⟩
  · obtain ⟨X, ζ, hζ, hrel⟩ := hUnit
    exact data.phaseClasses.blocks_not_equiv j k hjk hdim
      ⟨X, ζ, Complex.ne_zero_of_norm_eq_one hζ, hrel⟩

/-- For every block of a canonical form, a unit phase and an invertible gauge which realize it as
a gauged phase multiple of the representative of its phase class.

Source: arXiv:1606.00608, lines 265--301, and the normal-tensor gauge theorem at
lines 1080--1117. -/
structure _root_.MPTensor.CanonicalFormData.BNTRefinement (data : CanonicalFormData A) where
  /-- A block and the representative of its phase class have the same bond dimension. -/
  copyDimEq : ∀ k : Fin data.r,
    data.dim (data.representativeIndex (data.classCopy k).1) = data.dim k
  /-- The phase of a block relative to its representative. -/
  copyPhase : Fin data.r → ℂ
  /-- The phases have unit modulus. -/
  copyPhaseNorm : ∀ k : Fin data.r, ‖copyPhase k‖ = 1
  /-- The gauge of a block relative to its representative. -/
  copyGauge : (k : Fin data.r) → GL (Fin (data.dim k)) ℂ
  /-- Every block is the gauged phase multiple of its representative. -/
  blocks_eq : ∀ k i, data.blocks k i = copyPhase k • ((copyGauge k : Matrix _ _ ℂ) *
    (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) (copyDimEq k))
      (data.blocks (data.representativeIndex (data.classCopy k).1))) i *
    (↑((copyGauge k)⁻¹) : Matrix _ _ ℂ))

/-- The gauges and phases which relate the blocks of a canonical form to the representatives of
their phase classes.

Source: arXiv:1606.00608, lines 265--301, 1080--1117, and 1135--1146. -/
noncomputable def _root_.MPTensor.CanonicalFormData.bntRefinement
    (data : CanonicalFormData A) :
    data.BNTRefinement := by
  choose copyDimEq copyGauge copyPhase copyPhaseNorm blocks_eq using
    data.exists_gaugePhase_representative
  exact ⟨copyDimEq, copyPhase, copyPhaseNorm, copyGauge, blocks_eq⟩

section BNTRefinement


variable {data : CanonicalFormData A} (ref : data.BNTRefinement)

/-- The sector decomposition consisting exactly of the normal representatives.

The weight of a copy is its original canonical-form weight multiplied by the phase relating
that copy to its representative.

Source: arXiv:1606.00608, lines 265--301 and Appendix C.3, lines 1843--1858. -/
noncomputable def
    _root_.MPTensor.CanonicalFormData.BNTRefinement.representativeSectorDecomposition
    : SectorDecomposition α where
  basisCount := data.phaseClasses.g
  basisDim := fun j => data.dim (data.representativeIndex j)
  basis := fun j => data.blocks (data.representativeIndex j)
  sectors := {
    copies := data.phaseClasses.copies
    copies_pos := data.phaseClasses.copies_pos
    weight := fun j q =>
      data.weights (data.classCopyEquiv ⟨j, q⟩) * ref.copyPhase (data.classCopyEquiv ⟨j, q⟩)
    weight_ne_zero := fun _ _ => mul_ne_zero (data.weights_ne_zero _)
      (Complex.ne_zero_of_norm_eq_one (ref.copyPhaseNorm _))
  }

set_option linter.style.longLine false in
/-- A tensor in canonical form and the sector decomposition of its representatives have the same
matrix product vectors at every positive length.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--244, lines 265--301, and lines 1080--1117. -/
theorem _root_.MPTensor.CanonicalFormData.BNTRefinement.sameMPV₂Pos_representativeSectorDecomposition :
    SameMPV₂Pos A ref.representativeSectorDecomposition.toTensor := by
  intro N hN σ
  rw [data.mpv_eq_sum_weight_pow hN, SectorDecomposition.mpv_toTensor_eq_sum_sectors,
    ← data.classCopyEquiv.sum_comp, ← Fintype.sum_sigma']
  refine Finset.sum_congr rfl fun jq _ ↦ ?_
  have hmpv := mpv_eq_pow_mul_of_cast_gaugePhase (ref.copyDimEq (data.classCopyEquiv jq))
    (ref.blocks_eq (data.classCopyEquiv jq)) σ
  have hclass : (data.classCopy (data.classCopyEquiv jq)).1 = jq.1 :=
    congrArg Sigma.fst (data.classCopyEquiv.symm_apply_apply jq)
  have hrep : mpv (data.blocks (data.representativeIndex
      (data.classCopy (data.classCopyEquiv jq)).1)) σ =
        mpv (data.blocks (data.representativeIndex jq.1)) σ := by rw [hclass]
  rw [hmpv, hrep, ← mul_assoc, ← mul_pow]
  rfl

/-- A canonical form with at least one block is presented by the sector decomposition of its
representatives.

Source: arXiv:1606.00608, lines 217--246, 265--301, and 1135--1148. -/
theorem _root_.MPTensor.CanonicalFormData.BNTRefinement.isBNTSectorPresentation
    (hr : 0 < data.r) :
    IsBNTSectorPresentation A ref.representativeSectorDecomposition :=
  ⟨data.phaseClasses.g_pos_of_r_pos hr, ref.sameMPV₂Pos_representativeSectorDecomposition,
    fun _ ↦ data.blocks_normal _, data.isBasisOfNormalTensors_representatives.eventually_li⟩

end BNTRefinement

end CanonicalFormData

end MPSTensor
