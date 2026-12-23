/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockGroundSpaceAtInjectivityLength
import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
import TNLean.MPS.CanonicalForm.NormalBlocks.TPGauge
import TNLean.MPS.CanonicalForm.BlockSeparation.SharpBlocking
import TNLean.MPS.Tensor.Gauge.CoisometryGauge

/-!
# Canonical tensors at a supplied simultaneous injectivity length

Repeated copies of a normal block and the ambient reconstruction of a
canonical tensor do not alter its positive-length local ground spaces.
Thus the periodic closure theorem for distinct blocks applies to the original
canonical tensor, retaining the supplied simultaneous injectivity length.

This is the block-injective parent ground-space theorem of CPGSV21,
arXiv:2011.12127, Section IV.C, lines 2114--2129, including multiplicities
in the canonical form. The interaction range is at least the simultaneous
injectivity length plus one, as in the preceding intersection argument.

## Main results

* `MPSTensor.groundSpace_eq_of_coisometry_reconstruction`: a positive-length
  local space is unchanged when the tensor is reconstructed inside a larger bond
  space through a rectangular coisometry. This is a derived trace identity; it is
  not stated in arXiv:1606.00608.
* `MPTensor.CanonicalFormData.groundSpace_eq_iSup_representatives`: the local
  space of a canonical tensor is the sum of the local spaces of its distinct
  normal representatives.
* `MPTensor.CanonicalFormData.ker_parentHamiltonian_eq_of_wordTupleSpanTop`: the
  periodic kernel at a supplied simultaneous injectivity length.
-/

open MPTensor

section LocalSpace

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] [Fintype α] in
/-- A positive-length local MPS space is invariant under an exact rectangular
coisometric reconstruction.

If \(A_i=U^*C_iU\) and \(UU^*=1\), cyclicity of trace identifies the boundary
parametrizations through \(X \mapsto UXU^*\) and \(Y \mapsto U^*YU\).

This is a derived transport lemma, not a theorem stated in
arXiv:1606.00608. Its hypotheses abstract the exact reconstruction used by
the canonical-form data. -/
theorem groundSpace_eq_of_coisometry_reconstruction [Finite α]
    {A : MPTensor α (Fin d)} {C : MPTensor α (Fin n)}
    (U : Matrix (Fin n) (Fin d) ℂ)
    (hU : U * Uᴴ = 1)
    (hReconstruct : ∀ i, A i = Uᴴ * C i * U)
    {L : ℕ} (hL : 0 < L) :
    groundSpace A L = groundSpace C L := by
  have : Fintype α := Fintype.ofFinite α
  have hMap (X : Matrix (Fin d) (Fin d) ℂ) :
      groundSpaceMap A L X = groundSpaceMap C L (U * X * Uᴴ) := by
    ext σ
    rw [groundSpaceMap_apply, groundSpaceMap_apply]
    have hword : List.ofFn σ ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp [hL.ne'] at this
    rw [evalWord_eq_coisometry_reconstruction_of_ne_nil
      U hU hReconstruct (List.ofFn σ) hword]
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm Uᴴ (Kraus.evalWord C (List.ofFn σ) * U * X)
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    exact ⟨U * X * Uᴴ, (hMap X).symm⟩
  · rintro _ ⟨Y, rfl⟩
    refine ⟨Uᴴ * Y * U, ?_⟩
    rw [hMap]
    congr 1
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]

omit [DecidableEq α] [Fintype α] in
/-- Changing only the presentation of the bond dimension does not change the
local MPS space. -/
private theorem groundSpace_cast_bond_dim
    {D₁ D₂ : ℕ} (h : D₁ = D₂) (A : MPTensor α (Fin D₁)) (L : ℕ) :
    groundSpace (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) h) A) L = groundSpace A L := by
  subst D₂
  rfl

omit [DecidableEq α] in
/-- The positive-length local MPS space of literal CPSV canonical-form data is
the sum of the local spaces of its distinct normal representatives.

This is the unblocked form of equation `II_CF1` and the BNT regrouping in
equations `eq:II_ABasicTensors` and `decBSV`, arXiv:1606.00608, lines
237--301. -/
theorem _root_.MPTensor.CanonicalFormData.groundSpace_eq_iSup_representatives
    {d : ℕ} {A : MPTensor α (Fin d)} (data : CanonicalFormData A)
    (ref : data.BNTRefinement) {L : ℕ} (hL : 0 < L) :
    groundSpace A L =
      ⨆ j : Fin data.phaseClasses.g,
        groundSpace (data.blocks (data.representativeIndex j)) L := by
  classical
  have hCopy (k : Fin data.r) :
      groundSpace (data.blocks k) L =
        groundSpace (data.blocks (data.representativeIndex (data.classCopy k).1)) L := by
    have hGauge : GaugeEquiv (ref.regroupedBlocks k) (data.blocks k) :=
      ⟨ref.listedGauge k, ref.blocksEqListedGaugeConj k⟩
    have hPhaseNe : ref.copyPhase k ≠ 0 := by
      intro hk
      simpa [hk] using ref.copyPhaseNorm k
    calc
      groundSpace (data.blocks k) L = groundSpace (ref.regroupedBlocks k) L :=
        (hGauge.groundSpace_eq L).symm
      _ = groundSpace
          (ref.copyPhase k •
            cast (congr_arg (fun n ↦ MPTensor α (Fin n)) (ref.copyDimEq k))
              (data.blocks (data.representativeIndex (data.classCopy k).1))) L := by
        rw [ref.regroupedBlocksEq]
        rfl
      _ = groundSpace
          (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) (ref.copyDimEq k))
            (data.blocks (data.representativeIndex (data.classCopy k).1))) L :=
        groundSpace_smul_eq _ _ hPhaseNe L
      _ = groundSpace
          (data.blocks (data.representativeIndex (data.classCopy k).1)) L :=
        groundSpace_cast_bond_dim (ref.copyDimEq k) _ L
  have hCopies :
      (⨆ k : Fin data.r, groundSpace (data.blocks k) L) =
        ⨆ j : Fin data.phaseClasses.g,
          groundSpace (data.blocks (data.representativeIndex j)) L := by
    apply le_antisymm
    · refine iSup_le fun k => ?_
      rw [hCopy k]
      exact le_iSup (fun j : Fin data.phaseClasses.g =>
        groundSpace (data.blocks (data.representativeIndex j)) L) (data.classCopy k).1
    · refine iSup_le fun j => ?_
      let q : Fin (data.phaseClasses.copies j) :=
        ⟨0, data.phaseClasses.copies_pos j⟩
      let k : Fin data.r := data.classCopyEquiv ⟨j, q⟩
      have hkClass : (data.classCopy k).1 = j := by
        simpa [k] using congrArg Sigma.fst (data.classCopy_classCopyEquiv j q)
      have hkRep : k = data.representativeIndex j :=
        mpvPhaseClassData_enum_zero_eq_repr data.blocks j
      rw [← hkRep, hCopy k, hkClass]
      exact le_iSup (fun k : Fin data.r => groundSpace (data.blocks k) L) k
  calc
    groundSpace A L =
        groundSpace (toTensorFromBlocks data.weights data.blocks) L :=
      groundSpace_eq_of_coisometry_reconstruction data.ambient_coisometry
        data.coisometric data.reconstruct hL
    _ = ⨆ k : Fin data.r, groundSpace (data.blocks k) L :=
      groundSpace_toTensorFromBlocks_eq_iSup
        data.weights data.blocks data.weights_ne_zero L
    _ = _ := hCopies

end MPSTensor

end LocalSpace

section CanonicalBlockGroundSpaceAtInjectivityLength

open scoped BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] in
/-- At every positive length, the local ground space of a canonical tensor,
including its repeated block copies and ambient reconstruction, is that of the
unweighted block sum of its distinct normal representatives. Source: CPSV16,
arXiv:1606.00608, equations `II_CF1` and `decBSV`. -/
theorem _root_.MPTensor.CanonicalFormData.groundSpace_eq_toTensorFromBlocks_representatives
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {L : ℕ} (hL : 0 < L) :
    groundSpace A L = groundSpace
      (toTensorFromBlocks (fun _ ↦ 1)
        (fun j ↦ data.blocks (data.representativeIndex j))) L := by
  classical
  exact (data.groundSpace_eq_iSup_representatives data.bntRefinement hL).trans
      (groundSpace_toTensorFromBlocks_eq_iSup (fun _ ↦ 1)
        (fun j ↦ data.blocks (data.representativeIndex j)) (by simp) L).symm

variable [Nonempty α]

/-- The original canonical tensor, including all repeated block copies, has
the periodic ground space of its distinct normal representatives. The
supplied simultaneous injectivity length is retained. Source: CPGSV21,
arXiv:2011.12127, Section IV.C, lines 2114--2129. -/
theorem _root_.MPTensor.CanonicalFormData.ker_parentHamiltonian_eq_of_wordTupleSpanTop
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {S L N : ℕ}
    (hS : 0 < S)
    (hSpan : WordTupleSpanTop
      (fun j ↦ data.blocks (data.representativeIndex j)) S)
    (hSL : S + 1 ≤ L) (hLN : L ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toLin' (parentRingInteraction A L N).hamiltonian) =
      bntMPSVectorSpan (fun j ↦ data.blocks (data.representativeIndex j)) N := by
  let B := fun j ↦ data.blocks (data.representativeIndex j)
  let : ∀ j, NeZero (data.dim (data.representativeIndex j)) :=
    fun j ↦ ⟨(data.dim_pos (data.representativeIndex j)).ne'⟩
  have hGS : groundSpace A L =
      groundSpace (toTensorFromBlocks (fun _ ↦ 1) B) L :=
    data.groundSpace_eq_toTensorFromBlocks_representatives (by omega)
  rw [ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace _ (by omega) hLN,
    chainGroundSpace_eq_of_groundSpace_eq hGS]
  exact chainGroundSpace_toTensorFromBlocks_eq_of_wordTupleSpanTop
    (fun _ ↦ 1) B (by simp) hS hSpan hSL hLN

/-- Positive terms with the prescribed local kernels have the same BNT
kernel for the original canonical tensor, including repeated copies.
Source: CPGSV21, arXiv:2011.12127, parent interactions at lines 1995--2007
and the block-injective closure theorem at lines 2126--2129. -/
theorem _root_.MPTensor.CanonicalFormData.ker_sum_eq_of_wordTupleSpanTop
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {S L N : ℕ}
    (hS : 0 < S)
    (hSpan : WordTupleSpanTop
      (fun j ↦ data.blocks (data.representativeIndex j)) S)
    (hSL : S + 1 ≤ L) (hLN : L ≤ N)
    (H : Fin N → EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α))
    (hH : ∀ i, (H i).IsPositive)
    (hker : haveI : NeZero N := ⟨by omega⟩; ∀ i, LinearMap.ker (H i) =
      LinearMap.ker (Matrix.toEuclideanLin ((parentRingInteraction A L N).term i))) :
    LinearMap.ker (∑ i, H i) =
      (bntMPSVectorSpan (fun j ↦ data.blocks (data.representativeIndex j)) N).map
        (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm.toLinearMap := by
  have : NeZero N := ⟨by omega⟩
  have hEq : LinearMap.ker (∑ i, H i) =
      LinearMap.ker (Matrix.toEuclideanLin (parentRingInteraction A L N).hamiltonian) := by
    rw [ManyBody.Interaction.hamiltonian, map_sum, WeightedPositiveKernel.ker_sum_eq_iInf hH,
      WeightedPositiveKernel.ker_sum_eq_iInf (fun i ↦ Matrix.isPositive_toEuclideanLin_iff.mpr
        (posSemidef_parentRingInteraction_term A _ i))]
    simp only [hker]
  rw [hEq, ← ManyBody.groundSpace_zero,
    groundSpace_hamiltonian_parentRingInteraction_eq_map_ker,
    data.ker_parentHamiltonian_eq_of_wordTupleSpanTop hS hSpan hSL hLN]

/-- A canonical tensor admits a basis of normal tensors for which every
supplied simultaneous injectivity length gives the sharp periodic kernel
identity, for all positive parent interactions with the prescribed kernels.
Repeated copies in the original canonical form are retained in the original
Hamiltonian. Source: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2114--2129. -/
theorem _root_.MPTensor.IsCanonicalForm.exists_bnt_ker_sum_eq_of_wordTupleSpanTop
    {A : MPTensor α (Fin D)} (hA : IsCanonicalForm A) :
    ∃ (g : ℕ) (dim : Fin g → ℕ) (B : (j : Fin g) → MPTensor α (Fin (dim j))),
      IsBasisOfNormalTensors A (fun j ↦ ⟨dim j, B j⟩) ∧
      ∀ {S L N : ℕ}, 0 < S → WordTupleSpanTop B S → ∀ (hSL : S + 1 ≤ L) (hLN : L ≤ N),
        haveI : NeZero N := ⟨by omega⟩;
        ∀ H : Fin N → EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α),
          (∀ i, (H i).IsPositive) →
          (∀ i, LinearMap.ker (H i) =
            LinearMap.ker (Matrix.toEuclideanLin ((parentRingInteraction A L N).term i))) →
          LinearMap.ker (∑ i, H i) = (bntMPSVectorSpan B N).map
            (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm.toLinearMap := by
  let data := Classical.choice hA
  refine ⟨data.phaseClasses.g, (fun j ↦ data.dim (data.representativeIndex j)),
    (fun j ↦ data.blocks (data.representativeIndex j)),
    data.bntRefinement.representativesBNT, ?_⟩
  intro S L N hS hSpan hSL hLN H hH hker
  exact data.ker_sum_eq_of_wordTupleSpanTop hS hSpan hSL hLN H hH hker

end MPSTensor

end CanonicalBlockGroundSpaceAtInjectivityLength
