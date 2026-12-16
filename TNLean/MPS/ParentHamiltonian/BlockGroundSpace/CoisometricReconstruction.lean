/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
import TNLean.MPS.CanonicalForm.BlockSeparation.SharpBlocking
import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockDiagonalOneSiteSpan
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace

/-!
# Local ground spaces under coisometric reconstruction

A positive-length local MPS space is unchanged when a tensor is reconstructed
inside a larger bond space through a rectangular coisometry.  The two boundary
maps are \(X \mapsto UXU^*\) and \(Y \mapsto U^*YU\).

Combined with sharp CPSV blocking, this shows that a tensor in literal CPSV
canonical form admits a blocking of at most \(3D^5\) sites whose nearest-neighbor
parent-Hamiltonian ground space on the blocked lattice is spanned by the blocked
basis of normal tensors.

## Main results

* `MPSTensor.groundSpace_eq_of_coisometry_reconstruction`: exact equality of
  positive-length local ground spaces.
* `MPTensor.CanonicalFormData.groundSpace_block_eq_iSup_representatives`:
  positive-length local ground space of a blocked literal CPSV canonical form.
* `MPTensor.IsCanonicalForm.exists_bnt_blocked_hasNearestNeighborParentHamiltonian`:
  nearest-neighbor parent Hamiltonians on the blocked lattice after sharp CPSV
  blocking.

## Reference context

Equation `II_CF1` of Cirac--Perez-Garcia--Schuch--Verstraete,
arXiv:1606.00608, lines 237--244, states the literal direct-sum canonical form
\(A^i=\bigoplus_k\mu_kA_k^i\). It does not state the general rectangular
coisometry-invariance theorem below. That theorem is a derived trace-cyclicity
result for any exact coisometric reconstruction.

For the blocked nearest-neighbor statement, see
Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Proposition
`propblockinj`, lines 342--345, and Definition 3.9, lines 511--527, and
Perez-Garcia--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197, Theorem 12,
proof lines 1424--1456.
-/

open MPTensor

open scoped Matrix

namespace MPSTensor

section

variable {α : Type*} {s d n : ℕ}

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

private theorem groundSpace_block_cast_dim
    {D₁ D₂ : ℕ} (h : D₁ = D₂) (A : MPSTensor s D₁) (p L : ℕ) :
    groundSpace
        (Kraus.block (cast (congr_arg (MPSTensor s) h) A) p) L =
      groundSpace (Kraus.block A p) L := by
  subst D₂
  rfl

/-- The positive-length local space of a blocked literal CPSV canonical form is
the sum of the local spaces of its blocked distinct BNT representatives.
Repeated gauge-phase copies and the rectangular ambient coisometry do not
change this sum.

This is derived from the literal direct-sum canonical form at
arXiv:1606.00608, equation `II_CF1`, lines 237--244, and the phase-gauge BNT
regrouping in equations `eq:II_ABasicTensors` and `decBSV`, lines 265--301. -/
theorem _root_.MPTensor.CanonicalFormData.groundSpace_block_eq_iSup_representatives
    {A : MPSTensor s d} (data : CanonicalFormData A)
    (ref : data.BNTRefinement) {p L : ℕ} (hp : 0 < p) (hL : 0 < L) :
    groundSpace (Kraus.block A p) L =
      ⨆ j : Fin data.phaseClasses.g,
        groundSpace (Kraus.block (data.blocks (data.representativeIndex j)) p) L := by
  classical
  have hCopy (k : Fin data.r) :
      groundSpace (Kraus.block (data.blocks k) p) L =
        groundSpace
          (Kraus.block
            (data.blocks (data.representativeIndex (data.classCopy k).1)) p) L := by
    have hGauge : GaugeEquiv (ref.regroupedBlocks k) (data.blocks k) :=
      ⟨ref.listedGauge k, ref.blocksEqListedGaugeConj k⟩
    have hPhaseNe : ref.copyPhase k ≠ 0 := by
      intro hk
      simpa [hk] using ref.copyPhaseNorm k
    have hBlockedEq :
        Kraus.block (ref.regroupedBlocks k) p =
          (ref.copyPhase k ^ p) •
            Kraus.block
              (cast (congr_arg (MPSTensor s) (ref.copyDimEq k))
                (data.blocks (data.representativeIndex (data.classCopy k).1))) p := by
      funext i
      simp [Kraus.block, ref.regroupedBlocksEq,
        Kraus.evalWord_smul]
    calc
      groundSpace (Kraus.block (data.blocks k) p) L =
          groundSpace (Kraus.block (ref.regroupedBlocks k) p) L :=
        (hGauge.block p).groundSpace_eq L |>.symm
      _ = groundSpace
          ((ref.copyPhase k ^ p) •
            Kraus.block
              (cast (congr_arg (MPSTensor s) (ref.copyDimEq k))
                (data.blocks (data.representativeIndex (data.classCopy k).1))) p) L := by
        rw [hBlockedEq]
      _ = groundSpace
          (Kraus.block
            (cast (congr_arg (MPSTensor s) (ref.copyDimEq k))
              (data.blocks (data.representativeIndex (data.classCopy k).1))) p) L :=
        groundSpace_smul_eq _ _ (pow_ne_zero p hPhaseNe) L
      _ = groundSpace
          (Kraus.block
            (data.blocks (data.representativeIndex (data.classCopy k).1)) p) L :=
        groundSpace_block_cast_dim (ref.copyDimEq k) _ p L
  have hCopies :
      (⨆ k : Fin data.r, groundSpace (Kraus.block (data.blocks k) p) L) =
        ⨆ j : Fin data.phaseClasses.g,
          groundSpace (Kraus.block (data.blocks (data.representativeIndex j)) p) L := by
    apply le_antisymm
    · refine iSup_le fun k ↦ ?_
      rw [hCopy k]
      exact le_iSup (fun j : Fin data.phaseClasses.g ↦
        groundSpace (Kraus.block (data.blocks (data.representativeIndex j)) p) L)
        (data.classCopy k).1
    · refine iSup_le fun j ↦ ?_
      let q : Fin (data.phaseClasses.copies j) :=
        ⟨0, data.phaseClasses.copies_pos j⟩
      let k : Fin data.r := data.classCopyEquiv ⟨j, q⟩
      have hkClass : (data.classCopy k).1 = j := by
        simpa [k] using congrArg Sigma.fst (data.classCopy_classCopyEquiv j q)
      have hkRep : k = data.representativeIndex j :=
        mpvPhaseClassData_enum_zero_eq_repr data.blocks j
      rw [← hkRep, hCopy k, hkClass]
      exact le_iSup (fun k : Fin data.r ↦
        groundSpace (Kraus.block (data.blocks k) p) L) k
  let blocked := data.block p hp
  calc
    groundSpace (Kraus.block A p) L =
        groundSpace
          (toTensorFromBlocks (α := Fin p → Fin s) blocked.weights blocked.blocks) L :=
      groundSpace_eq_of_coisometry_reconstruction blocked.ambient_coisometry
        blocked.coisometric blocked.reconstruct hL
    _ = ⨆ k : Fin data.r, groundSpace (Kraus.block (data.blocks k) p) L := by
      simpa [blocked, CanonicalFormData.block] using
        groundSpace_toTensorFromBlocks_eq_iSup
          blocked.weights blocked.blocks blocked.weights_ne_zero L
    _ = _ := hCopies

end

section

variable {d D : ℕ}

/-- **CPSV16 blocked nearest-neighbor parent Hamiltonian.**

For a tensor in literal CPSV canonical form, some blocking length
\(1 \le p \le 3D^5\) makes the actual blocked tensor's range-two periodic parent
Hamiltonian have ground space spanned by the blocked distinct BNT vectors for
every blocked-chain length \(N>2\). The blocked tensors themselves form a BNT
of the blocked ambient tensor, as required by Definition 3.9.

This is the blocked-lattice statement in arXiv:1606.00608, line 527, using
Proposition `propblockinj` (lines 342--345) and Definition 3.9
(lines 511--525).

**Scope restriction (blocked lattice):** This theorem proves the second
statement of arXiv:1606.00608, line 527, on the blocked lattice. It does not
prove the preceding original-lattice range bound for every sufficiently long
ring. The distinction is documented in
`docs/paper-gaps/cpsv16_parent_hamiltonian_range_short_ring.tex`. -/
theorem _root_.MPTensor.IsCanonicalForm.exists_bnt_blocked_hasNearestNeighborParentHamiltonian
    {A : MPSTensor d D} [NeZero D] (hA : IsCanonicalForm A) :
    ∃ g : ℕ, ∃ dim : Fin g → ℕ,
      ∃ B : (j : Fin g) → MPSTensor d (dim j),
      IsBasisOfNormalTensors A (fun j => ⟨dim j, B j⟩) ∧
      ∃ p, 0 < p ∧ p ≤ 3 * D ^ 5 ∧
        IsBasisOfNormalTensors (Kraus.block A p)
          (fun j => ⟨dim j, Kraus.block (B j) p⟩) ∧
        HasParentHamiltonianGroundSpaceSpanning
          (Kraus.block A p) 2
          (fun j => Kraus.block (B j) p) := by
  let data := Classical.choice hA
  let ref := data.bntRefinement
  let dim : Fin data.phaseClasses.g → ℕ := fun j =>
    data.dim (data.representativeIndex j)
  let B : (j : Fin data.phaseClasses.g) → MPSTensor d (dim j) := fun j =>
    data.blocks (data.representativeIndex j)
  have hBNT : IsBasisOfNormalTensors A (fun j => ⟨dim j, B j⟩) := by
    simpa [dim, B] using ref.representativesBNT
  obtain ⟨p, hp, hpBound, hSpan⟩ :=
    hBNT.exists_positive_wordTupleSpanTop_le_three_cap_pow_five
      (NeZero.pos D) (by simpa [dim] using data.sum_representative_dim_le)
  have hOne : WordTupleSpanTop (fun j => Kraus.block (B j) p) 1 :=
    wordTupleSpanTop_block_one B hSpan
  have hLocal :
      groundSpace (Kraus.block A p) 2 =
        ⨆ j : Fin data.phaseClasses.g,
          groundSpace (Kraus.block (B j) p) 2 := by
    simpa [B] using
      data.groundSpace_block_eq_iSup_representatives ref hp (by omega : 0 < 2)
  refine ⟨data.phaseClasses.g, dim, B, hBNT, p, hp, hpBound,
    hBNT.block hp, ?_⟩
  by_cases hd : d = 0
  · subst d
    intro N hN
    ext ψ
    have hψ : ψ = 0 := by
      funext σ
      exact Fin.elim0 (σ ⟨0, by omega⟩ ⟨0, hp⟩)
    subst ψ
    simp
  · let : NeZero d := ⟨hd⟩
    let blocks : (j : Fin data.phaseClasses.g) →
        MPTensor (Fin p → Fin d) (Fin (dim j)) :=
      fun j ↦ Kraus.block (B j) p
    let : ∀ j : Fin data.phaseClasses.g, NeZero (dim j) := fun j ↦
      ⟨(hBNT.blocks_normal j).bondDim_ne_zero⟩
    have hDirect :
        HasParentHamiltonianGroundSpaceSpanning
          (toTensorFromBlocks (α := Fin p → Fin d) (fun _ ↦ 1) blocks) 2 blocks := by
      exact
        hasParentHamiltonianGroundSpaceSpanning_toTensorFromBlocks_of_wordTupleSpanTop_one
          (fun _ ↦ 1) blocks (by simp) hOne
    have hDirectLocal :
        groundSpace
            (toTensorFromBlocks (α := Fin p → Fin d) (fun _ ↦ 1) blocks) 2 =
          ⨆ j : Fin data.phaseClasses.g, groundSpace (blocks j) 2 :=
      groundSpace_toTensorFromBlocks_eq_iSup (fun _ ↦ 1) blocks (by simp) 2
    have hActualDirect :
        groundSpace (Kraus.block A p) 2 =
          groundSpace
            (toTensorFromBlocks (α := Fin p → Fin d) (fun _ ↦ 1) blocks) 2 := by
      exact hLocal.trans hDirectLocal.symm
    exact hDirect.of_groundSpace_eq hActualDirect

end

end MPSTensor
