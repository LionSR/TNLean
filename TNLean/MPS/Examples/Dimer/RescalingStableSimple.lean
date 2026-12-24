/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
public import TNLean.MPS.CanonicalForm.PhysicalReindex
public import TNLean.MPS.Examples.Dimer.RescalingStableLengthDependentRFPCanonicalForm
public import TNLean.MPS.CanonicalForm.SimpleMPO.Simple

/-!
# Simplicity of the dimer tensor

The rescaling-stable dimer tensor is simple in the sense of arXiv:1606.00608,
Definition 4.7. The witness uses blocking length one and the BNT refinement of
the tensor's literal CPSV canonical form. Its retained block has nonnilpotent
ket-against-bra contraction.

## Main results

* `blockOp_R_one`: one-site blocking is the canonical physical relabeling of the
  dimer tensor.
* `R_isSimple`: the dimer satisfies Definition 4.7.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Definition 4.7, lines 815--822
-/

@[expose] public section

open scoped Matrix BigOperators

noncomputable section

namespace MPOTensor.RescalingStableLengthDependentRFP

/-- The canonical relabeling from the ket-bra alphabet after one-site blocking to the
original ket-bra alphabet. -/
def oneSitePairEquiv :
    (Fin 1 → Fin 4) × (Fin 1 → Fin 4) ≃ Fin 4 × Fin 4 :=
  Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin 4)) (Equiv.funUnique (Fin 1) (Fin 4))

/-- One-site physical blocking of the dimer is the canonical physical relabeling of the
dimer tensor. -/
theorem blockOp_R_one :
    R.blockOp 1 = Kraus.reindexPhysical oneSitePairEquiv R := by
  funext ⟨a, b⟩
  simp [Kraus.reindexPhysical, oneSitePairEquiv]

/-- The rescaling-stable dimer tensor is simple in the sense of Definition 4.7.

The positive blocking length is $L=1$. The BNT is the representative family
supplied by the BNT refinement of `canonicalFormData`; its only retained
normal block is `retainedBlock`, whose physical-trace transfer is
nonnilpotent.

This theorem does not assert simplicity for every positive blocking.

Source: arXiv:1606.00608, Definition 4.7, lines 815--822. -/
theorem R_isSimple : MPOTensor.IsSimple R := by
  let data := canonicalFormData.reindexPhysical oneSitePairEquiv
  let ref := data.bntRefinement
  refine ⟨R_isMPDO, 1, by norm_num, ref.representativeSectorDecomposition, ?_, ?_⟩
  · rw [blockOp_R_one]
    exact ref.isBNTSectorPresentation Nat.one_pos
  · intro j
    change ¬ IsNilpotent (MPOTensor.physTraceTransfer
      (Kraus.reindexPhysical oneSitePairEquiv retainedBlock))
    have hTransfer : MPOTensor.physTraceTransfer
        (Kraus.reindexPhysical oneSitePairEquiv retainedBlock) =
        MPOTensor.physTraceTransfer retainedBlock := by
      simp only [MPOTensor.physTraceTransfer, Kraus.reindexPhysical, oneSitePairEquiv,
        Equiv.prodCongr_apply, Prod.map]
      exact (Equiv.funUnique (Fin 1) (Fin 4)).sum_comp (fun i : Fin 4 => retainedBlock (i, i))
    rw [hTransfer]
    exact physTraceTransfer_retainedBlock_not_isNilpotent

end MPOTensor.RescalingStableLengthDependentRFP
