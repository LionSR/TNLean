/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
public import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
public import TNLean.MPS.CanonicalForm.PhysicalReindex
public import TNLean.MPS.CanonicalForm.VerticalForm.VerticalCF
public import TNLean.MPS.Operator.DensityOperator.ZCL
public import TNLean.MPS.CanonicalForm.SimpleMPO.Simple
public import TNLean.MPS.Examples.Dimer.TwistedDimerHorizontalCF

/-!
# The twisted quantum dimer is not simple

**Scope: Definition 4.7 fails for the twisted dimer at every blocking
length.** The $\mathbb Z_2$-twisted quantum dimer `T` of
`TNLean.MPS.Examples.Dimer.TwistedDimer` is a project example, not a tensor stated in
the source. Its tensor on the pair alphabet is in literal canonical form with the two
rescaled horizontal blocks (`TNLean.MPS.Examples.Dimer.TwistedDimerHorizontalCF`).
Blocking $L$ sites keeps this canonical form, and its BNT refinement supplies
a BNT sector presentation of the blocked tensor. The rescaled
block $k = 1$ has vanishing physical-trace transfer, and blocking raises the
physical-trace transfer to the $L$-th power, so the representative of the
phase class of the blocked block $k = 1$ has nilpotent ket-against-bra
contraction. Presentation independence of nonnilpotency
(`MPOTensor.bnt_basis_not_isNilpotent_iff`) then rules out every presentation
with only nonnilpotent representatives, at every positive blocking length.

## Main results

* `blockedCanonicalFormData` — the literal canonical form of the blocked
  tensor, on the blocked pair alphabet;
* `T_not_isSimple` — the twisted dimer is not simple in the sense of
  Definition 4.7.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Definition 4.7, lines 815--822, and lines 995--1010 (project example, not a
  tensor stated in the source)
-/

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace MPOTensor.TwistedDimer

/-- The literal canonical form of the $L$-site blocking of the twisted dimer, obtained by blocking
`canonicalFormData` and identifying `Fin L → Fin 8 × Fin 8` with
`(Fin L → Fin 8) × (Fin L → Fin 8)`.

Source: arXiv:1606.00608, Section 2.3, lines 214--245, blocked as in lines
317--345 (project example). -/
def blockedCanonicalFormData (L : ℕ) (hL : 0 < L) :
    MPTensor.CanonicalFormData (T.blockOp L) :=
  (canonicalFormData.block L hL).reindexPhysical
    (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ Fin 8) (fun _ ↦ Fin 8)).symm

/-- The retained blocks of the blocked canonical form are the blocked rescaled horizontal
blocks. -/
lemma blockedCanonicalFormData_blocks (L : ℕ) (hL : 0 < L) (k : Fin 2) :
    (blockedCanonicalFormData L hL).blocks k = (normalizedBlock k).blockOp L :=
  rfl

/-- The blocked rescaled block $k = 1$ has vanishing ket-against-bra
contraction: the one-site physical-trace transfer vanishes
(`physTraceTransfer_normalizedBlock_one`), and blocking raises it to a
positive power (`MPOTensor.physTraceTransfer_blockOp`). -/
lemma physTraceTransfer_blockedCanonicalFormData_blocks_one (L : ℕ) (hL : 0 < L) :
    physTraceTransfer ((blockedCanonicalFormData L hL).blocks (1 : Fin 2)) = 0 := by
  have h : physTraceTransfer ((normalizedBlock 1).blockOp L) = 0 := by
    rw [physTraceTransfer_blockOp, physTraceTransfer_normalizedBlock_one, zero_pow hL.ne']
  exact (congrArg physTraceTransfer (blockedCanonicalFormData_blocks L hL 1)).trans h

/-- **The twisted quantum dimer is not simple** in the sense of
arXiv:1606.00608, Definition 4.7, lines 815--822.

Fix a positive blocking length $L$ and a BNT sector presentation $P$ of the
blocked tensor. The BNT refinement of the blocked literal
canonical form `blockedCanonicalFormData` is another presentation $Q$, whose
representatives are chosen among the two blocked rescaled horizontal blocks.
The blocked block $k = 1$ is a gauge-phase multiple of its class representative,
and its ket-against-bra contraction vanishes, so that representative has
nilpotent contraction. By presentation independence
(`bnt_basis_not_isNilpotent_iff`), $P$ also has a representative with
nilpotent contraction.

This is a project example, not a tensor stated in the source. -/
theorem T_not_isSimple : ¬ IsSimple T := by
  rintro ⟨_, L, hL, P, hPres, hNonNil⟩
  let data := blockedCanonicalFormData L hL
  let ref := data.bntRefinement
  have hQ := ref.isBNTSectorPresentation (show (0 : ℕ) < 2 by norm_num)
  have hAll := (bnt_basis_not_isNilpotent_iff hPres hQ).mp hNonNil
  let k₁ : Fin data.r := (1 : Fin 2)
  apply hAll (data.classCopy k₁).1
  have hGauge : MPTensor.GaugePhaseEquiv
      (cast (congr_arg (fun n ↦ MPTensor ((Fin L → Fin 8) × (Fin L → Fin 8)) (Fin n))
          (ref.copyDimEq k₁))
        (data.blocks (data.representativeIndex (data.classCopy k₁).1)))
      (data.blocks k₁) :=
    ⟨ref.copyGauge k₁, ref.copyPhase k₁,
      Complex.ne_zero_of_norm_eq_one (ref.copyPhaseNorm k₁), ref.blocks_eq k₁⟩
  have hNil : IsNilpotent (physTraceTransfer (data.blocks k₁)) := by
    rw [physTraceTransfer_blockedCanonicalFormData_blocks_one]
    exact IsNilpotent.zero
  exact (isNilpotent_physTraceTransfer_cast_iff (ref.copyDimEq k₁) _).mp
    ((isNilpotent_physTraceTransfer_iff_of_gaugePhaseEquiv hGauge).mpr hNil)

end MPOTensor.TwistedDimer
