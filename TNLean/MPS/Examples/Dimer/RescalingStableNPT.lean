/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dimer.RescalingStableLengthDependentRFPViaTS
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Operator.PhysicalSector.CommutingOverlappingCoordinates
public import QICLean.Channel.Entanglement.Separable
public import TNLean.Algebra.QubitBasics
import TNLean.MPS.MPDO.RFP.ProperIntervalMarkov

/-!
# Entanglement of adjacent sites in the rescaling-stable dimer

The proper two-site marginal has maximally mixed outer bits. On the inner
bits the bond state has coherence \(9/32\) between \(00\) and \(11\).
Fixing both outer bits to zero, the partial transpose therefore has an
entry \(9/128\) between \(01\) and \(10\) and zero diagonal there.
A positive semidefinite matrix with a zero diagonal entry has a zero
column at that index. The contradiction persists in any larger state
whose restriction to the dimer labels is a nonzero multiple of this marginal.

## References

* A. Peres, *Separability Criterion for Density Matrices*, arXiv:quant-ph/9604005.
* J. I. Cirac, D. Pérez-García, N. Schuch and F. Verstraete,
  arXiv:1606.00608, Definition 4.1.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace MPOTensor.RescalingStableLengthDependentRFP

/-- In the proper pair, the two outer bits are independent of one another
and of the inner bond, each with density matrix \(I/2\). -/
theorem physClose2_R_physTraceTransfer_apply (l r l' r' u v u' v' : Fin 2) :
    physClose2 R (physTraceTransfer R)
        (Fin.twoProdEquiv (l, u), Fin.twoProdEquiv (v, r)) (Fin.twoProdEquiv (l', u'),
            Fin.twoProdEquiv (v', r')) =
      if l = l' ∧ r = r' then (1 / 4 : ℂ) * bondInsertion (u, v) (u', v') else 0 := by
  let t := fun a ↦ (A a).trace
  have he : physTraceTransfer R = (25 / 32 : ℂ) • Matrix.vecMulVec t t := by
    ext a b
    rw [physTraceTransfer_R_entry, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      mul_assoc]
  have ht (i j : Fin 2) :
      (fun a ↦ A a i j) ⬝ᵥ t = if i = j then (16 / 25 : ℂ) else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [dotProduct, Fin.sum_univ_four, t, A]
  rw [physClose2_R_apply, physClose1_apply, R_eq_vecMulVec, he]
  simp only [bondBit1_eq_bondEquiv_symm_fst, bondBit2_eq_bondEquiv_symm_snd,
    Equiv.symm_apply_apply, smul_mul_assoc, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul, Matrix.trace_smul, Matrix.trace_vecMulVec, ht, smul_eq_mul]
  by_cases hl : l = l' <;> by_cases hr : r = r' <;> norm_num [hl, hr]

/-- A nonzero multiple of the dimer marginal on a product of local coordinate
subspaces obstructs positivity of the partial transpose on the entire space. -/
theorem not_isPPT_of_dimer_submatrix {d : ℕ} {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (f : Fin 4 → Fin d) {c : ℂ} (hc : c ≠ 0)
    (hρ : ∀ a b a' b', ρ (f a, f b) (f a', f b') =
      c * physClose2 R (physTraceTransfer R) (a, b) (a', b')) :
    ¬ ρ.IsPPT := by
  intro hppt
  rw [Matrix.IsPPT] at hppt
  let p := (f (Fin.twoProdEquiv (0, 0)), f (Fin.twoProdEquiv (1, 0)))
  let q := (f (Fin.twoProdEquiv (0, 1)), f (Fin.twoProdEquiv (0, 0)))
  have hdiag : Matrix.partialTransposeLeft ρ p p = 0 := by
    simp only [p, Matrix.partialTransposeLeft_apply, hρ, physClose2_R_physTraceTransfer_apply]
    norm_num [bondInsertion]
  have hcross : Matrix.partialTransposeLeft ρ q p = c * (9 / 128) := by
    simp only [p, q, Matrix.partialTransposeLeft_apply, hρ, physClose2_R_physTraceTransfer_apply]
    norm_num [bondInsertion, wMat]
  have hcol := (hppt.dotProduct_mulVec_zero_iff (x := Pi.single p (1 : ℂ))).mp (by
    rw [Pi.star_single, star_one, single_one_dotProduct, Matrix.mulVec_single_one,
      Matrix.col_apply, hdiag])
  rw [Matrix.mulVec_single_one] at hcol
  exact mul_ne_zero hc (by norm_num : (9 / 128 : ℂ) ≠ 0) (hcross.symm.trans (congrFun hcol q))

/-- The dimer pair obtained by tracing out one site of the three-site ring is NPT. -/
theorem not_isPPT_physClose2_R : ¬ (physClose2 R (physTraceTransfer R)).IsPPT :=
  not_isPPT_of_dimer_submatrix id one_ne_zero fun _ _ _ _ ↦ (one_mul _).symm

/-- At a fixed point, the same dimer restriction at the trace boundary
certifies NPT of the normalized pair on every ring with a nonempty complement. -/
theorem not_isPPT_reducedBlockState_of_dimer_submatrix {d D : ℕ} {M : MPOTensor d D}
    (hM : IsRFPViaTS M) (f : Fin 4 → Fin d) {c : ℂ} (hc : c ≠ 0)
    (hρ : ∀ a b a' b', physClose2 M (physTraceTransfer M) (f a, f b) (f a', f b') =
      c * physClose2 R (physTraceTransfer R) (a, b) (a', b')) {N : ℕ} (hN : 2 < N) :
    ¬ (pairBondMatrix (M.reducedBlockState N 2 hN.le)).IsPPT := by
  have hne : physTraceTransfer M ≠ 0 := by
    intro h
    apply not_isPPT_of_dimer_submatrix f hc hρ
    rw [h, map_zero]
    exact Matrix.PosSemidef.zero
  have ht := trace_mpo_ne_zero_of_isSourceZCL M (isSourceZCL_of_isRFPViaTS M hM hne) Nat.one_pos
  rw [hM.reducedBlockState_eq_physCloseN hN]
  refine not_isPPT_of_dimer_submatrix f (mul_ne_zero (inv_ne_zero ht) hc) ?_
  intro a b a' b'
  rw [mul_assoc, ← hρ, ← physCloseN_two_eq_physClose2]
  rfl

/-- In particular every proper pair of the dimer is entangled by the Peres criterion. -/
theorem not_isSeparable_reducedBlockState_R {N : ℕ} (hN : 2 < N) :
    ¬ (pairBondMatrix (R.reducedBlockState N 2 hN.le)).IsSeparable :=
  fun h ↦ not_isPPT_reducedBlockState_of_dimer_submatrix isRFPViaTS_R id one_ne_zero
    (fun _ _ _ _ ↦ (one_mul _).symm) hN h.isPPT

end MPOTensor.RescalingStableLengthDependentRFP
