/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PhysicalSector.CommutingBondEtaCyclicCore
public import TNLean.MPS.Operator.Periodic.CyclicEdgeWeightTensor

/-!
# Cyclic edge weights of neighboring operators

In the sector coordinates of a commuting bond, the product of its translates
has the entries `∏ₙ W (σₙ, τₙ; σₙ₊₁, τₙ₊₁)`, where `W` is the direct sum of the
neighboring operators.  This file defines `W` and identifies the closed operator
of the corresponding tensor with the direct sum of the cyclic products.

## Main declarations

* `MPOTensor.etaCyclicEdgeWeight`
* `MPOTensor.reindex_mpo_cyclicEdgeWeightTensor_etaCyclicEdgeWeight`

## References

* arXiv:1606.00608, Appendix C.2, equation `sigmaNK2`, lines 1581--1593.
-/

@[expose] public section

section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace MPOTensor

variable {d : ℕ}

/-- The scalar edge weight obtained from a family of neighboring operators.

The current site contributes its right coordinate and the following site
contributes its left coordinate.  The block-diagonal matrix forces the ket and
bra sector labels to agree at both endpoints of the edge.

Source: arXiv:1606.00608, Appendix C.2, equation `sigmaNK2`, lines
1586--1593. -/
noncomputable def etaCyclicEdgeWeight {K : ℕ} (dl dr : Fin K → ℕ)
    (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)
    (η : (q h : Fin K) →
      Matrix (Matrix.EtaEdgeIndex dl dr q h)
        (Matrix.EtaEdgeIndex dl dr q h) ℂ) :
    Fin d → Fin d → Fin d → Fin d → ℂ :=
  fun i j i' j' ↦
    let x := e.symm i
    let y := e.symm j
    let x' := e.symm i'
    let y' := e.symm j'
    Matrix.blockDiagonal' (fun qh : Fin K × Fin K ↦ η qh.1 qh.2)
      ⟨(x.1, x'.1), (x.2.1, x'.2.2)⟩
      ⟨(y.1, y'.1), (y.2.1, y'.2.2)⟩

/-- The cyclic edge-weight tensor is the direct sum of the cyclic products of
the neighboring operators in sector-edge coordinates.

Source: arXiv:1606.00608, Appendix C.2, equation `sigmaNK2`, lines
1581--1589. -/
theorem reindex_mpo_cyclicEdgeWeightTensor_etaCyclicEdgeWeight
    {K N : ℕ} [NeZero N] (dl dr : Fin K → ℕ)
    (e : Matrix.EtaSiteIndex K dl dr ≃ Fin d)
    (η : (q h : Fin K) →
      Matrix (Matrix.EtaEdgeIndex dl dr q h)
        (Matrix.EtaEdgeIndex dl dr q h) ℂ) :
    Matrix.reindex (Matrix.etaCyclicEdgeEquiv dl dr e)
        (Matrix.etaCyclicEdgeEquiv dl dr e)
        (mpo (cyclicEdgeWeightTensor (etaCyclicEdgeWeight dl dr e η)) N) =
      Matrix.blockDiagonal' fun k : Fin N → Fin K ↦
        fun x y ↦ ∏ n : Fin N, η (k n) (k (n + 1)) (x n) (y n) := by
  classical
  let P : (k : Fin N → Fin K) →
      Matrix ((n : Fin N) → Matrix.EtaEdgeIndex dl dr (k n) (k (n + 1)))
        ((n : Fin N) → Matrix.EtaEdgeIndex dl dr (k n) (k (n + 1))) ℂ :=
    fun k x y => ∏ n : Fin N, η (k n) (k (n + 1)) (x n) (y n)
  ext ⟨k, x⟩ ⟨h, y⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    mpo_cyclicEdgeWeightTensor]
  change _ = Matrix.blockDiagonal' P ⟨k, x⟩ ⟨h, y⟩
  by_cases hkh : k = h
  · subst h
    apply Eq.trans ?_ (Matrix.blockDiagonal'_apply_eq P k x y).symm
    apply Finset.prod_congr rfl
    intro n _
    have hx (m : Fin N) :
        e.symm ((Matrix.etaCyclicEdgeEquiv dl dr e).symm ⟨k, x⟩ m) =
          ⟨k m, (Matrix.etaFixedSectorCyclicEdgeEquiv dl dr k).symm x m⟩ := by
      rw [Matrix.etaCyclicEdgeEquiv_symm_apply, e.symm_apply_apply]
    have hy (m : Fin N) :
        e.symm ((Matrix.etaCyclicEdgeEquiv dl dr e).symm ⟨k, y⟩ m) =
          ⟨k m, (Matrix.etaFixedSectorCyclicEdgeEquiv dl dr k).symm y m⟩ := by
      rw [Matrix.etaCyclicEdgeEquiv_symm_apply, e.symm_apply_apply]
    rw [etaCyclicEdgeWeight]
    rw [hx n, hx (n + 1), hy n, hy (n + 1)]
    rw [Matrix.blockDiagonal'_apply_eq]
    exact congrArg₂ (η (k n) (k (n + 1)))
      (Matrix.etaFixedSectorCyclicEdgeEquiv_symm_edge dl dr k x n)
      (Matrix.etaFixedSectorCyclicEdgeEquiv_symm_edge dl dr k y n)
  · apply Eq.trans ?_ (Matrix.blockDiagonal'_apply_ne P x y hkh).symm
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hkh
    apply Finset.prod_eq_zero (Finset.mem_univ n)
    have hk :
        (e.symm ((Matrix.etaCyclicEdgeEquiv dl dr e).symm ⟨k, x⟩ n)).1 = k n := by
      rw [Matrix.etaCyclicEdgeEquiv_symm_apply, e.symm_apply_apply]
    have hh :
        (e.symm ((Matrix.etaCyclicEdgeEquiv dl dr e).symm ⟨h, y⟩ n)).1 = h n := by
      rw [Matrix.etaCyclicEdgeEquiv_symm_apply, e.symm_apply_apply]
    rw [etaCyclicEdgeWeight]
    rw [Matrix.blockDiagonal'_apply_ne]
    intro hpairs
    apply hn
    simpa only [hk, hh] using congrArg Prod.fst hpairs

end MPOTensor

end
