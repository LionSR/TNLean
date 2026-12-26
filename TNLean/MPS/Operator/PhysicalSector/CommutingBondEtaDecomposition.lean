/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PhysicalSector.CommutingOverlappingCoordinates

/-!
# Neighboring operators from a commuting bond

This file extracts the positive neighboring operators in the spatial decomposition of a
single translation-invariant commuting bond.  The same one-site unitary is used at both
ends of the bond, so the resulting family is independent of the position of the bond in a
finite chain.

## Main declarations

* `Matrix.etaPairSpatialBlockEquiv`
* `Matrix.exists_positive_etaPair_decomposition_of_overlappingLifts_commute`
* `MPOTensor.CommutingBond.exists_positive_eta_pairBond_decomposition`

## References

* S. Beigi, J. Phys. A 45 (2012) 025306, Lemma 2.1.
* arXiv:1606.00608, Appendix C.2, equation sigmaNK2, lines 1581--1605.
-/

@[expose] public section

open scoped ComplexOrder Kronecker Matrix

namespace Matrix

variable {d : ℕ}

/-- The index equivalence which orders a pair of spatially decomposed sites as
\[
  H_{q,l}\otimes(H_{q,r}\otimes H_{h,l})\otimes H_{h,r}.
\]

This is the order in which a neighboring operator acts between sectors \(q\) and \(h\) in
arXiv:1606.00608, Appendix C.2, equation sigmaNK2, lines 1581--1589. -/
def etaPairSpatialBlockEquiv {K : ℕ} {dl dr : Fin K → ℕ}
    (e : ((q : Fin K) × (Fin (dr q) × Fin (dl q))) ≃ Fin d) :
    ((qh : Fin K × Fin K) ×
      ((Fin (dl qh.1) × (Fin (dr qh.1) × Fin (dl qh.2))) × Fin (dr qh.2))) ≃
      (Fin d × Fin d) where
  toFun x :=
    (e ⟨x.1.1, (x.2.1.2.1, x.2.1.1)⟩,
      e ⟨x.1.2, (x.2.2, x.2.1.2.2)⟩)
  invFun y :=
    let x := e.symm y.1
    let z := e.symm y.2
    ⟨(x.1, z.1), ((x.2.2, (x.2.1, z.2.2)), z.2.1)⟩
  left_inv x := by
    obtain ⟨⟨q, h⟩, ⟨⟨lq, rq, lh⟩, rh⟩⟩ := x
    simp only
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv y := by
    obtain ⟨i, j⟩ := y
    simp only
    rw [e.apply_symm_apply, e.apply_symm_apply]

/-- Conjugating by `1 ⊗ U` and then by `U ⊗ 1` is conjugating by `U ⊗ U`. -/
private theorem conj_kronecker_self_apply_left
    (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (x x' j j' : Fin d) :
    (star (U ⊗ₖ U) * B * (U ⊗ₖ U)) (x, j) (x', j') =
      ∑ i', (∑ i, star U x i * (star ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) * B *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U)) (i, j) (i', j')) * U i' x' := by
  have h : U ⊗ₖ U = (1 ⊗ₖ U) * (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hM : star (U ⊗ₖ U) * B * (U ⊗ₖ U) = star (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
      (star ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) * B * (1 ⊗ₖ U)) * (U ⊗ₖ 1) := by
    simp only [h, star_mul, Matrix.mul_assoc]
  rw [hM]
  generalize star ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) * B * (1 ⊗ₖ U) = M
  simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_apply,
    kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp

/-- Conjugating by `U ⊗ 1` and then by `1 ⊗ U` is conjugating by `U ⊗ U`. -/
private theorem conj_kronecker_self_apply_right
    (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (x x' j j' : Fin d) :
    (star (U ⊗ₖ U) * B * (U ⊗ₖ U)) (x, j) (x', j') =
      ∑ i', (∑ i, star U j i * (star (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * B *
        (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))) (x, i) (x', i')) * U i' j' := by
  have h : U ⊗ₖ U = (U ⊗ₖ 1) * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hM : star (U ⊗ₖ U) * B * (U ⊗ₖ U) = star ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) *
      (star (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * B * (U ⊗ₖ 1)) * (1 ⊗ₖ U) := by
    simp only [h, star_mul, Matrix.mul_assoc]
  rw [hM]
  generalize star (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * B * (U ⊗ₖ 1) = M
  simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_apply,
    kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp

/-- A positive two-site operator whose overlapping translates commute has one spatial
decomposition and a positive neighboring operator \(\eta_{q,h}\) for each ordered pair of
sectors such that
\[
  (U^*\otimes U^*)B(U\otimes U)
    =\bigoplus_{q,h}\mathbf 1_{q,l}\otimes\eta_{q,h}\otimes\mathbf 1_{h,r}.
\]

This is the local matrix argument transporting Beigi's one-sided block actions to the
symmetric two-sided coordinates used in equation sigmaNK2.  It assumes only positivity of
the two-site operator and commutation of its two overlapping lifts.

No zero-correlation-length or area-law hypothesis is used.  In particular, this theorem
does not assert the rank-one trace factorization invoked later in Proposition 4to2.

Source: arXiv:1606.00608, Appendix C.2, equation sigmaNK2 and Proposition 4to2,
lines 1581--1605; Beigi, J. Phys. A 45 (2012) 025306, Lemma 2.1 and Section III,
equation (2). -/
theorem exists_positive_etaPair_decomposition_of_overlappingLifts_commute
    (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hB : B.PosSemidef)
    (hComm : Matrix.leftOverlappingLift B * Matrix.rightOverlappingLift B =
      Matrix.rightOverlappingLift B * Matrix.leftOverlappingLift B) :
    ∃ (K : ℕ) (dl dr : Fin K → ℕ)
      (e : ((q : Fin K) × (Fin (dr q) × Fin (dl q))) ≃ Fin d)
      (U : Matrix (Fin d) (Fin d) ℂ)
      (η : (q h : Fin K) →
        Matrix (Fin (dr q) × Fin (dl h)) (Fin (dr q) × Fin (dl h)) ℂ),
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
        (∀ q, 0 < dl q) ∧ (∀ q, 0 < dr q) ∧
        (∀ q h, (η q h).PosSemidef) ∧
        Matrix.reindex (Matrix.etaPairSpatialBlockEquiv e).symm
            (Matrix.etaPairSpatialBlockEquiv e).symm
            (star (U ⊗ₖ U) * B * (U ⊗ₖ U)) =
          Matrix.blockDiagonal' fun qh : Fin K × Fin K ↦
            ((1 : Matrix (Fin (dl qh.1)) (Fin (dl qh.1)) ℂ) ⊗ₖ
              η qh.1 qh.2) ⊗ₖ
                (1 : Matrix (Fin (dr qh.2)) (Fin (dr qh.2)) ℂ) := by
  classical
  obtain ⟨K, dl, dr, e, U, R, S, hU, hdl, hdr, -, -, hR, hS⟩ :=
    Matrix.exists_unitary_blockActions_of_overlappingLifts_commute B B
      hB.isHermitian hB.isHermitian hComm
  have hR' (i i' h h' rh rh' lh lh') := congrFun₂ hR ⟨h, ((i, lh), rh)⟩ ⟨h', ((i', lh'), rh')⟩
  have hS' (j j' q q' rq rq' lq lq') := congrFun₂ hS ⟨q, (lq, (rq, j))⟩ ⟨q', (lq', (rq', j'))⟩
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, leftSpatialBlockEquiv,
    rightSpatialBlockEquiv, Equiv.coe_fn_mk] at hR' hS'
  let l₀ (q) : Fin (dl q) := ⟨0, hdl q⟩
  let r₀ (q) : Fin (dr q) := ⟨0, hdr q⟩
  set B' := star (U ⊗ₖ U) * B * (U ⊗ₖ U) with hB'
  -- In either factor, `B'` is block diagonal and trivial on the half not seen by `B`.
  have hright (x x' h rh rh' lh lh') : B' (x, e ⟨h, (rh, lh)⟩) (x', e ⟨h, (rh', lh')⟩) =
      (1 : Matrix (Fin (dr h)) (Fin (dr h)) ℂ) rh rh' *
        B' (x, e ⟨h, (r₀ h, lh)⟩) (x', e ⟨h, (r₀ h, lh')⟩) := by
    simp [hB', conj_kronecker_self_apply_left, hR', Matrix.one_apply, Finset.mul_sum]
  have hright_ne (x x' h h' a a') (hh : h ≠ h') : B' (x, e ⟨h, a⟩) (x', e ⟨h', a'⟩) = 0 := by
    simp [hB', conj_kronecker_self_apply_left, hR' _ _ h h' a.1 a'.1 a.2 a'.2,
      blockDiagonal'_apply_ne _ _ _ hh]
  have hleft (y y' q rq rq' lq lq') : B' (e ⟨q, (rq, lq)⟩, y) (e ⟨q, (rq', lq')⟩, y') =
      (1 : Matrix (Fin (dl q)) (Fin (dl q)) ℂ) lq lq' *
        B' (e ⟨q, (rq, l₀ q)⟩, y) (e ⟨q, (rq', l₀ q)⟩, y') := by
    simp [hB', conj_kronecker_self_apply_right, hS', Matrix.one_apply, Finset.mul_sum]
  have hleft_ne (y y' q q' a a') (hq : q ≠ q') : B' (e ⟨q, a⟩, y) (e ⟨q', a'⟩, y') = 0 := by
    simp [hB', conj_kronecker_self_apply_right, hS' _ _ q q' a.1 a'.1 a.2 a'.2,
      blockDiagonal'_apply_ne _ _ _ hq]
  let f (q h) (x : Fin (dr q) × Fin (dl h)) : Fin d × Fin d :=
    (e ⟨q, (x.1, l₀ q)⟩, e ⟨h, (r₀ h, x.2)⟩)
  refine ⟨K, dl, dr, e, U, fun q h ↦ B'.submatrix (f q h) (f q h), hU, hdl, hdr,
    fun q h ↦ (hB.conjTranspose_mul_mul_same (U ⊗ₖ U)).submatrix _, ?_⟩
  ext ⟨⟨q, h⟩, ⟨⟨lq, ⟨rq, lh⟩⟩, rh⟩⟩ ⟨⟨q', h'⟩, ⟨⟨lq', ⟨rq', lh'⟩⟩, rh'⟩⟩
  change B' (e ⟨q, (rq, lq)⟩, e ⟨h, (rh, lh)⟩) (e ⟨q', (rq', lq')⟩, e ⟨h', (rh', lh')⟩) = _
  by_cases hq : q = q'
  · by_cases hh : h = h'
    · subst hq hh
      rw [hleft, hright]
      simp [f, mul_left_comm, mul_comm]
    · rw [blockDiagonal'_apply_ne _ _ _ fun hp ↦ hh (Prod.mk.inj hp).2]
      exact hright_ne _ _ _ _ _ _ hh
  · rw [blockDiagonal'_apply_ne _ _ _ fun hp ↦ hq (Prod.mk.inj hp).1]
    exact hleft_ne _ _ _ _ _ _ hq

end Matrix

namespace MPOTensor.CommutingBond

variable {d : ℕ}

/-- A positive translation-invariant commuting bond has one chain-independent symmetric
eta-pair decomposition.

Source: arXiv:1606.00608, Appendix C.2, equation sigmaNK2 and Proposition 4to2,
lines 1581--1605; Beigi, J. Phys. A 45 (2012) 025306, Lemma 2.1. -/
theorem exists_positive_eta_pairBond_decomposition
    (data : CommutingBond d) :
    ∃ (K : ℕ) (dl dr : Fin K → ℕ)
      (e : ((q : Fin K) × (Fin (dr q) × Fin (dl q))) ≃ Fin d)
      (U : Matrix (Fin d) (Fin d) ℂ)
      (η : (q h : Fin K) →
        Matrix (Fin (dr q) × Fin (dl h)) (Fin (dr q) × Fin (dl h)) ℂ),
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
        (∀ q, 0 < dl q) ∧ (∀ q, 0 < dr q) ∧
        (∀ q h, (η q h).PosSemidef) ∧
        Matrix.reindex (Matrix.etaPairSpatialBlockEquiv e).symm
            (Matrix.etaPairSpatialBlockEquiv e).symm
            (star (U ⊗ₖ U) * data.pairBond * (U ⊗ₖ U)) =
          Matrix.blockDiagonal' fun qh : Fin K × Fin K ↦
            ((1 : Matrix (Fin (dl qh.1)) (Fin (dl qh.1)) ℂ) ⊗ₖ
              η qh.1 qh.2) ⊗ₖ
                (1 : Matrix (Fin (dr qh.2)) (Fin (dr qh.2)) ℂ) := by
  have hpair : data.pairBond.PosSemidef := by
    have hsub := data.bond_pos.submatrix (finTwoArrowEquiv (Fin d)).symm
    simpa [CommutingBond.pairBond, pairBondMatrix,
      Matrix.reindex_apply] using hsub
  exact Matrix.exists_positive_etaPair_decomposition_of_overlappingLifts_commute
    data.pairBond hpair data.overlappingLifts_pairBond_comm

end MPOTensor.CommutingBond
