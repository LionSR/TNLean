/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Algebra.PartialTrace

/-!
# Renormalization fixed points by insertion of a state

Suppose that the two-site physical operator of a density-operator tensor is obtained from its
one-site physical operator by tensoring with one fixed density operator, regrouping the basis
into two sites, and conjugating with one fixed unitary. Then this procedure and its reversal
(undo the unitary and the regrouping, trace out the inserted system) are the two trace-preserving
completely positive maps of the renormalization fixed-point condition.

The case without a unitary, where a site splits into two halves and the density operator is
inserted between the halves, is stated separately.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Definition 4.1
  (lines 645--660)
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker

namespace MPOTensor

variable {α β L R : Type*} [Fintype α] [Fintype β] {D : ℕ}

/-- If the two-site physical operator is the one-site physical operator tensored with a density
operator `ω`, regrouped along `e` and conjugated with a unitary `U`, then the tensor is a
renormalization fixed point in the sense of arXiv:1606.00608, Definition 4.1. -/
theorem isRFPViaTS_of_physClose2_eq_conj [DecidableEq α] (M : MPTensor (α × α) (Fin D))
    (e : α × β ≃ α × α) {ω : Matrix β β ℂ} (hω : ω.PosSemidef) (htr : ω.trace = 1)
    {U : Matrix (α × α) (α × α) ℂ} (hU : Uᴴ * U = 1)
    (h : ∀ X, physClose2 M X =
      U * (physClose1 M X ⊗ₖ ω).submatrix e.symm e.symm * Uᴴ) :
    IsRFPViaTS M := by
  classical
  have hU' : Uᴴᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, mul_eq_one_comm.mp hU]
  refine ⟨Matrix.partialTraceRightLM ∘ₗ Matrix.equivReindexMap e.symm ∘ₗ singleKrausMap Uᴴ,
    singleKrausMap U ∘ₗ Matrix.equivReindexMap e ∘ₗ Matrix.preparationMap ω,
    isChannel_comp (isChannel_comp (singleKrausMap_isChannel _ hU')
      (Matrix.equivReindexMap_isChannel e.symm)) Matrix.partialTraceRightLM_isChannel,
    isChannel_comp (isChannel_comp (Matrix.preparationMap_isChannel ω hω htr)
      (Matrix.equivReindexMap_isChannel e)) (singleKrausMap_isChannel _ hU),
    fun X ↦ ?_, fun X ↦ ?_⟩
  · have hinv : Uᴴ * physClose2 M X * Uᴴᴴ =
        (physClose1 M X ⊗ₖ ω).submatrix e.symm e.symm := by
      rw [h, Matrix.conjTranspose_conjTranspose, mul_assoc, mul_assoc, hU, mul_one, ← mul_assoc,
        hU, one_mul]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, singleKrausMap_apply, hinv]
    change Matrix.partialTraceRight (((physClose1 M X ⊗ₖ ω).submatrix e.symm e.symm).submatrix
      e e) = _
    rw [Matrix.submatrix_submatrix, e.symm_comp_self, Matrix.submatrix_id_id,
      Matrix.partialTraceRight_kronecker, htr, one_smul]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, singleKrausMap_apply, h]
    rfl

variable [Fintype L] [Fintype R]

/-- Regroup a site `(l, r)` and an inserted bond `(u, v)` into the two sites `(l, u)` and
`(v, r)`, where `s` splits a site into its left and right halves. -/
def bondInsertionEquiv {α L R : Type*} (s : L × R ≃ α) : α × (R × L) ≃ α × α where
  toFun a := (s ((s.symm a.1).1, a.2.1), s (a.2.2, (s.symm a.1).2))
  invFun a := (s ((s.symm a.1).1, (s.symm a.2).2), ((s.symm a.1).2, (s.symm a.2).1))
  left_inv a := by simp
  right_inv a := by simp

/-- If the two-site physical operator is the one-site physical operator on the outer halves
tensored with a density operator `ω` on the inner halves, then the tensor is a renormalization
fixed point in the sense of arXiv:1606.00608, Definition 4.1. -/
theorem isRFPViaTS_of_physClose2_eq_mul (M : MPTensor (α × α) (Fin D)) (s : L × R ≃ α)
    {ω : Matrix (R × L) (R × L) ℂ} (hω : ω.PosSemidef) (htr : ω.trace = 1)
    (h : ∀ X l r l' r' u v u' v',
      physClose2 M X (s (l, u), s (v, r)) (s (l', u'), s (v', r')) =
        physClose1 M X (s (l, r)) (s (l', r')) * ω (u, v) (u', v')) :
    IsRFPViaTS M := by
  classical
  refine isRFPViaTS_of_physClose2_eq_conj M (bondInsertionEquiv s) hω htr (U := 1) (by simp)
    fun X ↦ ?_
  rw [Matrix.conjTranspose_one, one_mul, mul_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  obtain ⟨⟨l, u⟩, rfl⟩ := s.surjective i₁
  obtain ⟨⟨v, r⟩, rfl⟩ := s.surjective i₂
  obtain ⟨⟨l', u'⟩, rfl⟩ := s.surjective j₁
  obtain ⟨⟨v', r'⟩, rfl⟩ := s.surjective j₂
  rw [h]
  simp [bondInsertionEquiv]

end MPOTensor
