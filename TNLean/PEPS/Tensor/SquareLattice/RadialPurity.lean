/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.SquareLattice.SquareLatticeBoundaryRFPIsotropic
import TNLean.PEPS.Tensor.SquareLattice.SquareLatticeTransferSymmetry
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Algebra.Unitary.MatrixIsometryEntries

/-!
# Exact radial transfer forces the horizontal insertion to be pure

A consequence of the two-site equation in arXiv:1606.00608, Section 4.2,
lines 716–729. Conjugating the two-column row transfer by the horizontal
unitary splits off conjugation by the insert. If the boundaries are
exactly fixed at circumferences one and two, the insert has a pure output.
The two axes need not have the same dimension.

## References

* Cirac, Pérez-García, Schuch and Verstraete, arXiv:1606.00608v4, Section 4.2.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder Matrix.Norms.Frobenius
open Matrix MPOTensor

namespace TNLean.PEPS

variable {d Dh Dv : ℕ}
  {A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ}
  {U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ}
  {V : Matrix (Fin d × Fin d) (Fin d) ℂ} {B : Matrix (Fin Dv) (Fin Dv) ℂ}

private theorem trace_square_le {X : Matrix (Fin Dv) (Fin Dv) ℂ}
    (ht : (X * Xᴴ).trace = 1) :
    ((X * Xᴴ) * (X * Xᴴ)ᴴ).trace.re ≤ 1 := by
  have hF (Y : Matrix (Fin Dv) (Fin Dv) ℂ) : (Y * Yᴴ).trace.re = ‖Y‖ ^ 2 := by
    rw [Matrix.trace_mul_comm, Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
  have hx : ‖X‖ ^ 2 = 1 := by rw [← hF, ht, Complex.one_re]
  rw [hF]
  calc
    _ ≤ (‖X‖ * ‖Xᴴ‖) ^ 2 := by gcongr; exact Matrix.frobenius_norm_mul _ _
    _ = 1 := by rw [Matrix.frobenius_norm_conjTranspose, ← sq, hx, one_pow]

private theorem pure_of_fixed (ht : (B * Bᴴ).trace = 1)
    (hf : B * (B * Bᴴ) * Bᴴ = B * Bᴴ) :
    (B * Bᴴ) * (B * Bᴴ) = B * Bᴴ := by
  have h := eq_trace_smul_of_norm_trace_eq_one (trace_square_le ht)
    (trace_square_le (X := Bᴴ) (by rw [conjTranspose_conjTranspose, trace_mul_comm, ht]))
  rw [conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] at h
  have he : ((B * Bᴴ) * (Bᴴ * B)).trace = 1 := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, hf, ht]
  rw [he, one_smul] at h
  have hn := h norm_one
  calc
    _ = B * (Bᴴ * B) * Bᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hn, hf]

private theorem mix_kraus {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    [DecidableEq ι] (W : Matrix κ ι ℂ) (hW : Wᴴ * W = 1)
    (K : ι → Matrix α α ℂ) (X : Matrix α α ℂ) :
    ∑ j, (∑ i, W j i • K i) * X * (∑ i, W j i • K i)ᴴ =
      ∑ i, K i * X * (K i)ᴴ := by
  simp only [conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one W hW]
  simp [ite_smul]

local notation "e₁" => Equiv.symm (Equiv.funUnique (Fin 1) (Fin Dv))
local notation "e₂" => Equiv.symm (finTwoArrowEquiv (Fin Dv))

private theorem row_conj (h : IsPEPSHorizontalBlocking A U V B) (s : Fin d × Fin d) :
    U * (rowOperator A ((finTwoArrowEquiv _).symm s)).submatrix e₂ e₂ * Uᴴ =
      (∑ t, V s t • (rowOperator A (fun _ : Fin 1 ↦ t)).submatrix e₁ e₁) ⊗ₖ B := by
  have h₂ : (rowOperator A ((finTwoArrowEquiv _).symm s)).submatrix e₂ e₂ =
      ∑ l, twoSiteVerticalMatrix A l l s.1 s.2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [rowOperator, horizontalMatrix, trace, List.ofFn_succ, Matrix.mul_apply,
      finTwoArrowEquiv, twoSiteVerticalMatrix, Matrix.sum_apply]
  have h₁ (t : Fin d) : (rowOperator A (fun _ : Fin 1 ↦ t)).submatrix e₁ e₁ =
      ∑ l, oneSiteVerticalMatrix A l l t := by
    ext i j
    simp [rowOperator, horizontalMatrix, trace, List.ofFn_succ, oneSiteVerticalMatrix,
      Matrix.sum_apply, Equiv.funUnique]
  rw [h₂, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [h.conj_twoSiteVerticalMatrix, h₁, Finset.smul_sum]
  rw [← sum_kronecker, Finset.sum_comm]

/-- The two-column row transfer on a product in the disentangled basis.
Only horizontal blocking is used and neither factor is assumed positive. -/
theorem IsPEPSHorizontalBlocking.rowTransfer_two (h : IsPEPSHorizontalBlocking A U V B)
    (X : Matrix (Fin 2 → Fin Dv) (Fin 2 → Fin Dv) ℂ)
    (Y : Matrix (Fin 1 → Fin Dv) (Fin 1 → Fin Dv) ℂ) (Z : Matrix (Fin Dv) (Fin Dv) ℂ)
    (hX : U * X.submatrix e₂ e₂ * Uᴴ = Y.submatrix e₁ e₁ ⊗ₖ Z) :
    U * (rowTransferOperator A 2 X).submatrix e₂ e₂ * Uᴴ =
      (rowTransferOperator A 1 Y).submatrix e₁ e₁ ⊗ₖ (B * Z * Bᴴ) := by
  rw [rowTransferOperator_eq_sum_rowOperator, rowTransferOperator_eq_sum_rowOperator,
    ← (finTwoArrowEquiv (Fin d)).symm.sum_comp, ← (Equiv.funUnique (Fin 1) (Fin d)).symm.sum_comp]
  simp only [submatrix_sum, Matrix.mul_sum, Matrix.sum_mul, ← submatrix_mul_equiv _ _ e₂ e₂ e₂,
    ← submatrix_mul_equiv _ _ e₁ e₁ e₁, ← conjTranspose_submatrix]
  have hc (P : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ) :
      U * (P * X.submatrix e₂ e₂ * Pᴴ) * Uᴴ =
        (U * P * Uᴴ) * (U * X.submatrix e₂ e₂ * Uᴴ) * (U * P * Uᴴ)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, h.unitary, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U,
      h.unitary, Matrix.one_mul]
  simp_rw [hc, hX, row_conj h, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [← sum_kronecker, mix_kraus V h.isometry (fun t ↦
    (rowOperator A (fun _ : Fin 1 ↦ t)).submatrix e₁ e₁)]
  rfl

local notation "S" n:arg => mpo (localBoundaryMPOTensor A) n

private theorem cancel_left (h : IsPEPSBoundaryRFP A U V B) (hA : A ≠ 0)
    {X Y : Matrix (Fin Dv) (Fin Dv) ℂ}
    (he : (S 1).submatrix e₁ e₁ ⊗ₖ X = (S 1).submatrix e₁ e₁ ⊗ₖ Y) :
    X = Y := by
  have hn := h.mpo_localBoundaryMPOTensor_ne_zero hA one_pos
  obtain ⟨i, j, hne⟩ : ∃ i j, (S 1) i j ≠ 0 := by
    by_contra! hz
    exact hn (Matrix.ext hz)
  ext a b
  have hx := congrFun₂ he ((e₁).symm i, a) ((e₁).symm j, b)
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply] at hx
  exact mul_left_cancel₀ hne hx

private theorem split_two (h : IsPEPSBoundaryRFP A U V B) :
    U * (S 2).submatrix e₂ e₂ * Uᴴ = (S 1).submatrix e₁ e₁ ⊗ₖ (B * Bᴴ) := by
  have he := h.toIsPEPSHorizontalBlocking.rowTransfer_two 1 1 1 (by
    rw [submatrix_one_equiv, submatrix_one_equiv, Matrix.mul_one, mul_eq_one_comm.mp h.unitary,
      Matrix.one_kronecker_one])
  rw [rowTransferOperator_one_eq_mpo_localBoundaryMPOTensor,
    rowTransferOperator_one_eq_mpo_localBoundaryMPOTensor, Matrix.mul_one] at he
  exact he

/-- The first two radial eigenvalues determine the action on the insert. -/
theorem IsPEPSBoundaryRFP.insert_eigen (h : IsPEPSBoundaryRFP A U V B)
    (hA : A ≠ 0) {r s : ℂ}
    (h₁ : rowTransferOperator A 1 (S 1) = r • (S 1))
    (h₂ : rowTransferOperator A 2 (S 2) = s • (S 2)) :
    r • (B * (B * Bᴴ) * Bᴴ) = s • (B * Bᴴ) := by
  have ht := h.toIsPEPSHorizontalBlocking.rowTransfer_two _ _ _ (split_two h)
  rw [h₂, h₁, submatrix_smul, submatrix_smul, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, split_two h,
    Matrix.smul_kronecker] at ht
  apply cancel_left h hA
  rw [Matrix.kronecker_smul, Matrix.kronecker_smul, ht]

/-- At nonzero radial rates a normal or invertible insert must have
equal nonzero singular values. In the invertible case the Gram matrix
is a scalar multiple of the identity. -/
theorem IsPEPSBoundaryRFP.insert_square_of_normal_or_unit (h : IsPEPSBoundaryRFP A U V B)
    (hA : A ≠ 0) {r s : ℂ} (hr : r ≠ 0)
    (h₁ : rowTransferOperator A 1 (S 1) = r • (S 1))
    (h₂ : rowTransferOperator A 2 (S 2) = s • (S 2))
    (hb : B * Bᴴ = Bᴴ * B ∨ IsUnit B) :
    (B * Bᴴ) * (B * Bᴴ) = (s / r) • (B * Bᴴ) := by
  have ht : B * (B * Bᴴ) * Bᴴ = (s / r) • (B * Bᴴ) := by
    rw [div_eq_inv_mul, mul_smul, ← h.insert_eigen hA h₁ h₂, inv_smul_smul₀ hr]
  rcases hb with hb | hb
  · calc
      _ = B * (Bᴴ * B) * Bᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hb, ht]
  · have he : B * Bᴴ = (s / r) • (1 : Matrix (Fin Dv) (Fin Dv) ℂ) := by
      apply hb.star.mul_right_cancel
      apply hb.mul_left_cancel
      change B * (B * Bᴴ * Bᴴ) = B * ((s / r) • (1 : Matrix (Fin Dv) (Fin Dv) ℂ) * Bᴴ)
      rw [← Matrix.mul_assoc, ht, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    exact congrArg (· * (B * Bᴴ)) he |>.trans (by rw [Matrix.smul_mul, Matrix.one_mul])

/-- Exact invariance of just the first two periodic boundaries forces
the inserted density matrix to be a projection of trace one. -/
theorem IsPEPSBoundaryRFP.insert_pure_of_fixed (h : IsPEPSBoundaryRFP A U V B)
    (hA : A ≠ 0)
    (h₁ : IsRowTransferFixedPoint A 1 (S 1))
    (h₂ : IsRowTransferFixedPoint A 2 (S 2)) :
    (B * Bᴴ) * (B * Bᴴ) = B * Bᴴ := by
  apply pure_of_fixed h.trace_insert
  simpa only [one_smul] using h.insert_eigen hA (r := 1) (s := 1)
    (by rw [one_smul]; exact h₁) (by rw [one_smul]; exact h₂)

private theorem pure_of_simple {P : Matrix (Fin Dv) (Fin Dv) ℂ} {r s : ℂ}
    (ht : P.trace = 1) (hp : Pᴴ = P) (he : r • (B * P * Bᴴ) = s • P)
    (hs : ∀ X, r • (B * X * Bᴴ) = s • X → ∃ z : ℂ, X = z • P) : P * P = P := by
  have hn : P ≠ 0 := by intro hh; simp [hh] at ht
  obtain ⟨z, hz⟩ := hs (B * P) (by
    simpa only [Matrix.mul_smul, Matrix.mul_assoc] using congrArg (B * ·) he)
  have hz' : P * Bᴴ = star z • P := by
    simpa only [conjTranspose_mul, conjTranspose_smul, hp] using congrArg conjTranspose hz
  rw [hz, Matrix.smul_mul, hz', smul_smul, smul_smul] at he
  have heq := smul_left_injective ℂ hn he
  have hs' (X) : ∃ w : ℂ, P * X * P = w • P := by
    apply hs
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_assoc _ P, hz', Matrix.mul_smul, smul_smul,
      smul_smul, heq]
  obtain ⟨i, j, hij⟩ : ∃ i j, P i j ≠ 0 := by by_contra! hh; exact hn (Matrix.ext hh)
  obtain ⟨w, hw⟩ := hs' (Matrix.single j i 1)
  have hentry (a b) : P a j * P i b = w * P a b := by
    simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, ite_and, mul_ite]
      using congrFun₂ hw a b
  have hw' : w ≠ 0 := fun he ↦ mul_ne_zero hij hij (by rw [hentry, he, zero_mul])
  ext a b
  rw [Matrix.mul_apply, ← one_mul (P a b), ← ht, trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  apply mul_left_cancel₀ (mul_ne_zero hw' hw')
  rw [mul_mul_mul_comm w w, ← hentry, ← hentry, mul_mul_mul_comm w w, diag_apply,
    ← hentry, ← hentry]
  ring

/-- A simple eigenspace at width two also suffices, even if neither
eigenvalue is normalized to one. The eigenvalue at width one need not
be simple. -/
theorem IsPEPSBoundaryRFP.insert_pure_of_simple (h : IsPEPSBoundaryRFP A U V B)
    (hA : A ≠ 0) {r s : ℂ}
    (h₁ : rowTransferOperator A 1 (S 1) = r • (S 1))
    (h₂ : rowTransferOperator A 2 (S 2) = s • (S 2))
    (hs : ∀ X, rowTransferOperator A 2 X = s • X → ∃ z : ℂ, X = z • (S 2)) :
    (B * Bᴴ) * (B * Bᴴ) = B * Bᴴ := by
  refine pure_of_simple h.trace_insert (by simp) (h.insert_eigen hA h₁ h₂) ?_
  let F (Y : Matrix (Fin 2 → Fin Dv) (Fin 2 → Fin Dv) ℂ) := U * Y.submatrix e₂ e₂ * Uᴴ
  let G (Z : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ) :=
    (Uᴴ * Z * U).submatrix (e₂).symm (e₂).symm
  have hgf : Function.LeftInverse G F := by
    intro Y
    simp only [F, G, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, h.unitary, Matrix.one_mul, Matrix.mul_one]
    simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  have hfg : Function.RightInverse G F := by
    intro Z
    simp only [F, G, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, mul_eq_one_comm.mp h.unitary,
      Matrix.one_mul, Matrix.mul_one]
  have hsm (w : ℂ) (Y) : F (w • Y) = w • F Y := by
    simp only [F, submatrix_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  intro X hx
  let Y := G ((S 1).submatrix e₁ e₁ ⊗ₖ X)
  have hy : F Y = (S 1).submatrix e₁ e₁ ⊗ₖ X := hfg _
  have hy' : rowTransferOperator A 2 Y = s • Y := by
    apply hgf.injective
    rw [hsm, hy]
    change U * _ * Uᴴ = _
    rw [h.toIsPEPSHorizontalBlocking.rowTransfer_two Y (S 1) X hy, h₁, submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, Matrix.smul_kronecker, ← Matrix.kronecker_smul,
      hx, Matrix.kronecker_smul]
  obtain ⟨z, hz⟩ := hs Y hy'
  refine ⟨z, cancel_left h hA ?_⟩
  rw [← hy, hz, hsm, Matrix.kronecker_smul]
  exact congrArg (z • ·) (split_two h)

end TNLean.PEPS
