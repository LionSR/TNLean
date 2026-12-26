/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Periodic.FirstSite
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorCoordinateTransport
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Channel.KrausMap.SingleKrausPositivity
import QICLean.Algebra.Word.OrderedProduct
import QICLean.Algebra.Kronecker.PiKroneckerProducts

/-!
# Sitewise physical matrices on periodic MPOs

A one-site matrix `V` acts on a chain by its sitewise tensor power
`(Matrix.piKronecker fun _ : Fin N ↦ V)`, with entries `∏ₙ V (s n) (t n)`. Acting on
the ket leg at every site left-multiplies the closed MPO by this tensor power.
Acting on both physical legs is the same as changing the physical basis of
every local MPO matrix before closing the virtual trace.

This is finite-dimensional tensor-product algebra.  The construction is used
below with the BNT physical-sector projections of arXiv:1606.00608,
Appendix C.2, equations `generateMPDO` and `sigmaNKj`.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker

namespace MPOTensor

variable {d D e f : ℕ}

open PhysicalSectorFactorization

private theorem trace_mul_evalWord_ketLeftMul_ofFn {α : Type*} [Fintype α]
    (M : MPTensor (α × α) (Fin D)) (P : Matrix α α ℂ) {N : ℕ}
    (X : Matrix (Fin D) (Fin D) ℂ) (σ τ : Fin N → α) :
    Matrix.trace (X * evalWord (ketLeftMul M P) (List.ofFn σ) (List.ofFn τ)) =
      ∑ ρ : Fin N → α, (∏ n : Fin N, P (σ n) (ρ n)) *
        Matrix.trace (X * evalWord M (List.ofFn ρ) (List.ofFn τ)) := by
  simp only [evalWord_ofFn, ketLeftMul]
  rw [List.prod_ofFn_sum]
  simp only [List.prod_ofFn_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]

/-- Applying a matrix to the ket leg at every site left-multiplies the closed
MPO by its sitewise tensor power. -/
theorem mpo_ketLeftMul {α : Type*} [Fintype α] (M : MPTensor (α × α) (Fin D))
    (P : Matrix α α ℂ) (N : ℕ) :
    mpo (ketLeftMul M P) N = (Matrix.piKronecker fun _ : Fin N ↦ P) * mpo M N := by
  ext σ τ
  simp only [Matrix.mul_apply, mpo_apply, mpoMatrixEntry, Matrix.piKronecker_apply]
  simpa only [Matrix.one_mul] using
    trace_mul_evalWord_ketLeftMul_ofFn M P (1 : Matrix (Fin D) (Fin D) ℂ) σ τ

/-- Applying a matrix to the bra leg at every site right-multiplies the closed
MPO by its sitewise tensor power. -/
theorem mpo_braRightMul {α : Type*} [Fintype α] (M : MPTensor (α × α) (Fin D))
    (P : Matrix α α ℂ) (N : ℕ) :
    mpo (braRightMul M P) N = mpo M N * (Matrix.piKronecker fun _ : Fin N ↦ P) := by
  have hev : ∀ (A : MPTensor (α × α) (Fin D)) (is js : List α), is.length = js.length →
      evalWord (fun (i, j) ↦ A (j, i)) is js = evalWord A js is := by
    intro A is; induction is with
    | nil => intro js h; cases js <;> simp_all [evalWord]
    | cons i is ih => intro js h; cases js with
      | nil => simp at h | cons j js => simp [evalWord_cons, ih js (by simpa using h)]
  have hTr (A : MPTensor (α × α) (Fin D)) : mpo (fun (i, j) ↦ A (j, i)) N = (mpo A N)ᵀ := by
    ext σ τ; simp only [mpo_apply, mpoMatrixEntry, Matrix.transpose_apply]; rw [hev A _ _ (by simp)]
  have heq : braRightMul M P = fun (i, j) ↦ ketLeftMul (fun (a, b) ↦ M (b, a)) Pᵀ (j, i) := by
    funext ⟨i, j⟩; simp [braRightMul, ketLeftMul]
  rw [heq, hTr, mpo_ketLeftMul, hTr, Matrix.transpose_mul, Matrix.transpose_transpose]; congr 1

/-- Reindex a pair of bra and ket configurations as a configuration of pairs. -/
def braKetFunctionsEquiv {i a b : Type*} :
    ((i → b) × (i → a)) ≃ (i → a × b) :=
  (Equiv.prodComm _ _).trans
    (Equiv.arrowProdEquivProdArrow i (fun _ ↦ a) (fun _ ↦ b)).symm

/-- Word evaluation after a physical basis change, expanded over the original
ket and bra configurations. -/
theorem evalWord_changePhysicalBasis_ofFn {α β : Type*} [Fintype α]
    (V : Matrix β α ℂ) (M : MPTensor (α × α) (Fin D)) {N : ℕ} (s t : Fin N → β) :
    evalWord (changePhysicalBasis V M) (List.ofFn s) (List.ofFn t) =
      ∑ x : Fin N → α × α,
        (∏ i : Fin N, V (s i) (x i).1 * star (V (t i) (x i).2)) •
          evalWord M
            (List.ofFn fun i : Fin N ↦ (x i).1)
            (List.ofFn fun i : Fin N ↦ (x i).2) := by
  rw [evalWord_ofFn]
  simp_rw [changePhysicalBasis_apply_eq_sum]
  rw [List.prod_ofFn_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [List.prod_ofFn_smul, evalWord_ofFn]

/-- Acting on every site by `V` sends an arbitrary virtual-boundary closure
of `M` to the corresponding closure after changing the physical basis.

This is the configuration-index form of
\((V^{\otimes N})\rho_X^{(N)}(M)(V^{\otimes N})^\dagger\), with the same
virtual boundary matrix \(X\) on both sides. -/
theorem singleKrausMap_piKronecker_physCloseN {α β : Type*} [Fintype α] [Fintype β]
    (V : Matrix β α ℂ) (M : MPTensor (α × α) (Fin D)) (N : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    singleKrausMap (Matrix.piKronecker fun _ : Fin N ↦ V) (physCloseN M N X) =
      physCloseN (changePhysicalBasis V M) N X := by
  ext s t
  simp only [singleKrausMap_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.piKronecker_apply, physCloseN_apply,
    evalWord_changePhysicalBasis_ofFn, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, star_prod, Finset.sum_mul]
  rw [← (braKetFunctionsEquiv (i := Fin N) (a := α) (b := α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  change _ = (∏ i, V (s i) (p i) * star (V (t i) (q i))) *
    Matrix.trace (evalWord M (List.ofFn p) (List.ofFn q) * X)
  rw [Finset.prod_mul_distrib]
  ring

/-- Acting on every site by `V` sends the MPO of `M` to the MPO obtained by
changing every local physical matrix by `V`.

This is the configuration-index form of
\((V^{\otimes N})\rho^{(N)}(M)(V^{\otimes N})^\dagger\).
-/
theorem singleKrausMap_piKronecker_mpo {α β : Type*} [Fintype α] [Fintype β]
    (V : Matrix β α ℂ) (M : MPTensor (α × α) (Fin D)) (N : ℕ) :
    singleKrausMap (Matrix.piKronecker fun _ : Fin N ↦ V) (mpo M N) =
      mpo (changePhysicalBasis V M) N := by
  simpa only [physCloseN_identity_eq_mpo] using
    singleKrausMap_piKronecker_physCloseN V M N
      (1 : Matrix (Fin D) (Fin D) ℂ)

/-- If an MPO is positive after an isometric physical inclusion, then it was
already positive before inclusion. -/
theorem isMPDO_of_changePhysicalBasis_isMPDO_of_isometry
    (V : Matrix (Fin e) (Fin d) ℂ) (hV : Vᴴ * V = 1)
    (M : MPOTensor d D) (hM : IsMPDO (changePhysicalBasis V M)) :
    IsMPDO M := by
  intro N hN
  apply Matrix.posSemidef_of_singleKraus_isometry
    (Matrix.piKronecker fun _ : Fin N ↦ V) (Matrix.piKronecker_const_isometry V hV N)
  rw [singleKrausMap_piKronecker_mpo]
  exact hM N hN

end MPOTensor
