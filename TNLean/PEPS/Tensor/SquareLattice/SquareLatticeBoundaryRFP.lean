/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
public import TNLean.PEPS.Tensor.SquareLattice.SquareLatticeBoundaryMPO
public import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Algebra.Unitary.MatrixIsometryEntries

/-!
# PEPS boundary renormalization fixed points on the square lattice

This module formalizes the bulk-to-boundary renormalization correspondence for a
translationally invariant square-lattice PEPS tensor
`A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ`, following
arXiv:1606.00608, Section 4.2, lines 709--729 (`PEPSTransfer`, `FigureDavid0`,
`FigureDavid1`, and `FigureDavid2`).

## Main definitions

* `TNLean.PEPS.localTransferMatrix`, `TNLean.PEPS.rowTransferOperator`, and
  `TNLean.PEPS.IsRowTransferFixedPoint`: the single-site ket--bra transfer
  matrix, the periodic $N$-site row-to-row transfer operator, and its fixed
  points.
* `TNLean.PEPS.IsPEPSBoundaryRFP`: algebraic two-site horizontal PEPS
  renormalization fixed-point relation with vertical unitary `U`, physical
  isometry `V`, and unit-Frobenius-norm insert `B`.
* `TNLean.PEPS.pepsBoundaryCoarseGraining` and
  `TNLean.PEPS.pepsBoundaryRefinement`: the full-algebra boundary channels
  `Y ↦ Tr₂(U Y U†)` and `Z ↦ U† (Z ⊗ B B†) U`.

## Main results

* `TNLean.PEPS.rowTransferOperator_one_eq_mpo_localBoundaryMPOTensor`,
  `TNLean.PEPS.rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul`, and
  `TNLean.PEPS.isRowTransferFixedPoint_mpo_localBoundaryMPOTensor`: the
  one-row boundary operator is `mpo (localBoundaryMPOTensor A) N`, and under the
  radial isometric blocking relation it scales by `‖tr(C^N)‖²` and is fixed for
  every `N ≥ 1` whenever `C² = C` and `tr(C) = 1`.
* `TNLean.PEPS.pepsBoundaryCoarseGraining_isChannel`,
  `TNLean.PEPS.pepsBoundaryRefinement_isChannel`,
  `TNLean.PEPS.conj_physClose2_localBoundaryMPOTensor_eq_kronecker`, and
  `TNLean.PEPS.localBoundaryMPOTensor_isRFPViaTS`: complete positivity, trace
  preservation, the factorization `U M₂(X) U† = M₁(X) ⊗ (B B†)`, and the
  implication `IsPEPSBoundaryRFP A U V B → MPOTensor.IsRFPViaTS (localBoundaryMPOTensor A)`.
* `TNLean.PEPS.trace_insert_eq_one_of_isRFPViaTS`,
  `TNLean.PEPS.isPEPSBoundaryRFP_rescaled_of_blocking`, and
  `TNLean.PEPS.localBoundaryMPOTensor_rescaled_isRFPViaTS_of_blocking`: necessity
  of `tr(B B†) = 1` when the physical-trace transfer is nonzero, and exact
  rescaling by `‖B‖_F⁻¹` from any nonzero insert `B`.
* `TNLean.PEPS.exists_isPEPSBoundaryRFP_not_isRowTransferFixedPoint`: explicit
  counterexample (`d = Dh = 1`, `Dv = 2`, `A = B = diag(√3 / 2, 1 / 2)`) showing
  that `IsPEPSBoundaryRFP` alone does not make `mpo (localBoundaryMPOTensor A) 1`
  a fixed point (or even a proportional fixed point) of `rowTransferOperator A 1`.

**Local fix (horizontal blocking specification and insert normalization):** The
diagrams at arXiv:1606.00608, lines 716--729 omit the explicit spaces of `V` and
`U` and the normalization `tr(B B†) = 1` of the inserted matrix `B`. Documented
in `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`.

**Scope restriction (radial fixed-point identification):** Theorem
`isRowTransferFixedPoint_mpo_localBoundaryMPOTensor` derives
`IsRowTransferFixedPoint A N (MPOTensor.mpo (localBoundaryMPOTensor A) N)` only
under a separate radial two-site blocking relation whose horizontal insert `C`
satisfies `C² = C` and `tr(C) = 1`. As proved by
`exists_isPEPSBoundaryRFP_not_isRowTransferFixedPoint`, `IsPEPSBoundaryRFP`
alone does not imply this fixed-point identification. The radial relation
follows from the horizontal one when the tensor is invariant under exchange of
its two axes, up to a unitary; see
`TNLean.PEPS.IsUnitaryAxisSwapPEPS.radialBlocking_of_isPEPSBoundaryRFP` and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Section 4.2,
  lines 709--729 (`PEPSTransfer`, `FigureDavid0`, `FigureDavid1`, `FigureDavid2`).
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace TNLean
namespace PEPS

variable {d Dh Dv : ℕ}

/-! ### Auxiliary product, sum, and trace identities -/

theorem sum_kronecker {ι m n : Type*} [Fintype ι]
    (P : ι → Matrix m m ℂ) (Q : Matrix n n ℂ) : (∑ i, P i) ⊗ₖ Q = ∑ i, P i ⊗ₖ Q := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

private theorem sum_list_ofFn_prod {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {N : ℕ} (F : Fin N → ι → Matrix n n ℂ) :
    (∑ b : Fin N → ι, (List.ofFn fun k : Fin N ↦ F k (b k)).prod) =
      (List.ofFn fun k : Fin N ↦ ∑ x : ι, F k x).prod := by
  induction N with
  | zero =>
      simp only [List.ofFn_zero, List.prod_nil, Finset.sum_const, Finset.card_univ,
        Fintype.card_unique, one_smul]
  | succ N ih =>
      rw [← (finSuccArrowEquiv ι N).symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [List.ofFn_succ, List.prod_cons, finSuccArrowEquiv_symm_apply,
        Fin.cons_zero, Fin.cons_succ, ← Matrix.mul_sum, ih (fun k ↦ F k.succ)]
      rw [← Matrix.sum_mul]

private theorem list_ofFn_prod_kronecker {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {N : ℕ} (P : Fin N → Matrix m m ℂ) (Q : Fin N → Matrix n n ℂ) :
    (List.ofFn fun k : Fin N ↦ P k).prod ⊗ₖ (List.ofFn fun k : Fin N ↦ Q k).prod =
      (List.ofFn fun k : Fin N ↦ P k ⊗ₖ Q k).prod := by
  induction N with
  | zero => simp only [List.ofFn_zero, List.prod_nil, Matrix.one_kronecker_one]
  | succ N ih => simp only [List.ofFn_succ, List.prod_cons, ← ih, Matrix.mul_kronecker_mul]

private theorem list_ofFn_prod_submatrix_equiv {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {N : ℕ} (P : Fin N → Matrix n n ℂ) :
    ((List.ofFn P).prod).submatrix e e = (List.ofFn fun k : Fin N ↦ (P k).submatrix e e).prod := by
  induction N with
  | zero => ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]
  | succ N ih =>
      simp only [List.ofFn_succ, List.prod_cons]
      rw [← Matrix.submatrix_mul_equiv _ _ e e e, ih (fun k ↦ P k.succ)]

private theorem list_ofFn_prod_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) (hUV : U * V = 1) (hVU : V * U = 1) {N : ℕ} (P : Fin N → Matrix n n ℂ) :
    (List.ofFn fun k : Fin N ↦ U * P k * V).prod = U * (List.ofFn P).prod * V := by
  induction N with
  | zero => simp only [List.ofFn_zero, List.prod_nil, Matrix.mul_one, hUV]
  | succ N ih =>
      simp only [List.ofFn_succ, List.prod_cons, ih (fun k ↦ P k.succ)]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V U, hVU, Matrix.one_mul]

theorem list_ofFn_prod_const {n : Type*} [Fintype n] [DecidableEq n]
    (N : ℕ) (M : Matrix n n ℂ) : (List.ofFn fun _ : Fin N ↦ M).prod = M ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.ofFn_succ, List.prod_cons, ih, pow_succ']

theorem trace_mul_conjTranspose_eq_sum_normSq {n : Type*} [Fintype n] (B : Matrix n n ℂ) :
    (B * Bᴴ).trace = ((∑ u : n, ∑ b : n, Complex.normSq (B u b) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]

private theorem matrix_map_conj_pow {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℂ) (N : ℕ) : (C.map (starRingEnd ℂ)) ^ N = (C ^ N).map (starRingEnd ℂ) := by
  induction N with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ N ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]

private theorem sum_comm_2_2 {α₁ α₂ β₁ β₂ M : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [AddCommMonoid M]
    (f : α₁ → α₂ → β₁ → β₂ → M) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂) = ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ := by
  rw [← Fintype.sum_prod_type' (f := fun a₁ a₂ ↦ ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂)]
  simp_rw [← Fintype.sum_prod_type' (f := fun b₁ b₂ ↦ f _ _ b₁ b₂)]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private theorem sum_comm_2_3 {α₁ α₂ β₁ β₂ β₃ M : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [Fintype β₃] [AddCommMonoid M]
    (f : α₁ → α₂ → β₁ → β₂ → β₃ → M) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ b₃, f a₁ a₂ b₁ b₂ b₃) =
      ∑ b₁, ∑ b₂, ∑ b₃, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ b₃ := by
  rw [sum_comm_2_2 fun a₁ a₂ b₁ b₂ ↦ ∑ b₃, f a₁ a₂ b₁ b₂ b₃]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset α₂)) (t := (Finset.univ : Finset β₃))]
  exact Finset.sum_comm

private theorem sum_comm_2_4 {α₁ α₂ β₁ β₂ β₃ β₄ M : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [Fintype β₃] [Fintype β₄]
    [AddCommMonoid M] (f : α₁ → α₂ → β₁ → β₂ → β₃ → β₄ → M) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, f a₁ a₂ b₁ b₂ b₃ b₄) =
      ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ b₃ b₄ := by
  rw [sum_comm_2_2 fun a₁ a₂ b₁ b₂ ↦ ∑ b₃, ∑ b₄, f a₁ a₂ b₁ b₂ b₃ b₄]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_comm_2_2 _

private theorem trace_mul_finProdFinEquiv {D : ℕ} (M X : Matrix (Fin (D * D)) (Fin (D * D)) ℂ) :
    Matrix.trace (M * X) = ∑ l : Fin D, ∑ l' : Fin D, ∑ r : Fin D, ∑ r' : Fin D,
      X (finProdFinEquiv (r, r')) (finProdFinEquiv (l, l')) *
        M (finProdFinEquiv (l, l')) (finProdFinEquiv (r, r')) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### Periodic row-to-row transfer operator and boundary fixed points -/

/-- The single-site ket--bra PEPS transfer matrix at fixed outward vertical
indices `(u, u')` and inward vertical indices `(b, b')`, contracting only the
physical index `s` between ket and bra copies.

Source: arXiv:1606.00608, line 710 (`PEPSTransfer`). Summing over `b = b'`
recovers `localBoundaryMPOTensor A`. -/
noncomputable def localTransferMatrix
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (u b u' b' : Fin Dv) : Matrix (Fin (Dh * Dh)) (Fin (Dh * Dh)) ℂ :=
  Matrix.of fun left right ↦
    ∑ s : Fin d,
      A left.divNat right.divNat u b s *
        (starRingEnd ℂ) (A left.modNat right.modNat u' b' s)

@[simp]
theorem localTransferMatrix_apply (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (u b u' b' : Fin Dv) (left right : Fin (Dh * Dh)) :
    localTransferMatrix A u b u' b' left right = ∑ s : Fin d,
      A left.divNat right.divNat u b s * (starRingEnd ℂ) (A left.modNat right.modNat u' b' s) := rfl

@[simp]
theorem localTransferMatrix_finProdFinEquiv_apply
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (u b u' b' : Fin Dv) (lKet lBra rKet rBra : Fin Dh) :
    localTransferMatrix A u b u' b'
        (finProdFinEquiv (lKet, lBra)) (finProdFinEquiv (rKet, rBra)) =
      ∑ s : Fin d, A lKet rKet u b s * (starRingEnd ℂ) (A lBra rBra u' b' s) := by
  simp only [localTransferMatrix_apply, MPSTensor.finProdFinEquiv_divNat,
    MPSTensor.finProdFinEquiv_modNat]

/-- Contracting the inward vertical ket and bra indices of `localTransferMatrix`
yields `localBoundaryMPOTensor`. Source: arXiv:1606.00608, lines 710 and
721--724 (`PEPSTransfer` and `FigureDavid1`). -/
theorem sum_localTransferMatrix_eq_localBoundaryMPOTensor
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (u u' : Fin Dv) :
    ∑ b : Fin Dv, localTransferMatrix A u b u' b = localBoundaryMPOTensor A (u, u') := by
  ext left right; rw [Matrix.sum_apply, localBoundaryMPOTensor_apply]
  simp only [localTransferMatrix_apply]; exact Finset.sum_comm

/-- The periodic $N$-site row-to-row transfer operator of a homogeneous
square-lattice PEPS, acting on boundary operators on `(Fin N → Fin Dv)`.

Entrywise,
`((rowTransferOperator A N ρ) u u') = ∑ b b', tr(∏_k T_A(u_k, b_k; u'_k, b'_k)) * ρ b b'`,
where `T_A` is `localTransferMatrix A`. Source: arXiv:1606.00608, lines 709--712
(`PEPSTransfer`). -/
noncomputable def rowTransferOperator
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (N : ℕ) :
    Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ where
  toFun ρ := Matrix.of fun u u' ↦ ∑ b : Fin N → Fin Dv, ∑ b' : Fin N → Fin Dv,
    Matrix.trace ((List.ofFn fun k : Fin N ↦
      localTransferMatrix A (u k) (b k) (u' k) (b' k)).prod) * ρ b b'
  map_add' _ _ := by
    ext u u'; simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext u u'
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem rowTransferOperator_apply (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (N : ℕ)
    (ρ : Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ) (u u' : Fin N → Fin Dv) :
    rowTransferOperator A N ρ u u' = ∑ b : Fin N → Fin Dv, ∑ b' : Fin N → Fin Dv,
      Matrix.trace ((List.ofFn fun k : Fin N ↦
        localTransferMatrix A (u k) (b k) (u' k) (b' k)).prod) * ρ b b' := rfl

/-- An operator `ρ` on the $N$-site virtual boundary is a **row-transfer fixed
point** of the PEPS tensor `A` if `rowTransferOperator A N ρ = ρ`.

Source: arXiv:1606.00608, lines 709--712 (`PEPSTransfer`). -/
def IsRowTransferFixedPoint
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (N : ℕ)
    (ρ : Matrix (Fin N → Fin Dv) (Fin N → Fin Dv) ℂ) : Prop :=
  rowTransferOperator A N ρ = ρ

/-- Applying the $N$-site periodic row transfer operator to the identity matrix
produces the $N$-site periodic MPO generated by `localBoundaryMPOTensor A`.

Source: arXiv:1606.00608, lines 710 and 721--724 (`PEPSTransfer` and
`FigureDavid1`). -/
theorem rowTransferOperator_one_eq_mpo_localBoundaryMPOTensor
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (N : ℕ) :
    rowTransferOperator A N 1 = MPOTensor.mpo (localBoundaryMPOTensor A) N := by
  ext u u'
  rw [rowTransferOperator_apply, MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry,
    MPOTensor.evalWord_ofFn]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [← Matrix.trace_sum,
    sum_list_ofFn_prod (fun k x ↦ localTransferMatrix A (u k) x (u' k) x)]
  simp_rw [sum_localTransferMatrix_eq_localBoundaryMPOTensor]

private def radialIndexEquiv (Dh : ℕ) :
    (Fin Dh × Fin Dh) × (Fin Dh × Fin Dh) ≃ Fin (Dh * Dh) × Fin (Dh * Dh) where
  toFun p := (finProdFinEquiv (p.1.1, p.2.1), finProdFinEquiv (p.1.2, p.2.2))
  invFun q := ((q.1.divNat, q.2.divNat), (q.1.modNat, q.2.modNat))
  left_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp
  right_inv := by
    rintro ⟨q₁, q₂⟩
    exact Prod.ext (finProdFinEquiv.apply_symm_apply q₁) (finProdFinEquiv.apply_symm_apply q₂)

private def radialSplitEquiv (Dh : ℕ) :
    (Fin Dh × Fin Dh) × (Fin Dh × Fin Dh) ≃ Fin (Dh * Dh) × (Fin Dh × Fin Dh) where
  toFun p := (finProdFinEquiv (p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.divNat, q.2.1), (q.1.modNat, q.2.2))
  left_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp
  right_inv := by rintro ⟨q₁, ⟨_, _⟩⟩; exact Prod.ext (finProdFinEquiv.apply_symm_apply q₁) rfl

private noncomputable def radialDoubleMatrix
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (s₁ s₂ : Fin d) (u c : Fin Dv) : Matrix (Fin Dh × Fin Dh) (Fin Dh × Fin Dh) ℂ :=
  Matrix.of fun p q ↦ ∑ m : Fin Dv, A p.1 q.1 u m s₁ * A p.2 q.2 m c s₂

private theorem radialDoubleSite_submatrix_eq_sum_kronecker
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (u u' : Fin Dv) :
    (∑ b : Fin Dv, ∑ b' : Fin Dv,
      localTransferMatrix A u b u' b' ⊗ₖ localBoundaryMPOTensor A (b, b')).submatrix
        (radialIndexEquiv Dh) (radialIndexEquiv Dh) =
      ∑ s₁ : Fin d, ∑ s₂ : Fin d, ∑ c : Fin Dv,
        radialDoubleMatrix A s₁ s₂ u c ⊗ₖ
          (radialDoubleMatrix A s₁ s₂ u' c).map (starRingEnd ℂ) := by
  ext ⟨⟨p₁, p₂⟩, ⟨p'₁, p'₂⟩⟩ ⟨⟨q₁, q₂⟩, ⟨q'₁, q'₂⟩⟩
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, radialIndexEquiv, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply, localTransferMatrix_finProdFinEquiv_apply,
    localBoundaryMPOTensor_finProdFinEquiv_apply, Matrix.map_apply, radialDoubleMatrix,
    Matrix.of_apply, map_sum, map_mul]
  have hexp :
      (∑ b, ∑ b', (∑ s₁, A p₁ q₁ u b s₁ * (starRingEnd ℂ) (A p'₁ q'₁ u' b' s₁)) *
        (∑ s₂, ∑ c, A p₂ q₂ b c s₂ * (starRingEnd ℂ) (A p'₂ q'₂ b' c s₂))) =
      ∑ b, ∑ b', ∑ s₁, ∑ s₂, ∑ c, (A p₁ q₁ u b s₁ * A p₂ q₂ b c s₂) *
        ((starRingEnd ℂ) (A p'₁ q'₁ u' b' s₁) * (starRingEnd ℂ) (A p'₂ q'₂ b' c s₂)) := by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, sum_comm_2_3]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]

private theorem conj_radialDoubleSite_eq
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (W : Matrix (Fin Dh × Fin Dh) (Fin Dh × Fin Dh) ℂ)
    (V : Matrix (Fin d × Fin d) (Fin d) ℂ) (C : Matrix (Fin Dh) (Fin Dh) ℂ)
    (hV : Vᴴ * V = 1)
    (hblock : ∀ (l₁ l₂ r₁ r₂ : Fin Dh) (u b : Fin Dv) (s₁ s₂ : Fin d),
      ∑ l'₁, ∑ l'₂, ∑ r'₁, ∑ r'₂, ∑ m,
          W (l₁, l₂) (l'₁, l'₂) * A l'₁ r'₁ u m s₁ * A l'₂ r'₂ m b s₂ * Wᴴ (r'₁, r'₂) (r₁, r₂) =
        (∑ s, V (s₁, s₂) s * A l₁ r₁ u b s) * C l₂ r₂)
    (u u' : Fin Dv) :
    (W ⊗ₖ W.map (starRingEnd ℂ)) *
        ((∑ b : Fin Dv, ∑ b' : Fin Dv,
          localTransferMatrix A u b u' b' ⊗ₖ localBoundaryMPOTensor A (b, b')).submatrix
          (radialIndexEquiv Dh) (radialIndexEquiv Dh)) *
        (Wᴴ ⊗ₖ (Wᴴ).map (starRingEnd ℂ)) =
      (localBoundaryMPOTensor A (u, u') ⊗ₖ (C ⊗ₖ C.map (starRingEnd ℂ))).submatrix
        (radialSplitEquiv Dh) (radialSplitEquiv Dh) := by
  have hmat (s₁ s₂ : Fin d) (v c : Fin Dv) :
      W * radialDoubleMatrix A s₁ s₂ v c * Wᴴ =
        (Matrix.of fun l₁ r₁ ↦ ∑ s : Fin d, V (s₁, s₂) s * A l₁ r₁ v c s) ⊗ₖ C := by
    ext ⟨l₁, l₂⟩ ⟨r₁, r₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, radialDoubleMatrix, Matrix.of_apply,
      Matrix.kroneckerMap_apply]
    rw [← hblock l₁ l₂ r₁ r₂ v c s₁ s₂]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm_2_2 fun q₁ q₂ p₁ p₂ ↦ ∑ m : Fin Dv,
      W (l₁, l₂) (p₁, p₂) * (A p₁ q₁ v m s₁ * A p₂ q₂ m c s₂) * Wᴴ (q₁, q₂) (r₁, r₂)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [radialDoubleSite_submatrix_eq_sum_kronecker]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, ← Matrix.map_mul, hmat]
  ext ⟨⟨l₁, l₂⟩, ⟨l'₁, l'₂⟩⟩ ⟨⟨r₁, r₂⟩, ⟨r'₁, r'₂⟩⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.map_apply,
    Matrix.submatrix_apply, radialSplitEquiv, Equiv.coe_fn_mk,
    localBoundaryMPOTensor_finProdFinEquiv_apply, map_sum, map_mul]
  have horth (s s' : Fin d) :
      (∑ s₁, ∑ s₂, V (s₁, s₂) s * (starRingEnd ℂ) (V (s₁, s₂) s')) = if s = s' then 1 else 0 := by
    simpa only [Fintype.sum_prod_type, Complex.star_def] using
      Matrix.sum_mul_star_eq_ite_of_conjTranspose_mul_eq_one V hV s s'
  have hexp :
      (∑ s₁, ∑ s₂, ∑ c, ((∑ s, V (s₁, s₂) s * A l₁ r₁ u c s) * C l₂ r₂) *
        ((∑ s', (starRingEnd ℂ) (V (s₁, s₂) s') * (starRingEnd ℂ) (A l'₁ r'₁ u' c s')) *
          (starRingEnd ℂ) (C l'₂ r'₂))) =
      ∑ s₁, ∑ s₂, ∑ c, ∑ s, ∑ s', (V (s₁, s₂) s * (starRingEnd ℂ) (V (s₁, s₂) s')) *
        (A l₁ r₁ u c s * (starRingEnd ℂ) (A l'₁ r'₁ u' c s')) *
        (C l₂ r₂ * (starRingEnd ℂ) (C l'₂ r'₂)) := by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, sum_comm_2_3]
  simp_rw [← Finset.sum_mul, horth]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]

/-- Under the radial isometric blocking relation with horizontal two-site
unitary `W`, physical isometry `V`, and local horizontal insert `C`, applying
the $N$-site row transfer operator to `MPOTensor.mpo (localBoundaryMPOTensor A) N`
rescales it by `‖tr(C^N)‖²`.

Source: arXiv:1606.00608, Section 4.2, lines 709--724 (`PEPSTransfer`,
`FigureDavid0`, `FigureDavid1`) and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (W : Matrix (Fin Dh × Fin Dh) (Fin Dh × Fin Dh) ℂ)
    (V : Matrix (Fin d × Fin d) (Fin d) ℂ) (C : Matrix (Fin Dh) (Fin Dh) ℂ)
    (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1)
    (hblock : ∀ (l₁ l₂ r₁ r₂ : Fin Dh) (u b : Fin Dv) (s₁ s₂ : Fin d),
      ∑ l'₁, ∑ l'₂, ∑ r'₁, ∑ r'₂, ∑ m,
          W (l₁, l₂) (l'₁, l'₂) * A l'₁ r'₁ u m s₁ * A l'₂ r'₂ m b s₂ * Wᴴ (r'₁, r'₂) (r₁, r₂) =
        (∑ s, V (s₁, s₂) s * A l₁ r₁ u b s) * C l₂ r₂)
    (N : ℕ) :
    rowTransferOperator A N (MPOTensor.mpo (localBoundaryMPOTensor A) N) =
      (Complex.normSq ((C ^ N).trace) : ℂ) •
        MPOTensor.mpo (localBoundaryMPOTensor A) N := by
  have hmap1 : (1 : Matrix (Fin Dh × Fin Dh) (Fin Dh × Fin Dh) ℂ).map (starRingEnd ℂ) = 1 := by
    ext i j; simp [Matrix.one_apply]
  let U_W := W ⊗ₖ W.map (starRingEnd ℂ)
  let U_W_inv := Wᴴ ⊗ₖ (Wᴴ).map (starRingEnd ℂ)
  have hUW1 : U_W * U_W_inv = 1 := by
    dsimp [U_W, U_W_inv]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.map_mul, mul_eq_one_comm.mp hW, hmap1,
      Matrix.one_kronecker_one]
  have hUW2 : U_W_inv * U_W = 1 := by
    dsimp [U_W, U_W_inv]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.map_mul, hW, hmap1, Matrix.one_kronecker_one]
  ext u u'
  simp only [rowTransferOperator_apply, Matrix.smul_apply, smul_eq_mul,
    MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry, MPOTensor.evalWord_ofFn]
  let R : Fin N → Matrix (Fin (Dh * Dh) × Fin (Dh * Dh)) (Fin (Dh * Dh) × Fin (Dh * Dh)) ℂ :=
    fun k ↦ ∑ b, ∑ b', localTransferMatrix A (u k) b (u' k) b' ⊗ₖ localBoundaryMPOTensor A (b, b')
  have hprod :
      (∑ b : Fin N → Fin Dv, ∑ b' : Fin N → Fin Dv,
        Matrix.trace ((List.ofFn fun k : Fin N ↦
          localTransferMatrix A (u k) (b k) (u' k) (b' k)).prod) *
        Matrix.trace ((List.ofFn fun k : Fin N ↦
          localBoundaryMPOTensor A (b k, b' k)).prod)) = Matrix.trace ((List.ofFn R).prod) := by
    simp_rw [← Matrix.trace_kronecker, list_ofFn_prod_kronecker]
    rw [← Fintype.sum_prod_type (fun p : (Fin N → Fin Dv) × (Fin N → Fin Dv) ↦
      Matrix.trace ((List.ofFn fun k : Fin N ↦
        localTransferMatrix A (u k) (p.1 k) (u' k) (p.2 k) ⊗ₖ
          localBoundaryMPOTensor A (p.1 k, p.2 k)).prod))]
    let e := Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ Fin Dv) (fun _ ↦ Fin Dv)
    rw [← e.sum_comp, ← Matrix.trace_sum]
    have hsum := sum_list_ofFn_prod (fun k (p : Fin Dv × Fin Dv) ↦
      localTransferMatrix A (u k) p.1 (u' k) p.2 ⊗ₖ localBoundaryMPOTensor A (p.1, p.2))
    simp only [Fintype.sum_prod_type] at hsum
    simpa [e, R] using congrArg Matrix.trace hsum
  have hstep1 :
      Matrix.trace ((List.ofFn R).prod) =
        Matrix.trace ((List.ofFn fun k : Fin N ↦
          U_W * ((R k).submatrix (radialIndexEquiv Dh) (radialIndexEquiv Dh)) * U_W_inv).prod) := by
    rw [← Matrix.trace_submatrix_equiv (radialIndexEquiv Dh), list_ofFn_prod_submatrix_equiv,
      list_ofFn_prod_conj U_W U_W_inv hUW1 hUW2, Matrix.trace_mul_cycle, hUW2, Matrix.one_mul]
  have hstep2 :
      (List.ofFn fun k : Fin N ↦
        U_W * ((R k).submatrix (radialIndexEquiv Dh) (radialIndexEquiv Dh)) * U_W_inv).prod =
      ((List.ofFn fun k : Fin N ↦
        localBoundaryMPOTensor A (u k, u' k) ⊗ₖ (C ⊗ₖ C.map (starRingEnd ℂ))).prod).submatrix
        (radialSplitEquiv Dh) (radialSplitEquiv Dh) := by
    rw [list_ofFn_prod_submatrix_equiv]
    congr 1; congr 1; funext k
    exact conj_radialDoubleSite_eq A W V C hV hblock (u k) (u' k)
  rw [hprod, hstep1, hstep2, Matrix.trace_submatrix_equiv (radialSplitEquiv Dh),
    ← list_ofFn_prod_kronecker, Matrix.trace_kronecker, list_ofFn_prod_const]
  have hCpow :
      (C ⊗ₖ C.map (starRingEnd ℂ)) ^ N = (C ^ N) ⊗ₖ ((C ^ N).map (starRingEnd ℂ)) := by
    rw [← list_ofFn_prod_const, ← list_ofFn_prod_kronecker, list_ofFn_prod_const,
      list_ofFn_prod_const, matrix_map_conj_pow]
  have htrconj : ((C ^ N).map (starRingEnd ℂ)).trace = (starRingEnd ℂ) ((C ^ N).trace) := by
    simp [Matrix.trace, Matrix.diag]
  rw [hCpow, Matrix.trace_kronecker, htrconj, Complex.mul_conj, mul_comm]

/-- Under the radial isometric blocking relation whose local horizontal insert `C`
is a trace-one idempotent (`C² = C` and `tr(C) = 1`, for instance any rank-one
orthogonal projection), `MPOTensor.mpo (localBoundaryMPOTensor A) N` is an exact
fixed point of `rowTransferOperator A N` for every `N ≥ 1`.

Source: arXiv:1606.00608, Section 4.2, lines 709--724 (`PEPSTransfer`,
`FigureDavid0`, `FigureDavid1`) and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem isRowTransferFixedPoint_mpo_localBoundaryMPOTensor
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (W : Matrix (Fin Dh × Fin Dh) (Fin Dh × Fin Dh) ℂ)
    (V : Matrix (Fin d × Fin d) (Fin d) ℂ) (C : Matrix (Fin Dh) (Fin Dh) ℂ)
    (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1) (hCidem : C * C = C) (hCtr : C.trace = 1)
    (hblock : ∀ (l₁ l₂ r₁ r₂ : Fin Dh) (u b : Fin Dv) (s₁ s₂ : Fin d),
      ∑ l'₁, ∑ l'₂, ∑ r'₁, ∑ r'₂, ∑ m,
          W (l₁, l₂) (l'₁, l'₂) * A l'₁ r'₁ u m s₁ * A l'₂ r'₂ m b s₂ * Wᴴ (r'₁, r'₂) (r₁, r₂) =
        (∑ s, V (s₁, s₂) s * A l₁ r₁ u b s) * C l₂ r₂)
    {N : ℕ} (hN : 1 ≤ N) :
    IsRowTransferFixedPoint A N (MPOTensor.mpo (localBoundaryMPOTensor A) N) := by
  rw [IsRowTransferFixedPoint,
    rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul A W V C hW hV hblock N]
  have hpow : C ^ N = C := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
    clear hN
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hCidem]
  rw [hpow, hCtr, Complex.normSq_one, Complex.ofReal_one, one_smul]

/-! ### Algebraic PEPS boundary renormalization fixed-point relation -/

/-- The algebraic two-site horizontal PEPS renormalization fixed-point relation
for a homogeneous square-lattice tensor `A`, with vertical two-site unitary
`U ∈ U(Dv²)`, physical isometry `V : ℂ^d → ℂ^d ⊗ ℂ^d`, and local insert matrix
`B ∈ M_{Dv}(ℂ)` of unit Frobenius norm `tr(B B†) = 1`.

In components matching `localBoundaryMPOTensor A`,
```
∑ u'₁ u'₂ b'₁ b'₂ m, U_{(u₁,u₂),(u'₁,u'₂)} A^{s₁}_{l,m,u'₁,b'₁} A^{s₂}_{m,r,u'₂,b'₂}
    (U†)_{(b'₁,b'₂),(b₁,b₂)}
  = (∑ s, V_{(s₁,s₂),s} A^s_{l,r,u₁,b₁}) B_{u₂,b₂}.
```

Source: arXiv:1606.00608, Section 4.2, lines 716--720 (`FigureDavid0`) and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
structure IsPEPSBoundaryRFP
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ)
    (V : Matrix (Fin d × Fin d) (Fin d) ℂ)
    (B : Matrix (Fin Dv) (Fin Dv) ℂ) : Prop where
  /-- The vertical two-site disentangling gate `U` is unitary. -/
  unitary : Uᴴ * U = 1
  /-- The physical coarse-graining map `V` is an isometry. -/
  isometry : Vᴴ * V = 1
  /-- The inserted local matrix has unit squared Frobenius norm `tr(B B†) = 1`. -/
  trace_insert : (B * Bᴴ).trace = 1
  /-- The two-site horizontal blocking equation in component form. -/
  blocking : ∀ (l r : Fin Dh) (u₁ u₂ b₁ b₂ : Fin Dv) (s₁ s₂ : Fin d),
    ∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m,
        U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂ * Uᴴ (b'₁, b'₂) (b₁, b₂) =
      (∑ s, V (s₁, s₂) s * A l r u₁ b₁ s) * B u₂ b₂

/-! ### Boundary coarse-graining and refinement channels -/

/-- The boundary coarse-graining channel `S(Y) = Tr₂(U Y U†)` acting on the full
two-site boundary algebra `M_{Dv × Dv}(ℂ)`.

Source: arXiv:1606.00608, Section 4.2, lines 725--729 (`FigureDavid2`). -/
noncomputable def pepsBoundaryCoarseGraining
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ) :
    Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ →ₗ[ℂ] Matrix (Fin Dv) (Fin Dv) ℂ :=
  Matrix.partialTraceRightLM.comp (singleKrausMap U)

@[simp]
theorem pepsBoundaryCoarseGraining_apply
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ)
    (Y : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ) :
    pepsBoundaryCoarseGraining U Y = Matrix.partialTraceRight (U * Y * Uᴴ) := rfl

/-- The boundary coarse-graining map `Y ↦ Tr₂(U Y U†)` is trace-preserving and
completely positive for every unitary (or isometric) gate `U`.

Source: arXiv:1606.00608, Section 4.2, lines 725--729 (`FigureDavid2`). -/
theorem pepsBoundaryCoarseGraining_isChannel
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ) (hU : Uᴴ * U = 1) :
    IsChannel (pepsBoundaryCoarseGraining U) :=
  isChannel_comp (singleKrausMap_isChannel U hU) Matrix.partialTraceRightLM_isChannel

/-- The boundary refinement channel `T(Z) = U† (Z ⊗ B B†) U` acting on the full
one-site boundary algebra `M_{Dv}(ℂ)`.

Source: arXiv:1606.00608, Section 4.2, lines 725--729 (`FigureDavid2`). -/
noncomputable def pepsBoundaryRefinement
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ) (B : Matrix (Fin Dv) (Fin Dv) ℂ) :
    Matrix (Fin Dv) (Fin Dv) ℂ →ₗ[ℂ] Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ :=
  (singleKrausMap Uᴴ).comp (Matrix.preparationMap (B * Bᴴ))

@[simp]
theorem pepsBoundaryRefinement_apply
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ)
    (B : Matrix (Fin Dv) (Fin Dv) ℂ) (Z : Matrix (Fin Dv) (Fin Dv) ℂ) :
    pepsBoundaryRefinement U B Z = Uᴴ * (Z ⊗ₖ (B * Bᴴ)) * U := by
  simp [pepsBoundaryRefinement, Matrix.preparationMap, Matrix.conjTranspose_conjTranspose]

/-- The boundary refinement map `Z ↦ U† (Z ⊗ B B†) U` is trace-preserving and
completely positive whenever `U` is unitary and `tr(B B†) = 1`.

Source: arXiv:1606.00608, Section 4.2, lines 725--729 (`FigureDavid2`). -/
theorem pepsBoundaryRefinement_isChannel
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ) (B : Matrix (Fin Dv) (Fin Dv) ℂ)
    (hU : Uᴴ * U = 1) (hB : (B * Bᴴ).trace = 1) :
    IsChannel (pepsBoundaryRefinement U B) := by
  have hU' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU
  exact isChannel_comp
    (Matrix.preparationMap_isChannel (B * Bᴴ) (Matrix.posSemidef_self_mul_conjTranspose B) hB)
    (singleKrausMap_isChannel Uᴴ hU')

/-! ### Induced boundary MPO renormalization fixed point -/

private noncomputable def twoSiteVerticalMatrix
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (l r : Fin Dh) (s₁ s₂ : Fin d) : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ :=
  Matrix.of fun u b ↦ ∑ m : Fin Dh, A l m u.1 b.1 s₁ * A m r u.2 b.2 s₂

private noncomputable def oneSiteVerticalMatrix
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (l r : Fin Dh) (s : Fin d) : Matrix (Fin Dv) (Fin Dv) ℂ :=
  Matrix.of fun u b ↦ A l r u b s

private theorem twoSiteSlice_eq_sum_mul_conjTranspose
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (l l' r r' : Fin Dh) :
    (Matrix.of fun u v : Fin Dv × Fin Dv ↦
      (localBoundaryMPOTensor A (u.1, v.1) * localBoundaryMPOTensor A (u.2, v.2))
        (finProdFinEquiv (l, l')) (finProdFinEquiv (r, r'))) =
      ∑ s₁ : Fin d, ∑ s₂ : Fin d,
        twoSiteVerticalMatrix A l r s₁ s₂ * (twoSiteVerticalMatrix A l' r' s₁ s₂)ᴴ := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
    twoSiteVerticalMatrix, Fintype.sum_prod_type, Complex.star_def, map_sum, map_mul]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [localBoundaryMPOTensor_finProdFinEquiv_apply]
  have hexp :
      (∑ m, ∑ m', (∑ s₁, ∑ b₁, A l m u₁ b₁ s₁ * (starRingEnd ℂ) (A l' m' v₁ b₁ s₁)) *
        (∑ s₂, ∑ b₂, A m r u₂ b₂ s₂ * (starRingEnd ℂ) (A m' r' v₂ b₂ s₂))) =
      ∑ m, ∑ m', ∑ s₁, ∑ s₂, ∑ b₁, ∑ b₂, (A l m u₁ b₁ s₁ * A m r u₂ b₂ s₂) *
        ((starRingEnd ℂ) (A l' m' v₁ b₁ s₁) * (starRingEnd ℂ) (A m' r' v₂ b₂ s₂)) := by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, sum_comm_2_4]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]

private theorem oneSiteSlice_eq_sum_mul_conjTranspose
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (l l' r r' : Fin Dh) :
    (Matrix.of fun u v : Fin Dv ↦
      localBoundaryMPOTensor A (u, v)
        (finProdFinEquiv (l, l')) (finProdFinEquiv (r, r'))) =
      ∑ s : Fin d, oneSiteVerticalMatrix A l r s * (oneSiteVerticalMatrix A l' r' s)ᴴ := by
  ext u v
  simp only [Matrix.of_apply, localBoundaryMPOTensor_finProdFinEquiv_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    oneSiteVerticalMatrix, Complex.star_def]

/-- Exact two-site physical-closure factorization from the horizontal PEPS
blocking relation (without any normalization assumption on `B`):
`U * M₂(X) * U† = M₁(X) ⊗ (B B†)` for every virtual matrix `X`.

Source: arXiv:1606.00608, Section 4.2, lines 716--729 (`FigureDavid0` and
`FigureDavid2`) and `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem conj_physClose2_localBoundaryMPOTensor_eq_kronecker
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ)
    (V : Matrix (Fin d × Fin d) (Fin d) ℂ) (B : Matrix (Fin Dv) (Fin Dv) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hblock : ∀ (l r : Fin Dh) (u₁ u₂ b₁ b₂ : Fin Dv) (s₁ s₂ : Fin d),
      ∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m,
          U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂ * Uᴴ (b'₁, b'₂) (b₁, b₂) =
        (∑ s, V (s₁, s₂) s * A l r u₁ b₁ s) * B u₂ b₂)
    (X : Matrix (Fin (Dh * Dh)) (Fin (Dh * Dh)) ℂ) :
    U * MPOTensor.physClose2 (localBoundaryMPOTensor A) X * Uᴴ =
      MPOTensor.physClose1 (localBoundaryMPOTensor A) X ⊗ₖ (B * Bᴴ) := by
  have hmat (l r : Fin Dh) (s₁ s₂ : Fin d) :
      U * twoSiteVerticalMatrix A l r s₁ s₂ * Uᴴ =
        (∑ s : Fin d, V (s₁, s₂) s • oneSiteVerticalMatrix A l r s) ⊗ₖ B := by
    ext ⟨u₁, u₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, twoSiteVerticalMatrix, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      oneSiteVerticalMatrix]
    rw [← hblock l r u₁ u₂ b₁ b₂ s₁ s₂]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm_2_2 fun b'₁ b'₂ u'₁ u'₂ ↦ ∑ m : Fin Dh,
      U (u₁, u₂) (u'₁, u'₂) * (A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂) * Uᴴ (b'₁, b'₂) (b₁, b₂)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hslice (l l' r r' : Fin Dh) :
      U * (Matrix.of fun u v : Fin Dv × Fin Dv ↦
            (localBoundaryMPOTensor A (u.1, v.1) * localBoundaryMPOTensor A (u.2, v.2))
              (finProdFinEquiv (l, l')) (finProdFinEquiv (r, r'))) * Uᴴ =
        (Matrix.of fun u v : Fin Dv ↦
          localBoundaryMPOTensor A (u, v)
            (finProdFinEquiv (l, l')) (finProdFinEquiv (r, r'))) ⊗ₖ (B * Bᴴ) := by
    rw [twoSiteSlice_eq_sum_mul_conjTranspose, oneSiteSlice_eq_sum_mul_conjTranspose]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul]
    have hterm (s₁ s₂ : Fin d) :
        U * (twoSiteVerticalMatrix A l r s₁ s₂ * (twoSiteVerticalMatrix A l' r' s₁ s₂)ᴴ) * Uᴴ =
          (U * twoSiteVerticalMatrix A l r s₁ s₂ * Uᴴ) *
            (U * twoSiteVerticalMatrix A l' r' s₁ s₂ * Uᴴ)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    simp_rw [hterm, hmat, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← sum_kronecker]
    congr 1
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    have horth (s' s : Fin d) :
        (∑ s₁, ∑ s₂, star (V (s₁, s₂) s') * V (s₁, s₂) s) = if s' = s then 1 else 0 := by
      simpa only [Fintype.sum_prod_type] using
        Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one V hV s' s
    rw [sum_comm_2_2 fun s₁ s₂ s' s ↦
      (star (V (s₁, s₂) s') * V (s₁, s₂) s) •
        (oneSiteVerticalMatrix A l r s * (oneSiteVerticalMatrix A l' r' s')ᴴ)]
    simp_rw [← Finset.sum_smul, horth]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hclose2 : MPOTensor.physClose2 (localBoundaryMPOTensor A) X =
      ∑ l, ∑ l', ∑ r, ∑ r', X (finProdFinEquiv (r, r')) (finProdFinEquiv (l, l')) •
        Matrix.of fun u v : Fin Dv × Fin Dv ↦
          (localBoundaryMPOTensor A (u.1, v.1) * localBoundaryMPOTensor A (u.2, v.2))
            (finProdFinEquiv (l, l')) (finProdFinEquiv (r, r')) := by
    ext u v; simp only [MPOTensor.physClose2_apply, trace_mul_finProdFinEquiv,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hclose1 : MPOTensor.physClose1 (localBoundaryMPOTensor A) X =
      ∑ l, ∑ l', ∑ r, ∑ r', X (finProdFinEquiv (r, r')) (finProdFinEquiv (l, l')) •
        Matrix.of fun u v : Fin Dv ↦ localBoundaryMPOTensor A (u, v)
          (finProdFinEquiv (l, l')) (finProdFinEquiv (r, r')) := by
    ext u v; simp only [MPOTensor.physClose1_apply, trace_mul_finProdFinEquiv,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [hclose2, hclose1]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    sum_kronecker, Matrix.smul_kronecker, hslice]

/-- Under `IsPEPSBoundaryRFP A U V B`, `pepsBoundaryCoarseGraining U` satisfies
`S[M₂(X)] = M₁(X)` for every virtual matrix `X`.

Source: arXiv:1606.00608, Section 4.2, lines 725--729 (`FigureDavid2`). -/
theorem pepsBoundaryCoarseGraining_physClose2
    {A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ}
    {U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ}
    {V : Matrix (Fin d × Fin d) (Fin d) ℂ} {B : Matrix (Fin Dv) (Fin Dv) ℂ}
    (h : IsPEPSBoundaryRFP A U V B)
    (X : Matrix (Fin (Dh * Dh)) (Fin (Dh * Dh)) ℂ) :
    pepsBoundaryCoarseGraining U (MPOTensor.physClose2 (localBoundaryMPOTensor A) X) =
      MPOTensor.physClose1 (localBoundaryMPOTensor A) X := by
  rw [pepsBoundaryCoarseGraining_apply,
    conj_physClose2_localBoundaryMPOTensor_eq_kronecker A U V B h.unitary h.isometry h.blocking X,
    Matrix.partialTraceRight_kronecker, h.trace_insert, one_smul]

/-- Under `IsPEPSBoundaryRFP A U V B`, `pepsBoundaryRefinement U B` satisfies
`T[M₁(X)] = M₂(X)` for every virtual matrix `X`.

Source: arXiv:1606.00608, Section 4.2, lines 725--729 (`FigureDavid2`). -/
theorem pepsBoundaryRefinement_physClose1
    {A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ}
    {U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ}
    {V : Matrix (Fin d × Fin d) (Fin d) ℂ} {B : Matrix (Fin Dv) (Fin Dv) ℂ}
    (h : IsPEPSBoundaryRFP A U V B)
    (X : Matrix (Fin (Dh * Dh)) (Fin (Dh * Dh)) ℂ) :
    pepsBoundaryRefinement U B (MPOTensor.physClose1 (localBoundaryMPOTensor A) X) =
      MPOTensor.physClose2 (localBoundaryMPOTensor A) X := by
  rw [pepsBoundaryRefinement_apply,
    ← conj_physClose2_localBoundaryMPOTensor_eq_kronecker
      A U V B h.unitary h.isometry h.blocking X]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, h.unitary, Matrix.one_mul, Matrix.mul_one]

/-- A square-lattice PEPS tensor satisfying `IsPEPSBoundaryRFP A U V B` induces
a boundary MPO renormalization fixed point in the sense of Definition 4.1
(`MPOTensor.IsRFPViaTS`), witnessed by `pepsBoundaryCoarseGraining U` and
`pepsBoundaryRefinement U B`.

Source: arXiv:1606.00608, Section 4.2, lines 716--729 (`FigureDavid0`,
`FigureDavid1`, `FigureDavid2`) and
`docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem localBoundaryMPOTensor_isRFPViaTS
    {A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ}
    {U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ}
    {V : Matrix (Fin d × Fin d) (Fin d) ℂ} {B : Matrix (Fin Dv) (Fin Dv) ℂ}
    (h : IsPEPSBoundaryRFP A U V B) :
    MPOTensor.IsRFPViaTS (localBoundaryMPOTensor A) :=
  ⟨pepsBoundaryCoarseGraining U, pepsBoundaryRefinement U B,
    pepsBoundaryCoarseGraining_isChannel U h.unitary,
    pepsBoundaryRefinement_isChannel U B h.unitary h.trace_insert,
    pepsBoundaryCoarseGraining_physClose2 h,
    pepsBoundaryRefinement_physClose1 h⟩

/-! ### Necessity of unit Frobenius norm and unnormalized rescaling -/

/-- Rescaling the PEPS tensor by a real scalar `c` rescales
`localBoundaryMPOTensor A` by `c²`. -/
theorem localBoundaryMPOTensor_real_smul
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ) (c : ℝ) :
    localBoundaryMPOTensor (fun l r u b s ↦ (c : ℂ) * A l r u b s) =
      ((c * c : ℝ) : ℂ) • localBoundaryMPOTensor A := by
  funext ⟨u, u'⟩
  ext left right
  simp only [localBoundaryMPOTensor_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The unnormalized horizontal PEPS blocking relation forces the square of the
boundary physical-trace transfer to equal `tr(B B†)` times itself.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem physTraceTransfer_sq_localBoundaryMPOTensor_eq_smul
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ)
    (V : Matrix (Fin d × Fin d) (Fin d) ℂ) (B : Matrix (Fin Dv) (Fin Dv) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hblock : ∀ (l r : Fin Dh) (u₁ u₂ b₁ b₂ : Fin Dv) (s₁ s₂ : Fin d),
      ∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m,
          U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂ * Uᴴ (b'₁, b'₂) (b₁, b₂) =
        (∑ s, V (s₁, s₂) s * A l r u₁ b₁ s) * B u₂ b₂) :
    MPOTensor.physTraceTransfer (localBoundaryMPOTensor A) *
        MPOTensor.physTraceTransfer (localBoundaryMPOTensor A) =
      (B * Bᴴ).trace • MPOTensor.physTraceTransfer (localBoundaryMPOTensor A) := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  have htr := congrArg Matrix.trace
    (conj_physClose2_localBoundaryMPOTensor_eq_kronecker A U V B hU hV hblock X)
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_kronecker,
    MPOTensor.trace_physClose2_eq, MPOTensor.trace_physClose1_eq] at htr
  rw [htr, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- **Necessity of `tr(B B†) = 1`.** Under the unnormalized horizontal PEPS
blocking relation, if `localBoundaryMPOTensor A` satisfies `MPOTensor.IsRFPViaTS`
(via any pair of trace-preserving completely positive maps) and has nonzero
physical-trace transfer, then `(B * Bᴴ).trace = 1`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem trace_insert_eq_one_of_isRFPViaTS
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ)
    (V : Matrix (Fin d × Fin d) (Fin d) ℂ) (B : Matrix (Fin Dv) (Fin Dv) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hblock : ∀ (l r : Fin Dh) (u₁ u₂ b₁ b₂ : Fin Dv) (s₁ s₂ : Fin d),
      ∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m,
          U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂ * Uᴴ (b'₁, b'₂) (b₁, b₂) =
        (∑ s, V (s₁, s₂) s * A l r u₁ b₁ s) * B u₂ b₂)
    (hRFP : MPOTensor.IsRFPViaTS (localBoundaryMPOTensor A))
    (h0 : MPOTensor.physTraceTransfer (localBoundaryMPOTensor A) ≠ 0) :
    (B * Bᴴ).trace = 1 := by
  have h1 := physTraceTransfer_sq_localBoundaryMPOTensor_eq_smul A U V B hU hV hblock
  have h2 := MPOTensor.physTraceTransfer_sq_of_isRFPViaTS (localBoundaryMPOTensor A) hRFP
  have hsub :
      ((B * Bᴴ).trace - 1) • MPOTensor.physTraceTransfer (localBoundaryMPOTensor A) = 0 := by
    rw [sub_smul, one_smul, ← h1, h2, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right h0)

/-- **Unnormalized rescaling corollary.** Given any solution of the horizontal
PEPS blocking relation with nonzero insert matrix `B ≠ 0`, rescaling both `A`
and `B` by `‖B‖_F⁻¹ = (√ Re tr(B B†))⁻¹` produces an exact `IsPEPSBoundaryRFP`
representative with `tr(B' (B')†) = 1`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem isPEPSBoundaryRFP_rescaled_of_blocking
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ)
    (V : Matrix (Fin d × Fin d) (Fin d) ℂ) (B : Matrix (Fin Dv) (Fin Dv) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hblock : ∀ (l r : Fin Dh) (u₁ u₂ b₁ b₂ : Fin Dv) (s₁ s₂ : Fin d),
      ∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m,
          U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂ * Uᴴ (b'₁, b'₂) (b₁, b₂) =
        (∑ s, V (s₁, s₂) s * A l r u₁ b₁ s) * B u₂ b₂)
    (hB : B ≠ 0) :
    let c : ℝ := (Real.sqrt ((B * Bᴴ).trace.re))⁻¹
    IsPEPSBoundaryRFP (fun l r u b s ↦ (c : ℂ) * A l r u b s) U V ((c : ℂ) • B) := by
  intro c
  have htr := trace_mul_conjTranspose_eq_sum_normSq B
  have hre : (B * Bᴴ).trace.re = ∑ u : Fin Dv, ∑ b : Fin Dv, Complex.normSq (B u b) := by
    rw [htr, Complex.ofReal_re]
  have hpos : 0 < (B * Bᴴ).trace.re := by
    rw [hre]
    have hex : ∃ u b, B u b ≠ 0 := by
      by_contra h; push Not at h; exact hB (Matrix.ext fun u b ↦ h u b)
    obtain ⟨u₀, b₀, hne⟩ := hex
    exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨u₀, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
        ⟨b₀, Finset.mem_univ _, Complex.normSq_pos.mpr hne⟩⟩
  have hc_sq : c * c * (B * Bᴴ).trace.re = 1 := by
    dsimp [c]; rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ (ne_of_gt hpos)]
  refine ⟨hU, hV, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htr, ← hre]
    have hcast : (c : ℂ) * ((c : ℂ) * ((B * Bᴴ).trace.re : ℂ)) =
        ((c * c * (B * Bᴴ).trace.re : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, hc_sq, Complex.ofReal_one]
  · intro l r u₁ u₂ b₁ b₂ s₁ s₂
    have hlhs :
        (∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m,
          U (u₁, u₂) (u'₁, u'₂) * ((c : ℂ) * A l m u'₁ b'₁ s₁) *
            ((c : ℂ) * A m r u'₂ b'₂ s₂) * Uᴴ (b'₁, b'₂) (b₁, b₂)) =
        ((c : ℂ) * (c : ℂ)) *
          (∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m,
            U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂ *
              Uᴴ (b'₁, b'₂) (b₁, b₂)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hblock l r u₁ u₂ b₁ b₂ s₁ s₂]
    simp only [Matrix.smul_apply, smul_eq_mul]
    calc
      (c : ℂ) * (c : ℂ) * ((∑ s, V (s₁, s₂) s * A l r u₁ b₁ s) * B u₂ b₂)
          = ((c : ℂ) * ∑ s, V (s₁, s₂) s * A l r u₁ b₁ s) * ((c : ℂ) * B u₂ b₂) := by ring
      _ = (∑ s, V (s₁, s₂) s * ((c : ℂ) * A l r u₁ b₁ s)) * ((c : ℂ) * B u₂ b₂) := by
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For any solution of the horizontal PEPS blocking relation with nonzero
insert `B ≠ 0`, rescaling `A` by `‖B‖_F⁻¹` yields a boundary MPO tensor
satisfying `MPOTensor.IsRFPViaTS`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem localBoundaryMPOTensor_rescaled_isRFPViaTS_of_blocking
    (A : Fin Dh → Fin Dh → Fin Dv → Fin Dv → Fin d → ℂ)
    (U : Matrix (Fin Dv × Fin Dv) (Fin Dv × Fin Dv) ℂ)
    (V : Matrix (Fin d × Fin d) (Fin d) ℂ) (B : Matrix (Fin Dv) (Fin Dv) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hblock : ∀ (l r : Fin Dh) (u₁ u₂ b₁ b₂ : Fin Dv) (s₁ s₂ : Fin d),
      ∑ u'₁, ∑ u'₂, ∑ b'₁, ∑ b'₂, ∑ m,
          U (u₁, u₂) (u'₁, u'₂) * A l m u'₁ b'₁ s₁ * A m r u'₂ b'₂ s₂ * Uᴴ (b'₁, b'₂) (b₁, b₂) =
        (∑ s, V (s₁, s₂) s * A l r u₁ b₁ s) * B u₂ b₂)
    (hB : B ≠ 0) :
    let c : ℝ := (Real.sqrt ((B * Bᴴ).trace.re))⁻¹
    MPOTensor.IsRFPViaTS
      (localBoundaryMPOTensor (fun l r u b s ↦ (c : ℂ) * A l r u b s)) :=
  localBoundaryMPOTensor_isRFPViaTS
    (isPEPSBoundaryRFP_rescaled_of_blocking A U V B hU hV hblock hB)

/-! ### Counterexample: horizontal blocking alone does not force a row-transfer fixed point -/

/-- **Counterexample:** taking `d = Dh = 1`, `Dv = 2`, `U = 1`, `V = 1`, and
`A = B = diag(√3 / 2, 1 / 2)` satisfies `IsPEPSBoundaryRFP A U V B`, yet
`mpo (localBoundaryMPOTensor A) 1 = diag(3 / 4, 1 / 4)` is mapped by
`rowTransferOperator A 1` to `diag(9 / 16, 1 / 16)`, which is not even a scalar
multiple of `mpo (localBoundaryMPOTensor A) 1`. Thus `IsPEPSBoundaryRFP` alone
does not imply `IsRowTransferFixedPoint`.

Source: `docs/paper-gaps/cpsv16_peps_boundary_rfp_specification.tex`. -/
theorem exists_isPEPSBoundaryRFP_not_isRowTransferFixedPoint :
    ∃ (A : Fin 1 → Fin 1 → Fin 2 → Fin 2 → Fin 1 → ℂ)
      (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (V : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      IsPEPSBoundaryRFP A U V B ∧
      ¬ IsRowTransferFixedPoint A 1 (MPOTensor.mpo (localBoundaryMPOTensor A) 1) ∧
      ∀ c : ℂ, rowTransferOperator A 1 (MPOTensor.mpo (localBoundaryMPOTensor A) 1) ≠
        c • MPOTensor.mpo (localBoundaryMPOTensor A) 1 := by
  let r0 : ℝ := Real.sqrt 3 / 2
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(r0 : ℂ), (1 / 2 : ℂ)]
  let A : Fin 1 → Fin 1 → Fin 2 → Fin 2 → Fin 1 → ℂ := fun _ _ u b _ ↦ B u b
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
  let V : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  have hr0 : (r0 : ℂ) * (r0 : ℂ) = 3 / 4 := by
    have h : r0 * r0 = 3 / 4 := by
      dsimp [r0]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    simpa [Complex.ofReal_mul] using congrArg ((↑) : ℝ → ℂ) h
  have hBtr : (B * Bᴴ).trace = 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, B, hr0]
    norm_num
  have hRFP : IsPEPSBoundaryRFP A U V B := by
    refine ⟨by simp [U], ?_, hBtr, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Matrix.one_apply_eq]
      simp [V, Matrix.conjTranspose_apply]
    · intro l r u₁ u₂ b₁ b₂ s₁ s₂
      fin_cases b₁ <;> fin_cases b₂ <;> simp [A, U, V, Matrix.one_apply, ite_and]
  have hmpo (a b : Fin 2) :
      MPOTensor.mpo (localBoundaryMPOTensor A) 1 (fun _ ↦ a) (fun _ ↦ b) =
        if a = b then (if a = 0 then (3 / 4 : ℂ) else (1 / 4 : ℂ)) else 0 := by
    fin_cases a <;> fin_cases b <;>
      simp [MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry, Matrix.trace, Matrix.diag,
        localBoundaryMPOTensor_apply, A, B, hr0, map_ofNat]
    norm_num
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    ⟨fun a _ ↦ a, fun f ↦ f 0, fun _ ↦ rfl, fun f ↦ funext fun k ↦ by rw [Fin.eq_zero k]⟩
  have hrow (a : Fin 2) :
      rowTransferOperator A 1 (MPOTensor.mpo (localBoundaryMPOTensor A) 1)
        (fun _ ↦ a) (fun _ ↦ a) = if a = 0 then (9 / 16 : ℂ) else (1 / 16 : ℂ) := by
    rw [rowTransferOperator_apply, ← e.sum_comp]
    simp_rw [← e.sum_comp, show ∀ x : Fin 2, e x = fun _ ↦ x from fun _ ↦ rfl, hmpo]
    fin_cases a <;>
      simp [Matrix.trace, Matrix.diag, localTransferMatrix_apply, A, B, hr0, map_ofNat] <;> norm_num
  have hno : ∀ c : ℂ, rowTransferOperator A 1 (MPOTensor.mpo (localBoundaryMPOTensor A) 1) ≠
      c • MPOTensor.mpo (localBoundaryMPOTensor A) 1 := by
    intro c hc
    have h0 := congrFun (congrFun hc (fun _ ↦ 0)) (fun _ ↦ 0)
    have h1 := congrFun (congrFun hc (fun _ ↦ 1)) (fun _ ↦ 1)
    simp only [hrow, Matrix.smul_apply, smul_eq_mul, hmpo, ↓reduceIte] at h0 h1
    norm_num at h0 h1
    have hcontra : (9 / 16 : ℂ) = 3 * (1 / 16 : ℂ) := by linear_combination h0 - 3 * h1
    norm_num at hcontra
  exact ⟨A, U, V, B, hRFP, fun hfix ↦ hno 1 (by simpa [IsRowTransferFixedPoint] using hfix), hno⟩

end PEPS
end TNLean
