/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPDO.PhysicalSector.ActiveSectorTraceMatrixZCL
import TNLean.MPS.Operator.PhysicalSector.NeighboringPreparation
import TNLean.MPS.Operator.PairAlphabet
import QICLean.Kraus.BlockingTransfer

/-!
# Virtual spanning does not remove the active-sector nilpotent remainder

This file gives a four-sector, bond-dimension-two tensor for which the virtual
matrices of the physical sectors span the full matrix algebra, the
physical-trace transfer is idempotent, and every neighboring operator is
positive semidefinite.  The active sector trace matrix is primitive, but it is not
idempotent.  In the rectangular notation of Appendix C.2 of
arXiv:1606.00608, the tensor therefore satisfies
\[
  S=LQ,\qquad S^2=S,
\]
while
\[
  Q(1-S)L=T-T^2\ne0,\qquad T=QL.
\]

Thus spanning by the full virtual matrix algebra does not, by itself, prove
the missing vanishing in the proof of Lemma C.5.  The induced classical cyclic
family satisfies saturation of the area law mathematically.  The companion
`ActiveSectorInverseMapProvenance` calculation identifies the factorization
below with one selected by an explicit Hayashi decomposition, normalized tail,
and inverse map.

The same tensor also has an explicit one-sector factorization with a positive,
trace-one neighboring operator.  Thus the selected four-sector factorization is
nonminimal.  This observation concerns only the displayed tensor and does not
settle the general absorbed-representative assertion documented in
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>.

## Main result

* `virtual_spanning_does_not_force_rectangular_remainder_zero`: the combined
  counterexample to the proposed rectangular-vanishing argument.
* `exists_oneSector_neighboringTraceFactorization`: the explicit one-sector
  factorization with positive neighboring operator and normalized trace.

## Reference

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, lines 1406--1499

**Scope restriction (one explicit tensor):** These constructions and theorem prove
only that the selected four-sector inverse-map factorization is nonminimal for this
tensor. They neither supply a coarsening result for arbitrary physical-sector
factorizations nor settle the general factorization assertion documented in
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>. Applies to
`oneSectorFactorization`, `oneSectorNeighboringTraceFactorization`,
`exists_oneSector_neighboringTraceFactorization`.
-/

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor.ActiveSectorSpanningCounterexample

attribute [local instance] Classical.decEq Classical.propDecidable

/-- The closed left-sector vectors. -/
noncomputable def leftPairing : Matrix (Fin 2) (Fin 4) ℂ :=
  !![1 / 4, 1 / 4, 1 / 4, 1 / 4;
     1, -1, 1, -1]

/-- The closed right-sector functionals. -/
noncomputable def rightPairing : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 1 / 8;
     1, 1 / 8;
     1, -1 / 8;
     1, -1 / 8]

/-- The virtual matrix belonging to a scalar physical sector. -/
noncomputable def sectorMatrix (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (fun beta => leftPairing beta k) (fun alpha => rightPairing k alpha)

/-- The tensor whose four diagonal physical entries are the sector matrices. -/
noncomputable def tensor : MPOTensor 4 2 :=
  fun (i, j) => if i = j then sectorMatrix i else 0

lemma leftPairing_mul_rightPairing : leftPairing * rightPairing = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftPairing, rightPairing, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma rightPairing_mul_leftPairing : rightPairing * leftPairing =
    !![3 / 8, 1 / 8, 3 / 8, 1 / 8;
       3 / 8, 1 / 8, 3 / 8, 1 / 8;
       1 / 8, 3 / 8, 1 / 8, 3 / 8;
       1 / 8, 3 / 8, 1 / 8, 3 / 8] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [leftPairing, rightPairing] <;> ring

/-- The neighboring coefficients take only the values `3 / 8` and `1 / 8`. -/
private lemma rightPairing_mul_leftPairing_eq_or (k h : Fin 4) :
    (rightPairing * leftPairing) k h = 3 / 8 ∨ (rightPairing * leftPairing) k h = 1 / 8 := by
  rw [rightPairing_mul_leftPairing]
  fin_cases k <;> fin_cases h <;> first | exact Or.inl rfl | exact Or.inr rfl

lemma rightPairing_mul_leftPairing_re_pos (k h : Fin 4) :
    0 < ((rightPairing * leftPairing) k h).re := by
  rcases rightPairing_mul_leftPairing_eq_or k h with h' | h' <;> rw [h'] <;> norm_num

lemma rightPairing_mul_leftPairing_ne_idempotent :
    (rightPairing * leftPairing) * (rightPairing * leftPairing) ≠
      rightPairing * leftPairing := by
  intro h
  rw [rightPairing_mul_leftPairing] at h
  have hij := congrFun (congrFun h 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val_two,
    Matrix.cons_val_three] at hij

lemma sectorMatrix_span_eq_top : Submodule.span ℂ (Set.range sectorMatrix) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro X
  let c : Fin 4 → ℂ := ![
    X 0 0 + 8 * X 0 1 + (1 / 4) * X 1 0 + 2 * X 1 1,
    X 0 0 + 8 * X 0 1 - (1 / 4) * X 1 0 - 2 * X 1 1,
    X 0 0 - 8 * X 0 1 + (1 / 4) * X 1 0 - 2 * X 1 1,
    X 0 0 - 8 * X 0 1 - (1 / 4) * X 1 0 + 2 * X 1 1]
  have hsum : X = ∑ k, c k • sectorMatrix k := by
    ext i j
    change X i j = ∑ k : Fin 4, c k * sectorMatrix k i j
    fin_cases i <;> fin_cases j <;>
      simp [c, sectorMatrix, leftPairing, rightPairing, Fin.sum_univ_four] <;>
      ring_nf
  rw [hsum]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- The four diagonal sector matrices make the tensor injective. -/
lemma tensor_isInjective : Kraus.IsInjective tensor := by
  apply top_unique
  rw [← sectorMatrix_span_eq_top]
  apply Submodule.span_le.2
  rintro _ ⟨k, rfl⟩
  exact Submodule.subset_span ⟨(k, k), by simp [tensor]⟩

lemma physTraceTransfer_tensor : physTraceTransfer tensor = leftPairing * rightPairing := by
  ext i j
  change (∑ k : Fin 4, leftPairing i k * rightPairing k j) =
    ∑ k : Fin 4, leftPairing i k * rightPairing k j
  rfl

lemma physTraceTransfer_tensor_idempotent :
    physTraceTransfer tensor * physTraceTransfer tensor = physTraceTransfer tensor := by
  rw [physTraceTransfer_tensor, leftPairing_mul_rightPairing]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Idempotence of the nonzero physical-trace transfer gives source zero
correlation length. -/
lemma tensor_isSourceZCL : IsSourceZCL tensor := by
  apply isSourceZCL_of_physTraceTransfer_sq tensor
  · rw [physTraceTransfer_tensor, leftPairing_mul_rightPairing]
    intro h
    have hij := congrFun (congrFun h 0) 0
    norm_num at hij
  · exact physTraceTransfer_tensor_idempotent

/-- The identification of the four-dimensional physical space with four
one-dimensional sectors. -/
noncomputable def sectorEquiv :
    Fin 4 ≃ Σ _k : Fin 4, Fin 1 × Fin 1 where
  toFun k := ⟨k, (0, 0)⟩
  invFun q := q.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k, ⟨x, y⟩⟩
    have hx : x = 0 := Subsingleton.elim _ _
    have hy : y = 0 := Subsingleton.elim _ _
    subst x
    subst y
    rfl

/-- The scalar physical-sector factorization of the counterexample tensor. -/
noncomputable def factorization : PhysicalSectorFactorization tensor where
  sectorCount := 4
  leftDim := fun _ => 1
  rightDim := fun _ => 1
  leftDim_pos := fun _ => by omega
  rightDim_pos := fun _ => by omega
  sectorEquiv := sectorEquiv
  physicalIsometry := 1
  physicalIsometry_isometry := by simp
  leftTensor := fun k beta => Matrix.of fun _ _ => leftPairing beta k
  rightTensor := fun k alpha => Matrix.of fun _ _ => rightPairing k alpha
  factorization := by
    intro beta alpha
    ext q r
    obtain ⟨k, x, y⟩ := q
    obtain ⟨h, u, v⟩ := r
    fin_cases x
    fin_cases y
    fin_cases u
    fin_cases v
    by_cases hkh : k = h
    · subst h
      simp only [Matrix.reindex_apply, Matrix.conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one]
      rw [Matrix.blockDiagonal'_apply_eq]
      simp [Matrix.submatrix_apply, sectorEquiv, physicalSlice, tensor, sectorMatrix]
      rfl
    · simp only [Matrix.reindex_apply, Matrix.conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one]
      change tensor (k, h) beta alpha =
        Matrix.blockDiagonal'
          (fun q => Matrix.kroneckerMap (· * ·)
            (Matrix.of fun _ _ => leftPairing beta q) (Matrix.of fun _ _ => rightPairing q alpha))
          ⟨k, (0, 0)⟩ ⟨h, (0, 0)⟩
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hkh]
      simp [tensor, hkh]

/-- The four physical basis vectors, indexed by a parity coordinate and a
quotient coordinate, form one sector with two two-dimensional factors.

Derived from the physical-sector identity in arXiv:1606.00608, Appendix C.2,
equation `AppUkU=rl`, lines 1381--1388. -/
noncomputable def oneSectorEquiv :
    Fin 4 ≃ Σ _k : Fin 1, Fin 2 × Fin 2 where
  toFun k :=
    ⟨0, Prod.swap ((finProdFinEquiv (m := 2) (n := 2)).symm k)⟩
  invFun q := finProdFinEquiv (Prod.swap q.2)
  left_inv k := by
    simp
  right_inv := by
    rintro ⟨k, x⟩
    apply Sigma.ext (Subsingleton.elim _ _)
    simp

/-- The Pauli \(Z\) eigenvalue attached to a binary coordinate in the
project-derived one-sector factorization below.

Derived from the physical-sector identity in arXiv:1606.00608, Appendix C.2,
equation `AppUkU=rl`, lines 1381--1388. -/
noncomputable def oneSectorSign (i : Fin 2) : ℂ :=
  if i = 0 then 1 else -1

/-- The left factors \((\frac14 I,Z)\) in the one-sector decomposition.

Derived from the physical-sector identity in arXiv:1606.00608, Appendix C.2,
equation `AppUkU=rl`, lines 1381--1388. -/
noncomputable def oneSectorLeftTensor (beta : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i ↦ if beta = 0 then 1 / 4 else oneSectorSign i

/-- The right factors \((I,\frac18 Z)\) in the one-sector decomposition.

Derived from the physical-sector identity in arXiv:1606.00608, Appendix C.2,
equation `AppUkU=rl`, lines 1381--1388. -/
noncomputable def oneSectorRightTensor (alpha : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i ↦ if alpha = 0 then 1 else (1 / 8) * oneSectorSign i

/-- Entries of the left factor in the project-derived one-sector
factorization are diagonal.

Derived from the physical-sector identity in arXiv:1606.00608, Appendix C.2,
equation `AppUkU=rl`, lines 1381--1388. -/
@[simp] lemma oneSectorLeftTensor_apply (beta i j : Fin 2) :
    oneSectorLeftTensor beta i j =
      if i = j then (if beta = 0 then 1 / 4 else oneSectorSign i) else 0 := by
  rw [oneSectorLeftTensor, Matrix.diagonal_apply]

/-- Entries of the right factor in the project-derived one-sector
factorization are diagonal.

Derived from the physical-sector identity in arXiv:1606.00608, Appendix C.2,
equation `AppUkU=rl`, lines 1381--1388. -/
@[simp] lemma oneSectorRightTensor_apply (alpha i j : Fin 2) :
    oneSectorRightTensor alpha i j =
      if i = j then (if alpha = 0 then 1 else (1 / 8) * oneSectorSign i) else 0 := by
  rw [oneSectorRightTensor, Matrix.diagonal_apply]

private lemma leftPairing_apply (beta i j : Fin 2) :
    leftPairing beta (finProdFinEquiv (i, j)) =
      if beta = 0 then 1 / 4 else oneSectorSign j := by
  fin_cases beta <;> fin_cases i <;> fin_cases j <;> rfl

private lemma rightPairing_apply (alpha i j : Fin 2) :
    rightPairing (finProdFinEquiv (i, j)) alpha =
      if alpha = 0 then 1 else (1 / 8) * oneSectorSign i := by
  have h : (-1 / 8 : ℂ) = 1 / 8 * -1 := by norm_num
  fin_cases alpha <;> fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (mul_one _).symm
  · exact (mul_one _).symm
  · exact h
  · exact h

/-- A one-sector physical factorization of the counterexample tensor.  The
parity of the physical index controls the left Pauli \(Z\), while division by
two controls the right Pauli \(Z\).

Derived from the physical-sector identity in arXiv:1606.00608, Appendix C.2,
equation `AppUkU=rl`, lines 1381--1388. -/
noncomputable def oneSectorFactorization : PhysicalSectorFactorization tensor where
  sectorCount := 1
  leftDim := fun _ ↦ 2
  rightDim := fun _ ↦ 2
  leftDim_pos := fun _ ↦ by omega
  rightDim_pos := fun _ ↦ by omega
  sectorEquiv := oneSectorEquiv
  physicalIsometry := 1
  physicalIsometry_isometry := by simp
  leftTensor := fun _ ↦ oneSectorLeftTensor
  rightTensor := fun _ ↦ oneSectorRightTensor
  factorization := by
    intro beta alpha
    ext q r
    obtain ⟨k, x₁, x₂⟩ := q
    obtain ⟨h, y₁, y₂⟩ := r
    fin_cases k
    fin_cases h
    simp only [Matrix.reindex_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    change tensor (finProdFinEquiv (x₂, x₁), finProdFinEquiv (y₂, y₁)) beta alpha =
      Matrix.blockDiagonal' (fun _ : Fin 1 ↦ Matrix.kroneckerMap (· * ·)
        (oneSectorLeftTensor beta) (oneSectorRightTensor alpha)) ⟨0, (x₁, x₂)⟩ ⟨0, (y₁, y₂)⟩
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, oneSectorLeftTensor_apply,
      oneSectorRightTensor_apply]
    by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂
    · subst h₁ h₂
      simpa only [tensor, sectorMatrix, Matrix.vecMulVec_apply, ite_true] using
        congrArg₂ (· * ·) (leftPairing_apply beta x₂ x₁) (rightPairing_apply alpha x₂ x₁)
    all_goals simp [tensor, h₁, h₂]

/-- The sole neighboring operator of the one-sector factorization is diagonal,
with eigenvalues \(3/8,1/8,1/8,3/8\).

Derived from the neighboring-operator identities in arXiv:1606.00608,
Appendix C.2, equations `Appetakhetc` and `etarl`, lines 1387--1389 and
1441--1445. -/
lemma oneSector_neighboringOperator_eq
    (k h : Fin oneSectorFactorization.sectorCount) :
    oneSectorFactorization.neighboringOperator k h =
      Matrix.diagonal fun x : Fin 2 × Fin 2 ↦
        if x.1 = x.2 then (3 / 8 : ℂ) else 1 / 8 := by
  ext x y
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  fin_cases k
  fin_cases h
  change Fin 2 at x₁ x₂ y₁ y₂
  change (∑ a : Fin 2, oneSectorRightTensor a x₁ y₁ *
      oneSectorLeftTensor a x₂ y₂) =
    Matrix.diagonal (fun z : Fin 2 × Fin 2 ↦
      if z.1 = z.2 then (3 / 8 : ℂ) else 1 / 8) (x₁, x₂) (y₁, y₂)
  simp only [Fin.sum_univ_two]
  simp_rw [oneSectorLeftTensor_apply, oneSectorRightTensor_apply]
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂
  · subst h₁ h₂
    fin_cases x₁ <;> fin_cases x₂ <;> simp [oneSectorSign] <;> norm_num
  all_goals simp [h₁, h₂]

/-- The neighboring operator in the one-sector factorization is positive
semidefinite.

Derived from the neighboring-operator identities in arXiv:1606.00608,
Appendix C.2, equations `Appetakhetc` and `etarl`, lines 1387--1389 and
1441--1445. -/
lemma oneSector_neighboringOperator_posSemidef
    (k h : Fin oneSectorFactorization.sectorCount) :
    (oneSectorFactorization.neighboringOperator k h).PosSemidef := by
  fin_cases k
  fin_cases h
  rw [oneSector_neighboringOperator_eq]
  apply Matrix.PosSemidef.diagonal
  intro x
  change Fin 2 × Fin 2 at x
  change (0 : ℂ) ≤ if x.1 = x.2 then 3 / 8 else 1 / 8
  by_cases hx : x.1 = x.2
  · norm_num [hx, Complex.nonneg_iff]
  · norm_num [hx, Complex.nonneg_iff]

/-- The neighboring operator in the one-sector factorization has trace one.

Derived from the trace identities in arXiv:1606.00608, Appendix C.2, equations
`Apptralktrrk`, `AppPsiPhi`, and `etarl`, lines 1389--1403 and 1441--1450. -/
lemma oneSector_neighboringOperator_trace
    (k h : Fin oneSectorFactorization.sectorCount) :
    (oneSectorFactorization.neighboringOperator k h).trace = 1 := by
  fin_cases k
  fin_cases h
  rw [oneSector_neighboringOperator_eq]
  change (Matrix.diagonal (fun x : Fin 2 × Fin 2 ↦
    if x.1 = x.2 then (3 / 8 : ℂ) else 1 / 8)).trace = 1
  rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two]

/-- Positivity and the trace factorization \(1=1\cdot1\) for the one-sector
physical factorization.

Derived from the neighboring-trace identities in arXiv:1606.00608,
Appendix C.2, lines 1389--1403. -/
noncomputable def oneSectorNeighboringTraceFactorization :
    PhysicalSectorFactorization.NeighboringTraceFactorization
      oneSectorFactorization where
  neighboringOperator_pos := oneSector_neighboringOperator_posSemidef
  a := fun _ ↦ 1
  b := fun _ ↦ 1
  trace_neighboringOperator := by
    intro k h
    rw [oneSector_neighboringOperator_trace]
    norm_num
  sum_mul := by
    change ∑ _ : Fin 1, (1 : ℝ) * 1 = 1
    simp

/-- The explicit counterexample tensor admits a one-sector physical
factorization whose neighboring operator is positive semidefinite and whose
trace factors with normalized product.

Derived from the physical-sector and neighboring-trace identities in
arXiv:1606.00608, Appendix C.2, equations `AppUkU=rl` and `etarl`, lines
1381--1403 and 1441--1445. -/
theorem exists_oneSector_neighboringTraceFactorization :
    ∃ F : PhysicalSectorFactorization tensor,
      F.sectorCount = 1 ∧
        Nonempty (PhysicalSectorFactorization.NeighboringTraceFactorization F) :=
  ⟨oneSectorFactorization, by change (1 : ℕ) = 1; rfl,
    ⟨oneSectorNeighboringTraceFactorization⟩⟩

/-- The normalized, strictly positive weight of each sector. -/
noncomputable def p : Fin 4 → ℝ := fun _ => 1 / 4

lemma p_nonneg (k : Fin 4) : 0 ≤ p k := by norm_num [p]

lemma sum_p : ∑ k, p k = 1 := by
  simp [p]

lemma neighboringOperator_eq (k h : Fin 4) :
    factorization.neighboringOperator k h =
      Matrix.diagonal (fun _ : Fin 1 × Fin 1 => (rightPairing * leftPairing) k h) := by
  ext x y
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  fin_cases x₁
  fin_cases x₂
  fin_cases y₁
  fin_cases y₂
  simp [PhysicalSectorFactorization.neighboringOperator_apply,
    factorization, Matrix.mul_apply]

/-- Every neighboring operator is a positive semidefinite scalar matrix. -/
lemma neighboringOperator_posSemidef (k h : Fin 4) :
    (factorization.neighboringOperator k h).PosSemidef := by
  rw [neighboringOperator_eq]
  apply Matrix.PosSemidef.diagonal
  intro i
  rcases rightPairing_mul_leftPairing_eq_or k h with h' | h' <;> rw [h'] <;>
    norm_num [Complex.nonneg_iff]

lemma factorization_sectorVirtualMatrixFamily_span_eq_top :
    Submodule.span ℂ (Set.range factorization.sectorVirtualMatrixFamily) = ⊤ :=
  factorization.sectorVirtualMatrixFamily_span_eq_top
    (tensor_isInjective)

/-- All four sectors are active because their weights are strictly positive. -/
noncomputable def activeEquiv : factorization.ActiveSector p ≃ Fin 4 where
  toFun k := k.val
  invFun k := ⟨k, by norm_num [p]⟩
  left_inv k := Subtype.ext rfl
  right_inv _ := rfl

lemma reindex_activeSectorTraceMatrix :
    Matrix.reindex activeEquiv activeEquiv
        (factorization.activeSectorTraceMatrix p) =
      Matrix.map (rightPairing * leftPairing) Complex.re := by
  ext k h
  simp only [Matrix.reindex_apply, Matrix.map_apply]
  change (factorization.neighboringOperator k h).trace.re = ((rightPairing * leftPairing) k h).re
  rw [neighboringOperator_eq]
  change (∑ _ : Fin 1 × Fin 1, (rightPairing * leftPairing) k h).re = _
  simp

/-- The active-sector trace matrix is not idempotent. -/
lemma activeSectorTraceMatrix_ne_idempotent :
    factorization.activeSectorTraceMatrix p *
        factorization.activeSectorTraceMatrix p ≠
      factorization.activeSectorTraceMatrix p := by
  intro hidem
  have hmap := congrArg
    (Matrix.reindexAlgEquiv ℝ ℝ activeEquiv) hidem
  rw [map_mul] at hmap
  change Matrix.reindex activeEquiv activeEquiv
      (factorization.activeSectorTraceMatrix p) *
        Matrix.reindex activeEquiv activeEquiv
          (factorization.activeSectorTraceMatrix p) =
      Matrix.reindex activeEquiv activeEquiv
        (factorization.activeSectorTraceMatrix p) at hmap
  rw [reindex_activeSectorTraceMatrix] at hmap
  have h01 := congrFun (congrFun hmap 0) 1
  rw [rightPairing_mul_leftPairing] at h01
  norm_num [Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val_two,
    Matrix.cons_val_three] at h01

lemma trace_activeSectorTraceMatrix :
    Matrix.trace (factorization.activeSectorTraceMatrix p) = 1 := by
  rw [Matrix.trace]
  calc
    ∑ k, factorization.activeSectorTraceMatrix p k k =
        ∑ i : Fin 4, factorization.activeSectorTraceMatrix p
          (activeEquiv.symm i) (activeEquiv.symm i) :=
      (Equiv.sum_comp activeEquiv.symm
        (fun k => factorization.activeSectorTraceMatrix p k k)).symm
    _ = ∑ i : Fin 4, ((rightPairing * leftPairing) i i).re := by
      apply Finset.sum_congr rfl
      intro i _
      have happ := congrFun (congrFun reindex_activeSectorTraceMatrix i) i
      exact happ
    _ = 1 := by
      rw [rightPairing_mul_leftPairing]
      norm_num [Fin.sum_univ_four, Matrix.cons_val_two,
        Matrix.cons_val_three]

/-- Strict positivity of all entries makes the active-sector trace matrix primitive. -/
lemma activeSectorTraceMatrix_isPrimitive :
    Matrix.IsPrimitive (factorization.activeSectorTraceMatrix p) := by
  refine ⟨factorization.activeSectorTraceMatrix_nonneg p
    neighboringOperator_posSemidef, 1, by omega, ?_⟩
  intro k h
  rw [pow_one]
  have happ := congrFun (congrFun reindex_activeSectorTraceMatrix
    (activeEquiv k)) (activeEquiv h)
  change factorization.activeSectorTraceMatrix p
      (activeEquiv.symm (activeEquiv k)) (activeEquiv.symm (activeEquiv h)) =
    ((rightPairing * leftPairing) (activeEquiv k) (activeEquiv h)).re at happ
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at happ
  rw [happ]
  exact rightPairing_mul_leftPairing_re_pos (activeEquiv k) (activeEquiv h)

/-- The rectangular remainder is exactly the failure of the opposite product
`rightPairing * leftPairing` to be idempotent.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1484--1499. -/
lemma rectangular_remainder_eq_mul_sub_sq :
    rightPairing * (1 - leftPairing * rightPairing) * leftPairing =
      rightPairing * leftPairing -
        (rightPairing * leftPairing) * (rightPairing * leftPairing) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-- The rectangular remainder from CPSV16, Appendix C.2, does not vanish for
this factorization. -/
lemma rectangular_remainder_ne_zero :
    rightPairing * (1 - leftPairing * rightPairing) * leftPairing ≠ 0 := by
  intro hzero
  apply rightPairing_mul_leftPairing_ne_idempotent
  have hdiff :
      rightPairing * leftPairing -
          (rightPairing * leftPairing) * (rightPairing * leftPairing) = 0 := by
    rw [← rectangular_remainder_eq_mul_sub_sq]
    exact hzero
  exact (sub_eq_zero.mp hdiff).symm

/-- Full virtual-matrix spanning does not force the rectangular remainder
$Q(1-LQ)L$ to vanish.  The example has normalized positive sector weights,
positive semidefinite neighboring operators, an injective tensor with literal
physical-trace idempotence, and a primitive trace-one active trace matrix, while
that matrix is non-idempotent and the rectangular remainder is nonzero.

The companion area-law theorem proves saturation of the area law for this tensor.
Nevertheless, this is a counterexample only to the proposed intermediate
implication.  Lemma C.5 is proved in Case I under the standing assumption that
the tensor is an injective normal tensor; the raw tensor here does not have that
normalization, and its normalized representative loses the paper's literal
physical-trace identity.  Hence the result records a normalization obstruction,
not a counterexample to Lemma C.5 under its complete hypotheses.  The
source-selected inverse-map identification is proved separately in
`inverseMap_provenance_preserves_rectangular_remainder`.

**Scope restriction (non-normal representative):** documented in
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>. -/
theorem virtual_spanning_does_not_force_rectangular_remainder_zero :
    Kraus.IsInjective tensor ∧ IsSourceZCL tensor ∧
      physTraceTransfer tensor * physTraceTransfer tensor = physTraceTransfer tensor ∧
      (∀ k, p k = 1 / 4) ∧ (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
      Submodule.span ℂ (Set.range factorization.sectorVirtualMatrixFamily) = ⊤ ∧
      (∀ k h, (factorization.neighboringOperator k h).PosSemidef) ∧
      Matrix.IsPrimitive (factorization.activeSectorTraceMatrix p) ∧
      Matrix.trace (factorization.activeSectorTraceMatrix p) = 1 ∧
      factorization.activeSectorTraceMatrix p *
          factorization.activeSectorTraceMatrix p ≠
        factorization.activeSectorTraceMatrix p ∧
      rightPairing * (1 - leftPairing * rightPairing) * leftPairing ≠ 0 :=
  ⟨tensor_isInjective, tensor_isSourceZCL, physTraceTransfer_tensor_idempotent,
    (by intro k; rfl), p_nonneg, sum_p,
    factorization_sectorVirtualMatrixFamily_span_eq_top,
    neighboringOperator_posSemidef, activeSectorTraceMatrix_isPrimitive,
    trace_activeSectorTraceMatrix, activeSectorTraceMatrix_ne_idempotent,
    rectangular_remainder_ne_zero⟩

end MPOTensor.ActiveSectorSpanningCounterexample
