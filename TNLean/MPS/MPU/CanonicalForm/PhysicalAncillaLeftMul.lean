/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.CanonicalForm.PhysicalAncilla
public import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix
public import TNLean.MPS.Operator.Unitary.Basic
public import TNLean.MPS.MPU.CanonicalForm.MPUCanonicalForm
public import TNLean.MPS.Operator.Periodic.FirstSite
public import TNLean.MPS.Transfer.Irreducible.PeriodicRotation
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# Physical output actions with an identity ancilla

The physical matrix \(Q\otimes I_x\), in the product coordinates of
`tensorPhysicalId`, acts on every enlarged physical operator. Its output
action on an ancilla-attached tensor is the ancilla attachment of the
original output action.

Source: arXiv:1703.09188, identity ancillas at lines 706--724 and the output
transformation in Section `othersymmetries`, lines 1301--1322.

It also contains the following results.

* `MPOTensor.IsMPU.ketLeftMul`, `MPOTensor.isMPUCanonicalForm_ketLeftMul`,
  `MPOTensor.doubleLayerTensor_ketLeftMul`, `MPOTensor.IsMPUSimple.ketLeftMul`,
  `MPOTensor.IsMPUCanonicalFormII.ketLeftMul`, `MPOTensor.IsMPUCanonicalFormII.rho_ketLeftMul`:
  matrix product unitaries, double layers, simplicity, and canonical forms under physical
  output-leg unitary actions.
-/

@[expose] public section

open MPTensor

section KetLeftMulCanonicalForm

/-!
## Matrix product unitaries under physical left actions

A unitary acting on the ket leg of every local MPO matrix preserves the matrix product unitary
property.

### Canonical form under a unitary on the physical output

A unitary on the physical output of an MPO tensor acts on its pair alphabet
as \(P\otimes I\). This physical rotation preserves every irreducible
canonical block and its transfer normalization. In particular, it preserves the
canonical endpoints used in symmetry-preserving MPU paths.

Source: arXiv:1703.09188, canonical form at lines 259--267 and
Section `othersymmetries`, lines 1295--1332.
-/

section

open scoped Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Left multiplication by a one-site unitary preserves the MPU property. -/
theorem IsMPU.ketLeftMul {M : MPTensor (α × α) (Fin D)} (hM : IsMPU M)
    {P : Matrix α α ℂ}
    (hP : P ∈ Matrix.unitaryGroup α ℂ) :
    IsMPU (ketLeftMul M P) := by
  intro N hN
  rw [mpo_ketLeftMul]
  exact (Matrix.unitaryGroup (Fin N → α) ℂ).mul_mem
    (Matrix.piKronecker_mem_unitaryGroup fun _ : Fin N ↦ hP)
    (hM.mpo_mem_unitaryGroup hN)

end MPOTensor

end

section

open scoped Matrix BigOperators Kronecker

namespace MPSTensor
variable {d D : ℕ}

private noncomputable def rotateMPUCanonicalFormData {α : Type*} [Fintype α] [DecidableEq α]
    {A : MPTensor α (Fin D)} (data : MPUCanonicalFormData A)
    (P : Matrix α α ℂ) (hP : P ∈ Matrix.unitaryGroup α ℂ) :
    MPUCanonicalFormData (rotatePhysical P A) := by
  refine
    { r := data.r
      dim := data.dim
      dim_pos := data.dim_pos
      weights := data.weights
      weights_ne_zero := data.weights_ne_zero
      blocks := fun k => rotatePhysical P (data.blocks k)
      ambient_coisometry := data.ambient_coisometry
      coisometric := data.coisometric
      total_dim_eq := data.total_dim_eq
      blocks_canonical := fun k =>
        { irreducible := isIrreducibleFamily_rotatePhysical _ _
            (Matrix.mem_unitaryGroup_iff.mp hP) (data.blocks_canonical k).irreducible
          spectral_radius_one := by
            rw [transferMap_rotatePhysical _ _ (Matrix.mem_unitaryGroup_iff.mp hP)]
            exact (data.blocks_canonical k).spectral_radius_one }
      reconstruct := ?_ }
  intro i
  rw [← rotatePhysical_toTensorFromBlocks]
  simp only [rotatePhysical_apply]
  simp_rw [data.reconstruct]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- A physical rotation by the unitary `P` keeps the canonical form II of a tensor. -/
noncomputable def rotateCanonicalFormIIData {α : Type*} [Fintype α] [DecidableEq α]
    {A : MPTensor α (Fin D)} (data : CanonicalFormIIData A)
    (P : Matrix α α ℂ) (hP : P ∈ Matrix.unitaryGroup α ℂ) :
    CanonicalFormIIData (rotatePhysical P A) := by
  have hPu : P * Pᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hP
  refine
    { r := data.r
      dim := data.dim
      dim_pos := data.dim_pos
      weights := data.weights
      weights_ne_zero := data.weights_ne_zero
      blocks := fun k ↦ rotatePhysical P (data.blocks k)
      blocks_normal := fun k ↦
        { no_invariant_proj := isIrreducibleFamily_rotatePhysical _ _ hPu
            (data.blocks_normal k).no_invariant_proj
          spectral_radius_one := by
            rw [transferMap_rotatePhysical _ _ hPu]
            exact (data.blocks_normal k).spectral_radius_one
          primitive_transfer := by
            rw [transferMap_rotatePhysical _ _ hPu]
            exact (data.blocks_normal k).primitive_transfer }
      total_dim_le := data.total_dim_le
      ambient_coisometry := data.ambient_coisometry
      coisometric := data.coisometric
      reconstruct := ?_
      blocks_left_canonical := fun k ↦
        isLeftCanonical_rotatePhysical _ _ hPu (data.blocks_left_canonical k)
      blocks_fixed_point := fun k ↦ by
        rw [transferMap_rotatePhysical _ _ hPu]
        exact data.blocks_fixed_point k }
  intro i
  rw [← rotatePhysical_toTensorFromBlocks]
  simp only [rotatePhysical_apply]
  simp_rw [data.reconstruct]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

end MPSTensor

namespace MPOTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The operator `P` acting on the ket index of a pair of ket and bra indices. -/
noncomputable def ketLeftPhysicalMatrix
    (P : Matrix α α ℂ) : Matrix (α × α) (α × α) ℂ :=
  P ⊗ₖ (1 : Matrix α α ℂ)

theorem ketLeftPhysicalMatrix_mem_unitaryGroup
    (P : Matrix α α ℂ) (hP : P ∈ Matrix.unitaryGroup α ℂ) :
    ketLeftPhysicalMatrix P ∈ Matrix.unitaryGroup (α × α) ℂ :=
  Matrix.kronecker_mem_unitary hP (one_mem _)

private theorem ketLeftMul_eq_rotatePhysical (M : MPTensor (α × α) (Fin D))
    (P : Matrix α α ℂ) :
    ketLeftMul M P = MPSTensor.rotatePhysical (ketLeftPhysicalMatrix P) M := by
  funext ⟨i, j⟩
  symm
  change (∑ q : α × α, ketLeftPhysicalMatrix P (i, j) q • M q) =
    ∑ k : α, P i k • M (k, j)
  rw [Fintype.sum_prod_type]
  simp [ketLeftPhysicalMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Multiplication on the physical output by a unitary preserves MPU canonical form.

Each canonical block is rotated by the physical unitary \(P\otimes I\) on the pair alphabet.
The block dimensions, weights, and ambient coisometry are unchanged; the rotation
preserves irreducibility and the transfer map.

Source: arXiv:1703.09188, canonical form at lines 259--267 and the symmetry
transformation in Section `othersymmetries`, lines 1295--1332. -/
theorem isMPUCanonicalForm_ketLeftMul (M : MPTensor (α × α) (Fin D))
    (hM : MPTensor.IsMPUCanonicalForm M)
    (P : Matrix α α ℂ) (hP : P ∈ Matrix.unitaryGroup α ℂ) :
    MPTensor.IsMPUCanonicalForm (ketLeftMul M P) := by
  obtain ⟨data⟩ := hM
  rw [ketLeftMul_eq_rotatePhysical]
  exact ⟨MPSTensor.rotateMPUCanonicalFormData data _
    (ketLeftPhysicalMatrix_mem_unitaryGroup P hP)⟩

private theorem normalizedFlattening_ketLeftMul (U : MPTensor (α × α) (Fin D))
    (P : Matrix α α ℂ) :
    normalizedFlattening (ketLeftMul U P) =
      MPSTensor.rotatePhysical (ketLeftPhysicalMatrix P) (normalizedFlattening U) := by
  funext ⟨i, j⟩
  symm
  change ∑ q : α × α, ketLeftPhysicalMatrix P (i, j) q • normalizedFlattening U q =
    (Real.sqrt (Fintype.card α) : ℂ)⁻¹ • ∑ k : α, P i k • U (k, j)
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [ketLeftPhysicalMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply,
    normalizedFlattening, smul_smul, mul_comm]

/-- Left multiplication on the physical output leg by a unitary preserves canonical form II,
retaining the exact same positive diagonal trace-one fixed matrix `ρ`.

Source: arXiv:1703.09188, `Erightleft` (lines 269--281) and `othersymmetries`
(lines 1295--1332). -/
noncomputable def IsMPUCanonicalFormII.ketLeftMul {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ) :
    IsMPUCanonicalFormII (ketLeftMul U Q) := by
  have hP := ketLeftPhysicalMatrix_mem_unitaryGroup Q hQ
  have hPu : ketLeftPhysicalMatrix Q * (ketLeftPhysicalMatrix Q)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hP
  exact
    { isMPU := hU.isMPU.ketLeftMul hQ
      cfii := (MPSTensor.rotateCanonicalFormIIData hU.cfii _ hP).ofEq
        (by exact normalizedFlattening_ketLeftMul U Q)
      fullSupport_eq := hU.fullSupport_eq
      ρ := hU.ρ
      ρ_posDef := hU.ρ_posDef
      ρ_isDiag := hU.ρ_isDiag
      ρ_trace := hU.ρ_trace
      ρ_fixed := by
        rw [normalizedFlattening_ketLeftMul, MPSTensor.transferMap_rotatePhysical _ _ hPu]
        exact hU.ρ_fixed }

/-- Left multiplication on the physical output leg by a unitary preserves the recorded real
diagonal fixed matrix `ρ`. -/
@[simp] theorem IsMPUCanonicalFormII.rho_ketLeftMul {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ) :
    (hU.ketLeftMul hQ).ρ = hU.ρ := rfl

/-- Left multiplication on the physical output leg by a unitary preserves the double layer:
`(Q U)† (Q U) = U† U`.

Source: arXiv:1703.09188, Definition III.2 (lines 363--374). -/
theorem doubleLayerTensor_ketLeftMul (U : MPTensor (α × α) (Fin D))
    {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ) :
    doubleLayerTensor (ketLeftMul U Q) = doubleLayerTensor U := by
  have hQ' : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  have hEntry (i j : α) (a b : Fin D) :
      ketLeftMul U Q (i, j) a b = ∑ k : α, Q i k * U (k, j) a b := by
    simp [ketLeftMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  funext ⟨i, k⟩
  ext x y
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [doubleLayerTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, physicalAdjointTensor_apply,
    hEntry, star_sum, star_mul]
  calc
    ∑ j : α, (∑ n : α, star (U (n, i) a₁ b₁) * star (Q j n)) *
        (∑ m : α, Q j m * U (m, k) a₂ b₂)
      = ∑ j : α, ∑ n : α, ∑ m : α,
          (Qᴴ n j * Q j m) * (star (U (n, i) a₁ b₁) * U (m, k) a₂ b₂) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Matrix.conjTranspose_apply]; ring
    _ = ∑ n : α, ∑ m : α, (∑ j : α, Qᴴ n j * Q j m) *
          (star (U (n, i) a₁ b₁) * U (m, k) a₂ b₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ n : α, ∑ m : α, (if n = m then (1 : ℂ) else 0) *
          (star (U (n, i) a₁ b₁) * U (m, k) a₂ b₂) := by
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have hnm : (∑ j : α, Qᴴ n j * Q j m) = (1 : Matrix α α ℂ) n m := by
          simpa only [Matrix.mul_apply] using congrFun (congrFun hQ' n) m
        rw [hnm, Matrix.one_apply]
    _ = ∑ m : α, star (U (m, i) a₁ b₁) * U (m, k) a₂ b₂ := by simp [ite_mul]

/-- Left multiplication on the physical output leg by a unitary preserves simplicity.

Source: arXiv:1703.09188, Definition III.2 (lines 363--374). -/
theorem IsMPUSimple.ketLeftMul {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U)
    {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ) :
    IsMPUSimple (ketLeftMul U Q) := by
  simpa only [IsMPUSimple, doubleLayerTensor_ketLeftMul U hQ] using hU

end MPOTensor

end

end KetLeftMulCanonicalForm

section PhysicalAncillaLeftMul

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D : ℕ}

/-- The full physical matrix \(Q\otimes I_x\), in sitewise product coordinates.
Source: arXiv:1703.09188, identity ancillas, lines 706--724. -/
noncomputable def physicalIdMatrix (Q : Matrix (Fin d) (Fin d) ℂ) (x : ℕ) :
    Matrix (Fin (d * x)) (Fin (d * x)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Q ⊗ₖ (1 : Matrix (Fin x) (Fin x) ℂ))

/-- In product coordinates the ancillary physical matrix fixes the ancilla. -/
@[simp] theorem physicalIdMatrix_apply (Q : Matrix (Fin d) (Fin d) ℂ) (x : ℕ)
    (i j : Fin d) (a b : Fin x) :
    physicalIdMatrix Q x (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      Q i j * if a = b then 1 else 0 := by
  simp [physicalIdMatrix, Matrix.reindex_apply, Matrix.one_apply]

/-- Identity-ancilla extension preserves the identity physical matrix. -/
@[simp] theorem physicalIdMatrix_one (d x : ℕ) :
    physicalIdMatrix (1 : Matrix (Fin d) (Fin d) ℂ) x = 1 := by
  simp [physicalIdMatrix]

/-- Identity-ancilla extension preserves physical matrix multiplication. -/
theorem physicalIdMatrix_mul (P Q : Matrix (Fin d) (Fin d) ℂ) (x : ℕ) :
    physicalIdMatrix P x * physicalIdMatrix Q x = physicalIdMatrix (P * Q) x := by
  unfold physicalIdMatrix
  calc
    _ = Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((P ⊗ₖ (1 : Matrix (Fin x) (Fin x) ℂ)) * (Q ⊗ₖ 1)) :=
      Matrix.reindexLinearEquiv_mul ℂ ℂ finProdFinEquiv finProdFinEquiv
        finProdFinEquiv _ _
    _ = _ := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Identity-ancilla extension commutes with adjunction. -/
theorem physicalIdMatrix_conjTranspose (Q : Matrix (Fin d) (Fin d) ℂ) (x : ℕ) :
    (physicalIdMatrix Q x)ᴴ = physicalIdMatrix Qᴴ x := by
  simp [physicalIdMatrix, Matrix.conjTranspose_kronecker]

/-- Identity-ancilla extension commutes with transposition. -/
theorem physicalIdMatrix_transpose (Q : Matrix (Fin d) (Fin d) ℂ) (x : ℕ) :
    (physicalIdMatrix Q x)ᵀ = physicalIdMatrix Qᵀ x := by
  ext i j
  simp [physicalIdMatrix, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]

/-- A real physical matrix remains real after adjoining an identity ancilla. -/
theorem physicalIdMatrix_map_star (Q : Matrix (Fin d) (Fin d) ℂ) (x : ℕ)
    (hQ : Q.map (starRingEnd ℂ) = Q) :
    (physicalIdMatrix Q x).map (starRingEnd ℂ) = physicalIdMatrix Q x := by
  ext i j
  have h := congrFun (congrFun hQ i.divNat) j.divNat
  by_cases hab : i.modNat = j.modNat
  · simpa [physicalIdMatrix, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, hab] using h
  · simp [physicalIdMatrix, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
      hab]

/-- A physical unitary tensored with an identity ancilla is unitary. -/
theorem physicalIdMatrix_mem_unitaryGroup (Q : Matrix (Fin d) (Fin d) ℂ) (x : ℕ)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    physicalIdMatrix Q x ∈ Matrix.unitaryGroup (Fin (d * x)) ℂ :=
  Matrix.reindex_mem_unitaryGroup _ _ (Matrix.kronecker_mem_unitary hQ (one_mem _))

/-- Acting by \(Q\otimes I_x\) after identity-ancilla attachment is the
identity-ancilla attachment of the original physical output action.
Source: arXiv:1703.09188, lines 706--724 and Lemma `lemma:sym-trafo-swap`. -/
theorem ketLeftMul_tensorPhysicalId (U : MPOTensor d D)
    (Q : Matrix (Fin d) (Fin d) ℂ) (x : ℕ) :
    ketLeftMul (tensorPhysicalId U x) (physicalIdMatrix Q x) =
      tensorPhysicalId (ketLeftMul U Q) x := by
  classical
  funext ⟨i, j⟩
  simp only [ketLeftMul]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  by_cases hab : i.modNat = j.modNat
  · simp [physicalIdMatrix, tensorPhysicalId, ketLeftMul, Matrix.reindex_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, hab]
  · simp [physicalIdMatrix, tensorPhysicalId, Matrix.reindex_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, hab]

end MPOTensor

end PhysicalAncillaLeftMul
