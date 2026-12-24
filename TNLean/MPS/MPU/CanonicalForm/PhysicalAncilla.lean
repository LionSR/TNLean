/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
public import TNLean.MPS.Operator.Unitary.Simple
import QICLean.Analysis.Real.ComplexSqrt
import QICLean.Kraus.BlockingTransfer
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.Kraus.Transfer

/-!
# Attaching a physical identity ancilla to a matrix product unitary

This file formalizes the local tensor operation
$\mathcal U^{(x)} = \mathcal U \otimes I_x$ from arXiv:1703.09188,
lines 706--724.  It enlarges only the physical alphabet, from \(d\) to \(d x\);
the virtual bond dimension remains \(D\).

## Main definitions

* `MPOTensor.tensorPhysicalId`: attach an identity ancilla at each physical site.
* `MPOTensor.normalizedDiagonalLift`: adjoin the normalized diagonal ancilla alphabet.
* `MPOTensor.normalizedDiagonalLiftCFIIData`: construct canonical-form-II data for the lift.
* `MPOTensor.tensorPhysicalIdCFIIData`: construct canonical-form-II data after ancilla attachment.
* `MPOTensor.IsMPUCanonicalFormII.tensorPhysicalId`: preserve canonical form II after ancilla
  attachment, retaining the same ambient fixed matrix `ρ`.

## Main results

* `MPOTensor.mpo_tensorPhysicalId`: the generated MPO is the reindexed Kronecker
  product of the original MPO and the ancilla identity.
* `MPOTensor.IsMPU.tensorPhysicalId`: identity-ancilla attachment preserves the MPU
  property.
* `MPOTensor.transferMap_normalizedFlattening_tensorPhysicalId`: the normalized transfer map is
  unchanged.
* `MPOTensor.IsMPUCanonicalFormII.rho_tensorPhysicalId`: the recorded fixed matrix `ρ` is
  unchanged.
* `MPOTensor.doubleLayerTensor_tensorPhysicalId`, `MPOTensor.IsMPUSimple.tensorPhysicalId`:
  identity-ancilla attachment commutes with the double layer and preserves simplicity.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D x : ℕ}

/-- Attach a physical identity ancilla of dimension \(x\) to an MPO tensor, without
changing its virtual bond dimension \(D\).

In coordinates, the enlarged physical indices are pairs `(i, a)` and `(j, b)`, and
$\mathcal U^{(x)}_{(i,a),(j,b);\beta,\alpha}
  = \mathcal U_{i,j;\beta,\alpha}\,\delta_{a,b}$.

Source: arXiv:1703.09188, lines 706--724. -/
def tensorPhysicalId (U : MPOTensor d D) (x : ℕ) : MPOTensor (d * x) D :=
  fun (ia, jb) ↦ if ia.modNat = jb.modNat then U (ia.divNat, jb.divNat) else 0

/-- Coordinate formula for physical identity-ancilla attachment. -/
@[simp] theorem tensorPhysicalId_apply (U : MPOTensor d D) (i j : Fin d)
    (a b : Fin x) (β α : Fin D) :
    tensorPhysicalId U x (finProdFinEquiv (i, a), finProdFinEquiv (j, b)) β α =
      U (i, j) β α * if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [tensorPhysicalId, h]

private theorem evalWord_tensorPhysicalId (U : MPOTensor d D) (x : ℕ)
    (is js : List (Fin (d * x))) :
    evalWord (tensorPhysicalId U x) is js =
      if is.length = js.length ∧ is.map Fin.modNat = js.map Fin.modNat then
        evalWord U (is.map Fin.divNat) (js.map Fin.divNat)
      else 0 := by
  induction is generalizing js with
  | nil => cases js <;> simp [evalWord]
  | cons i is ih =>
      cases js with
      | nil => simp [evalWord]
      | cons j js =>
          by_cases h : i.modNat = j.modNat
          · simp [evalWord, tensorPhysicalId, h, ih]
          · simp [evalWord, tensorPhysicalId, h]

/-- The closed MPO generated after identity-ancilla attachment is the Kronecker
product of the original closed MPO and the ancilla identity, in the canonical
sitewise product coordinates.

Source: arXiv:1703.09188, lines 706--724. -/
theorem mpo_tensorPhysicalId (U : MPOTensor d D) (x N : ℕ) :
    mpo (tensorPhysicalId U x) N =
      Matrix.reindex (finTupleProdEquiv N d x).symm
        (finTupleProdEquiv N d x).symm
        (mpo U N ⊗ₖ (1 : Matrix (Fin N → Fin x) (Fin N → Fin x) ℂ)) := by
  ext σ τ
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mpo_apply, mpoMatrixEntry]
  rw [evalWord_tensorPhysicalId]
  simp only [List.length_ofFn, true_and, List.map_ofFn]
  by_cases h : (fun c ↦ (σ c).modNat) = (fun c ↦ (τ c).modNat) <;>
    simp [finTupleProdEquiv, Equiv.arrowCongr, Function.comp_def, h]

/-- Attaching a nonempty physical identity ancilla preserves the matrix product
unitary property.

Source: arXiv:1703.09188, lines 706--724. -/
theorem IsMPU.tensorPhysicalId {U : MPOTensor d D} (hU : IsMPU U)
    (x : ℕ) (_hx : 0 < x) : IsMPU (tensorPhysicalId U x) := by
  intro N hN
  rw [mpo_tensorPhysicalId]
  apply Matrix.reindex_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  rw [← Matrix.mul_kronecker_mul, hU.mpo_mul_conjTranspose_mpo hN,
    Matrix.one_mul, Matrix.one_kronecker_one]


/-! ## Normalized tensor with a diagonal ancilla -/

/-- Regroup a pair of letters of a product alphabet `Fin (d * e)` into the pair of first factors
and the pair of second factors. -/
def pairProdEquiv (d e : ℕ) :
    Fin (d * e) × Fin (d * e) ≃ (Fin d × Fin d) × (Fin e × Fin e) :=
  (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
    (Equiv.prodProdProdComm (Fin d) (Fin e) (Fin d) (Fin e))

/-- Coordinate formula for `pairProdEquiv`. -/
@[simp] theorem pairProdEquiv_apply (i j : Fin d) (a b : Fin x) :
    pairProdEquiv d x (finProdFinEquiv (i, a), finProdFinEquiv (j, b)) = ((i, j), (a, b)) := by
  simp [pairProdEquiv]

/-- Lift a tensor by a normalized diagonal ancilla alphabet: the letter `(i, (a, b))` is
`A i / √x` when `a = b` and zero otherwise. -/
noncomputable def normalizedDiagonalLift {α : Type*} (A : MPTensor α (Fin D)) (x : ℕ) :
    MPTensor (α × (Fin x × Fin x)) (Fin D) := fun p ↦
  if p.2.1 = p.2.2 then ((Real.sqrt x : ℂ)⁻¹) • A p.1 else 0

/-- Coordinate formula for the normalized diagonal lift. -/
@[simp] theorem normalizedDiagonalLift_apply {α : Type*} (A : MPTensor α (Fin D)) (x : ℕ)
    (i : α) (a b : Fin x) :
    normalizedDiagonalLift A x (i, (a, b)) =
      if a = b then ((Real.sqrt x : ℂ)⁻¹) • A i else 0 :=
  rfl

/-- The `x` copies of the squared normalization `1 / √x` sum to one. -/
private theorem natCast_mul_sqrt_inv_mul_sqrt_inv {x : ℕ} (hx : 0 < x) :
    (x : ℂ) * ((Real.sqrt x : ℂ)⁻¹ * (Real.sqrt x : ℂ)⁻¹) = 1 := by
  have hscale : (x : ℂ) * (Real.sqrt x : ℂ)⁻¹ * (Real.sqrt x : ℂ)⁻¹ = 1 := by
    rw [mul_assoc, Complex.ofReal_sqrt_inv_mul_self (x : ℝ) (by positivity)]
    simp [hx.ne']
  simpa [mul_assoc] using hscale

/-- A nonempty normalized diagonal ancilla leaves the transfer map unchanged. -/
theorem transferMap_normalizedDiagonalLift {α : Type*} [Fintype α] (A : MPTensor α (Fin D))
    (x : ℕ) (hx : 0 < x) :
    Kraus.mapLM (normalizedDiagonalLift A x) = Kraus.mapLM A := by
  classical
  apply LinearMap.ext
  intro X
  simp only [Kraus.transferMap_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  have hinner (a : Fin x) :
      (∑ b : Fin x,
        normalizedDiagonalLift A x (i, (a, b)) * X *
          (normalizedDiagonalLift A x (i, (a, b)))ᴴ) =
        ((Real.sqrt x : ℂ)⁻¹ * (Real.sqrt x : ℂ)⁻¹) • (A i * X * (A i)ᴴ) := by
    rw [Finset.sum_eq_single a]
    · simp [normalizedDiagonalLift_apply, Matrix.conjTranspose_smul,
        RCLike.star_def, Complex.conj_ofReal, smul_smul]
    · intro b _ hba
      have hab : a ≠ b := fun h ↦ hba h.symm
      simp [normalizedDiagonalLift_apply, hab]
    · simp
  rw [Finset.sum_congr rfl (fun a _ ↦ hinner a), Finset.sum_const]
  rw [Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [natCast_mul_sqrt_inv_mul_sqrt_inv hx, one_smul]

/-- A nonempty normalized diagonal lift preserves tensor irreducibility. -/
theorem isIrreducibleFamily_normalizedDiagonalLift {α : Type*}
    (A : MPTensor α (Fin D)) (x : ℕ) (hx : 0 < x)
    (hA : Kraus.IsIrreducibleFamily A) :
    Kraus.IsIrreducibleFamily (normalizedDiagonalLift A x) := by
  classical
  intro hInv
  apply hA
  rcases hInv with ⟨P, hP, hP0, hP1, hLower⟩
  refine ⟨P, hP, hP0, hP1, ?_⟩
  intro i
  let a : Fin x := ⟨0, hx⟩
  have h := hLower (i, (a, a))
  simp only [normalizedDiagonalLift_apply] at h
  have hsqrt : ((Real.sqrt x : ℂ)⁻¹) ≠ 0 := by
    exact inv_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.2 (by exact_mod_cast hx))
  apply (smul_eq_zero.mp ?_).resolve_left hsqrt
  simpa [Matrix.mul_assoc] using h

/-- A nonempty normalized diagonal lift preserves normal tensors. -/
theorem isNormalTensor_normalizedDiagonalLift {α : Type*} [Fintype α]
    {A : MPTensor α (Fin D)} (hA : MPTensor.IsNormalTensor A)
    (x : ℕ) (hx : 0 < x) :
    MPTensor.IsNormalTensor (normalizedDiagonalLift A x) := by
  refine ⟨isIrreducibleFamily_normalizedDiagonalLift A x hx hA.no_invariant_proj, ?_, ?_⟩
  · rw [transferMap_normalizedDiagonalLift A x hx]
    exact hA.spectral_radius_one
  · rw [transferMap_normalizedDiagonalLift A x hx]
    exact hA.primitive_transfer

/-- A nonempty normalized diagonal lift preserves left-canonical normalization. -/
theorem leftCanonical_normalizedDiagonalLift {α : Type*} [Fintype α]
    (A : MPTensor α (Fin D)) (x : ℕ) (hx : 0 < x)
    (hA : MPTensor.IsLeftCanonical A) :
    MPTensor.IsLeftCanonical (normalizedDiagonalLift A x) := by
  classical
  rw [MPTensor.IsLeftCanonical, Kraus.IsTP, Fintype.sum_prod_type]
  apply Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hA
  rw [Fintype.sum_prod_type]
  have hinner (a : Fin x) :
      (∑ b : Fin x,
        (normalizedDiagonalLift A x (i, (a, b)))ᴴ * normalizedDiagonalLift A x (i, (a, b))) =
        ((Real.sqrt x : ℂ)⁻¹ * (Real.sqrt x : ℂ)⁻¹) • ((A i)ᴴ * A i) := by
    rw [Finset.sum_eq_single a]
    · simp [normalizedDiagonalLift_apply, Matrix.conjTranspose_smul,
        RCLike.star_def, Complex.conj_ofReal, smul_smul]
    · intro b _ hba
      have hab : a ≠ b := fun h ↦ hba h.symm
      simp [normalizedDiagonalLift_apply, hab]
    · simp
  rw [Finset.sum_congr rfl (fun a _ ↦ hinner a), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [natCast_mul_sqrt_inv_mul_sqrt_inv hx, one_smul]

/-- The normalized tensor after identity-ancilla attachment is the normalized original tensor
with a diagonal ancilla, after regrouping the letters by `pairProdEquiv`.

Source: arXiv:1703.09188, lines 706--724, together with equation `eq:transfer-op`,
lines 336--340. -/
theorem normalizedFlattening_tensorPhysicalId (U : MPOTensor d D)
    (x : ℕ) :
    (normalizedFlattening (tensorPhysicalId U x)) =
      Kraus.reindexPhysical (pairProdEquiv d x)
        (normalizedDiagonalLift (normalizedFlattening U) x) := by
  funext ⟨ia, jb⟩
  rcases finProdFinEquiv.surjective ia with ⟨⟨i, a⟩, rfl⟩
  rcases finProdFinEquiv.surjective jb with ⟨⟨j, b⟩, rfl⟩
  ext β α
  rw [show Kraus.reindexPhysical (pairProdEquiv d x)
      (normalizedDiagonalLift (normalizedFlattening U) x)
      (finProdFinEquiv (i, a), finProdFinEquiv (j, b)) =
        normalizedDiagonalLift (normalizedFlattening U) x ((i, j), (a, b)) by
      simp [Kraus.reindexPhysical]]
  simp only [normalizedFlattening, Fintype.card_fin, Matrix.smul_apply]
  rw [tensorPhysicalId_apply, normalizedDiagonalLift_apply, Nat.cast_mul,
    Real.sqrt_mul (by positivity)]
  push_cast
  rw [mul_inv]
  by_cases hab : a = b
  · simp [hab, normalizedFlattening, Matrix.smul_apply,
      mul_assoc, mul_comm]
  · simp [hab]

/-- Lift literal CPSV canonical-form-II data through a nonempty normalized diagonal ancilla.

The retained dimensions, weights, ambient coisometry, and fixed-point matrices are unchanged. Only
physical letters are enlarged, so this does not identify source cuts or compact-SVD factors.

Source: arXiv:1703.09188, lines 706--724; CFII is used as in lines 271--281. -/
noncomputable def normalizedDiagonalLiftCFIIData {α : Type*} [Fintype α]
    {A : MPTensor α (Fin D)} (data : MPSTensor.CanonicalFormIIData A)
    (x : ℕ) (hx : 0 < x) :
    MPSTensor.CanonicalFormIIData (normalizedDiagonalLift A x) where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := data.weights
  weights_ne_zero := data.weights_ne_zero
  blocks := fun k ↦ normalizedDiagonalLift (data.blocks k) x
  blocks_normal := fun k ↦
    isNormalTensor_normalizedDiagonalLift (data.blocks_normal k) x hx
  total_dim_le := data.total_dim_le
  ambient_coisometry := data.ambient_coisometry
  coisometric := data.coisometric
  reconstruct := by
    rintro ⟨ij, a, b⟩
    by_cases hab : a = b
    · subst b
      simp only [normalizedDiagonalLift_apply]
      rw [data.reconstruct ij]
      simp only [MPTensor.toTensorFromBlocks]
      simp only [normalizedDiagonalLift_apply, ite_eq_left]
      rw [show (fun k ↦ data.weights k • ((Real.sqrt x : ℂ)⁻¹ • data.blocks k ij)) =
          ((Real.sqrt x : ℂ)⁻¹) •
            (fun k ↦ data.weights k • data.blocks k ij) by
        funext k
        simp [smul_smul, mul_comm]]
      rw [Matrix.blockDiagonal'_smul]
      simp [Matrix.submatrix_smul, Matrix.mul_smul, Matrix.smul_mul]
    · simp only [normalizedDiagonalLift_apply, ite_eq_right hab, MPTensor.toTensorFromBlocks,
        smul_zero]
      rw [show (fun _ : Fin data.r ↦
          (0 : Matrix (Fin (data.dim _)) (Fin (data.dim _)) ℂ)) = 0 by rfl,
        Matrix.blockDiagonal'_zero]
      simp
  blocks_left_canonical := fun k ↦
    leftCanonical_normalizedDiagonalLift (data.blocks k) x hx (data.blocks_left_canonical k)
  blocks_fixed_point := by
    intro k
    obtain ⟨Λ, hΛpos, hΛdiag, hΛfix⟩ := data.blocks_fixed_point k
    exact ⟨Λ, hΛpos, hΛdiag, by
      rw [transferMap_normalizedDiagonalLift (data.blocks k) x hx]
      exact hΛfix⟩

/-- Construct canonical-form-II data for the normalized flattening after attaching a nonempty
physical identity ancilla.

The construction first uses the normalized diagonal lift and then regroups the letters by
`pairProdEquiv`. It preserves virtual canonical data, but makes no claim that source cuts, ranks, or
chosen compact-SVD factors are unchanged.

Source: arXiv:1703.09188, lines 706--724; CFII is used as in lines 271--281. -/
noncomputable def tensorPhysicalIdCFIIData (U : MPOTensor d D)
    (data : MPSTensor.CanonicalFormIIData (normalizedFlattening U))
    (x : ℕ) (hx : 0 < x) :
    MPSTensor.CanonicalFormIIData (normalizedFlattening (tensorPhysicalId U x)) :=
  ((normalizedDiagonalLiftCFIIData data x hx).reindexPhysical (pairProdEquiv d x)).ofEq
    (normalizedFlattening_tensorPhysicalId U x)

/-- Identity-ancilla attachment leaves the transfer map of the normalized
flattening unchanged.

Source: arXiv:1703.09188, lines 706--724 and equation `eq:transfer-op`, lines 336--340. -/
theorem transferMap_normalizedFlattening_tensorPhysicalId (U : MPOTensor d D)
    (x : ℕ) (hx : 0 < x) :
    Kraus.mapLM (normalizedFlattening (tensorPhysicalId U x)) =
      Kraus.mapLM (normalizedFlattening U) := by
  rw [normalizedFlattening_tensorPhysicalId U x,
    Kraus.transferMap_reindexPhysical_equiv,
    transferMap_normalizedDiagonalLift (normalizedFlattening U) x hx]

/-- Attaching a positive-dimensional physical identity ancilla preserves canonical form II,
retaining the same virtual bond space and ambient positive diagonal trace-one fixed matrix `ρ`.

Source: arXiv:1703.09188, canonical form II at lines 269--281 and identity ancillas at
lines 706--724. -/
noncomputable def IsMPUCanonicalFormII.tensorPhysicalId
    {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (p : ℕ) (hp : 0 < p) :
    IsMPUCanonicalFormII (tensorPhysicalId U p) where
  isMPU := hU.isMPU.tensorPhysicalId p hp
  cfii := tensorPhysicalIdCFIIData U hU.cfii p hp
  fullSupport_eq := hU.fullSupport_eq
  ρ := hU.ρ
  ρ_posDef := hU.ρ_posDef
  ρ_isDiag := hU.ρ_isDiag
  ρ_trace := hU.ρ_trace
  ρ_fixed := by
    rw [transferMap_normalizedFlattening_tensorPhysicalId U p hp]
    exact hU.ρ_fixed

/-- Attaching a positive-dimensional physical identity ancilla preserves the recorded real
diagonal fixed matrix `ρ`. -/
@[simp] theorem IsMPUCanonicalFormII.rho_tensorPhysicalId
    {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (p : ℕ) (hp : 0 < p) :
    (hU.tensorPhysicalId p hp).ρ = hU.ρ := rfl

/-- Physical identity-ancilla attachment commutes with formation of the physical-adjoint double
layer: $W(\mathcal U \otimes I_p) = W(\mathcal U) \otimes I_p$.

Source: arXiv:1703.09188, Definition III.2 (lines 363--374) and identity ancillas
(lines 706--724). -/
theorem doubleLayerTensor_tensorPhysicalId (U : MPOTensor d D) (p : ℕ) :
    doubleLayerTensor (tensorPhysicalId U p) = tensorPhysicalId (doubleLayerTensor U) p := by
  funext ⟨ia, kb⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective ia
  obtain ⟨⟨k, b⟩, rfl⟩ := finProdFinEquiv.surjective kb
  have hz (j : Fin d) (c : Fin p) (hc : c ≠ a ∨ c ≠ b) :
      physicalAdjointTensor (tensorPhysicalId U p)
        (finProdFinEquiv (i, a), finProdFinEquiv (j, c)) ⊗ₖ
        tensorPhysicalId U p (finProdFinEquiv (j, c), finProdFinEquiv (k, b)) = 0 := by
    rcases hc with h | h <;>
      (ext x y; simp [physicalAdjointTensor, tensorPhysicalId, Matrix.kroneckerMap_apply, h])
  have hs :
      (∑ jc : Fin (d * p),
        physicalAdjointTensor (tensorPhysicalId U p) (finProdFinEquiv (i, a), jc) ⊗ₖ
          tensorPhysicalId U p (jc, finProdFinEquiv (k, b))) =
      if a = b then ∑ j : Fin d, physicalAdjointTensor U (i, j) ⊗ₖ U (j, k) else 0 := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_eq_single a (fun c hca ↦ hz j c (Or.inl hca))]
      ext x y
      simp [physicalAdjointTensor, tensorPhysicalId, Matrix.kroneckerMap_apply]
    · simp only [hab, ite_false]
      exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦
        hz j c (if h : c = a then Or.inr (h ▸ hab) else Or.inl h)
  simp only [doubleLayerTensor_apply]
  rw [hs]
  by_cases h : a = b <;> simp [tensorPhysicalId, h]

/-- Attaching a physical identity ancilla preserves MPU simplicity, with the same double-layer
boundary witness vectors.

Source: arXiv:1703.09188, Definition III.2 (lines 363--374) and identity ancillas
(lines 706--724). -/
theorem IsMPUSimple.tensorPhysicalId {U : MPOTensor d D} (hU : IsMPUSimple U) (p : ℕ) :
    IsMPUSimple (tensorPhysicalId U p) := by
  obtain ⟨a, b, h₁, h₂⟩ := hU
  refine ⟨a, b, fun ia jb ↦ ?_, fun ia jb kc ld ↦ ?_⟩
  · rw [doubleLayerTensor_tensorPhysicalId]
    by_cases hmod : ia.modNat = jb.modNat
    · have hdiv : ia.divNat = jb.divNat ↔ ia = jb :=
        ⟨fun hd ↦ finProdFinEquiv.symm.injective (Prod.ext hd hmod), fun h ↦ by subst h; rfl⟩
      simp only [MPOTensor.tensorPhysicalId, hmod, ite_true, h₁, hdiv]
    · simp [MPOTensor.tensorPhysicalId, hmod,
        show ia ≠ jb from fun h ↦ hmod (congrArg Fin.modNat h)]
  · rw [doubleLayerTensor_tensorPhysicalId]
    by_cases h1 : ia.modNat = jb.modNat <;> by_cases h2 : kc.modNat = ld.modNat <;>
      simp only [MPOTensor.tensorPhysicalId, h1, h2, ite_true, ite_false, mul_zero, zero_mul, h₂]

end MPOTensor
