/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.CanonicalForm.PhysicalAdjointCanonicalForm
public import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
public import TNLean.MPS.Operator.Unitary.Simple
public import TNLean.MPS.Operator.Unitary.SourceFactors
public import TNLean.MPS.MPU.Simple.SourceFactorContraction
import QICLean.Algebra.Combinatorics.FinSumPermutation
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.MPU.Simple.SuppliedFixedWitnesses
import QICLean.Kraus.BlockingTransfer
import QICLean.Kraus.NormalCommutant
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# The adjoint-simple six-tensor contraction

The six-tensor argument in arXiv:2502.20257, lines 1164--1254, removes
one double-layer letter at a canonical boundary. We align the simplicity
witnesses with the recorded fixed matrix, expand the six-tensor network,
and reduce it in two ways to prove the cross-product identity for the actual
marked three-tensor contraction. Normality then implies proportionality by
the existing cross-product rigidity theorem (source lines 1255--1325).
The source's additional assumption that the physical adjoint is simple is
retained explicitly.

All double-layer letters and the marked contraction are raw MPO tensors.
The transfer power used to align their boundary witnesses uses the normalized
flattening. For rigidity we scale the cross-product identity to that normalized
flattening, then absorb its scalar into the proportionality constant. We do not
identify raw and normalized normality by definitional equality.

This file does not prove the four normalized source-factor equations
`eq:MPUnice3` and `eq:MPUnice4`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Removal of a boundary letter in a pair of double-layer letters, with the
canonical left boundary \(I\) and right boundary \(\rho\).

These are the local boundary contractions needed in arXiv:2502.20257,
lines 1164--1254. For the reflected pair, transport the canonical data to
the physical adjoint and separately supply its simplicity; simplicity
of the original tensor is not used as a substitute for that hypothesis.
The witness alignment uses arXiv:1703.09188, equations `Erightleft`,
`simple1`, and `simple2`.
-/
theorem IsMPUCanonicalFormII.doubleLayer_boundary_contractions
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) :
    let Φ : Fin (D * D) → ℂ := fun x ↦
      (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)
    let ρ : Fin (D * D) → ℂ := fun x ↦ hU.ρ.vec (finProdFinEquiv.symm x)
    ∀ i j k l : α,
      Matrix.vecMul Φ (doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l)) =
        (if i = j then (1 : ℂ) else 0) • Matrix.vecMul Φ (doubleLayerTensor U (k, l)) ∧
      (doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l)) *ᵥ ρ =
        (if k = l then (1 : ℂ) else 0) • (doubleLayerTensor U (i, j) *ᵥ ρ) := by
  have := hU.nonempty_phys
  dsimp only
  let Φ : Fin (D * D) → ℂ := fun x ↦
    (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)
  let ρ : Fin (D * D) → ℂ := fun x ↦ hU.ρ.vec (finProdFinEquiv.symm x)
  have h₂ : ∀ i j k l : α,
      doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l) =
        doubleLayerTensor U (i, j) * Matrix.vecMulVec ρ Φ * doubleLayerTensor U (k, l) :=
    hU.simple2_recorded_fixed_pair hsimple
  have h₁ := hU.isMPU.simple1_of_simple2_supplied Φ ρ h₂
  intro i j k l
  change Matrix.vecMul Φ (_ * _) = _ • Matrix.vecMul Φ _ ∧
    (_ * _) *ᵥ ρ = _ • (_ *ᵥ ρ)
  rw [h₂ i j k l]
  constructor
  · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMulVec, ← Matrix.dotProduct_mulVec, h₁ i j,
      Matrix.smul_vecMul]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec, h₁ k l, Matrix.mulVec_smul]
    split_ifs <;> simp

/-- Physical adjunction preserves the canonical data with exactly the same
recorded diagonal matrix \(\rho\). This supplies the canonical boundaries for
the reflected double layer in arXiv:2502.20257, lines 1164--1254. It makes
no claim that physical adjunction preserves simplicity.
-/
noncomputable def IsMPUCanonicalFormII.physicalAdjointTensor
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    IsMPUCanonicalFormII (MPOTensor.physicalAdjointTensor U) where
  isMPU := hU.isMPU.physicalAdjointTensor
  cfii := hU.cfii.physicalAdjointNormalizedFlattening
  fullSupport_eq := hU.fullSupport_eq
  ρ := hU.ρ
  ρ_posDef := hU.ρ_posDef
  ρ_isDiag := hU.ρ_isDiag
  ρ_trace := hU.ρ_trace
  ρ_fixed := by
    rw [normalizedFlattening_physicalAdjointTensor,
      Kraus.transferMap_reindexPhysical_equiv]
    rw [← MPSTensor.map_star_eq_self_of_posDef_isDiag hU.ρ_posDef hU.ρ_isDiag,
      MPSTensor.transferMap_mapStar, hU.ρ_fixed,
      MPSTensor.map_star_eq_self_of_posDef_isDiag hU.ρ_posDef hU.ρ_isDiag]

/-- The reflected double layer admits canonical boundary removal using the
same \(I,\rho\) boundaries. The adjoint-simple hypothesis is the explicit
additional source hypothesis of arXiv:2502.20257, lines 1070--1163 (the
proposition establishing the normalized source-factor identities); the
contraction is used in lines 1164--1254.
-/
theorem IsMPUCanonicalFormII.physicalAdjoint_doubleLayer_boundary_contractions
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U)
    (hadjoint : IsMPUSimple (MPOTensor.physicalAdjointTensor U)) :
    let V := MPOTensor.physicalAdjointTensor U
    let Φ : Fin (D * D) → ℂ := fun x ↦
      (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)
    let ρ : Fin (D * D) → ℂ := fun x ↦ hU.ρ.vec (finProdFinEquiv.symm x)
    ∀ i j k l : α,
      Matrix.vecMul Φ (doubleLayerTensor V (i, j) * doubleLayerTensor V (k, l)) =
        (if i = j then (1 : ℂ) else 0) • Matrix.vecMul Φ (doubleLayerTensor V (k, l)) ∧
      (doubleLayerTensor V (i, j) * doubleLayerTensor V (k, l)) *ᵥ ρ =
        (if k = l then (1 : ℂ) else 0) • (doubleLayerTensor V (i, j) *ᵥ ρ) :=
  hU.physicalAdjointTensor.doubleLayer_boundary_contractions hadjoint

private theorem sum_doubled_bond (f : Fin (D * D) → ℂ) :
    (∑ z, f z) = ∑ x : Fin D, ∑ y : Fin D, f (finProdFinEquiv (x, y)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

omit [DecidableEq α] in
private theorem doubleLayerTensor_entry (V : MPTensor (α × α) (Fin D)) (i k : α)
    (x y m n : Fin D) :
    doubleLayerTensor V (i, k) (finProdFinEquiv (x, y)) (finProdFinEquiv (m, n)) =
      ∑ p : α, star (V (p, i) x m) * V (p, k) y n := by
  simp [Matrix.sum_apply, physicalAdjointTensor]

private theorem upper_boundary_entries
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U)
    (hadjoint : IsMPUSimple (MPOTensor.physicalAdjointTensor U))
    (i j k l : α) (b r : Fin D) :
    (∑ x : Fin D, ∑ m : Fin D, ∑ n : Fin D,
      (∑ p : α, U (i, p) x m * star (U (j, p) x n)) *
        (∑ q : α, U (k, q) m b * star (U (l, q) n r))) =
      (if i = j then (1 : ℂ) else 0) *
        ∑ x : Fin D, ∑ q : α, U (k, q) x b * star (U (l, q) x r) := by
  have h := congrArg (fun v ↦ v (finProdFinEquiv (b, r)))
    ((hU.physicalAdjoint_doubleLayer_boundary_contractions hadjoint i j k l).1)
  simpa only [Matrix.vecMul, dotProduct, Matrix.mul_apply, sum_doubled_bond, Matrix.vec,
    Matrix.one_apply, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, doubleLayerTensor_entry, Pi.smul_apply,
    smul_eq_mul, physicalAdjointTensor_apply, star_star] using h

private theorem lower_boundary_entries
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (i j k l : α) (x a : Fin D) :
    (∑ r : Fin D, ∑ t : Fin D, ∑ n : Fin D, ∑ z : Fin D,
      (∑ p : α, star (U (p, i) x n) * U (p, j) a z) *
        (∑ q : α, star (U (q, k) n r) * U (q, l) z t) * hU.ρ t r) =
      (if k = l then (1 : ℂ) else 0) *
        ∑ r : Fin D, ∑ t : Fin D,
          (∑ p : α, star (U (p, i) x r) * U (p, j) a t) * hU.ρ t r := by
  have h := congrArg (fun v ↦ v (finProdFinEquiv (x, a)))
    ((hU.doubleLayer_boundary_contractions hsimple i j k l).2)
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, sum_doubled_bond, Matrix.vec,
    Equiv.symm_apply_apply, doubleLayerTensor_entry, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul] using h

/-- The marked three-tensor contraction \(s\) in arXiv:2502.20257,
lines 1190--1218. Its left open bond is on the bottom tensor and its right
open bond on the top tensor. The entry \(\rho_{tr}\) follows the vectorization
order of the middle/bottom right boundary. There is no physical-dimension
normalization factor: these are raw MPO letters. Explicitly,
\[
  s^{ij}_{ab}=\sum_{p,q,x,r,t} U^{ip}_{xb}\,
    \overline{U^{qp}_{xr}}\,U^{qj}_{at}\,\rho_{tr}.
\]
For diagonal \(\rho\), the only surviving terms have \(t=r\), as in the
source diagram. -/
noncomputable def adjointSimpleContraction (U : MPTensor (α × α) (Fin D))
    (ρ : Matrix (Fin D) (Fin D) ℂ) : MPTensor (α × α) (Fin D) :=
  fun (i, j) a b ↦ ∑ p : α, ∑ x : Fin D, ∑ r : Fin D, ∑ t : Fin D,
    U (i, p) x b * (∑ q : α, star (U (q, p) x r) * U (q, j) a t) * ρ t r

/-- The first source cut of the raw adjoint-simple contraction is the source
cut Gram matrix dressed by the product-index boundary weight. The transpose
records that `adjointSimpleContraction` uses the boundary entry `ρ t r`.

Source: arXiv:2502.20257, proof of `eq:MPUnice3`, lines 1326--1398. -/
theorem sourceCutM₁_adjointSimpleContraction_raw (T : MPTensor (α × α) (Fin D))
    (ρ : Matrix (Fin D) (Fin D) ℂ) :
    sourceCutM₁ (adjointSimpleContraction T ρ) =
      sourceCutM₁ T * (sourceCutM₁ T)ᴴ * (sourceWeight (α := α) ρ)ᵀ *
        sourceCutM₁ T := by
  ext ⟨i, b⟩ ⟨a, j⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, sourceWeight, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_mul, Finset.mul_sum,
    sourceCutM₁_apply, adjointSimpleContraction]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_rhs =>
    rw [Fintype.sum_last_two_first_five, Finset.sum_comm]
    arg 2; ext p
    arg 2; ext x
    rw [Fintype.sum_reverse_three]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine Finset.sum_congr₂ fun x _ r _ ↦ ?_
  refine Finset.sum_congr₂ fun t _ q _ ↦ ?_
  ring

private noncomputable def sixTensorContraction (U : MPTensor (α × α) (Fin D))
    (ρ : Matrix (Fin D) (Fin D) ℂ) (i j k l : α) (a b : Fin D) : ℂ :=
  ∑ p : α, ∑ x : Fin D, ∑ q : α, ∑ m : Fin D,
    (U (i, p) x m * U (k, q) m b) *
      (∑ r : Fin D, ∑ t : Fin D, ∑ n : Fin D, ∑ z : Fin D,
        (∑ v : α, star (U (v, p) x n) * U (v, j) a z) *
          (∑ w : α, star (U (w, q) n r) * U (w, l) z t) * ρ t r)

private theorem sixTensorContraction_lower
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (i j k l : α) (a b : Fin D) :
    sixTensorContraction U hU.ρ i j k l a b =
      (adjointSimpleContraction U hU.ρ (i, j) * U (k, l)) a b := by
  simp only [sixTensorContraction, lower_boundary_entries hU hsimple]
  simp only [mul_ite, one_mul, mul_zero, mul_assoc, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm, Fintype.sum_reverse_three]
  simp only [Matrix.mul_apply, adjointSimpleContraction,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  apply Finset.sum_congr₂
  intro p _ x _
  apply Finset.sum_congr₂
  intro r _ t _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem sum_five {β₁ β₂ β₃ β₄ β₅ : Type*} [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype β₄] [Fintype β₅] (g : β₁ × β₂ × β₃ × β₄ × β₅ → ℂ) :
    ∑ t, g t = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, g (a, b, c, d, e) := by
  simp only [Fintype.sum_prod_type]

private theorem mul_sum_four {β₁ β₂ β₃ β₄ : Type*} [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype β₄] (a : ℂ) (g : β₁ → β₂ → β₃ → β₄ → ℂ) :
    a * ∑ r, ∑ t, ∑ n, ∑ z, g r t n z = ∑ r, ∑ t, ∑ n, ∑ z, a * g r t n z := by
  simp only [Finset.mul_sum]

private theorem mul_sum_mul_sum {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂] (a c : ℂ)
    (f : β₁ → ℂ) (g : β₂ → ℂ) :
    a * ((∑ v, f v) * (∑ w, g w) * c) = ∑ w, ∑ v, a * (f v * g w * c) := by
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]

omit [DecidableEq α] in
/-- Reordering of the ten sums in the six-tensor network, for arbitrary factors. -/
private theorem sum_six_reorder (A : α → Fin D → Fin D → ℂ) (B : α → Fin D → ℂ)
    (C : α → α → Fin D → Fin D → ℂ) (E : α → Fin D → ℂ) (F : α → Fin D → Fin D → ℂ)
    (R : Fin D → Fin D → ℂ) :
    (∑ p : α, ∑ x : Fin D, ∑ q : α, ∑ m : Fin D, (A p x m * B q m) *
      (∑ r : Fin D, ∑ t : Fin D, ∑ n : Fin D, ∑ z : Fin D,
        (∑ v : α, C v p x n * E v z) * (∑ w : α, C w q n r * F w z t) * R t r)) =
      ∑ v : α, ∑ w : α, ∑ z : Fin D, ∑ t : Fin D, ∑ r : Fin D, (E v z * F w z t * R t r) *
        (∑ x : Fin D, ∑ m : Fin D, ∑ n : Fin D,
          (∑ p : α, A p x m * C v p x n) * (∑ q : α, B q m * C w q n r)) := by
  have hperm (f : α → Fin D → α → Fin D → Fin D → Fin D → Fin D → Fin D → α → α → ℂ) :
      (∑ p, ∑ x, ∑ q, ∑ m, ∑ r, ∑ t, ∑ n, ∑ z, ∑ w, ∑ v, f p x q m r t n z w v) =
        ∑ v, ∑ w, ∑ z, ∑ t, ∑ r, ∑ x, ∑ m, ∑ n, ∑ q, ∑ p, f p x q m r t n z w v := by
    let e :
        ((α × Fin D × α × Fin D × Fin D) × (Fin D × Fin D × Fin D × α × α)) ≃
        ((α × α × Fin D × Fin D × Fin D) × (Fin D × Fin D × Fin D × α × α)) :=
      { toFun := fun ⟨⟨p, x, q, m, r⟩, ⟨t, n, z, w, v⟩⟩ ↦ ⟨⟨v, w, z, t, r⟩, ⟨x, m, n, q, p⟩⟩
        invFun := fun ⟨⟨v, w, z, t, r⟩, ⟨x, m, n, q, p⟩⟩ ↦ ⟨⟨p, x, q, m, r⟩, ⟨t, n, z, w, v⟩⟩
        left_inv := by rintro ⟨⟨p, x, q, m, r⟩, ⟨t, n, z, w, v⟩⟩; rfl
        right_inv := by rintro ⟨⟨v, w, z, t, r⟩, ⟨x, m, n, q, p⟩⟩; rfl }
    have h := Fintype.sum_equiv e
      (fun ⟨⟨p, x, q, m, r⟩, ⟨t, n, z, w, v⟩⟩ ↦ f p x q m r t n z w v)
      (fun ⟨⟨v, w, z, t, r⟩, ⟨x, m, n, q, p⟩⟩ ↦ f p x q m r t n z w v) (fun _ ↦ rfl)
    refine Eq.trans ?_ (h.trans ?_)
    · refine Eq.symm ((Fintype.sum_prod_type _).trans ((sum_five _).trans ?_))
      exact Finset.sum_congr₂ fun _ _ _ _ ↦ Finset.sum_congr₂ fun _ _ _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ sum_five _
    · refine (Fintype.sum_prod_type _).trans ((sum_five _).trans ?_)
      exact Finset.sum_congr₂ fun _ _ _ _ ↦ Finset.sum_congr₂ fun _ _ _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ sum_five _
  refine Eq.trans (Finset.sum_congr₂ fun p _ x _ ↦ Finset.sum_congr₂ fun q _ m _ ↦
    (mul_sum_four _ _).trans (Finset.sum_congr₂ fun r _ t _ ↦ Finset.sum_congr₂ fun n _ z _ ↦
      mul_sum_mul_sum _ _ _ _)) ((hperm _).trans ?_)
  refine Finset.sum_congr₂ fun v _ w _ ↦ Finset.sum_congr₂ fun z _ t _ ↦
    Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

omit [DecidableEq α] in
private theorem sixTensorContraction_reorder (U : MPTensor (α × α) (Fin D))
    (ρ : Matrix (Fin D) (Fin D) ℂ) (i j k l : α) (a b : Fin D) :
    sixTensorContraction U ρ i j k l a b =
      ∑ v : α, ∑ w : α, ∑ z : Fin D, ∑ t : Fin D, ∑ r : Fin D,
        (U (v, j) a z * U (w, l) z t * ρ t r) *
          (∑ x : Fin D, ∑ m : Fin D, ∑ n : Fin D,
            (∑ p : α, U (i, p) x m * star (U (v, p) x n)) *
              (∑ q : α, U (k, q) m b * star (U (w, q) n r))) :=
  sum_six_reorder (fun p x m ↦ U (i, p) x m) (fun q m ↦ U (k, q) m b)
    (fun v p x n ↦ star (U (v, p) x n)) (fun v z ↦ U (v, j) a z) (fun w z t ↦ U (w, l) z t) ρ

private theorem sixTensorContraction_upper
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U)
    (hadjoint : IsMPUSimple (MPOTensor.physicalAdjointTensor U))
    (i j k l : α) (a b : Fin D) :
    sixTensorContraction U hU.ρ i j k l a b =
      (U (i, j) * adjointSimpleContraction U hU.ρ (k, l)) a b := by
  rw [sixTensorContraction_reorder]
  simp only [upper_boundary_entries hU hadjoint]
  simp only [mul_ite, one_mul, mul_zero, mul_assoc, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [Matrix.mul_apply, adjointSimpleContraction,
    Finset.mul_sum, Finset.sum_mul]
  let e : (α × Fin D × Fin D × Fin D × Fin D × α) ≃
      (Fin D × α × Fin D × Fin D × Fin D × α) :=
    { toFun := fun ⟨w, z, t, r, x, q⟩ ↦ ⟨z, q, x, r, t, w⟩
      invFun := fun ⟨z, q, x, r, t, w⟩ ↦ ⟨w, z, t, r, x, q⟩
      left_inv := by rintro ⟨w, z, t, r, x, q⟩; rfl
      right_inv := by rintro ⟨z, q, x, r, t, w⟩; rfl }
  have h := Fintype.sum_equiv e
    (fun ⟨w, z, t, r, x, q⟩ ↦
      (U (i, j) a z * (U (w, l) z t * hU.ρ t r)) *
        (U (k, q) x b * star (U (w, q) x r)))
    (fun ⟨z, q, x, r, t, w⟩ ↦
      U (i, j) a z * (U (k, q) x b * (star (U (w, q) x r) * U (w, l) z t) * hU.ρ t r))
    (by rintro ⟨w, z, t, r, x, q⟩; dsimp [e]; ring)
  simpa only [Fintype.sum_prod_type, mul_assoc] using h

/-- The two reductions of the six-tensor network give the cross-product
identity for the actual marked contraction \(s\). The upper pair uses the
left-boundary identity for the physical adjoint; the lower pair uses the
right-boundary identity for the original tensor.

Source: arXiv:2502.20257, lines 1164--1254. Both simplicity hypotheses are
retained, and no cross-product identity is assumed. -/
theorem IsMPUCanonicalFormII.adjointSimpleContraction_cross_mul
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U)
    (hadjoint : IsMPUSimple (MPOTensor.physicalAdjointTensor U))
    (i j k l : α) :
    adjointSimpleContraction U hU.ρ (i, j) * U (k, l) =
      U (i, j) * adjointSimpleContraction U hU.ρ (k, l) := by
  ext a b
  exact (sixTensorContraction_lower hU hsimple i j k l a b).symm.trans
    (sixTensorContraction_upper hU hadjoint i j k l a b)

/-- The marked contraction \(s\) is one common scalar multiple of the raw
MPU tensor. Apply normality rigidity to the normalized flattening after scaling
the proved cross-product equation, then absorb \(1/\sqrt d\) into the scalar.

Source: arXiv:2502.20257, lines 1255--1325. This is only the proportionality
step, not the subsequent determination of the normalized source-factor constants.
-/
theorem IsMPUCanonicalFormII.adjointSimpleContraction_eq_smul
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U)
    (hadjoint : IsMPUSimple (MPOTensor.physicalAdjointTensor U)) :
    ∃ δ : ℂ, ∀ i j : α, adjointSimpleContraction U hU.ρ (i, j) = δ • U (i, j) := by
  have := hU.nonempty_phys
  have := hU.neZero_bond
  have hnormal : Kraus.IsNormal (normalizedFlattening U) :=
    hU.isNormalTensor_normalizedFlattening.isNormal
  have hcross : ∀ i j : α × α,
      adjointSimpleContraction U hU.ρ i * (normalizedFlattening U) j =
        (normalizedFlattening U) i * adjointSimpleContraction U hU.ρ j := by
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [normalizedFlattening, Matrix.mul_smul, Matrix.smul_mul]
    rw [hU.adjointSimpleContraction_cross_mul hsimple hadjoint]
  obtain ⟨δ, hδ⟩ := hnormal.eq_smul_of_cross_mul_eq hcross
  refine ⟨δ * ((Real.sqrt (Fintype.card α) : ℂ)⁻¹), ?_⟩
  intro i j
  simpa only [normalizedFlattening, smul_smul] using hδ (i, j)

end MPOTensor
