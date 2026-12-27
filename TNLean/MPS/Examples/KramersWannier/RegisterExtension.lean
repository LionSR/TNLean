/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.KramersWannier.HalfTranslation

/-!
# Adding a spectator register to an MPO fusion rule

A physical identity register does not change any of the invariant bond subspaces.
A unitary acting on that register can also be incorporated, by passing to an
admissible representative with identical operators on all positive lengths.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor
open scoped Matrix

namespace MPOTensor

variable {d D m E : ℕ} {A : MPOTensor d D} {B : MPOTensor m E}

theorem isAdmissible_tensorPhysicalId (h : A.IsAdmissible) (m : ℕ) [NeZero m] :
    (tensorPhysicalId A m).IsAdmissible := by
  let f : Fin d × Fin d → Fin (d * m) × Fin (d * m) :=
    fun p => (finProdFinEquiv (p.1, 0), finProdFinEquiv (p.2, 0))
  have he (p : Fin d × Fin d) : tensorPhysicalId A m (f p) = A p := by
    simp [f, tensorPhysicalId]
  constructor
  · intro W hW
    exact h.isIrreducibleAction W fun i => by rw [← he]; exact hW (f i)
  · obtain ⟨i, hi⟩ := h.exists_ne_zero
    exact ⟨f i, by rw [he]; exact hi⟩

theorem mpo_tensorPhysicalId_registerProduct (A : MPOTensor d D) (m L : ℕ) :
    mpo (tensorPhysicalId A m) L = registerProduct (mpo A L) 1 := mpo_tensorPhysicalId _ _ _

theorem IsMPUPos.tensorPhysicalId (h : IsMPUPos A) (m : ℕ) :
    IsMPUPos (tensorPhysicalId A m) := by
  intro L hL
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, mpo_tensorPhysicalId]
  change registerProduct (mpo A L) 1 * (registerProduct (mpo A L) 1)ᴴ = 1
  rw [registerProduct_conjTranspose, registerProduct_mul, h.mul_conjTranspose_self hL,
    Matrix.one_mul, Matrix.conjTranspose_one, registerProduct_one]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}
  {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)}
  {χU : ∀ a b c, Fin (N a b c) → ℕ} {U : ∀ a b c j, MPOTensor d (χU a b c j)}
  {χV : ι → ℕ} {V : ∀ a, MPOTensor d (χV a)}

/-- Tensor every label and correction with the identity on a second register. -/
theorem IsMPOFusionUpToQCA.tensorPhysicalId (h : IsMPOFusionUpToQCA O N e dual U V)
    (m : ℕ) [NeZero m] :
    IsMPOFusionUpToQCA (fun a => tensorPhysicalId (O a) m) N e dual
      (fun a b c j => tensorPhysicalId (U a b c j) m) (fun a => tensorPhysicalId (V a) m) where
  isFusionRing := h.isFusionRing
  isAdmissible a := isAdmissible_tensorPhysicalId (h.isAdmissible a) m
  isMPUPos_channel a b c j := (h.isMPUPos_channel a b c j).tensorPhysicalId m
  isMPUPos_adjoint a := (h.isMPUPos_adjoint a).tensorPhysicalId m
  mpo_unit L hL := by rw [mpo_tensorPhysicalId, h.mpo_unit L hL]; exact registerProduct_one
  mpo_mul_mpo a b L hL := by
    simp only [mpo_tensorPhysicalId_registerProduct, registerProduct_mul, Matrix.one_mul,
      h.mpo_mul_mpo a b L hL, registerProduct_sum]
  conjTranspose_mpo a L hL := by
    simp only [mpo_tensorPhysicalId_registerProduct, registerProduct_conjTranspose,
      Matrix.conjTranspose_one, registerProduct_mul, Matrix.one_mul, h.conjTranspose_mpo a L hL]

/-- Tensor an admissible operator with an arbitrary independent MPU. The conclusion
identifies the periodic operators, allowing a change in the bond dimension. -/
theorem exists_isAdmissible_registerProduct [NeZero d] [NeZero m]
    (hA : A.IsAdmissible) (hB : IsMPUPos B) :
    ∃ (D' : ℕ) (C : MPOTensor (d * m) D'), C.IsAdmissible ∧
      ∀ L, 0 < L → mpo C L = registerProduct (mpo A L) (mpo B L) := by
  have hI : IsMPUPos (idTensor (d * m)) := fun L _ => by rw [mpo_idTensor]; exact one_mem _
  have hU : IsMPUPos (tensorProduct (idTensor d) B) := by
    intro L hL
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, mpo_tensorProduct, mpo_idTensor]
    change registerProduct 1 (mpo B L) * (registerProduct 1 (mpo B L))ᴴ = 1
    rw [registerProduct_conjTranspose, registerProduct_mul, hB.mul_conjTranspose_self hL,
      Matrix.one_mul, Matrix.conjTranspose_one, registerProduct_one]
  obtain ⟨D', C, hC, he⟩ := exists_isAdmissible_mpo_eq_mul_mul
    (isAdmissible_tensorPhysicalId hA m) hI hU
  refine ⟨D', C, hC, fun L hL => ?_⟩
  rw [he L hL, mpo_idTensor, Matrix.one_mul, mpo_tensorPhysicalId, mpo_tensorProduct, mpo_idTensor]
  change registerProduct (mpo A L) 1 * registerProduct 1 (mpo B L) = _
  rw [registerProduct_mul, Matrix.one_mul, Matrix.mul_one]

end MPOTensor
