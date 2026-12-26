/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Unitary.Basic
import TNLean.MPS.MPU.CanonicalForm.VirtualSandwich

/-!
# Unused bond directions

A matrix product operator tensor of bond dimension `D` is embedded into bond dimension `D' ≥ D`
by placing every letter in the upper left `D × D` corner and zero on the adjoined directions.
This changes no periodic operator of positive length, hence preserves the MPU property. It is the
convention under which two tensors of different bond dimensions are compared in the definitions of
strict equivalence and equivalence (CPSV17, arXiv:1703.09188, Definitions IV.3 and IV.4, lines
706--724; `docs/paper-gaps/mpu_equivalence_fixed_bond.tex`).
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace MPOTensor

variable {α : Type*} {D D' : ℕ}

/-- The inclusion of the first `D` coordinates of `ℂ^{D'}`, as a `D' × D` matrix. -/
def bondInclusion (D D' : ℕ) (h : D ≤ D') : Matrix (Fin D') (Fin D) ℂ :=
  Matrix.of fun a b ↦ if a = Fin.castLE h b then 1 else 0

theorem bondInclusion_apply (h : D ≤ D') (a : Fin D') (b : Fin D) :
    bondInclusion D D' h a b = if (a : ℕ) = b then 1 else 0 := by
  simp [bondInclusion, Fin.ext_iff]

theorem bondInclusion_conjTranspose_mul (h : D ≤ D') :
    (bondInclusion D D' h)ᴴ * bondInclusion D D' h = 1 := by
  ext b c
  simp [bondInclusion, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem bondInclusion_self (h : D ≤ D) : bondInclusion D D h = 1 := by
  ext a b
  simp [bondInclusion, Matrix.one_apply, Fin.ext_iff]

/-- The tensor `U` with unused bond directions adjoined up to bond dimension `D'`: every letter
is the upper-left block, zero elsewhere. -/
noncomputable def padBond (U : MPTensor (α × α) (Fin D)) (D' : ℕ) (h : D ≤ D') :
    MPTensor (α × α) (Fin D') :=
  fun ij => bondInclusion D D' h * U ij * (bondInclusion D D' h)ᴴ

/-- Adjoining no bond direction is the identity. -/
@[simp] theorem padBond_self (U : MPTensor (α × α) (Fin D)) (h : D ≤ D) : padBond U D h = U := by
  funext i j
  simp [padBond, bondInclusion_self]

/-- Word evaluation of the enlarged tensor on nonempty words is the enlarged word evaluation. -/
theorem evalWord_padBond (U : MPTensor (α × α) (Fin D)) (h : D ≤ D') (is js : List α)
    (hne : is ≠ []) :
    evalWord (padBond U D' h) is js =
      bondInclusion D D' h * evalWord U is js * (bondInclusion D D' h)ᴴ :=
  evalWord_sandwich _ U _ (bondInclusion_conjTranspose_mul h) is js hne

/-- Adjoining unused bond directions changes no periodic operator of positive length.

Source: CPSV17, arXiv:1703.09188, Definitions IV.3 and IV.4 (lines 706--724), whose comparison of
tensors of different bond dimensions relies on this; the chapter's Remark on unused bond
directions. -/
theorem mpo_padBond (U : MPTensor (α × α) (Fin D)) (h : D ≤ D') (N : ℕ) [NeZero N] :
    mpo (padBond U D' h) N = mpo U N := by
  ext σ τ
  simp only [mpo_apply, mpoMatrixEntry]
  have hne : List.ofFn σ ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [List.length_ofFn, List.length_nil] at this
    exact NeZero.ne N this
  rw [evalWord_padBond U h (List.ofFn σ) (List.ofFn τ) hne, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, bondInclusion_conjTranspose_mul, Matrix.one_mul]

/-- Adjoining unused bond directions preserves the MPU property. -/
theorem IsMPU.padBond [Fintype α] [DecidableEq α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    (D' : ℕ) (h : D ≤ D') :
    IsMPU (padBond U D' h) := by
  intro N hN
  have : NeZero N := ⟨by omega⟩
  rw [mpo_padBond U h N]
  exact hU N hN

end MPOTensor
