/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Model.CleanWorkspace

/-!
# Exact scratch cleanup for a computed target operator

A control-dependent basis permutation computes a scratch label without
touching the target. An operator selected by that label acts only on
the target, so reversing the permutation returns the scratch register to
its initial basis state. The resulting identity holds on the full
logical space.

Source: Proposition `prop:controlled-approx` in
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix QuantumCircuit

namespace MPUCircuit

/-- A reversible computation on scratch indices, controlled by the unchanged
control register, with the target register untouched. -/
def controlledScratchPerm {T C S : Type*} (p : C → Equiv.Perm S) :
    Equiv.Perm (T × (C × S)) where
  toFun z := (z.1, z.2.1, p z.2.1 z.2.2)
  invFun z := (z.1, z.2.1, (p z.2.1).symm z.2.2)
  left_inv z := by simp
  right_inv z := by simp

/-- Embedding obtained by adjoining a fixed scratch basis state to a target
and control configuration. -/
def controlledWorkspaceEmbedding {T C S : Type*} (z₀ : S) : T × C ↪ T × (C × S) where
  toFun z := (z.1, z.2, z₀)
  inj' := fun _ _ h ↦ Prod.ext
    (congrArg (fun z : T × (C × S) ↦ z.1) h)
    (congrArg (fun z : T × (C × S) ↦ z.2.1) h)

@[simp] theorem controlledWorkspaceEmbedding_apply {T C S : Type*} (z₀ : S) (z : T × C) :
    controlledWorkspaceEmbedding z₀ z = (z.1, z.2, z₀) := rfl

/-- After a reversible computation controlled by the input register, apply
the target block specified by the computed scratch value and reverse the
computation. This implements the selected blocks on the original registers
and returns the scratch register exactly to its initial basis state.

This is the erasure step of Proposition `prop:controlled-approx` in
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem isCleanImplementation_computedTargetBlock {T C S : Type*}
    [Fintype T] [Fintype C] [Fintype S] [DecidableEq T] [DecidableEq C] [DecidableEq S]
    (p : C → Equiv.Perm S) (z₀ : S) (V : C × S → Matrix T T ℂ) :
    let P := (controlledScratchPerm (T := T) p).permMatrix ℂ
    IsCleanImplementation
      (basisInclusion (controlledWorkspaceEmbedding z₀))
      (P * blockDiagonal V * Pᴴ)
      (blockDiagonal fun c ↦ V (c, p c z₀)) := by
  intro P
  rw [IsCleanImplementation]
  ext u v
  rw [mul_basisInclusion_apply]
  have hP : P * blockDiagonal V * Pᴴ =
      (blockDiagonal V).submatrix (controlledScratchPerm p) (controlledScratchPerm p) := by
    rw [show P = (controlledScratchPerm (T := T) p).permMatrix ℂ from rfl,
      conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    rfl
  rw [hP]
  by_cases h : u.2.2 = z₀
  · have hu : u = controlledWorkspaceEmbedding z₀ (u.1, u.2.1) := by
      rcases u with ⟨a, c, z⟩
      change z = z₀ at h
      subst z
      rfl
    rw [hu, basisInclusion_mul_apply_self]
    simp only [Matrix.submatrix_apply, blockDiagonal_apply, controlledScratchPerm, Equiv.coe_fn_mk,
      controlledWorkspaceEmbedding_apply, Prod.mk.injEq]
    by_cases hc : u.2.1 = v.2
    · simp [hc]
    · simp [hc]
  · have hu : u ∉ Set.range (controlledWorkspaceEmbedding z₀ : T × C ↪ T × (C × S)) := by
      rintro ⟨a, ha⟩
      exact h (congrArg (fun z : T × (C × S) ↦ z.2.2) ha).symm
    rw [basisInclusion_mul_apply_of_notMem _ _ hu]
    simp only [Matrix.submatrix_apply, blockDiagonal_apply, controlledScratchPerm, Equiv.coe_fn_mk,
      controlledWorkspaceEmbedding_apply, Prod.mk.injEq]
    split_ifs with he
    · exact False.elim (h ((p u.2.1).injective
        (he.2.trans (congrArg (fun c ↦ p c z₀) he.1).symm)))
    · rfl

end MPUCircuit
