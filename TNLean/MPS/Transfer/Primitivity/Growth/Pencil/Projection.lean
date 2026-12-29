/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.Diagonal
public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.Resolvent
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Spectral projections inside a linear space

Polynomial interpolation on a finite spectrum only requires the
linear space to contain the individual powers. We use this to
recover the spectral projections of relative letters inside a Lie
normalizer, which need not be closed under ordinary multiplication.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Pencil

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable {P Q : End F V} {a b : F}

section
omit [Module.Finite F V]

/-- Action of the spectral projection on ordinary eigenvectors. -/
structure Projects (X : End F V) (a : F) (P : End F V) : Prop where
  same : ∀ v, X v = a • v → P v = v
  other : ∀ b : F, b ≠ a → ∀ v, X v = b • v → P v = 0

/-- A projection at an actual eigenvalue is nonzero. -/
theorem Projects.nonzero (h : Projects X a P) (ha : X.HasEigenvalue a) : P ≠ 0 := by
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  intro hz
  exact hv.2 ((h.same _ hv.apply_eq_smul).symm.trans (LinearMap.congr_fun hz v))

/-- On a spanning system of eigenvectors the prescribed action
implies idempotence. -/
theorem Projects.idempotent (h : Projects X a P) (hd : Diagonal X) : P * P = P := by
  apply hd.ext
  intro b v hv _
  rw [mul_apply_eq_comp]
  by_cases he : b = a
  · subst b
    rw [h.same _ hv, h.same _ hv]
  rw [h.other b he v hv, map_zero]

/-- Distinct spectral projections annihilate each other. -/
theorem Projects.orthogonal (h : Projects X a P) (g : Projects X b Q)
    (hd : Diagonal X) (hn : a ≠ b) : P * Q = 0 := by
  apply hd.ext
  intro c v hv _
  rw [mul_apply_eq_comp, LinearMap.zero_apply]
  by_cases he : c = b
  · subst c
    rw [g.same _ hv, h.other b hn.symm _ hv]
  rw [g.other c he _ hv, map_zero]

private theorem interpolate (ht : ∀ n : ℕ, X ^ n ∈ T) (a : F) (s : Finset F) (ha : a ∉ s) :
    ∃ P : End F V, (∀ n : ℕ, P * X ^ n ∈ T) ∧
      (∀ v, X v = a • v → P v = v) ∧ (∀ b ∈ s, ∀ v, X v = b • v → P v = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun n ↦ by simpa using ht n, fun _ _ ↦ rfl, by simp⟩
  | insert b s _ ih =>
    rw [Finset.mem_insert, not_or] at ha
    obtain ⟨P, hp, he, hz⟩ := ih ha.2
    let Q := (a - b)⁻¹ • (P * X - b • P)
    refine ⟨Q, ?_, ?_, ?_⟩
    · intro n
      unfold Q
      rw [smul_mul_assoc, sub_mul, mul_assoc P, ← pow_succ', smul_mul_assoc]
      exact T.smul_mem _ (T.sub_mem (hp _) (T.smul_mem b (hp n)))
    · intro v hv
      simp only [Q, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
        hv, map_smul, he v hv, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr ha.1)]
    intro c hc v hv
    unfold Q
    rw [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, hv, map_smul,
      LinearMap.smul_apply]
    rcases Finset.mem_insert.mp hc with h | h
    · rw [h, sub_self, smul_zero]
    rw [hz c h _ hv, smul_zero, smul_zero, sub_self, smul_zero]

end

/-- Spectral projection by finite interpolation. -/
theorem projection_mem (ht : ∀ n : ℕ, X ^ n ∈ T) (a : F) :
    ∃ P ∈ T, Projects X a P := by
  classical
  let s := (End.finite_spectrum X).toFinset
  obtain ⟨P, hp, he, hz⟩ := interpolate ht a (s.erase a) (Finset.notMem_erase _ _)
  refine ⟨P, by simpa using hp 0, he, ?_⟩
  intro b h v hv
  by_cases hv' : v = 0
  · rw [hv', map_zero]
  have hb : X.HasEigenvalue b :=
    End.hasEigenvalue_of_hasEigenvector (x := v) ⟨End.mem_eigenspace_iff.mpr hv, hv'⟩
  exact hz b (Finset.mem_erase.mpr ⟨h, ((End.finite_spectrum X).mem_toFinset).mpr
    (End.hasEigenvalue_iff_mem_spectrum.mp hb)⟩) v hv

/-- A diagonalizable operator belongs to every linear space which
contains a spectral projection at each eigenvalue. -/
theorem Diagonal.mem_of_projections (hd : Diagonal X)
    (hp : ∀ a : F, X.HasEigenvalue a → ∃ P ∈ T, Projects X a P) : X ∈ T := by
  classical
  let s := (End.finite_spectrum X).toFinset
  have hall (a : F) : ∃ P ∈ T, Projects X a P := by
    by_cases ha : X.HasEigenvalue a
    · exact hp a ha
    exact ⟨0, T.zero_mem, fun v hv ↦ (not_not.mp fun hn ↦ ha
      (End.hasEigenvalue_of_hasEigenvector (x := v) ⟨End.mem_eigenspace_iff.mpr hv, hn⟩)).symm,
      fun _ _ _ _ ↦ rfl⟩
  choose P hm he using hall
  have hsum : (∑ a ∈ s, a • P a) = X := by
    apply hd.ext
    intro b v hv hn
    have hb : X.HasEigenvalue b :=
      End.hasEigenvalue_of_hasEigenvector (x := v) ⟨End.mem_eigenspace_iff.mpr hv, hn⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem b
      (((End.finite_spectrum X).mem_toFinset).mpr (End.hasEigenvalue_iff_mem_spectrum.mp hb))]
    · rw [LinearMap.smul_apply, (he b).same v hv, hv]
    intro a _ ha
    rw [LinearMap.smul_apply, (he a).other b ha.symm v hv, smul_zero]
  exact hsum ▸ T.sum_mem fun a _ ↦ T.smul_mem _ (hm a)

end MPSTensor.WordGrowth.Pencil
