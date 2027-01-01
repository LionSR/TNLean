/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Locality

/-!
# Factoring the conjugated rotation across two seams

Replace the cycling region on one seam at a time. The second correction
commutes past the first gate because the seams are disjoint.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

open TorusExtension

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q k : ℕ} [NeZero k] {S A B : Finset V} {u : EuclideanSpace ℂ (V → Fin q)}

variable {T : Finset V} {U W : Matrix (Fin k × V → Fin q) (Fin k × V → Fin q) ℂ}

/-- Outside the support of the conjugation only the choice of the
cycling region matters. -/
theorem one_seam (hu : LocalGate (across (Fin k) S) U)
    (h : ∀ v ∉ S, v ∈ A ↔ v ∈ B) :
    ∃ P, LocalGate (across (Fin k) S) P ∧
      U * rotate q k A * Uᴴ = rotate q k B * P := by
  have he : A \ S = B \ S := by
    ext v
    by_cases hv : v ∈ S
    · simp [hv]
    · simp [hv, h v hv]
  have hd : Disjoint S (B \ S) :=
    Finset.disjoint_left.mpr fun _ hv h' ↦ (Finset.mem_sdiff.mp h').2 hv
  have hc := (hu.commute (rotate_local q k _) (across_disjoint (Fin k) hd)).eq
  have hr (Z : Finset V) : LocalGate (across (Fin k) S) (rotate q k (Z ∩ S)) :=
    (rotate_local _ _ _).mono (across_subset _ Finset.inter_subset_right)
  have hr' : rotate q k (B ∩ S) * (rotate q k (B ∩ S))ᴴ = 1 :=
    mem_unitaryGroup_iff.mp (hr B).unitary
  refine ⟨_, (hr B).adjoint.mul ((hu.mul (hr A)).mul hu.adjoint), ?_⟩
  rw [rotate_split q k A S, he, rotate_split q k B S, ← Matrix.mul_assoc, hc,
    Matrix.mul_assoc (rotate q k (B \ S)) (rotate q k (B ∩ S)), ← Matrix.mul_assoc
      (rotate q k (B ∩ S)), hr', Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- A circuit with two separated supports yields *two independent*
corrections to any rotation agreeing away from them. -/
theorem two_seams (hu : LocalGate (across (Fin k) S) U)
    (hw : LocalGate (across (Fin k) T) W) (hd : Disjoint S T)
    (h : ∀ v ∉ S ∪ T, v ∈ A ↔ v ∈ B) :
    ∃ P Q, LocalGate (across (Fin k) S) P ∧ LocalGate (across (Fin k) T) Q ∧
      U * W * rotate q k A * (U * W)ᴴ = rotate q k B * P * Q := by
  let L := (A \ T) ∪ (B ∩ T)
  have h₁ : ∀ v ∉ T, v ∈ A ↔ v ∈ L := by
    intro v hv
    simp [L, hv]
  have h₂ : ∀ v ∉ S, v ∈ L ↔ v ∈ B := by
    intro v hv
    by_cases hv' : v ∈ T
    · simp [L, hv']
    · simp [L, hv', h v (by simp [hv, hv'])]
  obtain ⟨Q, hQ, he⟩ := one_seam hw h₁
  obtain ⟨P, hP, he'⟩ := one_seam hu h₂
  refine ⟨P, Q, hP, hQ, ?_⟩
  have hc := (hu.adjoint.commute hQ (across_disjoint _ hd)).eq
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc U W, ← Matrix.mul_assoc,
    Matrix.mul_assoc U (W * _), he, ← he']
  simp only [Matrix.mul_assoc, hc]

end TNLean.PEPS.TorusPreparation
