/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Centralizer
public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.Projection
public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.Quadratic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Three complementary projections

An operator with three distinct eigenvalues provides a decomposition
of the identity into three nonzero orthogonal idempotents in any
space containing all its powers. For a normalized algebra a complete
spectral resolution must lie on one side of the commutant pair.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corners

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Pencil

variable {L : Submodule F (End F V)} {A : Subalgebra F (End F V)}

/-- Three nonzero complementary idempotents in an operator space. -/
structure Split (T : Submodule F (End F V)) where
  p : Fin 3 → End F V
  mem : ∀ i, p i ∈ T
  ne : ∀ i, p i ≠ 0
  idem : ∀ i, p i * p i = p i
  orth : ∀ i j, i ≠ j → p i * p j = 0
  total : ∑ i, p i = 1

/-- Two individual spectral projections and their common complement
give a three-way splitting. -/
theorem split_of_three (hd : Diagonal X) (ht : HasThree X) (hp : ∀ n : ℕ, X ^ n ∈ T) :
    Nonempty (Split T) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩ := ht
  obtain ⟨P, hp', hP⟩ := projection_mem hp a
  obtain ⟨Q, hq, hQ⟩ := projection_mem hp b
  have h1 : 1 ∈ T := by simpa using hp 0
  have hPP := hP.idempotent hd
  have hQQ := hQ.idempotent hd
  have hPQ := hP.orthogonal hQ hd hab
  have hQP := hQ.orthogonal hP hd hab.symm
  have hR : 1 - P - Q ≠ 0 := by
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    intro he
    have hh := LinearMap.congr_fun he v
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hP.other c hac.symm _ hv.apply_eq_smul,
      hQ.other c hbc.symm _ hv.apply_eq_smul, sub_zero, sub_zero] at hh
    exact hv.2 hh
  refine ⟨⟨![P, Q, 1 - P - Q], ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact hp'
    · exact hq
    exact T.sub_mem (T.sub_mem h1 hp') hq
  · intro i
    fin_cases i
    · exact hP.nonzero ha
    · exact hQ.nonzero hb
    exact hR
  · intro i
    fin_cases i
    · exact hPP
    · exact hQQ
    change (1 - P - Q) * (1 - P - Q) = 1 - P - Q
    simp only [mul_sub, mul_one, sub_mul, one_mul, hPP, hQP, hPQ, hQQ, sub_zero, sub_self]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [mul_sub, sub_mul]
  · rw [Fin.sum_univ_three]
    change P + Q + (1 - P - Q) = 1
    abel

/-- Orthogonality prevents different spectral projections of one
operator from belonging to opposite sides of a commutant pair. -/
theorem spectral_choice [IsAlgClosed F] [CharZero F] (he : L ^ N = ⊤)
    (hl : L ≤ lieNormalizer A.toSubmodule) (hd : Diagonal X)
    (hp : ∀ n : ℕ, X ^ n ∈ L) : X ∈ A ∨ X ∈ commutant A := by
  by_cases hc : ∀ a : F, X.HasEigenvalue a → ∃ P ∈ A.toSubmodule, Projects X a P
  · exact .inl (hd.mem_of_projections hc)
  push Not at hc
  obtain ⟨a, ha, ha'⟩ := hc
  obtain ⟨P, hp', hP⟩ := projection_mem hp a
  have hpc : P ∈ commutant A := (idempotent_choice he hl (hl hp') (hP.idempotent hd)).resolve_left
    (fun hm ↦ ha' P hm hP)
  right
  apply hd.mem_of_projections (T := (commutant A).toSubmodule)
  intro b hb
  by_cases hab : b = a
  · exact hab.symm ▸ ⟨P, hpc, hP⟩
  obtain ⟨Q, hq, hQ⟩ := projection_mem hp b
  refine ⟨Q, (idempotent_choice he hl (hl hq) (hQ.idempotent hd)).resolve_left ?_, hQ⟩
  exact fun hqa ↦ (mul_nonzero he hl hqa hpc (hQ.nonzero hb) (hP.nonzero ha))
    (hQ.orthogonal hP hd hab)

end MPSTensor.WordGrowth.Corners
