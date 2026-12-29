/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Words
public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.Sharp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.CharZero.Infinite

/-!
# Spectral restrictions on a letter pencil

At a failure of the companion bound, division by any unit in the
letter space gives a space of diagonalizable operators. Every
eigenspace has dimension at least two, even for relative letters
which are themselves singular.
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

open Regular

variable {D : ℕ} {B : (End F V)ˣ} {μ : F}

/-- A putative counterexample at the companion length. -/
structure Failure (S : Submodule F (End F V)) (D N : ℕ) : Prop where
  dim : D = finrank F V
  pos : 2 ≤ D
  active : 0 < N
  full : S ^ N = ⊤
  proper : S ^ (D * (D - 1) + 1) ≠ ⊤

/-- The ordinary eigenspaces span the whole vector space. -/
def Diagonal (X : End F V) : Prop := (⨆ μ : F, X.eigenspace μ) = ⊤

omit [Module.Finite F V] in
/-- To compare linear maps it suffices to compare them on eigenvectors. -/
theorem Diagonal.ext {A C : V →ₗ[F] W} (h : Diagonal X)
    (he : ∀ μ : F, ∀ v : V, X v = μ • v → v ≠ 0 → A v = C v) : A = C := by
  apply sub_eq_zero.mp
  apply ker_eq_top.mp
  refine top_unique (h.ge.trans (iSup_le fun μ v hv ↦ mem_ker.mpr ?_))
  by_cases hn : v = 0
  · simp [hn]
  exact sub_eq_zero.mpr (he μ v (End.mem_eigenspace_iff.mp hv) hn)

omit [Module.Finite F V] in
/-- A nilpotent diagonalizable operator vanishes. -/
theorem Diagonal.zero_of_nilpotent (h : Diagonal X) (hn : IsNilpotent X) : X = 0 := by
  obtain ⟨k, hk⟩ := hn
  apply h.ext
  intro μ v hv hv'
  have he (n : ℕ) : (X ^ n) v = μ ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, ← pow_succ']
  have hh := he k
  rw [hk, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hh
  rw [hv, eq_zero_of_pow_eq_zero (hh.resolve_right hv'), zero_smul, LinearMap.zero_apply]

/-- The absence of a vector of generalized order two at each scalar
suffices for diagonalizability over an algebraically closed field. -/
theorem diagonal_of_no_defect [IsAlgClosed F]
    (h : ∀ μ : F, ∀ x ∈ ker (X - μ • 1), x ∈ range (X - μ • 1) → x = 0) : Diagonal X := by
  apply top_unique
  rw [← End.iSup_maxGenEigenspace_eq_top X]
  refine iSup_le fun μ ↦ le_trans ?_ (le_iSup (fun a ↦ X.eigenspace a) μ)
  intro v hv
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp hv
  rw [End.mem_eigenspace_iff, ← sub_eq_zero]
  change (X - μ • 1) v = 0
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hk
    rw [hk, map_zero]
  | succ k ih =>
    cases k with
    | zero => simpa using hk
    | succ k =>
      apply ih
      rw [pow_succ', mul_apply_eq_comp] at hk
      exact h μ _ (mem_ker.mpr hk) (by
        rw [pow_succ', mul_apply_eq_comp]
        exact mem_range_self _ _)

namespace Failure

variable (h : Failure S D N)
include h

omit [Module.Finite F V] in
/-- Dimension at least two. -/
theorem two : 2 ≤ finrank F V := h.dim ▸ h.pos

/-- There is an invertible letter. -/
theorem exists_unit [Infinite F] : ∃ B : (End F V)ˣ, B.val ∈ S := by
  by_contra! hc
  exact h.proper (full_of_no_units h.two h.active h.full (fun Y hy hu ↦ hc hu.unit hy)
    (by rw [h.dim]))

/-- Every letter is traceless. -/
theorem traceless [IsAlgClosed F] (hx : X ∈ S) : trace F V X = 0 :=
  trace_zero_of_failure h.two h.active h.full (by rw [h.dim]) h.proper hx

/-- All relative letters have a complete set of eigenvectors. -/
theorem diagonal [IsAlgClosed F] (hb : B.val ∈ S) (hx : X ∈ layer S B 1) :
    Diagonal X := by
  apply diagonal_of_no_defect
  rintro μ x hx' ⟨w, rfl⟩
  have hm : B.val * (X - μ • 1) ∈ S := by
    rw [mul_sub, mul_smul_comm, mul_one]
    exact S.sub_mem (mem_one.mp hx) (S.smul_mem _ hb)
  apply zero_of_relative_defect h.two h.active h.full (by rw [h.dim]) h.proper hm hb B.isUnit
  · rw [mul_apply_eq_comp, mem_ker.mp hx', map_zero]
  exact ⟨w, rfl⟩

/-- The relative spectrum has no simple roots. -/
theorem multiplicity [IsAlgClosed F] [CharZero F] (hb : B.val ∈ S) (hx : X ∈ layer S B 1)
    (hm : X.HasEigenvalue μ) : 2 ≤ finrank F (X.eigenspace μ) := by
  have hn := Nat.pos_of_ne_zero fun he ↦ (End.hasEigenvalue_iff.mp hm)
    (Submodule.finrank_eq_zero.mp he)
  by_contra! hc
  apply h.proper
  have hl : B.val * (X - μ • 1) ∈ S := by
    rw [mul_sub, mul_smul_comm, mul_one]
    exact S.sub_mem (mem_one.mp hx) (S.smul_mem _ hb)
  apply full_of_corank_one h.two h.active h.full (by rw [h.dim]) hl
  have hk : ker (B.val * (X - μ • 1)) = X.eigenspace μ := by
    change ker (B.val.comp (X - μ • 1)) = X.genEigenspace μ 1
    rw [ker_comp, (isUnit_iff_ker_eq_bot _).mp B.isUnit, Submodule.comap_bot,
      End.genEigenspace_one]
  rw [hk]
  exact Nat.le_antisymm (Nat.le_of_lt_succ hc) hn

end Failure

end MPSTensor.WordGrowth.Pencil
