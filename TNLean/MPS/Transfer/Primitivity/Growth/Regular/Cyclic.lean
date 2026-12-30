/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Nullity
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Cyclic vectors and invariant flags

A vector avoiding the images of all singular translates generates
the whole space when all eigenspaces have dimension at most one.
An eigenvector in the quotient would otherwise contradict surjectivity
of the corresponding translate there.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Regular

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable [IsAlgClosed F]

/-- A proper invariant subspace extends by an eigenvector modulo it. -/
theorem next_vector (X : End F V) {U : Submodule F V} (hu : U ≠ ⊤)
    (hs : ∀ z ∈ U, X z ∈ U) :
    ∃ (μ : F) (z : V), z ∉ U ∧ X z - μ • z ∈ U := by
  have : Nontrivial (V ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hu
  let A := U.mapQ U X (show U ≤ U.comap X from hs)
  obtain ⟨μ, hμ⟩ := End.exists_eigenvalue A
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  obtain ⟨z, rfl⟩ := U.mkQ_surjective w
  refine ⟨μ, z, fun h ↦ hw.2 ((Submodule.Quotient.mk_eq_zero U).mpr h), ?_⟩
  apply (Submodule.Quotient.eq U).mp
  exact hw.apply_eq_smul

/-- Invariant subspaces of every dimension over a splitting field. -/
theorem invariant_dimension (X : End F V) (hn : n ≤ finrank F V) :
    ∃ U : Submodule F V, finrank F U = n ∧ ∀ z ∈ U, X z ∈ U := by
  induction n with
  | zero => exact ⟨⊥, finrank_bot _ _, by simp⟩
  | succ n ih =>
    obtain ⟨U, hr, hu⟩ := ih (by omega)
    obtain ⟨μ, z, hz, he⟩ := next_vector X (U := U)
      (by intro h; rw [h, finrank_top] at hr; omega) hu
    refine ⟨U ⊔ Submodule.span F {z}, by rw [Submodule.finrank_sup_span_singleton hz, hr], ?_⟩
    have hx : X z ∈ U ⊔ Submodule.span F {z} := by
      simpa using Submodule.add_mem_sup he (Submodule.mem_span_singleton.mpr
        (show ∃ a : F, a • z = μ • z from ⟨μ, rfl⟩))
    intro w hw
    obtain ⟨v, hv, _, h, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [map_add, map_smul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hu v hv)) (Submodule.smul_mem _ _ hx)

/-- A cyclic vector, phrased without a choice of coordinates. -/
def Generates (X : End F V) (v : V) : Prop :=
  ∀ U : Submodule F V, v ∈ U → (∀ z ∈ U, X z ∈ U) → U = ⊤

/-- A maximal commutator image over an algebraically closed field
gives a cyclic vector. -/
theorem IsRegular.cyclic (hx : IsRegular X) : ∃ v, Generates X v := by
  let p (μ : F) := range (X - μ • 1)
  have hp (μ : F) : μ ∈ spectrum F X ↔ p μ ≠ ⊤ := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, IsUnit.sub_iff,
      isUnit_iff_range_eq_top]
  have : Finite (spectrum F X) := (End.finite_spectrum X).to_subtype
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun μ : spectrum F X ↦ p μ.val) fun μ ↦ (hp μ.val).mp μ.property
  have hall (μ : F) : p μ ⊔ Submodule.span F {v} = ⊤ := by
    by_cases h : p μ = ⊤
    · rw [h, top_sup_eq]
    have hnm : v ∉ p μ := hv ⟨μ, (hp μ).mpr h⟩
    have hr := (X - μ • 1).finrank_range_add_finrank_ker
    have hdim := hx.geometric μ
    have hlt := Submodule.finrank_lt h
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hnm]
    unfold p at *
    omega
  refine ⟨v, fun U hu hs ↦ ?_⟩
  by_contra hn
  obtain ⟨μ, z, hz, he⟩ := next_vector X hn hs
  let A := U.mapQ U X (show U ≤ U.comap X from hs)
  have hg : Function.Surjective (A - μ • (1 : End F (V ⧸ U))) := by
    intro y
    obtain ⟨w, rfl⟩ := U.mkQ_surjective y
    obtain ⟨_, ⟨u, rfl⟩, w', ht, rfl⟩ := Submodule.mem_sup.mp
      (show w ∈ p μ ⊔ Submodule.span F {v} by rw [hall]; exact Submodule.mem_top)
    have hq : U.mkQ w' = 0 := (Submodule.Quotient.mk_eq_zero U).mpr
      ((Submodule.span_singleton_le_iff_mem v U).mpr hu ht)
    refine ⟨U.mkQ u, ?_⟩
    rw [map_add, hq, add_zero]
    change U.mkQ (X u) - μ • U.mkQ u = U.mkQ (X u - μ • u)
    rw [map_sub, map_smul]
  have hi := injective_iff_surjective.mpr hg
  apply hz
  apply (Submodule.Quotient.mk_eq_zero U).mp
  apply hi
  rw [map_zero]
  exact sub_eq_zero.mpr ((Submodule.Quotient.eq U).mpr he)

end MPSTensor.WordGrowth.Regular
