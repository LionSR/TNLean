/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Orbit
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Counting independent images of a cyclic subspace

Intertwiners on a cyclic subspace give independent copies of the
entire subspace whenever their images of each eigenvector are
independent. The proof only needs an eigenvector in a nonzero kernel.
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

/-- A nonzero invariant subspace contains an eigenvector. -/
theorem eigen_mem {U : Submodule F V} (hu : U ≠ ⊥) (h : ∀ v ∈ U, X v ∈ U) :
    ∃ (μ : F) (v : V), v ∈ U ∧ v ≠ 0 ∧ X v = μ • v := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hu
  obtain ⟨μ, hμ⟩ := End.exists_eigenvalue (X.restrict h)
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  exact ⟨μ, w, w.property, fun he ↦ hw.2 (Subtype.ext he), congrArg Subtype.val hw.apply_eq_smul⟩

variable {v : V} {A : End F W} {r : ℕ}

private theorem sum_injective (g : Fin r → V →ₗ[F] W)
    (hg : ∀ i z, g i (X z) = A (g i z))
    (hi : ∀ (μ : F) z, z ∈ orbit X v → z ≠ 0 → X z = μ • z →
      LinearIndependent F (fun i ↦ g i z)) :
    Function.Injective (show (Fin r → orbit X v) →ₗ[F] W from
      ∑ i, ((g i).comp (orbit X v).subtype).comp
      (LinearMap.proj i : (Fin r → orbit X v) →ₗ[F] orbit X v)) := by
  let L := ∑ i, ((g i).comp (orbit X v).subtype).comp
    (LinearMap.proj i : (Fin r → orbit X v) →ₗ[F] orbit X v)
  let T : End F (Fin r → orbit X v) :=
    LinearMap.pi fun i ↦ (onOrbit X v).comp (LinearMap.proj i)
  have hl (u : Fin r → orbit X v) : L u = ∑ i, g i (u i) := by
    simp only [L, LinearMap.sum_apply, comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  have hs (u) (hu : u ∈ ker L) : T u ∈ ker L := by
    rw [mem_ker, hl, ← map_zero A, ← mem_ker.mp hu, hl, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hg i _
  apply ker_eq_bot.mp
  by_contra h
  obtain ⟨μ, u, hu, hne, he⟩ := eigen_mem h hs
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! hall
    exact hne (funext hall)
  let K := ker (onOrbit X v - μ • 1)
  have hk (i) : u i ∈ K := by
    rw [show K = ker (onOrbit X v - μ • 1) from rfl, mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]
    exact congrFun he i
  have hk' : K = Submodule.span F {u j} :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hk j))
      ((eigen_dimension X v μ).trans_eq (finrank_span_singleton hj).symm)).symm
  have hm (i) := Submodule.mem_span_singleton.mp (hk' ▸ hk i :
    u i ∈ Submodule.span F {u j})
  choose c hc using hm
  have hz : X (u j) = μ • (u j).val := congrArg Subtype.val (congrFun he j)
  have hi' := hi μ (u j) (u j).property (fun he' ↦ hj (Subtype.ext he')) hz
  have h0 : ∑ i, c i • g i (u j) = 0 := by
    rw [← mem_ker.mp hu, hl]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul]
    exact congrArg (g i) (congrArg Subtype.val (hc i))
  have hh := hc j
  rw [Fintype.linearIndependent_iff.mp hi' c h0 j, zero_smul] at hh
  exact hj hh.symm

/-- Each independent copy of an eigenvector consumes a full cyclic
dimension inside the common target space. -/
theorem copies_le [Module.Finite F W] (g : Fin r → V →ₗ[F] W)
    (hg : ∀ i z, g i (X z) = A (g i z))
    (hi : ∀ (μ : F) z, z ∈ orbit X v → z ≠ 0 → X z = μ • z →
      LinearIndependent F (fun i ↦ g i z))
    {U : Submodule F W} (hu : ∀ i, ∀ z ∈ orbit X v, g i z ∈ U) :
    r * finrank F (orbit X v) ≤ finrank F U := by
  let L := ∑ i, ((g i).comp (orbit X v).subtype).comp
    (LinearMap.proj i : (Fin r → orbit X v) →ₗ[F] orbit X v)
  have hs : range L ≤ U := by
    rintro _ ⟨u, rfl⟩
    unfold L
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ hu i _ (u i).property
  have h := Submodule.finrank_mono hs
  rw [finrank_range_of_inj (f := L) (sum_injective g hg hi), finrank_pi_fintype] at h
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h

end MPSTensor.WordGrowth.Regular
