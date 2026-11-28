/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import Mathlib.LinearAlgebra.DFinsupp
import QICLean.Analysis.Projection.OverlapMatrix

/-!
# Joint intersection from independent middle support spaces

Suppose each sector satisfies a one-step intersection property and that the
sector support spaces on the common middle interval are independent. The sum
of the sector spaces then satisfies the same intersection property. The proof
is geometric: after adjoining the exterior physical indices, each pair of
left and right sector spaces lies in one member of an independent family.
Uniqueness of the sector decomposition separates the two restrictions.

No normalization, cyclic decomposition, or virtual-boundary injectivity is
assumed in the family theorem. Individual intersection identities and middle
independence are explicit hypotheses. In particular, the result is an
intermediate criterion, not the unrestricted intersection theorem for a
finite family of periodic tensors.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 4, Proposition
forintersection and Lemma intersectionequivalence, equations (4.4).
-/

open scoped BigOperators

namespace Submodule

variable {𝕜 E ι : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]

variable {F τ : Type*} [AddCommGroup F] [Module 𝕜 F]

private theorem iInf_comap_iSup_of_linearEquiv [Finite ι]
    (U : ι → Submodule 𝕜 F) (e : E ≃ₗ[𝕜] (τ → F)) :
    (⨅ t, (⨆ i, U i).comap ((LinearMap.proj t).comp e.toLinearMap)) =
      ⨆ i, ⨅ t, (U i).comap ((LinearMap.proj t).comp e.toLinearMap) := by
  classical
  let := Fintype.ofFinite ι
  apply le_antisymm
  · intro x hx
    have hx' : ∀ t, e x t ∈ ⨆ i, U i := (Submodule.mem_iInf _).mp hx
    choose v hv hsum using fun t =>
      (mem_iSup_iff_exists_finsupp U (e x t)).mp (hx' t)
    let y : ι → E := fun i => e.symm (fun t => v t i)
    have hy : ∀ i, y i ∈ ⨅ t, (U i).comap ((LinearMap.proj t).comp e.toLinearMap) := by
      intro i
      simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.proj_apply, y, LinearEquiv.apply_symm_apply]
      exact fun t => hv t i
    have heq : ∑ i, y i = x := by
      apply e.injective
      ext t
      simpa [map_sum, y, Finsupp.sum_fintype] using hsum t
    rw [← heq]
    exact Submodule.sum_mem _ fun i _ => mem_iSup_of_mem i (hy i)
  · refine iSup_le fun i => iInf_mono fun t => ?_
    exact Submodule.comap_mono (le_iSup U i)

end Submodule
namespace MPSTensor

private noncomputable def firstRestrictionEquiv (n : ℕ) :
    NSiteSpace α (n + 1) ≃ₗ[ℂ] (α → NSiteSpace α n) where
  toFun ψ := fun a => restrictFirst ψ a
  invFun φ := fun σ => φ (σ 0) (Fin.tail σ)
  left_inv ψ := by
    ext σ
    simp only [restrictFirst_apply, Fin.cons_self_tail]
  right_inv φ := by
    ext a σ
    simp [restrictFirst_apply]
  map_add' ψ φ := rfl
  map_smul' c ψ := rfl

private noncomputable def lastRestrictionEquiv (n : ℕ) :
    NSiteSpace α (n + 1) ≃ₗ[ℂ] (α → NSiteSpace α n) where
  toFun ψ := fun b => restrictLast ψ b
  invFun φ := fun σ => φ (σ (Fin.last n)) (Fin.init σ)
  left_inv ψ := by
    ext σ
    simp only [restrictLast_apply, Fin.snoc_init_self]
  right_inv φ := by
    ext b σ
    simp [restrictLast_apply]
  map_add' ψ φ := rfl
  map_smul' c ψ := rfl

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} {ι : Type*}

omit [DecidableEq α] [Fintype α] in
/-- Adjoining the first and last physical indices preserves independence
of the middle support spaces. No tensor representation is needed.
Source: Nachtergaele, arXiv:cond-mat/9410110, equation (4.2) and
Lemma intersectionequivalence. -/
theorem iSupIndep_middleRestriction_comap [Finite α]
    (G : ι → Submodule ℂ (NSiteSpace α n)) (hG : iSupIndep G) :
    iSupIndep (fun i => ⨅ a : α, ⨅ b : α,
      (G i).comap ((restrictLastₗ b).comp (restrictFirstₗ a))) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have h := Submodule.iSupIndep_iInf_comap_of_separating G hG
    (fun ab : α × α => (restrictLastₗ ab.2).comp (restrictFirstₗ ab.1))
  have hSep : ∀ ψ : NSiteSpace α (n + 2),
      (∀ ab : α × α, ((restrictLastₗ ab.2).comp (restrictFirstₗ ab.1)) ψ = 0) →
      ψ = 0 := by
    intro ψ hψ
    apply eq_of_forall_restrictFirst_eq
    intro a
    ext σ
    have hσ := congrFun (hψ (a, σ (Fin.last n))) (Fin.init σ)
    simpa only [LinearMap.comp_apply, restrictFirstₗ, restrictLastₗ,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_init_self, Pi.zero_apply,
      restrictFirst_apply] using hσ
  simpa only [iInf_prod] using h hSep

omit [DecidableEq α] [Fintype α] in
/-- If the sector spaces restrict into independent middle spaces, the
intersection of their two enlarged sums is the sum of their individual
intersections. Source: Nachtergaele, arXiv:cond-mat/9410110, Section 4,
Proposition forintersection and Lemma intersectionequivalence. -/
theorem restriction_intersection_iSup_eq_of_middle_independent [Finite α] [Finite ι]
    (G : ι → Submodule ℂ (NSiteSpace α n))
    (H : ι → Submodule ℂ (NSiteSpace α (n + 1)))
    (hG : iSupIndep G)
    (hFirst : ∀ i ψ, ψ ∈ H i → ∀ a, restrictFirst ψ a ∈ G i)
    (hLast : ∀ i ψ, ψ ∈ H i → ∀ b, restrictLast ψ b ∈ G i) :
    ((⨅ b : α, (⨆ i, H i).comap (restrictLastₗ b)) ⊓
      ⨅ a : α, (⨆ i, H i).comap (restrictFirstₗ a)) =
      ⨆ i, (⨅ b : α, (H i).comap (restrictLastₗ b)) ⊓
        ⨅ a : α, (H i).comap (restrictFirstₗ a) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let U := fun i => ⨅ b : α, (H i).comap (restrictLastₗ b)
  let V := fun i => ⨅ a : α, (H i).comap (restrictFirstₗ a)
  let W := fun i => ⨅ a : α, ⨅ b : α,
    (G i).comap ((restrictLastₗ b).comp (restrictFirstₗ a))
  have hU : ∀ i, U i ≤ W i := by
    intro i ψ hψ
    simp only [W, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply]
    intro a b
    have h := hFirst i (restrictLast ψ b) ((Submodule.mem_iInf _).mp hψ b) a
    convert h using 1
    ext σ
    simp only [restrictFirst, restrictLast, restrictFirstₗ, restrictLastₗ,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_snoc_eq_snoc_cons]
  have hV : ∀ i, V i ≤ W i := by
    intro i ψ hψ
    simp only [W, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply]
    intro a b
    exact hLast i (restrictFirst ψ a) ((Submodule.mem_iInf _).mp hψ a) b
  have hULift : (⨅ b : α, (⨆ i, H i).comap (restrictLastₗ b)) = ⨆ i, U i := by
    exact Submodule.iInf_comap_iSup_of_linearEquiv H (lastRestrictionEquiv (n + 1))
  have hVLift : (⨅ a : α, (⨆ i, H i).comap (restrictFirstₗ a)) = ⨆ i, V i := by
    exact Submodule.iInf_comap_iSup_of_linearEquiv H (firstRestrictionEquiv (n + 1))
  rw [hULift, hVLift]
  exact Submodule.iSup_inf_iSup_eq_of_le_independent U V W
    (iSupIndep_middleRestriction_comap G hG) hU hV

omit [DecidableEq α] [Fintype α] in
/-- A finite tensor family inherits the one-step intersection property
from its individual members whenever their middle ground spaces are
independent. No cyclic-boundary or normalization hypotheses are added.
Source: Nachtergaele, arXiv:cond-mat/9410110, equation (4.4), Proposition
forintersection, and Lemma intersectionequivalence. -/
theorem iSup_groundSpace_eq_restriction_intersection_of_middle_independent [Finite α]
    [Finite ι] {dim : ι → ℕ} (A : ∀ i, MPTensor α (Fin (dim i)))
    (hIndep : iSupIndep (fun i => groundSpace (A i) n))
    (hInter : ∀ i,
      ((⨅ b : α, (groundSpace (A i) (n + 1)).comap (restrictLastₗ b)) ⊓
        ⨅ a : α, (groundSpace (A i) (n + 1)).comap (restrictFirstₗ a)) =
        groundSpace (A i) (n + 2)) :
    ((⨅ b : α, (⨆ i, groundSpace (A i) (n + 1)).comap (restrictLastₗ b)) ⊓
      ⨅ a : α, (⨆ i, groundSpace (A i) (n + 1)).comap (restrictFirstₗ a)) =
      ⨆ i, groundSpace (A i) (n + 2) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [restriction_intersection_iSup_eq_of_middle_independent
    (fun i => groundSpace (A i) n) (fun i => groundSpace (A i) (n + 1)) hIndep
    (fun i ψ hψ => groundSpace_inRightGround (A i) n hψ)
    (fun i ψ hψ => groundSpace_inLeftGround (A i) n hψ)]
  simp only [hInter]

omit [DecidableEq α] [Fintype α] in
/-- Independence of the open-boundary support spaces is unchanged by
passing to their Euclidean realization. This coordinate observation relates
the geometric spaces in Nachtergaele, arXiv:cond-mat/9410110, Section 4,
to their orthogonal projections. -/
theorem groundSpace_iSupIndep_iff_map_groundSpace_iSupIndep
    {dim : ι → ℕ} (A : ∀ i, MPTensor α (Fin (dim i))) (N : ℕ) :
    iSupIndep (fun i => groundSpace (A i) N) ↔
      iSupIndep (fun i => ((groundSpace (A i) N).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap)) := by
  exact (iSupIndep_map_orderIso_iff
    (Submodule.orderIsoMapComap (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm)).symm

end MPSTensor
