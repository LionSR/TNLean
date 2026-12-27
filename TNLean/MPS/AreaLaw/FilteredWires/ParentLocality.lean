/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Comparison
import QICLean.ManyBody.Sites.Twirl

/-!
# Locality of orthogonalized filtered checks

A kernel is local if all operators on the exterior leave it invariant.
This criterion survives transport by an arbitrary local gate on the
enlarged support. A disjoint invertible gate can be deleted completely.
-/

@[expose] public section

noncomputable section

open Finset Matrix ContinuousLinearMap InnerProductSpace ManyBody
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires.Parent

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The full physical space. -/
abbrev Space (V : Type*) [Fintype V] (q : ℕ) :=
  EuclideanSpace ℂ (V → Fin q)

local notation "E" => Space V q

/-- Operators on the physical Hilbert space supported in a specified region. -/
def localOps (q : ℕ) (S : Finset V) : StarSubalgebra ℂ (Space V q →L[ℂ] Space V q) :=
  (supportedOperators (fun _ ↦ Fin q) S).comap
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q)).symm.toStarAlgHom

/-- An arbitrary subspace tensored with a free exterior. -/
def Local (S : Finset V) (U : Submodule ℂ (Space V q)) : Prop :=
  ∀ A ∈ localOps q Sᶜ, ∀ x ∈ U, A x ∈ U

variable {S D : Finset V} {U : Submodule ℂ (Space V q)}
  {T : Space V q →L[ℂ] Space V q}

theorem localOps_mono (h : S ⊆ D) : localOps q S ≤ localOps q D :=
  fun _ ha ↦ supportedOperators_mono (X := fun _ ↦ Fin q) h ha

theorem localOps_commute {A : E →L[ℂ] E} (ht : T ∈ localOps q S)
    (ha : A ∈ localOps q D) (hs : Disjoint S D) : Commute T A := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q)
  have hc : Commute (e.symm T) (e.symm A) :=
    commute_of_mem_supportedOperators_of_disjoint (X := fun _ ↦ Fin q) ht ha hs
  simpa only [StarAlgEquiv.apply_symm_apply] using hc.map e

theorem local_ker (ht : T ∈ localOps q S) : Local S (LinearMap.ker T.toLinearMap) := by
  intro A ha x hx
  change T x = 0 at hx
  change T (A x) = 0
  rw [← mul_apply_eq_comp, (localOps_commute ht ha disjoint_compl_right).eq,
    mul_apply_eq_comp, hx, map_zero]

theorem Local.mono (h : Local S U) (hs : S ⊆ D) : Local D U :=
  fun A ha ↦ h A (localOps_mono (compl_le_compl hs) ha)

theorem Local.orthogonal (h : Local S U) : Local S Uᗮ := by
  intro A ha x hx
  refine (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ ?_
  rw [← adjoint_inner_left]
  exact (Submodule.mem_orthogonal _ _).mp hx _ (h _ (star_mem ha) _ hy)

theorem Local.projection (h : Local S U) : U.starProjection ∈ localOps q S := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q)
  change e.symm U.starProjection ∈ supportedOperators (fun _ ↦ Fin q) S
  refine mem_supportedOperators_iff_forall_commute.mpr fun B hb ↦ ?_
  have ha : e B ∈ localOps q Sᶜ := by
    change e.symm (e B) ∈ supportedOperators (fun _ ↦ Fin q) Sᶜ
    rwa [StarAlgEquiv.symm_apply_apply]
  have hc : Commute U.starProjection (e B) := by
    change U.starProjection * e B = e B * U.starProjection
    ext x : 1
    simp only [mul_apply_eq_comp]
    have h₁ := h _ ha _ (U.starProjection_apply_mem x)
    have h₂ := h.orthogonal _ ha _ (Uᗮ.starProjection_apply_mem x)
    nth_rw 1 [← Submodule.starProjection_add_starProjection_orthogonal (K := U) x]
    rw [map_add, map_add, U.starProjection_eq_self_iff.mpr h₁,
      U.starProjection_apply_eq_zero_iff.mpr h₂, add_zero]
  simpa only [StarAlgEquiv.symm_apply_apply] using hc.map e.symm

theorem Local.transport (h : Local S U) (ht : T ∈ localOps q D) :
    Local (S ∪ D) (image T U) := by
  intro A ha y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  refine ⟨A x, h.mono subset_union_left _ ha _ hx, ?_⟩
  change T (A x) = A (T x)
  exact DFunLike.congr_fun (localOps_commute (localOps_mono subset_union_right ht) ha
    disjoint_compl_right).eq _

theorem Local.disjoint (h : Local S U) (ht : T ∈ localOps q D)
    (hi : Function.Injective T) (hd : Disjoint S D) : image T U = U := by
  have hc := localOps_commute h.projection ht hd
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact h T (localOps_mono (le_compl_iff_disjoint_right.mpr hd.symm) ht) _ hx
  · intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective (f := T.toLinearMap) hi y
    refine ⟨x, U.starProjection_eq_self_iff.mp (hi ?_), rfl⟩
    rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp]
    exact U.starProjection_eq_self_iff.mpr hy

end TNLean.MPS.AreaLaw.FilteredWires.Parent

end
