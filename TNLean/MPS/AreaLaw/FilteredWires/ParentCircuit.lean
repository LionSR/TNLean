/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.ParentLocality
public import TNLean.MPS.AreaLaw.FilteredWires.Gate

/-!
# Restricting the physical filter to a light cone

Process the physical gates in the order of application. Keep a gate just
when its support intersects the current region. Every kernel local to the
initial region is transported exactly by the same retained product.
-/

@[expose] public section

noncomputable section

open Finset Matrix ContinuousLinearMap InnerProductSpace ManyBody
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires.Parent

variable {W : Type*} [Fintype W] [DecidableEq W] {L q : ℕ}

local notation "E" => Space (W × Fin L) q

/-- Apply the placed physical gate, in the uncut basis. -/
def action (h : Gate W L q) : E →L[ℂ] E :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := W × Fin L → Fin q) (place h.S h.matrix)

theorem action_mem (h : Gate W L q) : action h ∈ localOps q h.S := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := W × Fin L → Fin q)
  change e.symm (e _) ∈ supportedOperators (fun _ ↦ Fin q) h.S
  rw [StarAlgEquiv.symm_apply_apply]
  exact place_mem_supportedOperators _

theorem action_deviation (h : Gate W L q) : ‖action h - 1‖ ≤ ‖h.matrix - 1‖ := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := W × Fin L → Fin q)
  have he : action h - 1 = e (place h.S (h.matrix - 1)) := by
    rw [place_sub, place_one, map_sub, map_one]
    rfl
  rw [he, l2_opNorm_toEuclideanCLM]
  exact norm_place_le _

/-- Circuit product in the uncut basis. -/
def applyAll (l : List (Gate W L q)) := (l.map action).prod

theorem image_cons (h : Gate W L q) (l : List (Gate W L q)) (U : Submodule ℂ E) :
    image (applyAll (h :: l)) U = image (action h) (image (applyAll l) U) := by
  ext x
  simp only [image, Submodule.mem_map, applyAll, List.map_cons, List.prod_cons,
    coe_coe, mul_apply_eq_comp]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- The enlarged support and the ordered retained list. -/
def cone (S : Finset (W × Fin L)) :
    List (Gate W L q) → Finset (W × Fin L) × List (Gate W L q)
  | [] => (S, [])
  | h :: l =>
    let p := cone S l
    if Disjoint p.1 h.S then p else (p.1 ∪ h.S, h :: p.2)

variable {S : Finset (W × Fin L)} {l : List (Gate W L q)}
  {U : Submodule ℂ (Space (W × Fin L) q)}

omit [Fintype W] in
theorem cone_subset : (cone S l).2 ⊆ l := by
  induction l with
  | nil => exact List.Subset.refl _
  | cons h l ih =>
    rw [cone]
    dsimp only
    split
    · exact ih.trans (List.subset_cons_of_subset _ (List.Subset.refl _))
    exact List.cons_subset_cons _ ih

/-- The exterior gates disappear even for nonunitary filters. This also
proves locality of the orthogonal excitation projector. -/
theorem Local.cone_image (hu : Local S U)
    (hi : ∀ h ∈ l, Function.Injective (action h)) :
    Local (cone S l).1 (image (applyAll l) U) ∧
      image (applyAll l) U = image (applyAll (cone S l).2) U := by
  induction l with
  | nil =>
    rw [cone]
    refine ⟨?_, rfl⟩
    change Local S (U.map LinearMap.id)
    rwa [Submodule.map_id]
  | cons h l ih =>
    obtain ⟨hl, he⟩ := ih (fun i hi' ↦ hi i (List.mem_cons_of_mem _ hi'))
    rw [cone, image_cons]
    dsimp only
    split
    · rename_i hd
      rw [hl.disjoint (action_mem _) (hi h (List.mem_cons_self ..)) hd]
      exact ⟨hl, he⟩
    · dsimp only
      exact ⟨hl.transport (action_mem _), by rw [he, image_cons]⟩

theorem projected_check_local (hu : Local S U)
    (hi : ∀ h ∈ l, Function.Injective (action h)) :
    (image (applyAll l) U)ᗮ.starProjection ∈ localOps q (cone S l).1 :=
  (hu.cone_image hi).1.orthogonal.projection

end TNLean.MPS.AreaLaw.FilteredWires.Parent

end
