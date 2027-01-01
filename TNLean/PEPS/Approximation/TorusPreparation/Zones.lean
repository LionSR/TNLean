/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Factor

/-!
# Allocating the auxiliary sites to two seams

The first seam receives the otherwise unused spectators. This makes
the complement of their union entirely physical, while both seams
have precisely the requested physical traces.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {A B S T C : Finset V} {x : EuclideanSpace ℂ (W → Fin q)} {f g : V ↪ W}

variable {l : List (Piece V)} {K : Insertions (Qudits V q)}
  {G : Piece V → Matrix (W → Fin q) (W → Fin q) ℂ}

/-- The second seam includes both its physical sites and the
corresponding partners. -/
def back (f g : V ↪ W) (T : Finset V) := T.map f ∪ T.map g

/-- All remaining auxiliary sites are assigned to the first seam. -/
def front (f g : V ↪ W) (S T : Finset V) := (Sᶜ.map f ∪ T.map g)ᶜ

omit [DecidableEq V] [Fintype W] in
theorem back_physical (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g)) (v : V) :
    f v ∈ back f g T ↔ v ∈ T := by
  have h := Finset.disjoint_left.mp (ranges hfg Finset.univ T)
    (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)
  simp [back, h]

theorem front_physical (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g)) (v : V) :
    f v ∈ front f g S T ↔ v ∈ S := by
  have h := Finset.disjoint_left.mp (ranges hfg Finset.univ T)
    (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)
  simp [front, h]

theorem front_back (hd : Disjoint S T) : Disjoint (front f g S T) (back f g T) := by
  refine Finset.disjoint_left.mpr fun w hw hw' ↦ (Finset.mem_compl.mp hw) ?_
  rcases Finset.mem_union.mp hw' with ht | ht
  · exact Finset.mem_union_left _ (Finset.map_subset_map.mpr
      (show T ⊆ Sᶜ from fun _ hv ↦ Finset.mem_compl.mpr (Finset.disjoint_right.mp hd hv)) ht)
  · exact Finset.mem_union_right _ ht

theorem front_contains (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    (hd : Disjoint S T) : back f g S ⊆ front f g S T := by
  intro w hw
  rcases Finset.mem_union.mp hw with hs | hs
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hs
    exact (front_physical hfg v).mpr hv
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hs
    have h := Finset.disjoint_right.mp (ranges hfg Sᶜ S) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    simp [front, h, Finset.disjoint_left.mp hd hv]

omit [Fintype V] [Fintype W] in
theorem footprint_subset {i : Piece V} (hs : i.support ⊆ S) : footprint f g i ⊆ back f g S :=
  Finset.union_subset_union (Finset.map_subset_map.mpr hs)
    (Finset.map_subset_map.mpr (Finset.subset_union_right.trans hs))

/-- Away from the two zones, cycling the first input register is
exactly cycling the physical band. -/
theorem flat_off_zones {Y : Finset V} (h : ∀ v ∉ S ∪ T, v ∈ A ↔ v ∈ Y) :
    ∀ w ∉ front (physical A C) (partner V) S T ∪ back (physical A C) (partner V) T,
      w ∈ firstRegister V ↔ w ∈ Y.map (physical A C) := by
  intro w hw
  have he := register_disjoint A C
  obtain ⟨hf, hb⟩ := not_or.mp (mt Finset.mem_union.mpr hw)
  have hx := not_not.mp (mt Finset.mem_compl.mpr hf)
  rcases Finset.mem_union.mp hx with hp | hg
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hp
    have hv' := mt (back_physical he v).mpr hb
    simpa [physical_mem] using h v (by simp [Finset.mem_compl.mp hv, hv'])
  · exact (hb (Finset.mem_union_right _ hg)).elim

end TNLean.PEPS.TorusPreparation
