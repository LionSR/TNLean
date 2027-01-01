/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Detection
public import TNLean.PEPS.Approximation.TorusSweep.Layers
import QICLean.Algebra.Combinatorics.ConnectedSetCount

/-!
# A schedule from the commutation degree

Colour the graph of noncommuting pairs. Its colour classes
are commuting layers and list each label exactly once.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

/-- A schedule with one occurrence of each test. -/
structure Complete (L : List (List ι)) : Prop where
  nodup : L.flatten.Nodup
  covers : ∀ i, i ∈ L.flatten

omit [CompleteSpace E] in
private theorem colors [Finite ι] (hd : Degree a d) :
    ∃ c : ι → Fin (d + 1), ∀ i j, c i = c j → Commute (a i) (a j) := by
  classical
  let _ := Fintype.ofFinite ι
  let G : SimpleGraph ι :=
    { Adj := fun i j ↦ ¬Commute (a i) (a j)
      symm := ⟨fun _ _ h h' ↦ h h'.symm⟩
      loopless := ⟨fun _ h ↦ h (Commute.refl _)⟩ }
  have hb (i : ι) : G.degree i ≤ d := by
    obtain ⟨s, hs, he⟩ := hd i
    rw [← G.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card ?_).trans hs
    intro j hj
    have h : ¬Commute (a i) (a j) := (G.mem_neighborFinset i j).mp hj
    by_contra hn
    exact h (he j (fun e ↦ h (e ▸ Commute.refl _)) hn)
  obtain ⟨c, hc⟩ := G.exists_coloring_list_of_forall_degree_le hb Finset.univ.toList
  exact ⟨c, fun i j he ↦ of_not_not fun h ↦ hc i (by simp) j (by simp) h he⟩

omit [CompleteSpace E] in
theorem Degree.layers [Finite ι] (hd : Degree a d) :
    ∃ L : List (List ι), Complete L ∧ Layered a L ∧ L.length = d + 1 := by
  let _ := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := colors hd
  let part (j : Fin (d + 1)) := (Finset.univ.filter fun i ↦ c i = j).toList
  have he (i : ι) (j) : i ∈ part j ↔ c i = j := by simp [part]
  refine ⟨List.ofFn part, ⟨?_, ?_⟩, ?_, List.length_ofFn⟩
  · rw [List.nodup_flatten]
    refine ⟨?_, List.pairwise_ofFn.mpr fun i j hij ↦ List.disjoint_left.mpr ?_⟩
    · intro l hl
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hl
      exact Finset.nodup_toList _
    · exact fun x hi hj ↦ hij.ne (((he x _).mp hi).symm.trans ((he x _).mp hj))
  · intro i
    exact List.mem_flatten.mpr ⟨part (c i), List.mem_ofFn.mpr ⟨_, rfl⟩, (he i _).mpr rfl⟩
  · intro l hl i hi j hj
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hl
    exact hc i j (((he i _).mp hi).trans ((he j _).mp hj).symm)

end TNLean.PEPS.TorusSweep
