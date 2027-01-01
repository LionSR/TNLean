/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.OneInsertion

/-!
# A layer of independent unitary insertion gates

The physical support is the original insertion support. Only
the partner of the gap is needed in the second register.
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

/-- Gate support including the second half of the Bell register. -/
def footprint (f g : V ↪ W) (i : Piece V) :=
  i.support.map f ∪ i.B.map g

/-- A unitary at each of the listed pieces, with both supports
specified as actual subsets of the ambient sites. -/
def Gates (f g : V ↪ W) (l : List (Piece V))
    (G : Piece V → Matrix (W → Fin q) (W → Fin q) ℂ) : Prop :=
  ∀ i ∈ l, G i ∈ unitaryGroup (W → Fin q) ℂ ∧
    G i ∈ supportedOperators (Qudits W q) (footprint f g i)

omit [Fintype V] in
theorem Gates.unitary (hg : Gates f g l G) :
    (l.map G).prod ∈ unitaryGroup (W → Fin q) ℂ := by
  refine list_prod_mem ?_
  intro M hM
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
  exact (hg i hi).1

omit [Fintype W] in
omit [DecidableEq V] [DecidableEq W] in
theorem ranges (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    (A B : Finset V) : Disjoint (A.map f) (B.map g) :=
  hfg.mono (Finset.map_subset_map.mpr (Finset.subset_univ _))
    (Finset.map_subset_map.mpr (Finset.subset_univ _))

omit [Fintype W] in
theorem footprints_disjoint (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    {i j : Piece V} (h : Disjoint i.support j.support) :
    Disjoint (footprint f g i) (footprint f g j) := by
  rw [footprint, footprint, Finset.disjoint_union_left, Finset.disjoint_union_right,
    Finset.disjoint_union_right]
  exact ⟨⟨(Finset.disjoint_map _).mpr h, ranges hfg _ _⟩, (ranges hfg _ _).symm,
    (Finset.disjoint_map _).mpr (h.mono Finset.subset_union_right Finset.subset_union_right)⟩

theorem choose_gates (hfg : Disjoint (Finset.univ.map f) (Finset.univ.map g))
    (hp : ∀ i ∈ l, BellOn f g i.B x) (hk : ∀ i, IsInsertion i.separate (K i)) :
    ∃ G : Piece V → Matrix (W → Fin q) (W → Fin q) ℂ,
      Gates f g l G ∧ ∀ i ∈ l, toEuclideanLin (G i) x =
        factor q i.B • toEuclideanLin (placeAlong (X := Qudits W q) f
          (place i.support (K i))) x := by
  classical
  have he (i : Piece V) : ∃ U ∈ unitaryGroup (W → Fin q) ℂ,
      U ∈ supportedOperators (Qudits W q) (footprint f g i) ∧
      (i ∈ l → toEuclideanLin U x = factor q i.B •
        toEuclideanLin (placeAlong (X := Qudits W q) f (place i.support (K i))) x) := by
    by_cases hi : i ∈ l
    · obtain ⟨U, hu, hs, he⟩ := (hp i hi).unitary (ranges hfg _ _) (hk i)
      exact ⟨U, hu, hs, fun _ ↦ he⟩
    · exact ⟨1, one_mem _, one_mem _, fun h ↦ (hi h).elim⟩
  choose G hu hs he using he
  exact ⟨G, fun i _ ↦ ⟨hu i, hs i⟩, he⟩

end TNLean.PEPS.TorusPreparation
