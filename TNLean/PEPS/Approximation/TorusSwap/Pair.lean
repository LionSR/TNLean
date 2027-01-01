/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.SpinTests

/-!
# Constructing the two tests for a dressed swap

There is one test family on each of the two physical slots.
Every joint contraction in the retained region is a valid insertion.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSwap

open Approximation.Periodic (Ket Density)
open TorusPreparation TorusExtension TorusCover TorusSeams
open Function ManyBody.GlobalMarkov

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {u : Ket V q} {z : Ket W q} {f : V ↪ W} {A B C S T : Finset V}

variable {X : Density (Fin 2 × W) q} {Y U : Finset V}

open TorusSweep
open scoped MatrixOrder ComplexOrder

variable {ι : Type} {H : ι → Density V q} {L R : Finset ι}
  {η ρ α : ℝ} {d t : ℕ} {D : Finset V}

/-- One physical slot, with the other copy and all its registers idle. -/
noncomputable def slotTests (f : V ↪ W) (H : ι → Density V q) (j : Fin 2) :=
  actions (read (f.trans (slot j)) H)

noncomputable def slotProjection (f : V ↪ W) (u : Ket V q) (j : Fin 2) :=
  toEuclideanCLM (𝕜 := ℂ) (test (f.trans (slot j)) u)

omit [Fintype W] [DecidableEq W] [DecidableEq V] in
theorem separate_slots (f : V ↪ W) :
    Disjoint (Finset.univ.map (f.trans (slot (0 : Fin 2))))
      (Finset.univ.map (f.trans (slot (1 : Fin 2)))) := by
  refine Finset.disjoint_left.mpr fun y hy hy' ↦ ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨x', -, he⟩ := Finset.mem_map.mp hy'
  exact one_ne_zero (Prod.mk.inj he).1

variable [Fintype ι]

theorem SpinTests.pair (h : SpinTests H L R Y D U d t η u)
    (hx : Exchange f Y D u z X α) :
    let x := copies (Fin 2) z
    TestPair (slotTests f H 0) (slotTests f H 1) (slotProjection f u 0)
      (slotProjection f u 1) L R d t η x (toEuclideanLin X x) := by
  intro x
  refine ⟨h.sector hx 0, h.sector hx 1, (copies_norm _ hx.norm).le, slot_fix 0 hx.fixed,
    slot_fix 1 hx.fixed, ?_⟩
  intro i _
  have hc : Commute (test (f.trans (slot (0 : Fin 2))) u)
      (read (f.trans (slot (1 : Fin 2))) H i) :=
    commute_placeAlong_of_disjoint _ (separate_slots f) _ _
  exact hc.map (toEuclideanCLM (𝕜 := ℂ))

theorem SpinTests.insertion (h : SpinTests H L R Y D U d t η u)
    (hx : Exchange f Y D u z X α) {O : Density (Fin 2 × W) q}
    (hO : O ∈ supportedOperators (Qudits (Fin 2 × W) q) (across (Fin 2) (U.map f)))
    (ho : ‖O‖ ≤ 1) :
    Insertion (slotTests f H 0) (slotTests f H 1) (slotProjection f u 0)
      (slotProjection f u 1) L (copies (Fin 2) z) (toEuclideanCLM (𝕜 := ℂ) O) := by
  have hc (j : Fin 2) (i) (hi : i ∈ L) :
      Commute (toEuclideanCLM (𝕜 := ℂ) O) (slotTests f H j i) := by
    have hd : Disjoint (U.map f) (Uᶜ.map f) :=
      (Finset.disjoint_map f).mpr disjoint_compl_right
    exact (commute_of_mem_supportedOperators_of_disjoint hO
      (slot_support (h.left i hi) f j) (across_disjoint _ hd)).map (toEuclideanCLM (𝕜 := ℂ))
  exact ⟨(l2_opNorm_toEuclideanCLM O).le.trans ho, hc 0, hc 1,
    joint_compress hx.norm hx.fixed hO⟩

end TNLean.PEPS.TorusSwap
