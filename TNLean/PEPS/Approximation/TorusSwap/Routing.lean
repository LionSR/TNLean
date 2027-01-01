/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Physical
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Routing one local term through a swap

A term with support on just one side of the exchange goes to
the same term in one of the two copies. The value is independent
of the copy, even if the choice depends on the term.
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

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem slot_subset (f : V ↪ W) (B : Finset V) (j : Fin 2) :
    B.map (f.trans (slot j)) ⊆ across (Fin 2) (B.map f) := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
  exact mem_across.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩)

theorem slot_support {M : Density V q} (hM : M ∈ supportedOperators (Qudits V q) B)
    (f : V ↪ W) (j : Fin 2) :
    placeAlong (X := Qudits (Fin 2 × W) q) (f.trans (slot j)) M ∈
      supportedOperators (Qudits (Fin 2 × W) q) (across (Fin 2) (B.map f)) :=
  supportedOperators_mono (slot_subset f B j)
    (placeAlong_mem_supportedOperators_map _ hM)

theorem single_route {M : Density V q} (hM : M ∈ supportedOperators (Qudits V q) B)
    (hb : B ⊆ Y ∨ Disjoint B Y) (f : V ↪ W) (j : Fin 2) :
    ∃ k : Fin 2, let F := rotate q 2 (Y.map f)
      F * placeAlong (X := Qudits (Fin 2 × W) q) (f.trans (slot j)) M * Fᴴ =
        placeAlong (X := Qudits (Fin 2 × W) q) (f.trans (slot k)) M := by
  let π := partialPerm (Equiv.addRight (1 : Fin 2)) (Y.map f)
  obtain ⟨k, he⟩ : ∃ k : Fin 2, ∀ x ∈ B, π (j, f x) = (k, f x) := by
    obtain h | h := hb
    · exact ⟨j + 1, fun x hx ↦ partialPerm_on _ (z := (j, f x))
        (Finset.mem_map.mpr ⟨x, h hx, rfl⟩)⟩
    exact ⟨j, fun x hx ↦ partialPerm_off _ (z := (j, f x))
      (by simpa using Finset.disjoint_left.mp h hx)⟩
  refine ⟨k, ?_⟩
  dsimp only [rotate]
  rw [sitePermOp_mul_placeAlong_mul_conjTranspose]
  obtain ⟨N, rfl⟩ := exists_eq_place_of_mem_supportedOperators hM
  exact place_agree (B := B) he N

theorem slot_value (hz : ‖z‖ = 1) (hf : toEuclideanLin (test f u) z = z)
    (M : Density V q) (j : Fin 2) :
    let x := copies (Fin 2) z
    amplitude x x (placeAlong (X := Qudits (Fin 2 × W) q) (f.trans (slot j)) M) =
      amplitude u u M := by
  intro x
  rw [← placeAlong_placeAlong, amplitude_apply, slot_inner j hz]
  exact physical_value hz hf _

theorem FlatOn.routed (h : FlatOn X (Y.map f) (U.map f)) (hs : Xᴴ = X)
    (hz : ‖z‖ = 1) (hf : toEuclideanLin (test f u) z = z)
    {M : Density V q} (hM : M ∈ supportedOperators (Qudits V q) B)
    (hb : B ⊆ Y ∨ Disjoint B Y) (hu : B ⊆ U) (j : Fin 2) :
    let v := toEuclideanLin X (copies (Fin 2) z)
    amplitude v v (placeAlong (X := Qudits (Fin 2 × W) q) (f.trans (slot j)) M) =
      amplitude u u M := by
  intro v
  obtain ⟨k, he⟩ := single_route hM hb f j
  have h' := h.mono (Finset.map_subset_map.mpr hu) _ (slot_support hM f j)
  rw [hs] at h'
  unfold v
  rw [conjugate_value, hs, h', he]
  exact slot_value hz hf _ k

end TNLean.PEPS.TorusSwap
