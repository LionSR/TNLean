/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Copies

/-!
# Restricting a dressed exchange

The replica cycle is an involution for two copies. On sites
disjoint from both corrections, conjugation agrees exactly with
the physical exchange, including for joint observables.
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

variable {X P Q O : Density (Fin 2 × V) q} {Y U : Finset V}

omit [Fintype V] in
private theorem twice (Y : Finset V) :
    let π := partialPerm (Equiv.addRight (1 : Fin 2)) Y
    π * π = 1 := by
  intro π
  apply Equiv.ext
  rintro ⟨j, x⟩
  by_cases hx : x ∈ Y
  · rw [Equiv.Perm.mul_apply, partialPerm_on _ (z := (j, x)) hx,
      partialPerm_on _ (z := (_, x)) hx]
    change (j + 1 + 1, x) = (j, x)
    have hh : ∀ i : Fin 2, i + 1 + 1 = i := by decide
    rw [hh]
  · simp [π, Equiv.Perm.mul_apply, partialPerm, hx]

theorem rotate_two (q : ℕ) (Y : Finset V) : (rotate q 2 Y)ᴴ = rotate q 2 Y := by
  rw [rotate, conjTranspose_sitePermOp, inv_eq_of_mul_eq_one_right (twice Y)]

theorem dressed_two {l : List (Piece V)}
    (G : Piece V → Density (Registers V) q) :
    (dressed 2 l G)ᴴ = dressed 2 l G := by
  rw [dressed, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, rotate_two,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem rotate_support (Y : Finset V)
    (hO : O ∈ supportedOperators (Qudits (Fin 2 × V) q) (across (Fin 2) U)) :
    rotate q 2 Y * O * (rotate q 2 Y)ᴴ ∈
      supportedOperators (Qudits (Fin 2 × V) q) (across (Fin 2) U) := by
  refine supportedOperators_mono ?_ (sitePermOp_mul_mul_conjTranspose_mem_supportedOperators
    (partialPerm (Equiv.addRight (1 : Fin 2)) Y) hO)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  exact (partialPerm_across _ _ _ _).mp hx

/-- Exact action of a swap away from the two seams. -/
def FlatOn (X : Density (Fin 2 × V) q) (Y U : Finset V) : Prop :=
  ∀ O ∈ supportedOperators (Qudits (Fin 2 × V) q) (across (Fin 2) U),
    X * O * Xᴴ = rotate q 2 Y * O * (rotate q 2 Y)ᴴ

theorem FlatOn.mono (h : FlatOn X Y U) (hs : S ⊆ U) : FlatOn X Y S :=
  fun O hO ↦ h O (supportedOperators_mono (across_subset _ hs) hO)

private theorem cancel_gate (hp : LocalGate (across (Fin 2) S) P)
    (hd : Disjoint S U)
    (hO : O ∈ supportedOperators (Qudits (Fin 2 × V) q) (across (Fin 2) U))
    (X : Density (Fin 2 × V) q) : X * P * O * (X * P)ᴴ = X * O * Xᴴ := by
  have hc := commute_of_mem_supportedOperators_of_disjoint hp.supported hO
    (across_disjoint _ hd)
  have he : P * Pᴴ = 1 := mem_unitaryGroup_iff.mp hp.unitary
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc X P, hc.eq,
    ← Matrix.mul_assoc X O, Matrix.mul_assoc, ← Matrix.mul_assoc P, he, Matrix.one_mul]

theorem flat_of_seams (hp : LocalGate (across (Fin 2) S) P)
    (hq : LocalGate (across (Fin 2) T) Q) (hs : Disjoint S U) (ht : Disjoint T U)
    (he : X = rotate q 2 Y * P * Q) : FlatOn X Y U := by
  intro O hO
  rw [he, cancel_gate hq ht hO, cancel_gate hp hs hO]

end TNLean.PEPS.TorusSwap
