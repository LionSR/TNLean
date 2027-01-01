/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Charts
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Locating the retained pieces in each description

We compare regional states using only where each site in that
region came from. The permutation elsewhere is immaterial.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

theorem move_mul (π τ : Equiv.Perm V) (x : EuclideanSpace ℂ (V → Fin q)) :
    move π (move τ x) = move (π * τ) x := by
  unfold move
  rw [← toEuclideanLin_mul_apply, sitePermOp_mul]

theorem region_fixed {π : Equiv.Perm V} (h : ∀ i ∈ A, π i = i)
    (x : EuclideanSpace ℂ (V → Fin q)) :
    regionState (move π x) A = regionState x A := by
  have hp : ∀ i ∉ Aᶜ, π i = i := fun i hi ↦ h i (by simpa using hi)
  exact regionState_toEuclideanLin_of_mem_supportedOperators disjoint_compl_left
    (sitePermOp_mem_supportedOperators hp)
    (mem_unitaryGroup_iff'.mp (sitePermOp_mem_unitary _)) _

theorem region_move_eq {π τ : Equiv.Perm V} (h : ∀ i ∈ A, π (τ.symm i) = i)
    (x : EuclideanSpace ℂ (V → Fin q)) :
    regionState (move π x) A = regionState (move τ x) A := by
  have he := region_fixed (π := π * τ⁻¹) h (move τ x)
  rwa [move_mul, inv_mul_cancel_right] at he

theorem information_move {π : Equiv.Perm V} {A' B' : Finset V}
    (ha : ∀ i, i ∈ A ↔ π i ∈ A') (hb : ∀ i, i ∈ B ↔ π i ∈ B')
    (x : EuclideanSpace ℂ (V → Fin q)) :
    regionMutualInformation (move π x) A' B' = regionMutualInformation x A B := by
  have he : move π x = relabelVector (X := Qudits V q) (X' := Qudits V q) π
      (fun _ ↦ Equiv.refl _) x := sitePermOp_mulVec_eq_relabelVector (α := Fin q) π x
  rw [he]
  exact regionMutualInformation_relabel (X := Qudits V q) (X' := Qudits V q) A B A' B' π ha hb
    (fun _ ↦ Equiv.refl (Fin q)) x

end TNLean.PEPS.TorusSeams
