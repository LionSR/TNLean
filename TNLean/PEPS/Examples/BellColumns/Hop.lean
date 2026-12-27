/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Relabel
import Mathlib.Tactic.NoncommRing

/-!
# Biased hopping along one vertical edge

For each occupied colour `c` the local term is the outer product of
`2 |o,c⟩ - |c,o⟩` with itself, where `o` denotes a hole. The lower
site is listed first. A second square gives a lower bound by twice the
source projection minus the target projection.
-/

@[expose] public section

open Matrix ManyBody
open scoped MatrixOrder ComplexOrder

namespace BellColumns

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Configurations with an empty lower site and an occupied upper site. -/
noncomputable def hopSource (o : S) (u v : V) : Matrix (V → S) (V → S) ℂ :=
  diagonal fun x ↦ if x u = o ∧ x v ≠ o then 1 else 0

/-- Biased swap of a particle at `v` with a hole at `u`. -/
noncomputable def hop (o : S) (u v : V) : Matrix (V → S) (V → S) ℂ :=
  let U := sitePermOp (α := S) (Equiv.swap u v)
  (2 - U) * hopSource o u v * (2 - U)

omit [DecidableEq V] [Fintype S] in
private theorem hopSource_posSemidef (o : S) (u v : V) : (hopSource o u v).PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro x
  split <;> simp

private theorem swap_mul_hopSource (o : S) (u v : V) :
    sitePermOp (Equiv.swap u v) * hopSource o u v =
      hopSource o v u * sitePermOp (Equiv.swap u v) := by
  ext x y
  rw [hopSource, hopSource, mul_diagonal, diagonal_mul, sitePermOp_apply]
  split
  next h =>
    have hu : y u = x v := (congrFun h u).trans (congrArg x (Equiv.swap_apply_left u v))
    have hv : y v = x u := (congrFun h v).trans (congrArg x (Equiv.swap_apply_right u v))
    rw [hu, hv, one_mul, mul_one]
  next => simp

private theorem swap_mul_hopSource_mul_swap (o : S) (u v : V) :
    sitePermOp (Equiv.swap u v) * hopSource o u v * sitePermOp (Equiv.swap u v) =
      hopSource o v u := by
  rw [swap_mul_hopSource, Matrix.mul_assoc, sitePermOp_mul]
  have h : Equiv.swap u v * Equiv.swap u v = (1 : Equiv.Perm V) := Equiv.swap_swap _ _
  rw [h, sitePermOp_one, Matrix.mul_one]

private theorem sq_posSemidef (o : S) (u v : V) {A : Matrix (V → S) (V → S) ℂ}
    (hA : Aᴴ = A) :
    ((A - sitePermOp (Equiv.swap u v)) * hopSource o u v *
      (A - sitePermOp (Equiv.swap u v))).PosSemidef := by
  have h := (hopSource_posSemidef o u v).conjTranspose_mul_mul_same
    (A - sitePermOp (Equiv.swap u v))
  have hu : (Equiv.swap u v)⁻¹ = Equiv.swap u v := Equiv.symm_swap _ _
  rw [conjTranspose_sub, hA, conjTranspose_sitePermOp, hu] at h
  exact h

/-- Each hop is positive semidefinite. -/
theorem hop_posSemidef (o : S) (u v : V) : (hop o u v).PosSemidef :=
  sq_posSemidef o u v (A := 2) (conjTranspose_ofNat _)

/-- The diagonal lower bound leaves twice the unbiased hopping form. -/
theorem hopSource_le_hop (o : S) (u v : V) :
    2 * hopSource o u v - hopSource o v u ≤ hop o u v := by
  have h := sq_posSemidef o u v (A := 1) conjTranspose_one
  rw [Matrix.le_iff, ← swap_mul_hopSource_mul_swap o u v]
  convert h.add h using 1
  dsimp only [hop]
  noncomm_ring

/-- The hopping term acts only on its two sites. -/
theorem hop_mem_supportedOperators (o : S) (u v : V) :
    hop o u v ∈ supportedOperators (fun _ : V ↦ S) {u, v} := by
  let A := supportedOperators (fun _ : V ↦ S) {u, v}
  have hU : 2 - sitePermOp (Equiv.swap u v) ∈ A := by
    refine sub_mem (ofNat_mem A 2) (sitePermOp_mem_supportedOperators fun i hi ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
  have hS : hopSource o u v ∈ A := by
    apply diagonal_mem_supportedOperators
    intro x y h
    rw [h u (by simp), h v (by simp)]
  exact mul_mem (mul_mem hU hS) hU

/-- Each colour contributes a two by two block with diagonal entries
four and one and both off-diagonal entries equal to minus two. -/
theorem hop_apply (o : S) (u v : V) (x y : V → S) :
    hop o u v x y =
      if y u = o ∧ y v ≠ o then
        (if x = y then 4 else 0) - (if x = y ∘ Equiv.swap u v then 2 else 0)
      else if y v = o ∧ y u ≠ o then
        (if x = y then 1 else 0) - (if x = y ∘ Equiv.swap u v then 2 else 0)
      else 0 := by
  let U := sitePermOp (α := S) (Equiv.swap u v)
  have hS : hopSource o u v * U = U * hopSource o v u := by
    simpa only [U, Equiv.swap_comm v u] using (swap_mul_hopSource o v u).symm
  have he : hop o u v = 2 * (2 * hopSource o u v) + hopSource o v u -
      2 * (U * hopSource o u v + U * hopSource o v u) := by
    rw [← hS, ← swap_mul_hopSource_mul_swap o u v]
    dsimp only [U, hop]
    noncomm_ring
  have hU : U x y = if x = y ∘ Equiv.swap u v then 1 else 0 := by
    have hu : (Equiv.swap u v)⁻¹ = Equiv.swap u v := Equiv.symm_swap _ _
    have hU : Uᴴ = U := by unfold U; rw [conjTranspose_sitePermOp, hu]
    rw [← hU, conjTranspose_apply]
    simp [U, sitePermOp_apply]
  rw [he]
  simp only [two_mul, Matrix.sub_apply, Matrix.add_apply, hopSource, mul_diagonal, hU,
    diagonal_apply]
  by_cases hxy : x = y
  · subst x
    split_ifs <;> norm_num <;> grind
  · simp only [hxy, ite_false]
    split_ifs <;> norm_num
    grind

/-- The term annihilates both a pair of holes and a pair of occupied sites. -/
theorem hop_mulVec_single_eq_zero (o : S) (u v : V) (x : V → S)
    (h : x u = o ↔ x v = o) : hop o u v *ᵥ Pi.single x 1 = 0 := by
  rw [mulVec_single_one]
  funext y
  simp [hop_apply, h]

/-- Every off-diagonal transition exchanges exactly one hole and one particle. -/
theorem eq_or_swap_of_hop_ne_zero {o : S} {u v : V} {x y : V → S} (h : hop o u v x y ≠ 0) :
    x = y ∨ x = y ∘ Equiv.swap u v ∧ ¬(y u = o ↔ y v = o) := by
  by_cases hxy : x = y
  · exact .inl hxy
  refine .inr ⟨?_, ?_⟩
  · by_contra hswap
    simp [hop_apply, hxy, hswap] at h
  · intro heq
    simp [hop_apply, heq] at h

end BellColumns
