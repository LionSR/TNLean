/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Information
public import TNLean.PEPS.Approximation.TorusExtension.Action

/-!
# Permuting the copies over one region

A partial permutation acts like an exact global symmetry on one
region and the identity on another. The individual marginals do
not change. Additivity bounds the change in the joint marginal.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams
open scoped InnerProductSpace

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q : ℕ} {x : EuclideanSpace ℂ (V → Fin q)} {A B : Finset V}

variable {U : Finset V} {μ : ℝ}

/-- Permute the replica label exactly on the sites of `U`. -/
def partialPerm (π : Equiv.Perm I) (U : Finset V) : Equiv.Perm (I × V) where
  toFun z := (if z.2 ∈ U then π z.1 else z.1, z.2)
  invFun z := (if z.2 ∈ U then π.symm z.1 else z.1, z.2)
  left_inv z := by by_cases h : z.2 ∈ U <;> simp [h]
  right_inv z := by by_cases h : z.2 ∈ U <;> simp [h]

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem partialPerm_on (π : Equiv.Perm I) {z : I × V} (h : z.2 ∈ U) :
    partialPerm π U z = (π z.1, z.2) := by simp [partialPerm, h]

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem partialPerm_off (π : Equiv.Perm I) {z : I × V} (h : z.2 ∉ U) :
    partialPerm π U z = z := by simp [partialPerm, h]

omit [Fintype V] [DecidableEq I] in
theorem partialPerm_across (π : Equiv.Perm I) (A U : Finset V) (z : I × V) :
    z ∈ across I A ↔ partialPerm π U z ∈ across I A := by
  rw [mem_across, mem_across]
  rfl

theorem partial_region (π : Equiv.Perm I) (h : B ⊆ U) (x : EuclideanSpace ℂ (V → Fin q)) :
    regionState (move (partialPerm π U) (copies I x)) (across I B) =
      regionState (copies I x) (across I B) := by
  refine (region_move_eq (τ := π.prodCongr (Equiv.refl V)) ?_ _).trans ?_
  · rintro ⟨i, v⟩ hi
    have hv := h (mem_across.mp hi)
    change partialPerm π U (π.symm i, v) = (i, v)
    rw [partialPerm_on (z := (π.symm i, v)) π hv]
    simp
  · rw [copies_permute]

/-- Full trace cost of the partial permutation on separated
regions on opposite sides of the cut. -/
theorem partial_error (π : Equiv.Perm I) (hx : ‖x‖ = 1)
    (ha : Disjoint A U) (hb : B ⊆ U) (hi : regionMutualInformation x A B ≤ μ) :
    traceNorm (regionState (move (partialPerm π U) (copies I x)) (across I (A ∪ B)) -
      regionState (copies I x) (across I (A ∪ B))) ≤ 2 * √(2 * (Fintype.card I * μ)) := by
  have hf : ∀ z ∈ across I A, partialPerm π U z = z :=
    fun _ h ↦ partialPerm_off π (Finset.disjoint_left.mp ha (mem_across.mp h))
  have hn := copies_norm I hx
  have he := compare_pair ((norm_move _ _).trans hn) hn (across_disjoint I (ha.mono_right hb))
    (region_fixed hf _) (partial_region π hb x)
  rw [information_move (partialPerm_across π A U) (partialPerm_across π B U),
    copies_information I hx, ← two_mul] at he
  rw [across_union]
  exact he.trans (by gcongr)

end TNLean.PEPS.TorusExtension
