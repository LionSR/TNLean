/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Seed
public import TNLean.PEPS.Approximation.Cover.CycleWeight

/-!
# The first register is a product factor

The input separates across the entire first copy. Its intersection
with the physical readout consists precisely of the first kept set.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {A B C : Finset V} {u : EuclideanSpace ℂ (V → Fin q)} {l : List (Piece V)}

/-- The whole first register, including the purifying sites. -/
def firstRegister (V : Type) [Fintype V] : Finset (Registers V) :=
  Finset.univ.map (first V)

omit [DecidableEq V] in
theorem first_mem (v : V) : first V v ∈ firstRegister V :=
  Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩

omit [DecidableEq V] in
theorem second_not_mem (v : V) : second V v ∉ firstRegister V := by
  simp [firstRegister, first, second]

omit [DecidableEq V] in
theorem pair_not_mem (v : V ⊕ V) : Sum.inr v ∉ firstRegister V := by
  simp [firstRegister, first]

theorem physical_mem (v : V) : physical A C v ∈ firstRegister V ↔ v ∈ A := by
  by_cases h : v ∈ A
  · simp [physical_first C v h, first_mem, h]
  · by_cases hc : v ∈ C
    · simp [physical, h, hc, second_not_mem]
    · simp [physical, h, hc, third, pair_not_mem]

/-- Rank one across the cut used for replica cycling. -/
theorem seed_rank (u : EuclideanSpace ℂ (V → Fin q)) :
    cutRank (X := Qudits (Registers V) q) (firstRegister V) (seed u).ofLp ≤ 1 := by
  let X := Qudits (Registers V) q
  let D := firstRegister V
  let L := fun a : RegionConfig X D ↦ u (fun v ↦ a ⟨first V v, first_mem v⟩)
  let R := fun b : ComplConfig X D ↦
    u (fun v ↦ b ⟨second V v, second_not_mem v⟩) *
      pairs V q (fun v ↦ b ⟨Sum.inr v, pair_not_mem v⟩)
  have he : cutMatrix (X := X) D (seed u).ofLp = vecMulVec L R := by
    have ht (c : Config X) :
        cutMatrix D (seed u).ofLp ((cutEquiv X D) c).1 ((cutEquiv X D) c).2 =
          vecMulVec L R ((cutEquiv X D) c).1 ((cutEquiv X D) c).2 := by
      rw [cutMatrix_cutEquiv]
      exact mul_assoc (u (c ∘ first V)) (u (c ∘ second V)) (pairs V q (c ∘ Sum.inr))
    ext a b
    simpa only [Equiv.apply_symm_apply] using ht ((cutEquiv X D).symm (a, b))
  rw [cutRank, he]
  exact rank_vecMulVec_le L R

end TNLean.PEPS.TorusPreparation
