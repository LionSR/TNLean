/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Contact
import QICLean.ManyBody.Entropy.ConditionalTwoFamilies

/-!
# Two families of shielding boxes

Split a retained region into interiors and wedges. For the interiors,
a box must avoid the opposite region. For the wedges, the box must
stay inside the retained region. Conditional information duality
changes which exterior has to be avoided.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {D ε J Δ C : ℝ} {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
  {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)}

open Entropy.OrderedSetFunction

variable {I : Type} [Fintype I] {A E : Finset (TorusVertex m n)}
  {X Y : I → Finset (TorusVertex m n)} {V Z : I → Box m n}

private theorem past_outside [LinearOrder I]
    (hX : ∀ i, X i ⊆ (V i).sites)
    (hV : Pairwise fun i j ↦ Disjoint (V i).sites (V j).sites) (i : I) :
    past X Finset.univ i ⊆ (V i).sitesᶜ := by
  intro x hx
  obtain ⟨j, hj, hjx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_compl.mpr (Finset.disjoint_left.mp
    (hV (ne_of_lt (Finset.mem_filter.mp hj).2)) (hX j hjx))

/-- Two fields of mutually disjoint boxes within each family
give a cost of one contact bound per box. -/
theorem ContactBound.two_families (hi : ContactBound u k b h C) (hu : ‖u‖ = 1)
    (hA : A = Finset.univ.biUnion X ∪ Finset.univ.biUnion Y)
    (hE : Disjoint A E)
    (hV : Pairwise fun i j ↦ Disjoint (V i).sites (V j).sites)
    (hZ : Pairwise fun i j ↦ Disjoint (Z i).sites (Z j).sites)
    (hXY : ∀ i j, Disjoint (X i) (Y j))
    (hX : ∀ i, (V i).width + 8 * b ≤ min m n ∧ Marked (V i) (X i) k h ∧ E ⊆ (V i).sitesᶜ)
    (hY : ∀ i, (Z i).width + 8 * b ≤ min m n ∧ Marked (Z i) (Y i) k h ∧ (Z i).sites ⊆ A) :
    regionMutualInformation u A E ≤ 2 * Fintype.card I * C := by
  classical
  let : LinearOrder I := (Fintype.equivFin I).linearOrder
  have hx (i : I) := (hX i).2.1.1
  have hy (i : I) := (hY i).2.1.1
  have hz (i : I) (_ : i ∈ Finset.univ) :
      regionMutualInformation u (X i) (E ∪ ∅ ∪ past X Finset.univ i) ≤ C := by
    rw [Finset.union_empty]
    exact hi (hX i).1 (hX i).2.1 (Finset.union_subset (hX i).2.2 (past_outside hx hV i))
  have hw (i : I) (_ : i ∈ Finset.univ) :
      regionMutualInformation u (Y i) (E ∪ (A ∪ ∅ ∪ E)ᶜ ∪ past Y Finset.univ i) ≤ C := by
    rw [target_union_complement_eq_exterior A ∅ E hE (by simp), Finset.union_empty]
    exact hi (hY i).1 (hY i).2.1 (Finset.union_subset (compl_le_compl (hY i).2.2)
      (past_outside hy hZ i))
  have he := conditionalMutualInformation_le_two_family_sum (Qudits _ q) u hu
    A ∅ E ∅ X Finset.univ Y Finset.univ (by rwa [Finset.empty_union]) (by simp)
    hE (by simp) (by simp) (by simp) (fun i _ j _ h ↦ (hV h).mono (hx i) (hx j))
    (fun i _ j _ h ↦ (hZ h).mono (hy i) (hy j)) (fun i _ j _ ↦ hXY i j)
    (fun _ ↦ C) (fun _ ↦ C) hz hw
  rw [conditionalMutualInformation, Finset.union_empty, Finset.union_empty, Finset.union_empty,
    regionEntropy_empty _ u hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  unfold regionMutualInformation
  linarith only [he]

end TNLean.PEPS.TorusHorizontal
