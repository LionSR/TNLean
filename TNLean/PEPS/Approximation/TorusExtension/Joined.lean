/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Position

/-!
# One preparation for all the joins

All seams have the same position relative to their copy. One gate
handles every admissible placement of the second cut, and gives
joint control of the retained regions of all copies.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams Function

variable {I : Type} [Fintype I] [DecidableEq I]
  {n H b c q : ℕ} [NeZero n] [NeZero H] {μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n H → Fin q)}

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Tests may meet several copies at once. In the comparison state
the high columns have their copy labels permuted by `π`. -/
def Joined (π : Equiv.Perm I) (b : ℕ) (g : I × TorusVertex n H ↪ W)
    (Ω : EuclideanSpace ℂ (TorusVertex n H → Fin q))
    (ψ : EuclideanSpace ℂ (W → Fin q)) (ε : ℝ) : Prop :=
  ∀ {c : ℕ}, 2 * b ≤ c → c + 3 * b ≤ n →
    ∀ {T : Type} [Fintype T] [DecidableEq T] (f : T ↪ I × TorusVertex n H),
      (∀ i, (f i).2.1.val < c ∨ c + b ≤ (f i).2.1.val) →
      Matches (f.trans (joinAt π n H c).toEmbedding) (f.trans g) (copies I Ω) ψ ε

/-- The error is incurred once, with the information bound
multiplied by the number of copies. -/
theorem join_copies [NeZero q] (π : Equiv.Perm I) (hb : 8 * b ≤ n)
    (hΩ : ‖Ω‖ = 1) (hi : BandBound Ω b μ) :
    ∃ p : EuclideanSpace ℂ ((I × TorusVertex n H) ⊕ (I × TorusVertex n H) → Fin q),
      ‖p‖ = 1 ∧ Joined π b ((joinAt π n H (2 * b)).toEmbedding.trans Embedding.inl)
        Ω p (2 * seamError (Fintype.card I * μ)) := by
  let τ := joinAt π n H (2 * b)
  let y := copies I Ω
  have hy : ‖y‖ = 1 := copies_norm I hΩ
  obtain ⟨p, hp, hall⟩ := glue_charts ((norm_move τ y).trans hy) hy
    (across_disjoint I gap_disjoint) (joined_information I hb hΩ hi)
  refine ⟨p, hp, ?_⟩
  intro c hc hc' T _ _ f hf
  let σ := joinAt π n H c
  refine (hall (f.trans τ.toEmbedding)).2 (f.trans σ.toEmbedding) (σ * τ⁻¹)
    (across I (arms n n H b c)) (2 * √(2 * (Fintype.card I * μ))) ?_ ?_
    (across_disjoint I (gap_arms le_rfl hc')) ?_ ?_ ?_
  · intro i h
    rw [← across_union, gap_union, mem_across] at h
    exact position_fixed π hc hc' h
  · intro i
    exact congrArg σ (τ.symm_apply_apply (f i))
  · intro i h
    exact mem_across.mpr (shoulders_arms le_rfl hc hc' (mem_across.mp h))
  · intro i
    rw [← across_union, mem_across]
    change (f i).2 ∈ gapSites n H b ∪ arms n n H b c
    have hv := hf i
    simp only [Finset.mem_union, mem_gapSites, arms, mem_front, mem_back]
    omega
  · rw [move_mul, inv_mul_cancel_right]
    exact joined_error π (by omega) hΩ hi

end TNLean.PEPS.TorusExtension
