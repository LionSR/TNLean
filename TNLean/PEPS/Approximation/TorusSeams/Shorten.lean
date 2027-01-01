/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Retained

/-!
# Shortening the first circumference

The input and gate are independent of the movable gap. Moving
the gap changes neither the output state nor its physical sites.
Only the correspondence used to compare the test is changed.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

variable {q R : ℕ} {J Δ D μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n H → Fin q)}

open Function

/-- All the tests avoiding a single gap of width `b` in the shorter
torus. The gap location `c` can depend on the test. -/
def StripCharts {W : Type} [Fintype W] [DecidableEq W]
    (hm : m ≤ n) (b : ℕ) (g : TorusVertex m H ↪ W)
    (Ω : EuclideanSpace ℂ (TorusVertex n H → Fin q))
    (ψ : EuclideanSpace ℂ (W → Fin q)) (ε : ℝ) : Prop :=
  ∀ {c : ℕ}, 2 * b ≤ c → c + 3 * b ≤ m →
    ∀ {T : Type} [Fintype T] [DecidableEq T] (f : T ↪ TorusVertex m H),
      (∀ i, (f i).1.val < c ∨ c + b ≤ (f i).1.val) →
      Matches (f.trans (align hm c)) (f.trans g) Ω ψ ε

/-- The distance between vectors in the two descriptions, in terms
of the information bound. The trace norm cost is at most twice this. -/
noncomputable def seamError (μ : ℝ) : ℝ := √(2 * √(2 * μ)) + 2 * √(√μ)

/-- A single state matching every admissible strip, with an extra
copy and unused columns allowed for now. -/
theorem shorten [NeZero q] (hm : m ≤ n) (hb : 8 * b ≤ m) (hΩ : ‖Ω‖ = 1)
    (ht : Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft (shift m n))))
    (hi : BandBound Ω b μ) :
    ∃ p : EuclideanSpace ℂ (TorusVertex n H ⊕ TorusVertex n H → Fin q), ‖p‖ = 1 ∧
      StripCharts hm b ((align hm (2 * b)).trans Embedding.inl) Ω p (2 * seamError μ) := by
  obtain ⟨p, hp, h⟩ := glue_charts ((norm_move (arrange hm (2 * b)) Ω).trans hΩ)
    hΩ gap_disjoint (hi.gap (by omega))
  refine ⟨p, hp, ?_⟩
  intro c hc hc' T _ _ f hf
  refine (h (f.trans (align hm (2 * b)))).2 (f.trans (align hm c)) (transition hm b c)
    (arms m n H b c) (2 * √(2 * μ)) ?_ (fun i ↦ transition_apply hm b c (f i))
    (gap_arms hm hc') (shoulders_arms hm hc hc') (fun i ↦ align_mem hm (hf i)) ?_
  · intro i h₁
    rw [gap_union, mem_gapSites] at h₁
    exact transition_fixed hm hc (by omega) h₁
  · rw [move_mul, transition, inv_mul_cancel_right]
    exact retained_error hm (by omega) hΩ ht hi

end TNLean.PEPS.TorusSeams
