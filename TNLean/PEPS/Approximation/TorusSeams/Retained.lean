/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Arms

/-!
# The full trace norm estimate for the retained sites

Each separate marginal is exactly unchanged by rearrangement.
For the joint marginal use the distance of each of the two states
to their common product.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

variable {q R : ℕ} {J Δ D μ : ℝ}
  {Ω : EuclideanSpace ℂ (TorusVertex n H → Fin q)}

theorem back_unchanged (hm : m ≤ n)
    (ht : Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft (shift m n)))) :
    regionState (move (arrange hm c) Ω) (back m n H b c) = regionState Ω (back m n H b c) := by
  refine (region_move_eq (τ := Equiv.addLeft (shift m n)) ?_ Ω).trans (region_invariant ht _)
  intro i h
  have he : (Equiv.addLeft (shift m n)).symm i = i - shift m n := by
    apply (Equiv.addLeft (shift m n)).injective
    rw [Equiv.apply_symm_apply]
    change i = shift m n + (i - shift m n)
    abel
  rw [he]
  exact high hm (by rw [mem_back] at h; omega)

/-- The two arms, excluding the central gap and a movable second gap. -/
def arms (m n H b c : ℕ) [NeZero n] [NeZero H] : Finset (TorusVertex n H) :=
  front n H b c ∪ back m n H b c

theorem retained_error (hm : m ≤ n) (hc : c + b ≤ m) (hΩ : ‖Ω‖ = 1)
    (ht : Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft (shift m n))))
    (hi : BandBound Ω b μ) :
    traceNorm (regionState (move (arrange hm c) Ω) (arms m n H b c) -
      regionState Ω (arms m n H b c)) ≤ 2 * √(2 * μ) := by
  have ha := hi.arranged hm hc
  have hb := hi.arms (E := back m n H b c) (hc.trans hm)
    (fun i h ↦ by rw [mem_back] at h; omega)
  refine (compare_pair ((norm_move _ Ω).trans hΩ) hΩ arms_disjoint
    (region_fixed (fun i h ↦ front_fixed hm (by omega) h) Ω) (back_unchanged hm ht)).trans ?_
  rw [two_mul (√_)]
  exact add_le_add (Real.sqrt_le_sqrt (by linarith only [ha]))
    (Real.sqrt_le_sqrt (by linarith only [hb]))

omit [NeZero m] in
theorem gap_arms (hm : m ≤ n) (hc : c + 3 * b ≤ m) :
    Disjoint (gapSites n H b) (arms m n H b c) := by
  rw [Finset.disjoint_left]
  intro i h₁ h₂
  simp only [arms, Finset.mem_union, mem_gapSites, mem_front, mem_back] at *
  omega

omit [NeZero m] in
theorem shoulders_arms (hm : m ≤ n) (hc : 2 * b ≤ c) (hc' : c + 3 * b ≤ m) :
    shoulders n H b ⊆ arms m n H b c := by
  intro i h
  simp only [shoulders, arms, Finset.mem_sdiff, Finset.mem_union, mem_gapSites, mem_front,
    mem_back] at *
  omega

theorem align_mem (hm : m ≤ n) {i : TorusVertex m H}
    (h : i.1.val < c ∨ c + b ≤ i.1.val) :
    align hm c i ∈ gapSites n H b ∪ arms m n H b c := by
  simp only [arms, Finset.mem_union, mem_gapSites, mem_front, mem_back, align_val]
  split <;> omega

end TNLean.PEPS.TorusSeams
