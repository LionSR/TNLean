/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingSpectrum
public import TNLean.MPS.Examples.PVBS.PVBSOpenOneParticle
public import TNLean.Algebra.CosineOrder

/-!
# Interlacing the two parity bands with the open chain

In each parity sector, distribute the twist, reduce the total phase,
and order the momenta by increasing distance from zero. The two ordered
bands interlace the same open-chain Dirichlet energies at every phase.
All inequalities include degenerate modes and `q = 0`.
-/

@[expose] public section

noncomputable section

open Real Matrix Polynomial

namespace MPSTensor

variable {N : ℕ}

/-- Unsigned residual angle for the parity grid. A half-step changes
the residual from `a` to `π - a`. -/
def pvbsRingResidual (q : ℂ) (N : ℕ) (p : ℂ) : ℝ :=
  if p = 1 then π - |(q ^ N).arg| else |(q ^ N).arg|

theorem pvbsRingResidual_mem (q : ℂ) (N : ℕ) (p : ℂ) :
    pvbsRingResidual q N p ∈ Set.Icc 0 π := by
  have h := Complex.abs_arg_le_pi (q ^ N)
  have h' := abs_nonneg (q ^ N).arg
  rw [pvbsRingResidual, Set.mem_Icc]
  split <;> constructor <;> linarith

/-- Sorted one-particle energies. Only the first `N` entries are used. -/
def pvbsOrderedDispersion (q : ℂ) (N : ℕ) (p : ℂ) (j : ℕ) : ℝ :=
  1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * cos (cosGridAngle (pvbsRingResidual q N p) N j)

private theorem residual_angle (q p : ℂ) (hN : 0 < N) :
    let a := pvbsRingResidual q N p
    let θ := q.arg + if p = 1 then π / N else 0
    ((a - N * θ : ℝ) : Angle) = 0 ∨ ((-a - N * θ : ℝ) : Angle) = 0 := by
  have he : (((q ^ N).arg - N * q.arg : ℝ) : Angle) = 0 := by
    rw [Angle.coe_sub, Complex.arg_pow_coe_angle, ← nsmul_eq_mul, Angle.coe_nsmul, sub_self]
  dsimp only [pvbsRingResidual]
  split
  · rw [mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    rcases le_total 0 (q ^ N).arg with h | h
    · right
      rw [abs_of_nonneg h, show -(π - (q ^ N).arg) - (N * q.arg + π) =
        (q ^ N).arg - N * q.arg - 2 * π by ring,
        Angle.coe_sub, he, Angle.coe_two_pi, sub_zero]
    · left
      rw [abs_of_nonpos h, show π - -(q ^ N).arg - (N * q.arg + π) =
        (q ^ N).arg - N * q.arg by ring, he]
  · rw [add_zero]
    rcases le_total 0 (q ^ N).arg with h | h
    · exact Or.inl (by rw [abs_of_nonneg h, he])
    · exact Or.inr (by rw [abs_of_nonpos h, neg_neg, he])

/-- The ordering is a permutation, also at the exceptional angles
`0` and `π` where different labels can have the same energy. -/
theorem exists_equiv_pvbsOrderedDispersion (q p : ℂ) (hN : 0 < N) :
    ∃ e : Equiv.Perm (Fin N), ∀ j : Fin N,
      pvbsParityDispersion q N p (e j) = pvbsOrderedDispersion q N p j.val := by
  obtain ⟨e, he⟩ := exists_equiv_cos_grid hN (residual_angle q p hN)
  exact ⟨e, fun j ↦ by rw [pvbsParityDispersion, pvbsPeriodicDispersion,
    pvbsOrderedDispersion, he]⟩

theorem monotone_pvbsOrderedDispersion (q p : ℂ) (N : ℕ) :
    Monotone (fun i : Fin N ↦ pvbsOrderedDispersion q N p i.val) := by
  intro i j hij
  have ha := pvbsRingResidual_mem q N p
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
    (cosGridAngle_mem_zero_pi ha i.isLt).1 (cosGridAngle_mem_zero_pi ha j.isLt).2
    (monotone_cosGridAngle ha N hij)) (by positivity)) _

/-- Every open mode interlaces the corresponding adjacent ordered
modes in each periodic band. -/
theorem pvbsOrderedDispersion_interlace (q p : ℂ) (i : Fin (N - 1)) :
    pvbsOrderedDispersion q N p i.val ≤ pvbsOpenDispersion ‖q‖ N i ∧
    pvbsOpenDispersion ‖q‖ N i ≤ pvbsOrderedDispersion q N p (i.val + 1) := by
  have ha := pvbsRingResidual_mem q N p
  have hi := (cosGridAngle_mem ha N i.val).2
  have hj := (cosGridAngle_mem ha N (i.val + 1)).1
  rw [Nat.cast_succ] at hj
  have h₁ := (cosGridAngle_mem_zero_pi ha (show i.val < N by omega)).1
  have h₂ := (cosGridAngle_mem_zero_pi ha (show i.val + 1 < N by omega)).2
  have hv : 0 ≤ 2 * ‖q‖ / (1 + ‖q‖ ^ 2) := by positivity
  rw [pvbsOpenDispersion, mul_comm π, mul_div_assoc _ π]
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
      h₁ (hj.trans h₂) hi) hv) _,
    sub_le_sub_left (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
      (h₁.trans hi) h₂ hj) hv) _⟩

theorem pvbsOrderedDispersion_nonneg (q p : ℂ) {i : ℕ} (hi : i < N) :
    0 ≤ pvbsOrderedDispersion q N p i := by
  obtain ⟨e, he⟩ := exists_equiv_pvbsOrderedDispersion q p (show 0 < N by omega)
  rw [← he ⟨i, hi⟩]
  exact pvbsPeriodicDispersion_nonneg (norm_nonneg q) _ _

/-- Ordered labels for the parity-dependent one-particle matrix. -/
theorem charpoly_pvbsRingFactor_ordered [NeZero N] (q : ℂ) (hN : 2 ≤ N) {p : ℂ}
    (hp : p = 1 ∨ p = -1) :
    let B := pvbsRingFactor q p N
    (Bᴴ * B).charpoly =
      ∏ m : Fin N, (X - C (pvbsOrderedDispersion q N p m.val : ℂ)) := by
  obtain ⟨e, he⟩ := exists_equiv_pvbsOrderedDispersion q p (show 0 < N by omega)
  dsimp only
  rw [charpoly_pvbsRingFactor q hN hp, ← Equiv.prod_comp e]
  simp only [he]

end MPSTensor
