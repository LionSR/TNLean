/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.RangePropagation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chain velocities in physical and gap units

Choose inverse localization length `1/ρ`, where `ρ = max(1,R)`. The resulting
time rate is proportional to cut strength, with no exponential in the range
beyond the combinatorial count of the interactions actually present.
Project estimates for Hastings, arXiv:0705.2024v4, lines 96–112 and 139–142.
-/

@[expose] public section

open ManyBody (ChainInteraction chainCutCount rangeStep boundaryCommutatorConst)
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- The time rate `2 e b`, using the sharp cut count at positive range.
At zero range the extra unit gives a positive velocity for positive `J`. -/
noncomputable def chainTimeRate (R : ℕ) (J : ℝ) : ℝ :=
  2 * ((max 1 (chainCutCount R) : ℕ) * |J|) * Real.exp 1

/-- The coefficient of time in the light cone in lattice sites. -/
noncomputable def chainLRVelocity (R : ℕ) (J : ℝ) : ℝ :=
  rangeStep R * chainTimeRate R J

/-- Dimensionless rate, with the argument measured in gap units. -/
noncomputable def chainScale (R : ℕ) (x : ℝ) : ℝ :=
  max 2 (chainTimeRate R x)

/-- The common factorization length for the boundary contraction and its
positive square. -/
noncomputable def lemmaOneLength (R : ℕ) (J Δ : ℝ) : ℝ :=
  4 * rangeStep R * chainScale R (J / Δ)

theorem one_le_rangeStep_cast (R : ℕ) : (1 : ℝ) ≤ rangeStep R := by
  exact_mod_cast ManyBody.one_le_rangeStep R

theorem rangeStep_pos (R : ℕ) : (0 : ℝ) < rangeStep R :=
  zero_lt_one.trans_le (one_le_rangeStep_cast _)

theorem chainTimeRate_nonneg (R : ℕ) (J : ℝ) : 0 ≤ chainTimeRate R J := by
  unfold chainTimeRate; positivity

theorem chainLRVelocity_nonneg (R : ℕ) (J : ℝ) : 0 ≤ chainLRVelocity R J :=
  mul_nonneg (Nat.cast_nonneg _) (chainTimeRate_nonneg R J)

theorem chainLRVelocity_pos (R : ℕ) {J : ℝ} (hJ : 0 < J) : 0 < chainLRVelocity R J := by
  have := rangeStep_pos R
  unfold chainLRVelocity chainTimeRate
  positivity

theorem two_le_chainScale (R : ℕ) (x : ℝ) : 2 ≤ chainScale R x := le_max_left _ _

theorem one_le_chainScale (R : ℕ) (x : ℝ) : 1 ≤ chainScale R x :=
  one_le_two.trans (two_le_chainScale R x)

theorem chainScale_pos (R : ℕ) (x : ℝ) : 0 < chainScale R x :=
  zero_lt_one.trans_le (one_le_chainScale R x)

theorem chainTimeRate_le (R : ℕ) (x : ℝ) : chainTimeRate R x ≤ chainScale R x :=
  le_max_right _ _

/-- The cut count also controls the weight of a strip of `R` endpoints. -/
theorem rangeStep_mul_pow_le (R : ℕ) :
    rangeStep R * 2 ^ R ≤ 2 * max 1 (chainCutCount R) := by
  rcases R with _ | _ | n
  · decide
  · decide
  · change rangeStep (n + 2) * 2 ^ (n + 2) ≤ 2 * max 1 (chainCutCount (n + 2))
    have h := ManyBody.chainCutCount_add (n + 2)
    rw [rangeStep, max_eq_right (by omega : 1 ≤ n + 2)]
    have := Nat.mul_le_mul_right (2 ^ (n + 2)) (show 2 ≤ n + 2 by omega)
    omega

/-- The weight of a strip is at most `3/8` of the dimensionless scale. -/
theorem strip_weight_le (R : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (rangeStep R : ℝ) * 2 ^ R * x ≤ 3 / 8 * chainScale R x := by
  let u := ((max 1 (chainCutCount R) : ℕ) : ℝ) * x
  have hu : 0 ≤ u := by unfold u; positivity
  have he : 2 ≤ 3 / 8 * (2 * Real.exp 1) := by linarith [Real.exp_one_gt_d9]
  calc
    _ ≤ 2 * u := by
      unfold u
      rw [← mul_assoc 2]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast rangeStep_mul_pow_le R) hx
    _ ≤ 3 / 8 * chainTimeRate R x := by
      unfold chainTimeRate
      rw [abs_of_nonneg hx]
      exact (mul_le_mul_of_nonneg_right he hu).trans_eq (by unfold u; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (chainTimeRate_le _ _) (by norm_num)

/-- The commutator energy in gap units is at most one seventh of the
squared rate, uniformly in the interaction range. -/
theorem commutator_weight_le (R : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    boundaryCommutatorConst R * x ^ 2 ≤ chainScale R x ^ 2 / 7 := by
  have hb : (chainCutCount R : ℝ) * x ≤ 3 / 16 * chainScale R x := by
    have he : 1 ≤ 3 / 16 * (2 * Real.exp 1) := by linarith [Real.exp_one_gt_d9]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (chainTimeRate_le R x)
      (by norm_num : (0 : ℝ) ≤ 3 / 16))
    unfold chainTimeRate
    rw [abs_of_nonneg hx]
    have h₁ := mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ ((max 1 (chainCutCount R) : ℕ) : ℝ) * x)
    refine le_trans ?_ (h₁.trans_eq (by ring))
    rw [one_mul]
    gcongr
    exact le_max_right _ _
  have := chainScale_pos R x
  have hr : (R : ℝ) * 2 ^ R * x ≤ 3 / 8 * chainScale R x := by
    refine le_trans ?_ (strip_weight_le R hx)
    gcongr
    exact ManyBody.le_rangeStep R
  calc
    _ = 2 * (chainCutCount R * x) * ((R : ℝ) * 2 ^ R * x) := by
      unfold boundaryCommutatorConst
      push_cast
      ring
    _ ≤ 2 * (3 / 16 * chainScale R x) * (3 / 8 * chainScale R x) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (chainScale R x)]

theorem eight_le_lemmaOneLength (R : ℕ) (J Δ : ℝ) : 8 ≤ lemmaOneLength R J Δ :=
  calc
    _ = 4 * (1 : ℝ) * 2 := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (one_le_rangeStep_cast R) (by norm_num))
      (two_le_chainScale _ _) (by norm_num) (by positivity)

theorem lemmaOneLength_pos (R : ℕ) (J Δ : ℝ) : 0 < lemmaOneLength R J Δ :=
  lt_of_lt_of_le (by norm_num) (eight_le_lemmaOneLength R J Δ)

/-- Normalizing the Hamiltonian and its gap by the same positive energy
does not change the factorization length. -/
theorem lemmaOneLength_div (R : ℕ) (J Δ : ℝ) :
    lemmaOneLength R (J / Δ) 1 = lemmaOneLength R J Δ := by simp [lemmaOneLength]

/-- The velocity is homogeneous in the coupling. -/
theorem chainLRVelocity_div (R : ℕ) (J : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    chainLRVelocity R (J / Δ) = chainLRVelocity R J / Δ := by
  unfold chainLRVelocity chainTimeRate
  rw [abs_div, abs_of_pos hΔ]
  ring

/-- Exact source convention `ξ = max(2v/Δ, ξ_C)`, with the gap-independent
velocity `v = 2 chainLRVelocity` and decay length `ξ_C = 8ρ`. -/
theorem lemmaOneLength_eq_sourceLength (R : ℕ) (J : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    lemmaOneLength R J Δ =
      max (2 * (2 * chainLRVelocity R J) / Δ) (8 * rangeStep R) := by
  rw [lemmaOneLength, chainScale, mul_max_of_nonneg _ _ (by positivity), max_comm,
    mul_assoc 4, ← chainLRVelocity, chainLRVelocity_div R J hΔ]
  ring_nf

/-- The propagation rate at the maximal allowed cut strength. -/
theorem cut_rate_le (R : ℕ) (J : ℝ) :
    2 * (chainCutCount R * J) * Real.exp ((rangeStep R : ℝ)⁻¹ * rangeStep R) ≤
      chainTimeRate R J := by
  rw [inv_mul_cancel₀ (rangeStep_pos R).ne', chainTimeRate]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (by positivity)
  exact (mul_le_mul_of_nonneg_left (le_abs_self J) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (abs_nonneg _))

/-- An operator on a union of at most `m` intervals localizes with numerical
prefactor `3m` and time exponent bounded by the physical time rate. -/
theorem _root_.ManyBody.ChainInteraction.HasRangeBudget.norm_sub_regionExpectation_le
    {L q R : ℕ} {J : ℝ} {h : ChainInteraction L q R}
    (hh : ∀ X, (h.term X).IsHermitian) (hb : h.HasRangeBudget J)
    {S : Finset (Fin L)} {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hA : A ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S) {m : ℕ}
    (hs : ManyBody.intervalCount S ≤ m) (ℓ t : ℝ) :
    ‖ManyBody.heisenbergEvolution h.hamiltonian t A -
        ManyBody.regionExpectation
          (ManyBody.graphNeighborhood (SimpleGraph.pathGraph L) S ⌊ℓ⌋₊)
            (ManyBody.heisenbergEvolution h.hamiltonian t A)‖ ≤
      3 * (m : ℝ) * ‖A‖ * Real.exp (chainTimeRate R J * |t| - ℓ / rangeStep R) := by
  have he := ManyBody.ChainInteraction.HasCutBound.norm_sub_regionExpectation_exp
    hh hb.cut hA (inv_nonneg.mpr (rangeStep_pos R).le) ℓ t
  rw [← div_eq_inv_mul ℓ] at he
  refine he.trans ?_
  have hr := cut_rate_le R J
  gcongr

/-- The two parts of a range budget scale together under a change of
energy units. -/
theorem _root_.ManyBody.ChainInteraction.HasRangeBudget.div
    {L q R : ℕ} {J Δ : ℝ} {h : ChainInteraction L q R}
    (hb : h.HasRangeBudget J) (hΔ : 0 < Δ) : (Δ⁻¹ • h).HasRangeBudget (J / Δ) := by
  have scale (S : Finset (ManyBody.ChainSupport L R)) (c : ℝ)
      (hs : ∑ X ∈ S, ‖h.term X‖ ≤ c * J) :
      ∑ X ∈ S, ‖(Δ⁻¹ • h).term X‖ ≤ c * (J / Δ) := by
    simp only [ManyBody.LocalInteraction.norm_smul_term, abs_of_pos (inv_pos.mpr hΔ)]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hΔ.le)).trans_eq (by ring)
  exact ⟨div_nonneg hb.nonneg hΔ.le, fun j ↦ scale _ _ (hb.cut j),
    fun right a ↦ scale _ _ (hb.endpoint right a)⟩

end TNLean.MPS.AreaLaw
