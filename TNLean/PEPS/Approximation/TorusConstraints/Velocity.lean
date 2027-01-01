/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.FactorialPropagation

/-!
# Propagation after dropping distant terms

A bound on chain weights turns into exponential decay with the
number of propagation steps. Only the strength incident on a site
and the number of sites touched by one term enter the velocity.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {H K A : Matrix ι ι ℂ} {δ J E Δ e ε c : ℝ}

variable {V κ : Type} [DecidableEq V] [Fintype κ]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix ι ι ℂ)} {T : κ → Finset V}

/-- Velocity in units of one interaction range. -/
noncomputable def speed (b : ℝ) (s : ℕ) : ℝ := Real.exp 1 * (2 * (|b| * s + 1))

theorem speed_pos (b : ℝ) (s : ℕ) : 0 < speed b s := by unfold speed; positivity

private theorem series (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    a ^ (m + 1) / (m + 1).factorial ≤ Real.exp (Real.exp 1 * a - m) := by
  have h := Real.pow_div_factorial_le_exp (Real.exp 1 * a) (by positivity) (m + 1)
  rw [mul_pow, ← Real.exp_natCast_mul, mul_one, mul_div_assoc] at h
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (Nat.cast_le.mpr (Nat.le_succ m))) (by positivity)) h

/-- Drop any set of terms for which the union of removed supports
is separated from the initial observable. -/
theorem cut_dynamics [IsLocalNet 𝓡] (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T)
    (hh : ∀ i, (Φ.term i).IsHermitian) (R : ℕ)
    (hd : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R)
    (s : ℕ) (hs : ∀ i, (T i).card ≤ s) (b : ℝ)
    (hb : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), ‖Φ.term i‖ ≤ b)
    (hK : K.IsHermitian) (Y : Finset V)
    (ha : ∀ Z : Finset V, Disjoint Z Y → ∀ M ∈ 𝓡 Z, Commute (K - Φ.hamiltonian) M)
    (m : ℕ) (i : κ) (hsep : ∀ x ∈ T i, ∀ y ∈ Y, (↑(m * R) : ℕ∞) < G.edist x y)
    (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t (Φ.term i) - heisenbergEvolution K t (Φ.term i)‖ ≤
      2 * ‖Φ.term i‖ * Real.exp (speed b s * |t| - m) := by
  refine (norm_heisenbergEvolution_sub_le_chainWeight G Φ hh R hd hK Y ha m (T i)
    (Φ.mem i) hsep t).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hw : Φ.chainWeight (m + 1) (T i) ≤ (|b| * s + 1) ^ (m + 1) := by
    refine (Φ.chainWeight_succ_le s hs (abs_nonneg b)
      (fun x ↦ (hb x).trans (le_abs_self _)) m (T i)).trans ?_
    rw [pow_succ']
    gcongr
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs i))
        (abs_nonneg b)).trans (le_add_of_nonneg_right zero_le_one)
    · exact le_add_of_nonneg_right zero_le_one
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  rw [← mul_div_assoc, ← mul_pow]
  convert series ((|b| * s + 1) * (2 * |t|)) (by positivity) m using 2
  unfold speed
  ring

end TNLean.PEPS.TorusConstraints
