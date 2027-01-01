/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.GroundMean
public import TNLean.PEPS.Approximation.Empirical.Grid
public import TNLean.PEPS.Tensor.SquareLattice.Basic
import TNLean.PEPS.Graph.Region.SquareLatticeConnectivity

/-!
# A pure open PEPS with a prescribed mean local state

The margin-free estimate here concerns the mean over all interior
placements. The source is a gapped sample of any size. Its side
enters neither the error nor the extra bond.
-/

@[expose] public section

open ManyBody Matrix
open scoped ComplexOrder MatrixOrder

namespace TNLean.PEPS.Approximation.Empirical.Square

variable {r m q : ℕ} {W : Type}

theorem card_anchors (r m : ℕ) :
    Fintype.card (Anchors r m) = (m - r + 1) ^ 2 := by
  simp [Anchors, SquareLatticeVertex, sq]

theorem area_ratio (hm : 2 * r ≤ m) :
    (m : ℝ) ^ 2 ≤ 4 * (Fintype.card (Anchors r m) : ℝ) := by
  have h : m ≤ 2 * (m - r + 1) := by omega
  rw [card_anchors]
  exact_mod_cast (Nat.pow_le_pow_left h 2).trans_eq (mul_pow _ _ _)

variable [Fintype W] [DecidableEq W]

/-- Number of projector-color pairs. -/
noncomputable def tests (W : Type) [Fintype W] [DecidableEq W] (q r : ℕ) :=
  Fintype.card (Tomography.Probe (W → Fin q) × SquareLatticeVertex r r)

/-- A fixed numerator for the error at inverse accuracy `t`. -/
noncomputable def numerator (W : Type) [Fintype W] [DecidableEq W] (q r : ℕ) (H : ℝ) :=
  Tomography.cost (W → Fin q) * ((r : ℝ) ^ 2 *
    (4 * (2 * (√(tests W q r : ℝ) * (3 * (2 * H + 1))))))

variable {Z : Type} [DecidableEq Z] [Finite Z] {d D k t : ℕ} {J δ H : ℝ}
  {ρ σ : Matrix (SquareLatticeVertex m m → Fin d) (SquareLatticeVertex m m → Fin d) ℂ}
  {τ : Matrix (W → Fin q) (W → Fin q) ℂ} {e : Fin q × Z ≃ Fin d}

private theorem error_le (hm : 2 * r ≤ m) (hH : 0 < H) :
    Tomography.cost (W → Fin q) * (Fintype.card (SquareLatticeVertex r r) *
      ((m : ℝ) ^ 2 * countError (tests W q r) t H) / Fintype.card (Anchors r m)) ≤
      numerator W q r H / t := by
  have hn := countError_nonneg (tests W q r) t hH
  have ha : 0 < (Fintype.card (Anchors r m) : ℝ) := by rw [card_anchors]; positivity
  have hh : (m : ℝ) ^ 2 * countError (tests W q r) t H / Fintype.card (Anchors r m) ≤
      4 * countError (tests W q r) t H := by
    rw [div_le_iff₀ ha, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (area_ratio hm) hn
  rw [show Fintype.card (SquareLatticeVertex r r) = r ^ 2 by simp [SquareLatticeVertex, sq],
    Nat.cast_pow, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity))
    Tomography.cost_nonneg).trans_eq ?_
  simp only [countError, numerator, ← mul_div_assoc]

/-- A single normalized original-alphabet PEPS, with both the bond
and the full trace-norm error explicit. The common marginal `τ` can
come from an arbitrarily large sample. -/
theorem pure_patch (w : W ↪ SquareLatticeVertex r r) (hr : 0 < r) (hm : 2 * r ≤ m)
    (h : IsGroundReduction k J δ ρ) (hd : 1 ≤ d)
    (hj : 0 ≤ J) (hδ : 0 < δ) (hH : 0 < H) (he : vonNeumannEntropy ρ h.ps.isHermitian ≤ H * m)
    (hσ : traceNorm (σ - ρ) ≤ 1 / 8)
    (hc : ∀ z, Bond (squareLatticeGraph m m) D (σ.col z))
    (hτ : HasMarginals e (windows w (by omega : r ≤ m)) ρ τ)
    (ht : FilterScale k (r * r) (tests W q r) J δ t m) :
    ∃ A : Tensor (squareLatticeGraph m m) q,
      (∀ i, 0 < A.bondDim i ∧ A.bondDim i ≤
        filterCost (SquareLatticeVertex m m) d (r * r) ^ tests W q r * D) ∧
      ‖pepsVector A‖ = 1 ∧
      traceNorm (mean (windows w (by omega : r ≤ m)) (pepsVector A) - τ) ≤
        numerator W q r H / t := by
  have hm' : 0 < m := by omega
  have hv : Fintype.card (SquareLatticeVertex m m) ≤ m ^ 2 := by
    simp [SquareLatticeVertex, sq]
  obtain ⟨ψ, hu, ⟨A,hA,ha⟩, he'⟩ := ground_mean h (squareLatticeGraph_connected hm' hm')
    hd hj hδ hH he hσ hc hv (coloring w hr (by omega)) hτ (by rw [card_anchors]; positivity) ht
  have hv' : pepsVector A = ψ := by
    ext x
    exact congrFun ha x
  refine ⟨A, hA, hv' ▸ hu, ?_⟩
  rw [hv']
  exact he'.trans (error_le hm hH)

end TNLean.PEPS.Approximation.Empirical.Square
