/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.SheetLayer
public import TNLean.PEPS.Approximation.Empirical.GroundReduction

/-!
# Simultaneous empirical averages on the original alphabet

Use a single product-basis selection for the entire list. No extra
physical level or statistical mixture survives on the output graph.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

namespace TNLean.PEPS.Approximation.Empirical

variable {W Z : Type} [Fintype W] [LinearOrder W] [Finite Z] [DecidableEq Z]
  {G : SimpleGraph W} [DecidableRel G.Adj] {d q D R k t m : ℕ} {J δ H : ℝ}
  {ρ σ : Matrix (W → Fin d) (W → Fin d) ℂ} (e : Fin q × Z ≃ Fin d)

/-- Error per unit area after selecting one outcome for `p` tests. -/
noncomputable def countError (p t : ℕ) (H : ℝ) :=
  2 * (√(p : ℝ) * (3 * ((2 * H + 1) / t)))

theorem countError_nonneg (p t : ℕ) (hH : 0 < H) : 0 ≤ countError p t H := by
  unfold countError
  positivity

/-- Simultaneous absolute errors on the unscaled projector counts.
One normalized PEPS uses only `q` letters, even when the sample and
its approximation have a larger alphabet `d`. -/
theorem ground_counts {B : Type} [Fintype B]
    (h : IsGroundReduction k J δ ρ) (hG : G.Connected) (hd : 1 ≤ d)
    (hj : 0 ≤ J) (hδ : 0 < δ) (hH : 0 < H) (he : vonNeumannEntropy ρ h.ps.isHermitian ≤ H * m)
    (hσ : traceNorm (σ - ρ) ≤ 1 / 8) (hc : ∀ z, Bond G D (σ.col z))
    (hv : Fintype.card W ≤ m ^ 2) (X : B → Layer G q R)
    (ht : FilterScale k R (Fintype.card B) J δ t m) :
    ∃ v : EuclideanSpace ℂ (W → Fin q), ‖v‖ = 1 ∧
      Bond G (filterCost W d R ^ Fintype.card B * D) v.ofLp ∧
      ∀ i, ‖⟪v, toEuclideanLin (X i).data.hamiltonian v⟫_ℂ -
        (Sheet.extend e (X i).data.hamiltonian * ρ).trace‖ ≤
          (m : ℝ) ^ 2 * countError (Fintype.card B) t H := by
  obtain ⟨u, hu, hD, hX⟩ := h.column hG hd hj hδ hH he hσ hc hv
    (fun i ↦ (X i).onSheet e) ht
  simp only [Layer.onSheet_test] at hX
  obtain ⟨v, hv', hD', hY⟩ := Sheet.select e hG (fun i ↦ (X i).residual e m ρ)
    hu hD (by positivity) hX
  refine ⟨v, hv', hD', fun i ↦ ?_⟩
  have hm : 0 < m := lt_of_lt_of_le (pow_pos ht.positive _) ht.side
  refine ((X i).error_bound e h.ps.isHermitian hm hv' (hY i)).trans_eq ?_
  unfold countError
  ring

end TNLean.PEPS.Approximation.Empirical
