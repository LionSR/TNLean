/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Mean

/-!
# Full trace norm of the mean marginal

Every color of every tomographic projector is tested on the same
ket. A lower bound on the number of anchors then turns the count
estimates into trace-norm accuracy for that ket.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {V W A C Z : Type} [Fintype V] [LinearOrder V] [Fintype W] [DecidableEq W]
  [Fintype A] [Fintype C] [DecidableEq C] [DecidableEq Z]
  {q d R : ℕ} {G : SimpleGraph V} {w : A → W ↪ V}
  {ρ : Matrix (V → Fin d) (V → Fin d) ℂ} {τ : Matrix (W → Fin q) (W → Fin q) ℂ}
  {e : Fin q × Z ≃ Fin d}

open Tomography

variable {D k m t : ℕ} {H J δ r : ℝ} {σ : Matrix (V → Fin d) (V → Fin d) ℂ}

namespace Coloring

/-- One layer per projector and color. -/
noncomputable def probes (F : Coloring G w C R) (q : ℕ)
    (i : Probe (W → Fin q) × C) : Layer G q R :=
  F.layer i.2 (probe i.1) (Tomography.orthogonal i.1)

theorem mean_error (F : Coloring G w C R) (hτ : HasMarginals e w ρ τ)
    (ψ : EuclideanSpace ℂ (V → Fin q))
    (h : ∀ i, ‖⟪ψ, toEuclideanLin (F.probes q i).data.hamiltonian ψ⟫_ℂ -
      (Sheet.extend e (F.probes q i).data.hamiltonian * ρ).trace‖ ≤ r)
    (ha : 0 < Fintype.card A) :
    traceNorm (mean w ψ - τ) ≤ cost (W → Fin q) * (Fintype.card C * r / Fintype.card A) := by
  apply trace_bound
  intro u
  rw [le_div_iff₀ (by positivity), mul_comm, ← Complex.norm_natCast, ← norm_mul,
    F.error_sum hτ ψ (probe u) (Tomography.orthogonal u)]
  refine (norm_sum_le _ _).trans ?_
  exact (Finset.sum_le_sum (fun c _ ↦ h (u, c))).trans_eq (by simp)

end Coloring

variable [DecidableRel G.Adj] [Finite Z]

omit [DecidableEq C] in
/-- Polynomial-bond pure PEPS for a mean of actual marginals.
The relative density of placements is explicit. The input operator
needs only constant trace accuracy, uniformly in the ambient volume. -/
theorem ground_mean (h : IsGroundReduction k J δ ρ) (hG : G.Connected) (hd : 1 ≤ d)
    (hj : 0 ≤ J) (hδ : 0 < δ) (hH : 0 < H) (he : vonNeumannEntropy ρ h.ps.isHermitian ≤ H * m)
    (hσ : traceNorm (σ - ρ) ≤ 1 / 8) (hc : ∀ z, Bond G D (σ.col z))
    (hv : Fintype.card V ≤ m ^ 2) (F : Coloring G w C R)
    (hτ : HasMarginals e w ρ τ) (ha : 0 < Fintype.card A)
    (ht : FilterScale k R (Fintype.card (Probe (W → Fin q) × C)) J δ t m) :
    let p := Fintype.card (Probe (W → Fin q) × C)
    ∃ ψ : EuclideanSpace ℂ (V → Fin q), ‖ψ‖ = 1 ∧
      Bond G (filterCost V d R ^ p * D) ψ.ofLp ∧
      traceNorm (mean w ψ - τ) ≤ cost (W → Fin q) *
        (Fintype.card C * ((m : ℝ) ^ 2 * countError p t H) / Fintype.card A) := by
  classical
  obtain ⟨ψ, hu, hD, hX⟩ := ground_counts e h hG hd hj hδ hH he hσ hc hv (F.probes q) ht
  exact ⟨ψ, hu, hD, F.mean_error hτ ψ hX ha⟩

end TNLean.PEPS.Approximation.Empirical
