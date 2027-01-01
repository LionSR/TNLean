/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.GroundColumn

/-!
# Parameters of the reduced-state extraction

The source volume is existential and does not enter the cost. The
accuracy threshold depends on the number and size of the projector
layers, local strength, interaction size and gap.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {W : Type} [Fintype W] [LinearOrder W]
  {G : SimpleGraph W} {q R m : ℕ} {ρ : Matrix (W → Fin q) (W → Fin q) ℂ}

variable {k p t : ℕ} {J δ : ℝ}

/-- A marginal of a unique, gapped ground state in an arbitrary finite
ambient volume. The interaction has arity at most `k` and sitewise
strength at most `J`. -/
def IsGroundReduction (k : ℕ) (J δ : ℝ) (ρ : Matrix (W → Fin q) (W → Fin q) ℂ) : Prop :=
  ∃ (V I : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype I) (w : W ↪ V)
      (T : I → Finset V) (Φ : Interaction (Qudits V q) T)
      (ψ : EuclideanSpace ℂ (V → Fin q)) (E : ℝ),
    Φ.hamiltonian.IsHermitian ∧ IsGapped Φ.hamiltonian E δ ∧ ‖ψ‖ = 1 ∧
    groundSpace Φ.hamiltonian E = Submodule.span ℂ {ψ} ∧ (∀ i, (T i).card ≤ k) ∧
    (∀ v, ∑ i ∈ Finset.univ.filter (fun i ↦ v ∈ T i), ‖Φ.term i‖ ≤ J) ∧
    ρ = (regionState (X := Qudits V q) ψ (Finset.univ.map w)).submatrix
      (windowConfigEquiv (X := Qudits V q) w) (windowConfigEquiv (X := Qudits V q) w)

omit [LinearOrder W] in
theorem IsGroundReduction.ps (h : IsGroundReduction k J δ ρ) : ρ.PosSemidef := by
  obtain ⟨V, I, fV, dV, fI, w, T, Φ, ψ, E, -, -, -, -, -, -, rfl⟩ := h
  exact (regionState_posSemidef ..).submatrix _

/-- Sufficient scalar conditions for inverse accuracy `t`. -/
structure FilterScale (k R p : ℕ) (J δ : ℝ) (t m : ℕ) : Prop where
  positive : 1 ≤ t
  side : t ^ 4 ≤ m
  shift : 2 * p * R ≤ t
  loss : 8 * p * √(varianceCost 1 k J δ) ≤ t
  tail : 16 * p ≤ t ^ 2

theorem filterScale_eventually (k R p : ℕ) (J δ : ℝ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ m ≥ t ^ 4, FilterScale k R p J δ t m := by
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * p * √(varianceCost 1 k J δ))
  refine ⟨1 + n + 2 * p * R + 16 * p, fun t ht m hm ↦ ⟨by omega, hm, by omega, ?_, ?_⟩⟩
  · exact hn.le.trans (Nat.cast_le.mpr (by omega))
  · exact (show 16 * p ≤ t by omega).trans (Nat.le_self_pow (by decide) t)

variable [DecidableRel G.Adj] {D : ℕ} {H : ℝ} {σ : Matrix (W → Fin q) (W → Fin q) ℂ}

theorem IsGroundReduction.column {B : Type} [Fintype B]
    (h : IsGroundReduction k J δ ρ) (hG : G.Connected) (hq : 1 ≤ q)
    (hj : 0 ≤ J) (hδ : 0 < δ) (hH : 0 < H) (he : vonNeumannEntropy ρ h.ps.isHermitian ≤ H * m)
    (hσ : traceNorm (σ - ρ) ≤ 1 / 8) (hc : ∀ z, Bond G D (σ.col z))
    (hv : Fintype.card W ≤ m ^ 2) (X : B → Layer G q R)
    (ht : FilterScale k R (Fintype.card B) J δ t m) :
    ∃ v : EuclideanSpace ℂ (W → Fin q), v ≠ 0 ∧
      Bond G (filterCost W q R ^ Fintype.card B * D) v.ofLp ∧
      ∀ i, ‖toEuclideanLin ((X i).test m ρ) v‖ ≤ 3 * ((2 * H + 1) / t) * ‖v‖ := by
  have hp := h.ps
  obtain ⟨V, I, fV, dV, fI, w, T, Φ, ψ, E, hΦ, hg, hu, hψ, hk, hJ, hρ⟩ := h
  obtain ⟨v, hv', hD, hx⟩ := ground_column w (Finset.univ.toList.map X) hG hq hΦ hg hδ hu
    hψ hk hj hJ hρ hp hH he hσ hc ht.positive ht.side hv (by simpa using ht.shift)
    (by simpa using ht.loss) (by simpa using ht.tail)
  exact ⟨v, hv', by simpa using hD, fun i ↦ hx _ (List.mem_map_of_mem (by simp))⟩

end TNLean.PEPS.Approximation.Empirical
