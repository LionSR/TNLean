/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.LayerFilter
public import TNLean.PEPS.Approximation.Empirical.Scaled

/-!
# A pure PEPS passing all empirical tests

Combine extraction of a single column with exact tensor operations.
The tests may use different path partitions and need not commute.
Neither positivity nor a purification of the input approximation is needed.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q D R : ℕ}
  {L : List (Matrix (V → Fin q) (V → Fin q) ℂ)} {σ ρ : Matrix (V → Fin q) (V → Fin q) ℂ}

/-- A scalar affine function of the count in a partition into short
paths. Zero blocks can account for any unused sites. -/
def IsLayer (G : SimpleGraph V) (R : ℕ) (Y : Matrix (V → Fin q) (V → Fin q) ℂ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (T : PathPartition G K) (P : Blocks T q) (s a : ℂ),
    (∀ k, T.size k ≤ R) ∧ (∀ k, P k * P k = P k) ∧
    Y = s • (∑ k, term T P k) - a • 1

theorem IsLayer.filter {Y : Matrix (V → Fin q) (V → Fin q) ℂ}
    (h : IsLayer G R Y) (hG : G.Connected) (hq : 1 ≤ q) (d : ℕ) :
    OperatorBond G (filterCost V q R) (attenuate Y d) := by
  obtain ⟨K, hK, T, P, s, a, hR, hp, rfl⟩ := h
  exact filter_bond T hG hq hR P hp s a d

theorem column_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (z : ι) :
    (column M z).ofLp = M.col z := by
  change M *ᵥ (EuclideanSpace.single z (1 : ℂ)).ofLp = _
  rw [PiLp.ofLp_single, mulVec_single_one]

/-- Exact implementation of all filters on a fixed column. -/
theorem filtered_bond (hG : G.Connected) (hq : 1 ≤ q) (hl : ∀ A ∈ L, IsLayer G R A)
    (z : V → Fin q) (hz : Bond G D (σ.col z)) (d : ℕ) :
    Bond G (filterCost V q R ^ L.length * D) (column (batch L d * σ) z).ofLp := by
  rw [column_ofLp]
  induction L with
  | nil => simpa [batch] using hz
  | cons A L ih =>
    have h := ((hl A List.mem_cons_self).filter hG hq d).act
      (ih (fun X hX ↦ hl X (List.mem_cons_of_mem _ hX)))
    rw [List.length_cons, pow_succ', mul_assoc, batch_cons, Matrix.mul_assoc]
    exact h

variable {H B V₀ : ℝ} {m t : ℕ}

/-- One pure PEPS, simultaneously accurate for a fixed list of
possibly incompatible tests. The bond depends polynomially on volume
for bounded path length, physical dimension and number of tests. -/
theorem Tests.pure (h : Tests L (B / (m : ℝ) ^ 2)) (hG : G.Connected) (hq : 1 ≤ q)
    (hl : ∀ A ∈ L, IsLayer G R A) (hρ : ρ.PosSemidef) (hu : ρ.trace = 1)
    (hH : 0 < H) (he : vonNeumannEntropy ρ hρ.isHermitian ≤ H * m)
    (hσ : traceNorm (σ - ρ) ≤ 1 / 8) (hc : ∀ z, Bond G D (σ.col z)) (hV : 0 ≤ V₀)
    (hv : ∀ A ∈ L, (A ^ 2 * ρ).trace.re ≤ V₀ / (m : ℝ) ^ 2)
    (ht : 1 ≤ t) (hm : t ^ 4 ≤ m) (hb : 2 * L.length * B ≤ t)
    (hw : 8 * L.length * √V₀ ≤ t) (hn : 16 * L.length ≤ t ^ 2) :
    ∃ v : EuclideanSpace ℂ (V → Fin q), v ≠ 0 ∧
      Bond G (filterCost V q R ^ L.length * D) v.ofLp ∧
      ∀ A ∈ L, ‖toEuclideanLin A v‖ ≤ 3 * ((2 * H + 1) / t) * ‖v‖ := by
  obtain ⟨z, hz, hA⟩ := h.scaled hρ hu hH he hσ hV hv ht hm hb hw hn
  exact ⟨_, hz, filtered_bond hG hq hl z (hc z) _, hA⟩

end TNLean.PEPS.Approximation.Empirical
