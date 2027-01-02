/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.LayerTests

/-!
# From a coarse operator approximation to one accurate pure PEPS

The source can be much larger than the patch. The assumptions charge
the entropy and input bond to the patch and use the spectral gap only
on the source. The observables are explicit local projector layers.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {W : Type} [Fintype W] [LinearOrder W]
  {G : SimpleGraph W} {q R m : ℕ} {ρ : Matrix (W → Fin q) (W → Fin q) ℂ}

variable [DecidableRel G.Adj] {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
  {T : I → Finset V} {Φ : Interaction (Qudits V q) T}
  {ψ : EuclideanSpace ℂ (V → Fin q)} {σ : Matrix (W → Fin q) (W → Fin q) ℂ}
  {k D t : ℕ} {E J δ H : ℝ}

/-- Simultaneous fluctuations in a single pure PEPS. There is no rate
of convergence in the ambient volume among the hypotheses. -/
theorem ground_column (w : W ↪ V) (layers : List (Layer G q R))
    (hG : G.Connected) (hq : 1 ≤ q) (hΦ : Φ.hamiltonian.IsHermitian)
    (hg : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hu : ‖ψ‖ = 1) (he : groundSpace Φ.hamiltonian E = Submodule.span ℂ {ψ})
    (hk : ∀ i, (T i).card ≤ k) (hj : 0 ≤ J)
    (hJ : ∀ v, ∑ i ∈ Finset.univ.filter (fun i ↦ v ∈ T i), ‖Φ.term i‖ ≤ J)
    (hρ : ρ = (regionState (X := Qudits V q) ψ (Finset.univ.map w)).submatrix
      (windowConfigEquiv (X := Qudits V q) w) (windowConfigEquiv (X := Qudits V q) w))
    (hps : ρ.PosSemidef) (hH : 0 < H) (hS : vonNeumannEntropy ρ hps.isHermitian ≤ H * m)
    (hσ : traceNorm (σ - ρ) ≤ 1 / 8) (hc : ∀ z, Bond G D (σ.col z))
    (ht : 1 ≤ t) (hm : t ^ 4 ≤ m) (hv : Fintype.card W ≤ m ^ 2)
    (hb : 2 * layers.length * R ≤ t)
    (hw : 8 * layers.length * √(varianceCost 1 k J δ) ≤ t) (hn : 16 * layers.length ≤ t ^ 2) :
    ∃ v : EuclideanSpace ℂ (W → Fin q), v ≠ 0 ∧
      Bond G (filterCost W q R ^ layers.length * D) v.ofLp ∧
      ∀ L ∈ layers, ‖toEuclideanLin (L.test m ρ) v‖ ≤ 3 * ((2 * H + 1) / t) * ‖v‖ := by
  have htρ : ρ.trace = 1 := by
    rw [hρ, trace_submatrix_equiv, trace_regionState_eq_one hu]
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  let L := layers.map fun l ↦ l.test m ρ
  have hl : ∀ A ∈ L, IsLayer G R A := by
    intro A hA
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hA
    exact l.isLayer _ _
  have hvar : ∀ A ∈ L, (A ^ 2 * ρ).trace.re ≤ varianceCost 1 k J δ / (m : ℝ) ^ 2 := by
    intro A hA
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hA
    exact l.measurement.patch_variance w hΦ hg hδ hu he hk hj hJ hρ
      (l.test_centered m hps.isHermitian htρ) hm' hv (Layer.rate_le m)
  obtain ⟨v, hne, hD, h⟩ := (Layer.tests layers hps htρ hm' hv).pure hG hq hl hps htρ hH hS
    hσ hc (by unfold varianceCost; positivity) hvar ht hm
    (by rw [List.length_map]; exact_mod_cast hb) (by simpa using hw) (by simpa using hn)
  rw [List.length_map] at hD
  exact ⟨v, hne, hD, fun l hL ↦ h _ (List.mem_map_of_mem hL)⟩

end TNLean.PEPS.Approximation.Empirical
