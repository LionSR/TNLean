/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Chain.Interval
public import QICLean.Channel.Choi.Rectangular
public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
public import QICLean.Channel.TransferMatrix.Basic
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousDoeblin
import QICLean.Channel.FixedPoint.Stationary.WindowMinorization
import QICLean.Channel.KrausMap.ChoiResidual
import TNLean.MPS.Preparation.Inhomogeneous.VaryingReferencePreparation
import QICLean.Analysis.Norm.UnitNormalizationDistance
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.KrausMap.KrausMap
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import TNLean.MPS.Tensor.Chain.BlockTensor
import QICLean.Kraus.Transfer

/-!
# Ordered mixing from actual fixed-window minorization

A fixed-width minorization of actual ordered windows yields quantitative convergence towards
site-dependent density resets. Compatible densities are obtained from a whole-ring stationary
density and propagated backwards through suffixes. The minorizing densities themselves need
not be stationary, common, or faithful. Only nonwrapping windows in the selected cut occur.

**Scope restriction (local minorization):** this is an additional quantitative sufficient
condition for arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS", not a
consequence of its qualitative finite-correlation definition. See
`docs/paper-gaps/mswc24_inhomogeneous_scope.tex`. Bond spaces are
square with a fixed dimension; rectangular bonds are not covered here.

## References

* Wolf, *Quantum Channels & Operations*, Theorems 6.11 and 8.17, and Eq. (8.86).
* arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS".

## Physical preparation from a local window criterion

Trace-preserving actual site tensors and a uniform Choi minorization on every fixed-width
nonwrapping window imply eventual physical logarithmic-depth preparation. The reference
densities and global mixing rate are derived rather than supplied. The window minorizers
may vary with the ring and position and may be singular.

### References

* arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS".
* Wolf, *Quantum Channels & Operations*, Theorem 8.17 and Eq. (8.86) (the local Choi criterion).
-/

@[expose] public section

section

open Matrix MPSTensor
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace MPSPreparation

/-- A trace-preserving tensor chain has compatible density matrices at its cuts. The cut
at `N` equals the cut at zero, and each actual nonwrapping interval transports its right
endpoint density to its left endpoint density. No faithful stationary state is required. -/
theorem exists_compatible_density_family {d D N : ℕ} [NeZero D]
    (A : MPSChainTensor (Fin d) (Fin D) N)
    (htp : ∀ i, IsTracePreservingMap (Kraus.mapLM (A i))) :
    ∃ σ : ℕ → Matrix (Fin D) (Fin D) ℂ,
      (∀ i, (σ i).PosSemidef ∧ (σ i).trace = 1) ∧ σ N = σ 0 ∧
      ∀ a n (h : a + n ≤ N),
        Kraus.mapLM (MPSChainTensor.eval (A.interval a n h)) (σ (a + n)) = σ a := by
  classical
  obtain ⟨σ, hσ, hcyc, htr⟩ := Matrix.exists_compatible_channelInterval_densities
    (D := fun _ => D) (fun i => if hi : i < N then Kraus.mapLM (A ⟨i, hi⟩) else LinearMap.id)
    N (Nat.pos_of_ne_zero (NeZero.ne D)) rfl
    (fun i hi => by simpa only [dite_eq_left hi] using
      (⟨Kraus.isCPMap_mapLM _, htp _⟩ : IsChannel (Kraus.mapLM (A ⟨i, hi⟩))))
  refine ⟨fun a => if h : a ≤ N then σ a h else σ 0 (Nat.zero_le N),
    fun a => by dsimp only; split_ifs <;> exact hσ _ _, ?_, fun a n h => ?_⟩
  · simp only [le_rfl, Nat.zero_le, dite_true, hcyc]
    ext x y
    simp [Matrix.equivReindexMap]
  · simp only [h, (Nat.le_add_right a n).trans h, dite_true]
    rw [MPSChainTensor.transferMap_interval_eq_channelInterval]
    exact htr a (a + n) (Nat.le_add_right a n) h

/-- A fixed-width Choi minorization of each actual nonwrapping window bounds the whole
chain Gram error by the number of complete windows. The final shorter block uses only
trace preservation and complete positivity. Window-dependent minorizers are allowed. -/
theorem norm_gram_block_sub_transport_le_of_window_domination
    {d D N : ℕ} (A : MPSChainTensor (Fin d) (Fin D) N) (s : ℕ) (δ : ℝ)
    (htp : ∀ i, IsTracePreservingMap (Kraus.mapLM (A i)))
    (hwindow : ∀ a (ha : a + s ≤ N), ∃ τ : Matrix (Fin D) (Fin D) ℂ,
      τ.PosSemidef ∧ τ.trace = 1 ∧
      ChoiRectangular.choiMatrix (Kraus.mapLM
        (MPSChainTensor.eval (A.interval a s ha))) ≥
          ((δ : ℂ) / D) • (τ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)))
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    ‖(physicalMatrix (MPSChainTensor.eval A))ᴴ *
        physicalMatrix (MPSChainTensor.eval A) -
      (Kraus.mapLM (MPSChainTensor.eval A) ρ)ᵀ ⊗ₖ
        (1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ 2 * D * (1 - δ) ^ (N / s) := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simpa using norm_gram_sub_transport_le_of_residual A _ 1 (Kraus.isCPMap_mapLM _)
      (fun X => by rw [MPSChainTensor.trace_transferMap_eval A htp X, Complex.ofReal_one,
        one_mul]) (fun _ _ => rfl) ρ hρ hρtr
  have := Matrix.neZero_of_trace_eq_one hρtr
  have hwhole := MPSChainTensor.transferMap_interval_eq_channelInterval A 0 N (by omega)
  rw [show A.interval 0 N (by omega) = A from funext fun i => by
    simp [MPSChainTensor.interval]] at hwhole
  obtain ⟨Q, hQ, hQtr, hQzero⟩ := Matrix.exists_channelInterval_residual_of_window_domination
    (D := fun _ => D) (fun i => if hi : i < N then Kraus.mapLM (A ⟨i, hi⟩) else LinearMap.id)
    N s hs δ (fun _ _ => Nat.pos_of_ne_zero (NeZero.ne D))
    (fun i hi => by simpa only [dite_eq_left hi] using
      (⟨Kraus.isCPMap_mapLM _, htp _⟩ : IsChannel (Kraus.mapLM (A ⟨i, hi⟩))))
    (fun a ha => by
      rw [← MPSChainTensor.transferMap_interval_eq_channelInterval A a s ha]
      exact hwindow a ha) 0 (0 + N) (Nat.le_add_right 0 N) (by omega)
  rw [Nat.zero_add, Nat.sub_zero] at hQtr
  exact norm_gram_sub_transport_le_of_residual A Q _ hQ hQtr
    (fun X hX => by rw [hwhole]; exact hQzero X hX) ρ hρ hρtr

/-- Uniform actual-window minorization produces compatible reset references and a
transfer-matrix rate. The prefactor is fixed by `D` before the physical dimension, chain,
window width, minorization strength, and reference family are chosen. -/
theorem exists_norm_transferMatrix_interval_sub_le_of_window_domination
    (D : ℕ) [NeZero D] :
    ∃ K : ℝ, 0 < K ∧ ∀ {d N : ℕ} (A : MPSChainTensor (Fin d) (Fin D) N)
      (s : ℕ), 0 < s → ∀ δ : ℝ,
      (∀ i, IsTracePreservingMap (Kraus.mapLM (A i))) →
      (∀ a (ha : a + s ≤ N), ∃ τ : Matrix (Fin D) (Fin D) ℂ,
        τ.PosSemidef ∧ τ.trace = 1 ∧
        ChoiRectangular.choiMatrix (Kraus.mapLM
          (MPSChainTensor.eval (A.interval a s ha))) ≥
            ((δ : ℂ) / D) • (τ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ))) →
      ∃ σ : ℕ → Matrix (Fin D) (Fin D) ℂ,
        (∀ i, (σ i).PosSemidef ∧ (σ i).trace = 1) ∧ σ N = σ 0 ∧
        ∀ a n (h : a + n ≤ N),
        ‖transferMatrix (Kraus.mapLM (MPSChainTensor.eval (A.interval a n h))) -
          transferMatrix (Kraus.mapLM (fixedPointTensor (σ a)))‖ ≤
            K * (1 - δ) ^ (n / s) := by
  obtain ⟨Kr, hKr, hconv⟩ := exists_norm_gram_transferMatrix_sub_le D
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  refine ⟨Kr * (2 * D), by positivity, fun {d N} A s hs δ htp hwindow => ?_⟩
  obtain ⟨σ, hσ, hcyc, htransport⟩ := exists_compatible_density_family A htp
  refine ⟨σ, hσ, hcyc, fun a n h => ?_⟩
  let B := A.interval a n h
  have hBtp : ∀ i, IsTracePreservingMap (Kraus.mapLM (B i)) := fun i => htp _
  have hBwindow : ∀ b (hb : b + s ≤ n), ∃ τ : Matrix (Fin D) (Fin D) ℂ,
      τ.PosSemidef ∧ τ.trace = 1 ∧
      ChoiRectangular.choiMatrix (Kraus.mapLM
        (MPSChainTensor.eval (B.interval b s hb))) ≥
          ((δ : ℂ) / D) • (τ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) := by
    intro b hb
    dsimp only [B]
    rw [MPSChainTensor.interval_interval]
    exact hwindow (a + b) (by omega)
  have hg := norm_gram_block_sub_transport_le_of_window_domination B s δ hBtp
    hBwindow (σ (a + n)) (hσ _).1 (hσ _).2
  change ‖(physicalMatrix (MPSChainTensor.eval B))ᴴ *
      physicalMatrix (MPSChainTensor.eval B) -
      (Kraus.mapLM (MPSChainTensor.eval (A.interval a n h)) (σ (a + n)))ᵀ ⊗ₖ
        (1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ _ at hg
  rw [htransport] at hg
  exact (hconv (MPSChainTensor.eval B) (σ a) (hσ a).1).2.trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hg hKr.le)

end MPSPreparation

end

section

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Kronecker
  Matrix.Norms.L2Operator

namespace MPSPreparation

/-- A fixed-width local Choi minorization criterion gives eventual physical logarithmic-depth
preparation of the original tensor family. Actual sites preserve trace, and every actual
nonwrapping window of `s ≥ 1` sites has normalized Choi matrix at least `(η/D) (τ ⊗ I)` for
some density matrix `τ`. The density may depend on the ring and window and may be singular.
For `η > 0`, the actual window at length `s` forces `η ≤ 1`; compatible references and
uniform ordered mixing are derived internally.

The cutoff is at least `s`. No cyclic-wrap window, supplied global rate, common stationary
state, faithful reference, or short-ring nonzero premise is required. The endpoint `η = 1`
is handled by weakening to `η/2` before taking a logarithm. -/
theorem exists_isPreparedInDepth_inhomogeneous_le_log_eventually_of_window_domination
    (d D : ℕ) (hd : 0 < d) (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    (s : ℕ) (hs : 0 < s) {η : ℝ} (hη : 0 < η)
    (htp : ∀ (N : ℕ) (i : Fin N), IsTracePreservingMap (Kraus.mapLM (A N i)))
    (hwindow : ∀ (N a : ℕ) (ha : a + s ≤ N), ∃ τ : Matrix (Fin D) (Fin D) ℂ,
      τ.PosSemidef ∧ τ.trace = 1 ∧
      ChoiRectangular.choiMatrix (Kraus.mapLM
        (MPSChainTensor.eval ((A N).interval a s ha))) ≥
          ((η : ℂ) / D) • (τ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ))) :
    ∃ N₀ : ℕ, s ≤ N₀ ∧ ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ C * Real.log (N / ε) ∧
        IsPreparedInDepth (Geometry.ring N) T (fun x => ψ x) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)⟫_ℂ‖ ≤ ε := by
  obtain ⟨τ₀, -, hτ₀tr, -⟩ := hwindow s 0 (by omega)
  have := Matrix.neZero_of_trace_eq_one hτ₀tr
  obtain ⟨N₀, hN₀, C, hC⟩ :=
    exists_isPreparedInDepth_le_log_eventually_of_rectangular_window_domination d D hd
      (fun N => VaryingBondChain.ofChain (A N)) s hs hη
      (fun _ _ _ => Nat.pos_of_ne_zero (NeZero.ne D))
      (fun N _ i => ⟨Kraus.isCPMap_mapLM _, htp N i⟩) fun N _ a ha => by
        rw [VaryingBondChain.channelInterval_siteTransferAt_ofChain (A N) a s ha]
        exact hwindow N a ha
  refine ⟨N₀, hN₀, C, fun ε hε hε1 N _ hN => ?_⟩
  simpa only [VaryingBondChain.state_eq_chainState, VaryingBondChain.zeroPad_ofChain] using
    hC ε hε hε1 N hN

end MPSPreparation

end
