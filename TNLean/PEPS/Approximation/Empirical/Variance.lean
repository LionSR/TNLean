/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Double
import QICLean.Analysis.Norm.MatrixToEuclidean
import Mathlib.Tactic.FieldSimp

/-!
# Gap implies inverse-area variance

Apply the variational gap estimate to the centered empirical mean.
Neither a gap for the patch Hamiltonian nor decay of correlations
is assumed.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.Approximation.Empirical

variable {V K : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {S : K → Finset V} {P : Interaction X S} {s a : ℝ}

variable [Fintype K] {I : Type*} [Fintype I] {T : I → Finset V}
  {Φ : Interaction X T} {J E δ C : ℝ} {m k : ℕ}
  {ψ : EuclideanSpace ℂ (Config X)}

/-- The chain from the full gap to fluctuations in any measured patch. -/
theorem Measurement.variance (hP : Measurement P)
    (hΦ : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E δ)
    (hu : ‖ψ‖ = 1) (he : groundSpace Φ.hamiltonian E = Submodule.span ℂ {ψ})
    {U : Finset V} (hU : ∀ j, S j ⊆ U) (hk : ∀ i, (T i).card ≤ k)
    (hJ : ∀ v, ∑ i ∈ Finset.univ.filter (fun i ↦ v ∈ T i), ‖Φ.term i‖ ≤ J)
    (hc : ⟪ψ, toEuclideanLin (centered P s a) ψ⟫_ℂ = 0) :
    δ * ‖toEuclideanLin (centered P s a) ψ‖ ^ 2 ≤
      2 * (|s| * k) ^ 2 * (U.card * J) := by
  have hψ : ψ ∈ groundSpace Φ.hamiltonian E := he.symm ▸ Submodule.mem_span_singleton_self ψ
  have ho : toEuclideanLin (centered P s a) ψ ∈ (groundSpace Φ.hamiltonian E)ᗮ := by
    rw [he, Submodule.mem_orthogonal_singleton_iff_inner_right, hc]
  have h := gap_mul_norm_sq_le_doubleCommutator hΦ hg (hP.centered_hermitian s a) hψ ho
  have hnorm := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) ψ
    (toEuclideanLin (doubleCommutator Φ.hamiltonian (centered P s a)) ψ))
  rw [hu, one_mul] at hnorm
  have hd := (h.trans hnorm).trans (norm_toEuclideanLin_apply_le _ _)
  rw [hu, mul_one] at hd
  linarith only [hd.trans (hP.double_bound Φ s a hU hk hJ)]

/-- Variance coefficient for inverse-volume scaling by at most `C/m²`. -/
noncomputable def varianceCost (C : ℝ) (k : ℕ) (J δ : ℝ) := 2 * (C * k) ^ 2 * J / δ

theorem Measurement.variance_area (hP : Measurement P)
    (hΦ : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hu : ‖ψ‖ = 1) (he : groundSpace Φ.hamiltonian E = Submodule.span ℂ {ψ})
    {U : Finset V} (hU : ∀ j, S j ⊆ U) (hk : ∀ i, (T i).card ≤ k) (hj : 0 ≤ J)
    (hJ : ∀ v, ∑ i ∈ Finset.univ.filter (fun i ↦ v ∈ T i), ‖Φ.term i‖ ≤ J)
    (hc : ⟪ψ, toEuclideanLin (centered P s a) ψ⟫_ℂ = 0)
    (hm : 0 < m) (hv : U.card ≤ m ^ 2) (hs : |s| ≤ C / (m : ℝ) ^ 2) :
    ‖toEuclideanLin (centered P s a) ψ‖ ^ 2 ≤ varianceCost C k J δ / (m : ℝ) ^ 2 := by
  apply le_of_mul_le_mul_left _ hδ
  refine (hP.variance hΦ hg hu he hU hk hJ hc).trans ?_
  calc
    _ ≤ 2 * (C / (m : ℝ) ^ 2 * k) ^ 2 * ((m : ℝ) ^ 2 * J) := by
      have hv' : (U.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hv
      gcongr
    _ = _ := by unfold varianceCost; field_simp

end TNLean.PEPS.Approximation.Empirical
