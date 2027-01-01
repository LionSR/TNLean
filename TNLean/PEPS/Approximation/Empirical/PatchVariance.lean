/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Variance
public import QICLean.ManyBody.Sites.RegionState
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Fluctuations of a reduced state

A local measurement on the patch lifts to a disjoint measurement on
the full sample. Apply the gap estimate there, retaining the patch area
in the numerator. No dependence on the ambient volume remains.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.Approximation.Empirical

variable {V W : Type} {K : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {S : K → Finset W} {P : Interaction (Qudits W q) S} (w : W ↪ V)
  {ψ : EuclideanSpace ℂ (V → Fin q)} {ρ : Matrix (W → Fin q) (W → Fin q) ℂ}

/-- Embed a measurement on the patch without introducing new terms. -/
noncomputable def embed (P : Interaction (Qudits W q) S) :
    Interaction (Qudits V q) (fun i ↦ (S i).map w) where
  term i := placeAlong (X := Qudits V q) w (P.term i)
  mem i := placeAlong_mem_supportedOperators_map w (P.mem i)

theorem Measurement.embed (hP : Measurement P) : Measurement (Empirical.embed w P) where
  disjoint i j hij := (Finset.disjoint_map w).mpr (hP.disjoint i j hij)
  hermitian i := isHermitian_placeAlong (X := Qudits V q) w (hP.hermitian i)
  norm i := (norm_placeAlong_le (X := Qudits V q) w (P.term i)).trans (hP.norm i)

/-- Pair a patch observable with the QICLean regional state in patch coordinates. -/
theorem patch_trace
    (hρ : ρ = (regionState (X := Qudits V q) ψ (Finset.univ.map w)).submatrix
      (windowConfigEquiv (X := Qudits V q) w) (windowConfigEquiv (X := Qudits V q) w))
    (A : Matrix (W → Fin q) (W → Fin q) ℂ) :
    (A * ρ).trace = ⟪ψ, toEuclideanLin (placeAlong (X := Qudits V q) w A) ψ⟫_ℂ := by
  rw [trace_mul_comm, hρ]
  exact trace_regionState_submatrix_mul (X := Qudits V q)
    (windowConfigEquiv (X := Qudits V q) w).symm ψ A

variable [Fintype K]

theorem embed_centered (P : Interaction (Qudits W q) S) (s a : ℝ) :
    placeAlong (X := Qudits V q) w (centered P s a) = centered (embed w P) s a := by
  simp only [centered, ← Complex.coe_smul, placeAlong_sub, placeAlong_smul, placeAlong_one,
    placeAlong_sum, embed]

variable {I : Type*} [Fintype I] {T : I → Finset V}
  {Φ : Interaction (Qudits V q) T} {J E δ C s a : ℝ} {m k : ℕ}

/-- Inverse-area bound for centered patch measurements in a unique gapped sample. -/
theorem Measurement.patch_variance (hP : Measurement P)
    (hΦ : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hu : ‖ψ‖ = 1) (he : groundSpace Φ.hamiltonian E = Submodule.span ℂ {ψ})
    (hk : ∀ i, (T i).card ≤ k) (hj : 0 ≤ J)
    (hJ : ∀ v, ∑ i ∈ Finset.univ.filter (fun i ↦ v ∈ T i), ‖Φ.term i‖ ≤ J)
    (hρ : ρ = (regionState (X := Qudits V q) ψ (Finset.univ.map w)).submatrix
      (windowConfigEquiv (X := Qudits V q) w) (windowConfigEquiv (X := Qudits V q) w))
    (hc : (centered P s a * ρ).trace = 0)
    (hm : 0 < m) (hv : Fintype.card W ≤ m ^ 2) (hs : |s| ≤ C / (m : ℝ) ^ 2) :
    (centered P s a ^ 2 * ρ).trace.re ≤ varianceCost C k J δ / (m : ℝ) ^ 2 := by
  rw [patch_trace w hρ, embed_centered] at hc
  rw [patch_trace w hρ, placeAlong_pow, embed_centered, sq, toEuclideanLin_mul_apply,
    ← (isSymmetric_toEuclideanLin_iff.mpr ((hP.embed w).centered_hermitian s a)) ψ,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact (hP.embed w).variance_area hΦ hg hδ hu he
    (U := Finset.univ.map w) (fun i ↦ Finset.map_subset_map.mpr (Finset.subset_univ _))
    hk hj hJ hc hm (by simpa using hv) hs

end TNLean.PEPS.Approximation.Empirical
