/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.AreaLaw.MixedProjector.BandFilter
public import TNLean.MPS.AreaLaw.MixedProjector.ProjectionError
public import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.Spectral.Filter.ChebyshevSpectralProjector

/-!
# From the clipped low cluster to the original projector

We pay separately for rotation of the low space and the scalar filtering
error. The polynomial need only approximate the original projector at one
scale. It need not fix the original ground space.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.MixedProjector

open Polynomial

/-- A polynomial of the clipped operator `B` approximates the projection onto
the original space `G` in operator norm. The two spaces may be different. -/
theorem exists_clipped_approximation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Matrix ι ι ℂ)
    (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    {g E : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hE : 0 ≤ E)
    {k : ℕ} (hk : UsefulScale g k)
    (hB : ‖B‖ ≤ 3 * (k : ℝ) ^ 4 + 4 * ((k ^ 3 : ℕ) : ℝ))
    (he : ∀ j, toEuclideanCLM (𝕜 := ℂ) B (v j) = (lam j : ℂ) • v j)
    (hgap : ∀ j, lam j ≤ E + g / 10 ∨ E + 9 * g / 10 ≤ lam j)
    (hband : ∀ j, lam j ≤ E + g / 10 → |lam j - E| ≤ scaleError g k ^ 4 * g / 1000000)
    (hTG : Submodule.IsCloseTo (scaleError g k ^ 4 / 200 : ℝ)
      (Submodule.spectralSpanLE v lam (E + g / 10)) G)
    (hGT : Submodule.IsCloseTo (scaleError g k ^ 4 / 200 : ℝ)
      G (Submodule.spectralSpanLE v lam (E + g / 10))) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ (k ^ 3) ^ 2 ∧
      ‖G.starProjectionMatrix - aeval B Q‖ ≤ scaleError g k := by
  let T := Submodule.spectralSpanLE v lam (E + g / 10)
  let s := scaleError g k
  obtain ⟨p, hp, hl, hh⟩ := exists_band_filter hg hg' hE hk
  let Q := p.map (algebraMap ℝ ℂ)
  have hQ : Q.natDegree ≤ (k ^ 3) ^ 2 := by simpa [Q, natDegree_map] using hp
  refine ⟨Q, hQ, ?_⟩
  let f := toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have hu (j : ι) : lam j ≤ ‖B‖ := by
    have h := (f B).le_opNorm (v j)
    change ‖toEuclideanCLM (𝕜 := ℂ) B (v j)‖ ≤ ‖B‖ * ‖v j‖ at h
    rw [he, norm_smul, v.norm_eq_one, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have htot : ‖T.starProjection - aeval (f B) Q‖ ≤ s ^ 2 := by
    refine norm_filter_sub_projection_le v lam (E + g / 10) _ (fun x ↦ p.eval x)
      (fun j ↦ ContinuousLinearMap.aeval_map_apply_of_apply_eq_smul (f B) (he j) p)
      (sq_nonneg _) (fun j hj ↦ hl _ (hband j hj)) ?_
    exact fun j hj ↦ hh _ ((hgap j).resolve_left hj.not_ge) ((hu j).trans hB)
  have hrot : ‖G.starProjection - T.starProjection‖ ≤ 2 * s ^ 2 :=
    projection_distance_le hGT hTG (sq_nonneg _) (by
      change s ^ 4 / 200 ≤ (s ^ 2) ^ 2
      linarith [show 0 ≤ s ^ 4 by positivity])
  have hP : f G.starProjectionMatrix = G.starProjection := by
    apply ContinuousLinearMap.coe_injective
    exact G.toEuclideanLin_starProjectionMatrix
  change ‖f (G.starProjectionMatrix - aeval B Q)‖ ≤ s
  rw [map_sub, hP, ← aeval_algHom_apply]
  have hs : 0 < s := Real.exp_pos _
  refine (norm_sub_le_norm_sub_add_norm_sub _ T.starProjection _).trans ?_
  nlinarith [show s ≤ 1 / 4 from hk.2.1]

end TNLean.MPS.AreaLaw.MixedProjector
