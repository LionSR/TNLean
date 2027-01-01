/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Universal
public import TNLean.PEPS.Approximation.Projection.Target

/-!
# One repeated pure tensor near any given cluster point

This is the accumulation-point target in Titov, PC-12187, §1.
The only ground-state property needed here is translation symmetry
of the prescribed marginal. The bond bound holds for any accumulation
point, with the same constants and possibly different tensors.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection


open Filter Topology

variable {q k r : ℕ} {W : Type} [Fintype W] [DecidableEq W] {w : W ↪ Point r}
    {Ω : Family q} {ρ : Density W q} {ε : ℝ}

/-- No gap or quantitative convergence hypothesis. The accumulation
point is specified before choosing the tensor. -/
theorem of_cluster (hq : 2 ≤ q) (hr : 0 < r) (hu : ∀ᶠ n in atTop, ‖Ω n‖ = 1)
    (hs : ∀ᶠ n in atTop, ∀ h : r ≤ n + 3, ∀ v,
      marginal (Window.atSite w h v) (Ω n) = marginal (Window.atSite w h 0) (Ω n))
    (hc : MapClusterPt ρ atTop (observation w Ω (fun _ ↦ 0))) (hε : 0 < ε) :
    ∃ a : Entry (snakeBond q r (patchSide r (Fintype.card W) ε)) q,
      ∃ τ, a.Realizes w τ ∧ traceNorm (τ - ρ) ≤ ε := by
  have hρ : traceNorm ρ = 1 := by
    change traceNorm ρ ∈ ({1} : Set ℝ)
    apply isClosed_singleton.mem_of_mapClusterPt
      (hc.continuousAt_comp continuous_traceNorm.continuousAt)
    filter_upwards [hu, eventually_ge_atTop r] with n hn hr
    simp only [Function.comp_apply, observation, dite_eq_left (by omega : r ≤ n + 3),
      Set.mem_singleton_iff]
    exact traceNorm_marginal _ hn
  refine universal (w := w) (Ω := Ω) hq hr hρ (fun δ hd ↦ ?_) hε
  have ht : Tendsto (fun x : Density W q ↦ traceNorm (x - ρ)) (𝓝 ρ) (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, sub_self, traceNorm_zero] using
      (continuous_traceNorm.tendsto _).comp
        ((tendsto_id : Tendsto id (𝓝 ρ) (𝓝 ρ)).sub_const ρ)
  refine ((hc.frequently (ht.eventually (gt_mem_nhds hd))).and_eventually (hu.and hs)).mono ?_
  rintro n ⟨hn, hu, hs⟩
  refine ⟨hu, fun h v ↦ ?_⟩
  rw [hs h v]
  simp only [observation, dite_eq_left h] at hn
  exact hn.le

/-- Specialization to one fixed interaction with a unique gapped
ground line on all sufficiently large square tori. -/
theorem GappedFamily.cluster {h : Density (Point k) q} {Δ : ℝ} (hg : GappedFamily h Δ Ω)
    (hq : 2 ≤ q) (hr : 0 < r)
    (hc : MapClusterPt ρ atTop (observation w Ω (fun _ ↦ 0))) (hε : 0 < ε) :
    ∃ a : Entry (snakeBond q r (patchSide r (Fintype.card W) ε)) q,
      ∃ τ, a.Realizes w τ ∧ traceNorm (τ - ρ) ≤ ε := by
  apply of_cluster hq hr _ _ hc hε
  · filter_upwards [hg, eventually_ge_atTop k] with n hn hk
    exact (hn (by omega)).1
  · filter_upwards [hg, eventually_ge_atTop k] with n hn hk
    exact fun h v ↦ (hn (by omega)).homogeneous w h v 0

end TNLean.PEPS.Approximation.Projection
