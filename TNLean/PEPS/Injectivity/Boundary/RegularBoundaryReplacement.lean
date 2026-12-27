/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryCover
public import QICLean.Channel.Entanglement.ReverseBlockCriterion
public import QICLean.Channel.KrausMap.SupportCompletion

/-!
# Independent replacement noise on the regular boundary

A nonidentity translation has zero trace. Each independent local replacement
therefore scales that full product by the local survival probability. The
identity term is fixed, even with a different probability at each site.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 6.9 (virtual boundary).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Finset Matrix PermutationRepresentation

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- With probability `p` discard a single register and prepare the uniform state. -/
def replaceSite (G : Type*) [Fintype G] [DecidableEq G] (p : ℝ) :
    Matrix G G ℂ →ₗ[ℂ] Matrix G G ℂ :=
  ((1 - p : ℝ) : ℂ) • LinearMap.id + (p : ℂ) • tracePrepareMap (mixed G)

omit [Group G] in
theorem replaceSite_isChannel [Nonempty G] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsChannel (replaceSite G p) := by
  refine ⟨(isCPMap_id.smul_nonneg (sub_nonneg.mpr hp')).add
    ((tracePrepareMap_isChannel _ mixed_posSemidef trace_mixed).cp.smul_nonneg hp), ?_⟩
  intro X
  simp [replaceSite, tracePrepareMap_apply, trace_mixed]
  ring

private theorem replaceSite_regular (p : ℝ) {g : G} (hg : g ≠ 1) :
    replaceSite G p (permOp (regular G) g) = ((1 - p : ℝ) : ℂ) • permOp (regular G) g := by
  have ht : (permOp (regular G) g).trace = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [diag_apply, permOp_apply_apply, regular, hg]
  simp [replaceSite, tracePrepareMap_apply, ht]

private theorem replaceSite_one (p : ℝ) :
    replaceSite G p 1 = 1 := by
  simp only [replaceSite, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    tracePrepareMap_apply, trace_one, mixed, smul_smul, mul_inv_cancel₀ (by positivity :
      (Fintype.card G : ℂ) ≠ 0), one_smul, Complex.ofReal_sub, Complex.ofReal_one]
  module

/-- Independent site replacements multiply the visibility by the product of survival
probabilities. -/
theorem independent_replacement {n : ℕ} (p : Fin (n + 1) → ℝ) :
    piTensorMap (fun i => replaceSite G (p i)) (regularBoundaryDensity (G := G) n) =
      noisy (∏ i, (1 - p i)) (regularBoundaryDensity (G := G) n) := by
  let v : ℂ := ↑(∏ i, (1 - p i))
  have he (g : G) : piTensorMap (fun i => replaceSite G (p i)) (translate (n + 1) g) =
      v • translate (n + 1) g + if g = 1 then (1 - v) • 1 else 0 := by
    rw [translate, piTensorMap_piKronecker]
    by_cases h : g = 1
    · simp [h, replaceSite_one]
    · rw [ite_eq_right h, add_zero]
      ext x y
      simp only [piKronecker_apply, replaceSite_regular _ h, Matrix.smul_apply,
        smul_eq_mul, prod_mul_distrib, v, Complex.ofReal_prod]
  rw [density_translation_sum, map_smul, map_sum]
  simp_rw [he]
  rw [sum_add_distrib, ← Finset.smul_sum, sum_ite_eq', ite_eq_left (mem_univ _)]
  simp only [noisy, mixed, v]
  module

/-- Identical local replacement rates give exponential visibility in the site count. -/
theorem uniform_replacement (n : ℕ) (p : ℝ) :
    piTensorMap (fun _ : Fin (n + 1) => replaceSite G p) (regularBoundaryDensity (G := G) n) =
      noisy ((1 - p) ^ (n + 1)) (regularBoundaryDensity (G := G) n) := by
  simpa using independent_replacement (G := G) (fun _ : Fin (n + 1) => p)

end TNLean.PEPS.RegularBoundary
