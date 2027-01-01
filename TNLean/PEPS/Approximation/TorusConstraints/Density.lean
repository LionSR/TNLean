/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Patch
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Spectral.Filter.PositiveReplacement

/-!
# Recovering the common scalar center

Translation invariance is a property of the ground line. The chosen
ket may have a nontrivial phase under a lattice shift.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

variable {h : Density (Point k) q} {J Δ ε e : ℝ}

variable {hs : k ≤ n} {Ω : Ket (Site n) q}

theorem term_hermitian (hs : k ≤ n) (hh : h.IsHermitian) (x : Site n) :
    ((model hs h).term x).IsHermitian :=
  Interaction.isHermitian_ofPlaceAlong_term _ (h := fun _ ↦ h) (fun _ ↦ hh) x

theorem model_hermitian (hs : k ≤ n) (hh : h.IsHermitian) :
    (model hs h).hamiltonian.IsHermitian :=
  Interaction.isHermitian_hamiltonian (term_hermitian hs hh)

theorem term_norm (hs : k ≤ n) (hJ : ‖h‖ ≤ J) (x : Site n) :
    ‖(model hs h).term x‖ ≤ J :=
  (Interaction.norm_ofPlaceAlong_term_le _ (fun _ ↦ h) x).trans hJ

theorem fixed_terms (hk : 0 < k) (hs : k ≤ n) (hh : h.IsHermitian) (hJ : ‖h‖ ≤ J) :
    LocalTerms (model hs h) k (k ^ 2 * J) :=
  LocalTerms.square hk hs _ (fun _ _ ↦ rfl) hh hJ

/-- The real energy per anchor. -/
noncomputable def density (hs : k ≤ n) (h : Density (Point k) q) (Ω : Ket (Site n) q) : ℝ :=
  (star Ω.ofLp ⬝ᵥ ((model hs h).term 0 *ᵥ Ω.ofLp)).re

private theorem same (hg : Ground hs h Δ Ω) (x : Site n) :
    star Ω.ofLp ⬝ᵥ ((model hs h).term x *ᵥ Ω.ofLp) =
      star Ω.ofLp ⬝ᵥ ((model hs h).term 0 *ᵥ Ω.ofLp) := by
  let w := Window.atSite (Function.Embedding.refl _) hs
  have ht (y : Site n) :
      trace (marginal (w y) Ω * h) = star Ω.ofLp ⬝ᵥ ((model hs h).term y *ᵥ Ω.ofLp) := by
    rw [← inner_toEuclideanCLM_eq_dotProduct]
    exact trace_marginal_mul (w y) Ω h
  rw [← ht x, ← ht 0, hg.homogeneous (Function.Embedding.refl _) hs x 0]

private theorem total (hg : Ground hs h Δ Ω) {E : ℝ}
    (hl : groundSpace (model hs h).hamiltonian E = ℂ ∙ Ω) :
    (Fintype.card (Site n) : ℂ) * (star Ω.ofLp ⬝ᵥ ((model hs h).term 0 *ᵥ Ω.ofLp)) = E := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  rw [Finset.sum_congr (g := fun x ↦ star Ω.ofLp ⬝ᵥ ((model hs h).term x *ᵥ Ω.ofLp))
    rfl (fun x _ ↦ (same hg x).symm)]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, ← LocalInteraction.hamiltonian,
    mulVec_eq_of_groundSpace_eq_span hl, dotProduct_smul,
    EuclideanSpace.star_dotProduct_self_eq_one_of_norm_eq_one hg.1, smul_eq_mul, mul_one]

theorem density_eq (hg : Ground hs h Δ Ω) (x : Site n) :
    star Ω.ofLp ⬝ᵥ ((model hs h).term x *ᵥ Ω.ofLp) = (density hs h Ω : ℂ) := by
  obtain ⟨E, -, hl⟩ := hg.2
  have hi := congrArg Complex.im (total hg hl)
  simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
    Complex.ofReal_im] at hi
  have hc : (Fintype.card (Site n) : ℝ) ≠ 0 := by positivity
  rw [same hg x]
  exact Complex.ext rfl ((mul_eq_zero.mp hi).resolve_left hc)

theorem density_bound (hg : Ground hs h Δ Ω) (hJ : ‖h‖ ≤ J) : |density hs h Ω| ≤ J := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← density_eq hg 0]
  exact (SpectralFilter.norm_star_dotProduct_mulVec_le hg.1 _).trans (term_norm hs hJ _)

theorem density_ground (hg : Ground hs h Δ Ω) :
    IsGapped (model hs h).hamiltonian (Fintype.card (Site n) * density hs h Ω) Δ ∧
    groundSpace (model hs h).hamiltonian (Fintype.card (Site n) * density hs h Ω) = ℂ ∙ Ω := by
  obtain ⟨E, ha, hl⟩ := hg.2
  have hE := total hg hl
  rw [density_eq hg 0, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_inj] at hE
  exact hE.symm ▸ (show IsGapped (model hs h).hamiltonian E Δ ∧
    groundSpace (model hs h).hamiltonian E = ℂ ∙ Ω from ⟨ha, hl⟩)

end TNLean.PEPS.TorusConstraints
