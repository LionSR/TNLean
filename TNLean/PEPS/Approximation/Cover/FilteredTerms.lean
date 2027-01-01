/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.ReverseComparison
public import QICLean.ManyBody.Hamiltonian.GaussianFilter
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# From local Gaussian estimates to the two spectral tests

Filter the centered local terms under their sum. The sum is unchanged.
A Heisenberg bound on the appropriate side of each seam then supplies
a witness. For a separate observable the scalar compression can be
checked before Gaussian filtering, even with ancillary multiplicity.
-/

@[expose] public section

open ManyBody Matrix Complex SpectralFilter GaussianFilter MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace TNLean.PEPS.TorusCover

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {G P O : Matrix n n ℂ} {M : ι → Matrix n n ℂ}
    {Q R : EuclideanSpace ℂ n} {T δ d e : ℝ} {x : ℂ}

/-- Heisenberg localization on the original ket suffices. -/
theorem heisenberg_test (hG : G.IsHermitian)
    (h : ∀ t : ℝ, |t| ≤ T → ‖toEuclideanLin (heisenbergEvolution G t O) R‖ ≤ δ) :
    ∀ t : ℝ, |t| ≤ T → ‖toEuclideanLin (O * hermitianUnitaryPath G t) R‖ ≤ δ := by
  intro t ht
  have he := h (-t) (by rwa [abs_neg])
  rw [heisenbergEvolution, neg_neg, Matrix.mul_assoc, toEuclideanLin_mul_apply,
    norm_toEuclideanLin_of_conjTranspose_mul_self (hermitianUnitaryPath_mem_unitary hG _).1] at he
  exact he

/-- Use one tolerance for every centered term. Which side controls the
term can depend on its position. -/
theorem witness_of_filtered_terms (hG : G.IsHermitian) (hs : ∑ i, M i = G)
    (hm : ∀ i, (M i).IsHermitian) (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) (q Δ : ℝ)
    (h : ∀ i, let A := gaussianFilteredTerm q Δ G (M i)
      ‖toEuclideanLin A Q‖ ≤ δ ∨
        ∀ t : ℝ, |t| ≤ T → ‖toEuclideanLin (heisenbergEvolution G t A) R‖ ≤ δ) :
    Witness G (fun i ↦ gaussianFilteredTerm q Δ G (M i)) Q R T δ := by
  refine ⟨hG, sum_gaussianFilteredTerm _ q Δ hG hs, hQ, hR, hT, hδ, ?_⟩
  intro i
  rcases h i with hl | hr
  · exact .inl (by rwa [(isHermitian_gaussianFilteredTerm q Δ hG (hm i)).eq])
  · exact .inr (heisenberg_test hG hr)

private theorem compressed_path (hc : Commute P G) (ho : P * O * P = x • P) (t : ℝ) :
    P * (hermitianUnitaryPath G t * O * hermitianUnitaryPath G (-t)) * P = x • P := by
  have h (s : ℝ) : Commute P (hermitianUnitaryPath G s) :=
    ((hc.smul_right I).smul_right s).exp_right
  rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, (h t).eq,
    Matrix.mul_assoc _ P O, Matrix.mul_assoc _ _ P, (h (-t)).symm.eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc (P * O), ho,
    Matrix.smul_mul, Matrix.mul_smul, (h (-t)).eq, ← Matrix.mul_assoc,
    hermitianUnitaryPath_mul_neg, one_mul]

theorem compressed_filter (hG : G.IsHermitian) (hc : Commute P G)
    (ho : P * O * P = x • P) (q Δ : ℝ) :
    P * gaussianFilteredTerm q Δ G O * P = x • P := by
  let s := (q / Δ ^ 2).toNNReal
  let L := ContinuousLinearMap.mulLeftRight ℂ (Matrix n n ℂ) P P
  change L (gaussianIntertwiner s G G O) = _
  rw [gaussianIntertwiner, ← L.integral_comp_comm (integrable_intertwinerIntegrand s hG hG O)]
  simp only [L, ContinuousLinearMap.mulLeftRight_apply, compressed_path hc ho,
    integral_const, probReal_univ, one_smul]

theorem commute_below (G : Matrix n n ℂ) (d : ℝ) :
    Commute (1 - spectralProjectionGE G d) G :=
  (Commute.one_left _).sub_left ((Commute.refl G).cfc_real _)

/-- Only the raw observable needs to be compressed on the ground space. -/
theorem Witness.filtered_test (h : Witness G M Q R T δ) (s : ℝ≥0) (hd : 0 ≤ d)
    (hgap : ∀ y ∈ spectrum ℝ G, y = e ∨ d ≤ y)
    {ε : ℝ} (hε : 0 ≤ ε) (q Δ : ℝ)
    (hc : (1 - spectralProjectionGE G d) * O * (1 - spectralProjectionGE G d) =
      x • (1 - spectralProjectionGE G d))
    (ht : ∀ t : ℝ, |t| ≤ T → ‖toEuclideanLin
      (heisenbergEvolution G t (gaussianFilteredTerm q Δ G O)) R‖ ≤ ε) :
    ‖x‖ * (‖⟪Q, R⟫_ℂ‖ - isolationError (Fintype.card ι) T δ d s) ≤
      ε + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * ‖O‖ + ‖O‖ * response s d := by
  have he := h.test_bound s hd hgap hε
    (compressed_filter h.hermitian (commute_below _ _) hc q Δ) (heisenberg_test h.hermitian ht)
  have hn := norm_gaussianFilteredTerm_le q Δ h.hermitian O
  have hp := (response_pos s d).le
  exact he.trans (by gcongr)

end TNLean.PEPS.TorusCover
