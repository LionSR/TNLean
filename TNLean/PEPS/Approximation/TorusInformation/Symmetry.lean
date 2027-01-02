/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Eigenstate
import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Exact symmetries survive removal of the purifier

A density matrix of entropy below `log 2` has a unique eigenvalue
above one half, counting multiplicity. Its rank-one projection is a
function of the density matrix, hence preserves its whole commutant.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}

private theorem below_half (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {i j : ι}
    (hi : 1 / 2 < hρ.isHermitian.eigenvalues i) (hn : i ≠ j) :
    hρ.isHermitian.eigenvalues j < 1 / 2 := by
  have hs : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    have h := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [ht] at h
    exact Complex.ofReal_injective (by simpa using h.symm)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, j} : Finset ι)) (fun k _ _ ↦ hρ.eigenvalues_nonneg k)
  rw [hs, Finset.sum_pair hn] at hle
  linarith

theorem eigenstate_commute (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {i : ι}
    (hi : 1 / 2 < hρ.isHermitian.eigenvalues i) {M : Matrix ι ι ℂ} (hM : Commute ρ M) :
    let v := (hρ.isHermitian.eigenvectorBasis i).ofLp
    Commute (vecMulVec v (star v)) M := by
  let f : ℝ → ℝ := fun t ↦ if 1 / 2 ≤ t then 1 else 0
  suffices h : cfc f ρ = vecMulVec (hρ.isHermitian.eigenvectorBasis i).ofLp
      (star (hρ.isHermitian.eigenvectorBasis i).ofLp) by
    dsimp only
    rw [← h]
    exact hM.cfc_real f
  apply Matrix.toEuclideanLin.injective
  refine hρ.isHermitian.eigenvectorBasis.toBasis.ext fun j ↦ ?_
  rw [toEuclideanLin_vecMulVec_star_self_apply]
  apply WithLp.ofLp_injective 2
  let b := hρ.isHermitian.eigenvectorBasis
  change cfc f ρ *ᵥ (b j).ofLp = ⟪b i, b j⟫_ℂ • (b i).ofLp
  dsimp only [b]
  rw [hρ.isHermitian.cfc_mulVec_eigenvectorBasis]
  by_cases hij : i = j
  · subst j
    simp only [f, ite_eq_left hi.le, hρ.isHermitian.eigenvectorBasis.inner_eq_one,
      Complex.ofReal_one]
  · simp only [f, ite_eq_right (not_le.mpr (below_half hρ ht hi hij)),
      Complex.ofReal_zero, zero_smul, hρ.isHermitian.eigenvectorBasis.orthonormal.inner_eq_zero hij]

/-- Select one pure state. Its trace error is at most twice the
entropy, and all the exact symmetries hold simultaneously. -/
theorem pure_of_small_entropy (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {b : ℝ} (hs : vonNeumannEntropy ρ hρ.isHermitian ≤ b) (hb : b < Real.log 2) :
    ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧
      traceNorm (ρ - vecMulVec u.ofLp (star u.ofLp)) ≤ 2 * b ∧
      ∀ M, Commute ρ M → Commute (vecMulVec u.ofLp (star u.ofLp)) M := by
  obtain ⟨i, hi⟩ := largest_weight hρ ht
  have hr : Real.exp (-b) ≤ hρ.isHermitian.eigenvalues i :=
    (Real.exp_le_exp.mpr (neg_le_neg hs)).trans hi
  have hp : 1 / 2 < hρ.isHermitian.eigenvalues i := by
    have h := Real.exp_lt_exp.mpr (neg_lt_neg hb)
    rw [Real.exp_neg (Real.log _), Real.exp_log (by norm_num)] at h
    exact (one_div (2 : ℝ)).trans_lt (h.trans_le hr)
  refine ⟨_, hρ.isHermitian.eigenvectorBasis.norm_eq_one i, (eigenstate_error hρ ht i).trans ?_,
    fun _ ↦ eigenstate_commute hρ ht hp⟩
  linarith [Real.add_one_le_exp (-b)]

end TNLean.PEPS.TorusInformation
