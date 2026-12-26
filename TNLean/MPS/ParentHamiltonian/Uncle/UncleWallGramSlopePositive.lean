/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Uncle.UncleWallGramAsymptotics
import TNLean.Algebra.InstanceShortcuts
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Nonnegativity and a positive witness for the wall coefficient

The normalized Gram limit is nonnegative for a positive density.
A wall with vanishing correlation seed has slope equal to its positive
one-site Gram weight whenever the density is faithful and the wall is
nonzero. Counting equations gives such a wall as soon as the physical
dimension is at least two.

Source: arXiv:1210.6613, proof of Lemma lowenergystates, lines 1250–1265.
This gives an explicit positive case for the source norm coefficient;
polynomial dependence and the proper exceptional-set conclusion are
separate statements.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder TNOperatorSpace Topology
open Filter

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}

omit [DecidableEq α] in
/-- Nonnegativity of the limiting wall coefficient follows from the
positive finite Gram weights; arXiv:1210.6613, proof of Lemma lowenergystates.
This does not assert strict positivity or genericity. -/
theorem uncleWallNormSlope_nonneg (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (ρ : Matrix (Fin a) (Fin a) ℂ) (hρ : ρ.PosSemidef)
    (hA : Kraus.adjointMap A ρ = ρ) (hB : Kraus.mapLM B 1 = 1)
    (hSpect : Kraus.mixedMapSpectralRadius A B < 1) :
    0 ≤ uncleWallNormSlope A B R ρ := by
  classical
  have hlim := uncleWallGramWeight_normalized_tendsto A B R ρ hρ.isHermitian hA hB hSpect
  have hnonneg (n : ℕ) : 0 ≤ ((n : ℝ)⁻¹) • uncleWallGramWeight A B R ρ n :=
    smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (uncleWallGramWeight_nonneg A B R ρ hρ n)
  refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
  · exact ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hlim)
      (fun n ↦ (Complex.nonneg_iff.mp (hnonneg n)).1)
  · have him := (Complex.continuous_im.tendsto _).comp hlim
    have hzero : Tendsto (fun n : ℕ ↦
        (((n : ℝ)⁻¹) • uncleWallGramWeight A B R ρ n).im) atTop (𝓝 (0 : ℝ)) :=
      Tendsto.congr (fun n ↦ (Complex.nonneg_iff.mp (hnonneg n)).2) tendsto_const_nhds
    exact tendsto_nhds_unique hzero him

omit [DecidableEq α] in
/-- If the correlation seed vanishes, every mixed correlation term
vanishes, so the source slope is exactly its one-site Gram contraction;
arXiv:1210.6613, proof of Lemma lowenergystates. -/
theorem uncleWallNormSlope_of_seed_eq_zero (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (ρ : Matrix (Fin a) (Fin a) ℂ) (hC : uncleWallSeed B R = 0) :
    uncleWallNormSlope A B R ρ = Matrix.trace (ρ * ∑ i, R i * (R i)ᴴ) := by
  classical
  simp [uncleWallNormSlope, uncleWallCorrelationLimit, hC]

omit [DecidableEq α] in
private theorem uncleWall_oneSiteGram_ne_zero
    (R : α → Matrix (Fin a) (Fin b) ℂ) (hR : R ≠ 0) :
    (∑ i, R i * (R i)ᴴ) ≠ 0 := by
  intro hG
  apply hR
  funext i
  have hnonneg (j : α) : 0 ≤ (Matrix.trace (R j * (R j)ᴴ)).re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose (R j)).trace_nonneg).1
  have hsum : ∑ j, (Matrix.trace (R j * (R j)ᴴ)).re = 0 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hG]
    simp
  have hre : (Matrix.trace (R i * (R i)ᴴ)).re = 0 :=
    congrFun (Fintype.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum) i
  have him : (Matrix.trace (R i * (R i)ᴴ)).im = 0 :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose (R i)).trace_nonneg).2.symm
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (Complex.ext hre him)

omit [DecidableEq α] in
/-- A nonzero wall with zero correlation seed has strictly positive
slope for a faithful density. This is a derived positive case, not a
norm-growth premise; arXiv:1210.6613, proof of Lemma lowenergystates. -/
theorem uncleWallNormSlope_pos_of_seed_eq_zero
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (ρ : Matrix (Fin a) (Fin a) ℂ) (hρ : ρ.PosDef)
    (hC : uncleWallSeed B R = 0) (hR : R ≠ 0) :
    0 < uncleWallNormSlope A B R ρ := by
  classical
  rw [uncleWallNormSlope_of_seed_eq_zero A B R ρ hC]
  exact hρ.trace_mul_pos_of_posSemidef_of_ne_zero
    (Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_self_mul_conjTranspose (R i))
    (uncleWall_oneSiteGram_ne_zero R hR)

/-- The wall correlation seed as a linear map of the wall. -/
noncomputable def uncleWallSeedLinear (B : MPTensor α (Fin b)) :
    (α → Matrix (Fin a) (Fin b) ℂ) →ₗ[ℂ] Matrix (Fin a) (Fin b) ℂ where
  toFun := uncleWallSeed B
  map_add' R S := by simp [uncleWallSeed, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c R := by simp [uncleWallSeed, Matrix.smul_mul, Finset.smul_sum]

omit [DecidableEq α] in
/-- If the physical dimension is at least two, some nonzero wall has zero correlation seed and
strictly positive limiting slope: `uncleWallSeed B R = 0` is a system of `a * b` linear equations
in `d * a * b` unknowns. Source: arXiv:1210.6613, proof of Lemma lowenergystates, nonzero
quadratic norm coefficients. -/
theorem exists_uncleWallNormSlope_pos [NeZero a] [NeZero b]
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (ρ : Matrix (Fin a) (Fin a) ℂ) (hρ : ρ.PosDef) (hd : 1 < Fintype.card α) :
    ∃ R : α → Matrix (Fin a) (Fin b) ℂ,
      uncleWallSeed B R = 0 ∧ R ≠ 0 ∧ 0 < uncleWallNormSlope A B R ρ := by
  have hker : LinearMap.ker (uncleWallSeedLinear (a := a) B) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt <| by
      simpa [Module.finrank_pi_fintype, Module.finrank_matrix] using
        lt_mul_of_one_lt_left (Nat.mul_pos (NeZero.pos a) (NeZero.pos b)) hd
  obtain ⟨R, hC, hR⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨R, hC, hR, uncleWallNormSlope_pos_of_seed_eq_zero A B R ρ hρ hC hR⟩

end MPSTensor
