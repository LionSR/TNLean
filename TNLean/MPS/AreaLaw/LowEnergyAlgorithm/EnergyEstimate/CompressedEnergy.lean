/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.RitzCompression
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The least energy of a compression as a function of the space

Let `Z` be a Hermitian matrix and `P` the orthogonal projection onto a nonzero space `S`. The least
eigenvalue of the compression of `Z` to `S` is `‖Z‖ - ‖P (‖Z‖ - Z) P‖`. In particular it is a
continuous, hence Borel, function of the matrix of `P`.

This is the number computed at every merge of the algorithm of ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, lines 1620–1645.

## Main definitions

* `Submodule.leastCompressedEnergy`

## Main results

* `Submodule.eigenvalues_last_eq_leastCompressedEnergy`
* `TNLean.MPS.AreaLaw.ALVV.exists_continuous_leastCompressedEnergy`
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The least eigenvalue of the compression of the self-adjoint operator `A` to a nonzero space
`S`, written as `‖A‖ - ‖P (‖A‖ - A) P‖` with `P` the projection onto `S`. -/
noncomputable def leastCompressedEnergy (S : Submodule ℂ E) (A : E →L[ℂ] E) : ℝ :=
  ‖A‖ - ‖S.starProjection * ((‖A‖ : ℂ) • 1 - A) * S.starProjection‖

/-- The formula for the least eigenvalue of a compression. -/
theorem eigenvalues_last_eq_leastCompressedEnergy (S : Submodule ℂ E) {A : E →L[ℂ] E}
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric) {n : ℕ} (hn : Module.finrank ℂ S = n + 1) :
    (S.orthogonalCompression_isSymmetric hA).eigenvalues hn (Fin.last n) =
      S.leastCompressedEnergy A := by
  set hC := S.orthogonalCompression_isSymmetric hA
  set lam := hC.eigenvalues hn (Fin.last n) with hlam
  set P := S.starProjection
  set Q : E →L[ℂ] E := P * ((‖A‖ : ℂ) • 1 - A) * P with hQ
  -- The quadratic form of `Q`.
  have hform (x : E) : (inner ℂ (Q x) x).re = ‖A‖ * ‖P x‖ ^ 2 - (inner ℂ (P x) (A (P x))).re := by
    have h1 : inner ℂ (Q x) x = inner ℂ (((‖A‖ : ℂ) • 1 - A) (P x)) (P x) :=
      S.inner_starProjection_left_eq_right _ _
    have h2 : inner ℂ (A (P x)) (P x) = inner ℂ (P x) (A (P x)) := hA _ _
    rw [h1, _root_.sub_apply, inner_sub_left, Complex.sub_re, h2]
    simp only [_root_.smul_apply, one_apply_eq_self, inner_smul_left,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  have hlow (x : S) : lam * ‖(x : E)‖ ^ 2 ≤ (inner ℂ (x : E) (A (x : E))).re := by
    by_cases hx : x = 0
    · simp [hx]
    have hx2 : 0 < ‖x‖ ^ 2 := by positivity
    have hle : lam ≤ (inner ℂ (x : E) (A (x : E))).re / ‖x‖ ^ 2 := by
      refine hC.eigenvalue_le_of_trial_subspace hn (ℂ ∙ x) _ (fun y hy ↦ ?_) (Fin.last n) ?_
      · obtain ⟨a, rfl⟩ := mem_span_singleton.mp hy
        rw [inner_orthogonalCompression]
        have hq : (inner ℂ ((a • x : S) : E) (A ((a • x : S) : E))).re =
            ‖a‖ ^ 2 * (inner ℂ (x : E) (A (x : E))).re := by
          rw [Submodule.coe_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        refine hq.trans_le (le_of_eq ?_)
        rw [norm_smul]
        field_simp
      · rw [finrank_span_singleton hx]; simp
    rw [le_div_iff₀ hx2] at hle
    exact hle
  have hlamA : lam ≤ ‖A‖ := by
    have : Nontrivial S := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have h1 := hlow x
    have h2 : (inner ℂ (x : E) (A (x : E))).re ≤ ‖A‖ * ‖(x : E)‖ ^ 2 := by
      calc _ ≤ ‖(x : E)‖ * ‖A (x : E)‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖(x : E)‖ * (‖A‖ * ‖(x : E)‖) := by gcongr; exact A.le_opNorm _
        _ = _ := by ring
    have hx2 : 0 < ‖(x : E)‖ ^ 2 := by
      have : (x : E) ≠ 0 := by simpa using hx
      positivity
    exact le_of_mul_le_mul_right (h1.trans h2) hx2
  have hQsymm : (Q : E →ₗ[ℂ] E).IsSymmetric := by
    intro x y
    change inner ℂ (P (((‖A‖ : ℂ) • 1 - A) (P x))) y = inner ℂ x (P (((‖A‖ : ℂ) • 1 - A) (P y)))
    rw [S.inner_starProjection_left_eq_right, ← S.inner_starProjection_left_eq_right x]
    have hAs := hA (P x) (P y)
    simp only [ContinuousLinearMap.coe_coe] at hAs
    simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    exact congrArg₂ _ rfl hAs
  have hnorm : ‖Q‖ = ‖A‖ - lam := by
    refine le_antisymm ?_ ?_
    · rw [Q.norm_eq_iSup_rayleighQuotient hQsymm]
      refine ciSup_le fun x ↦ ?_
      rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_sq]
      refine div_le_of_le_mul₀ (sq_nonneg _) (by linarith only [hlamA]) ?_
      change |(inner ℂ (Q x) x).re| ≤ _
      have h1 := hlow ⟨P x, S.starProjection_apply_mem x⟩
      dsimp only at h1
      have h2 : (inner ℂ (P x) (A (P x))).re ≤ ‖A‖ * ‖P x‖ ^ 2 := by
        calc _ ≤ ‖P x‖ * ‖A (P x)‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ‖P x‖ * (‖A‖ * ‖P x‖) := by gcongr; exact A.le_opNorm _
          _ = _ := by ring
      have h3 : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr; exact S.norm_starProjection_apply_le x
      rw [hform, abs_of_nonneg (by linarith only [h2])]
      calc _ ≤ (‖A‖ - lam) * ‖P x‖ ^ 2 := by linarith only [h1]
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith only [hlamA])
    · set u := hC.eigenvectorBasis hn (Fin.last n)
      have hu : ‖(u : E)‖ = 1 := (hC.eigenvectorBasis hn).norm_eq_one _
      have hPu : P (u : E) = u := S.starProjection_eq_self_iff.mpr u.property
      have hlamu : (inner ℂ (u : E) (A (u : E))).re = lam := by
        have h := inner_orthogonalCompression S (A : E →ₗ[ℂ] E) u u
        rw [hC.apply_eigenvectorBasis hn, inner_smul_right, inner_self_eq_norm_sq_to_K,
          (hC.eigenvectorBasis hn).norm_eq_one] at h
        have h' := congrArg Complex.re h
        simp only [ContinuousLinearMap.coe_coe] at h'
        rw [← h']
        simp [hlam]
      have h := hform u
      rw [hPu, hlamu, hu] at h
      have hle : (inner ℂ (Q u) (u : E)).re ≤ ‖Q‖ := by
        calc _ ≤ ‖Q u‖ * ‖(u : E)‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ‖Q‖ := by rw [hu, mul_one]; simpa [hu] using Q.le_opNorm (u : E)
      linarith only [h, hle]
  rw [leastCompressedEnergy, ← hQ, hnorm]
  ring

end Submodule

namespace TNLean.MPS.AreaLaw.ALVV

/-- The least energy of the compression of `Z` is a continuous function of the matrix of the
projection onto the space. -/
theorem exists_continuous_leastCompressedEnergy {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix m m ℂ) :
    ∃ f : Matrix m m ℂ → ℝ, Continuous f ∧
      ∀ S : Submodule ℂ (EuclideanSpace ℂ m),
        S.leastCompressedEnergy (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) Z) =
          f ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m)).symm S.starProjection) := by
  refine ⟨fun M ↦ ‖Z‖ - ‖M * ((‖Z‖ : ℂ) • 1 - Z) * M‖, by fun_prop, fun S ↦ ?_⟩
  have h (M : Matrix m m ℂ) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) M‖ = ‖M‖ :=
    (Matrix.l2_opNorm_def M).symm
  dsimp only [Submodule.leastCompressedEnergy]
  rw [← h (_ * _), map_mul, map_mul, StarAlgEquiv.apply_symm_apply, map_sub, map_smul, map_one, h]

end TNLean.MPS.AreaLaw.ALVV
