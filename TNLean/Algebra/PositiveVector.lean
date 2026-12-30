/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Lower bounds from positive vectors

Weighted row discs give operator lower bounds for Hermitian matrices.
For nonpositive off-diagonal entries a positive test vector suffices,
including when the support graph is disconnected and the ground
energy is degenerate. No choice of an eigenvector phase is needed.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {c : ℝ} {f : ι → ℝ}

/-- Real eigenvalues respect a scalar operator lower bound. -/
theorem le_of_smul_one_le_of_hasEigenvalue {E : ℝ} (h : c • (1 : Matrix ι ι ℂ) ≤ H)
    (he : Module.End.HasEigenvalue (toEuclideanLin H) (E : ℂ)) : c ≤ E := by
  rw [← Complex.coe_smul] at h
  have hx : Module.End.HasEigenvalue (toEuclideanLin (H - (c : ℂ) • 1)) ((E : ℂ) - c) := by
    rw [Module.End.hasEigenvalue_iff, ManyBody.eigenspace_toEuclideanLin_sub_smul_one]
    exact Module.End.hasEigenvalue_iff.mp he
  have hp := Matrix.le_iff.mp h
  obtain ⟨i, hi⟩ := hp.isHermitian.hasEigenvalue_toEuclideanLin_iff.mp hx
  rw [← Complex.ofReal_sub, Complex.ofReal_inj] at hi
  linarith [hp.eigenvalues_nonneg i]

/-- For a Hermitian matrix with known bottom energy, a scalar lower
bound holds exactly up to that energy. -/
theorem smul_one_le_iff_of_isLeast {E : ℝ} (hH : H.IsHermitian)
    (he : IsLeast {r : ℝ | Module.End.HasEigenvalue (toEuclideanLin H) (r : ℂ)} E) :
    c • (1 : Matrix ι ι ℂ) ≤ H ↔ c ≤ E := by
  refine ⟨fun h ↦ le_of_smul_one_le_of_hasEigenvalue h he.1, fun h ↦ ?_⟩
  rw [← Complex.coe_smul, Matrix.le_iff]
  exact hH.posSemidef_sub_smul_one_of_le_eigenvalues fun i ↦
    h.trans (he.2 (hH.hasEigenvalue_toEuclideanLin_iff.mpr ⟨i, rfl⟩))

/-- **Weighted Gershgorin lower bound.** The weights may vary
arbitrarily, subject only to strict positivity. -/
theorem IsHermitian.smul_one_le_of_weighted_rows (hH : H.IsHermitian) (hf : ∀ i, 0 < f i)
    (hr : ∀ i, ∑ j ∈ univ.erase i, ‖H i j‖ * f j ≤ ((H i i).re - c) * f i) :
    c • (1 : Matrix ι ι ℂ) ≤ H := by
  rw [← Complex.coe_smul, Matrix.le_iff]
  refine hH.posSemidef_sub_smul_one_of_le_eigenvalues fun a ↦ ?_
  let v := (hH.eigenvectorBasis a).ofLp
  let μ := hH.eigenvalues a
  have hv : H *ᵥ v = (μ : ℂ) • v := by
    rw [Complex.coe_smul]
    exact hH.mulVec_eigenvectorBasis a
  obtain ⟨k, _, hk⟩ := univ.exists_max_image (fun i ↦ ‖v i‖ / f i) ⟨a, mem_univ _⟩
  have hk' (i : ι) : ‖v i‖ ≤ ‖v k‖ / f k * f i :=
    (div_le_iff₀ (hf i)).mp (hk i (mem_univ i))
  have hpos : 0 < ‖v k‖ := by
    by_contra! h
    have hz : hH.eigenvectorBasis a = 0 := by
      ext i
      apply norm_le_zero_iff.mp
      exact (hk' i).trans (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg h (hf k).le) (hf i).le)
    simpa [hz] using hH.eigenvectorBasis.orthonormal.1 a
  have he : ((μ : ℂ) - H k k) * v k = ∑ j ∈ univ.erase k, H k j * v j := by
    rw [sub_mul, sub_eq_iff_eq_add, sum_erase_add _ _ (mem_univ k)]
    exact (congrFun hv k).symm
  have hu : ((H k k).re - μ) * ‖v k‖ ≤ ((H k k).re - c) * ‖v k‖ := by
    calc
      _ ≤ ‖(μ : ℂ) - H k k‖ * ‖v k‖ := by
        have h := Complex.re_le_norm (H k k - (μ : ℂ))
        rw [Complex.sub_re, Complex.ofReal_re, norm_sub_rev] at h
        exact mul_le_mul_of_nonneg_right h hpos.le
      _ = ‖∑ j ∈ univ.erase k, H k j * v j‖ := by rw [← norm_mul, he]
      _ ≤ ∑ j ∈ univ.erase k, ‖H k j * v j‖ := norm_sum_le _ _
      _ ≤ ‖v k‖ / f k * ∑ j ∈ univ.erase k, ‖H k j‖ * f j := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, mul_left_comm (‖v k‖ / f k)]
        exact mul_le_mul_of_nonneg_left (hk' j) (norm_nonneg _)
      _ ≤ ‖v k‖ / f k * (((H k k).re - c) * f k) :=
        mul_le_mul_of_nonneg_left (hr k) (div_nonneg hpos.le (hf k).le)
      _ = _ := by rw [mul_left_comm, div_mul_cancel₀ _ (hf k).ne']
  exact (sub_le_sub_iff_left _).mp (le_of_mul_le_mul_right hu hpos)

/-- A componentwise supersolution gives an operator lower bound for
Hermitian matrices with nonpositive off-diagonal entries. -/
theorem IsHermitian.smul_one_le_of_positive_vector (hH : H.IsHermitian)
    (hn : ∀ i j, i ≠ j → H i j ≤ 0) (hf : ∀ i, 0 < f i)
    (hr : ∀ i, c * f i ≤ ((H *ᵥ fun j ↦ (f j : ℂ)) i).re) :
    c • (1 : Matrix ι ι ℂ) ≤ H := by
  refine hH.smul_one_le_of_weighted_rows hf fun i ↦ ?_
  have he (j) (hj : j ∈ univ.erase i) : ‖H i j‖ = -(H i j).re := by
    obtain ⟨ha, hb⟩ := Complex.nonpos_iff.mp (hn i j (mem_erase.mp hj).1.symm)
    have hz : H i j = ((H i j).re : ℂ) := Complex.ext rfl hb
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos ha, Complex.ofReal_re]
  have hx := hr i
  simp only [mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hx
  rw [← sum_erase_add _ _ (mem_univ i)] at hx
  rw [sum_congr rfl (fun j hj ↦ congrArg (· * f j) (he j hj))]
  simp only [neg_mul, sum_neg_distrib]
  linarith


/-- A strictly positive eigenvector of a Hermitian matrix with
nonpositive off-diagonal entries certifies its least eigenvalue. -/
theorem IsHermitian.isLeast_of_positive_eigenvector [Nonempty ι] (hH : H.IsHermitian)
    (hn : ∀ i j, i ≠ j → H i j ≤ 0) (hf : ∀ i, 0 < f i)
    (he : H *ᵥ (fun i ↦ (f i : ℂ)) = (c : ℂ) • (fun i ↦ (f i : ℂ))) :
    IsLeast {r : ℝ | Module.End.HasEigenvalue (toEuclideanLin H) (r : ℂ)} c := by
  constructor
  · let v : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ (f i : ℂ)
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      (Module.End.hasEigenvector_iff.mpr ⟨?_, ?_⟩)
    · rw [Module.End.mem_eigenspace_iff]
      exact WithLp.ofLp_injective 2 he
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hz : (f i : ℂ) = 0 := congrFun (congrArg WithLp.ofLp h) i
    exact (hf i).ne' (Complex.ofReal_eq_zero.mp hz)
  intro r hr
  have hu := hH.smul_one_le_of_positive_vector (c := c) hn hf (fun i ↦ by
    rw [he, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re])
  exact le_of_smul_one_le_of_hasEigenvalue hu hr

end Matrix
