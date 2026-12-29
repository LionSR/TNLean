/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.SpectralSums
public import QICLean.Analysis.Exponential.MatrixBernsteinInputs

/-!
# Gibbs traces for number-preserving fermions

The partition function for a Hermitian quadratic Hamiltonian factors
over the one-particle levels. With parity-dependent boundary conditions
a projection onto even or odd number gives four products instead.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]

/-- The canonical partition function, the real part of the trace of
the matrix exponential at inverse temperature `β`. -/
def gibbsTrace (H : Matrix W W ℂ) (β : ℝ) : ℝ :=
  (NormedSpace.exp ((-β) • H)).trace.re

theorem gibbsTrace_eq_sum {H : Matrix W W ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsTrace H β = ∑ i, Real.exp (-β * hH.eigenvalues i) :=
  hH.re_trace_exp_smul_eq_sum (-β)

theorem gibbsTrace_pos [Nonempty W] {H : Matrix W W ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < gibbsTrace H β := by
  rw [gibbsTrace_eq_sum hH]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

namespace Fermion

/-- Product generating the occupation statistics with fugacity `z`.
At `z = -1` the signs separate the two parities. -/
def modeProduct (d : V → ℝ) (β z : ℝ) : ℝ := ∏ i, (1 + z * Real.exp (-β * d i))

variable [DecidableEq V]

theorem modeProduct_eq_sum (d : V → ℝ) (β z : ℝ) :
    modeProduct d β z =
      ∑ σ : V → Fin 2, z ^ (occupied σ).card * Real.exp (-β * ∑ i ∈ occupied σ, d i) := by
  let F (i : V) (b : Fin 2) := if b = 1 then z * Real.exp (-β * d i) else 1
  have hs (i : V) : 1 + z * Real.exp (-β * d i) = ∑ b : Fin 2, F i b := by
    simp [Fin.sum_univ_two, F]
  unfold modeProduct
  simp_rw [hs]
  rw [Fintype.prod_sum F]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [F, ← Finset.prod_filter, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.mul_sum, Real.exp_sum, occupied]

omit [DecidableEq V] in
/-- Unit-fugacity factorization for a Hermitian
quadratic operator with arbitrary real one-particle spectrum. -/
theorem gibbsTrace_quadratic {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (d : V → ℝ) (h : A.charpoly = ∏ i, (X - C (d i : ℂ))) (β : ℝ) :
    gibbsTrace (quadratic A) β = modeProduct d β 1 := by
  classical
  rw [gibbsTrace_eq_sum (isHermitian_quadratic hA), modeProduct_eq_sum]
  have hc := charpoly_quadratic_of_charpoly hA h
  simp only [energy_eq_sum, ← Complex.ofReal_sum] at hc
  simp only [one_pow, one_mul]
  exact (isHermitian_quadratic hA).sum_eigenvalues_of_charpoly
    (fun σ : V → Fin 2 ↦ ∑ i ∈ occupied σ, d i) hc (fun x ↦ Real.exp (-β * x))

/-- A factor of two for a free zero mode. -/
theorem gibbsTrace_of_zero_mode_charpoly {H : Matrix W W ℂ}
    (hH : H.IsHermitian) (d : V → ℝ)
    (h : H.charpoly = (∏ σ : V → Fin 2, (X - C (energy (fun i ↦ d i) σ))) ^ 2) (β : ℝ) :
    gibbsTrace H β = 2 * modeProduct d β 1 := by
  rw [gibbsTrace_eq_sum hH, modeProduct_eq_sum]
  simp only [one_pow, one_mul]
  exact sum_eigenvalues_of_zero_mode_charpoly hH d h (fun x ↦ Real.exp (-β * x))

/-- The parity projection uses the sum of the two products on the
even band and their difference on the odd band. -/
theorem gibbsTrace_of_parity_charpoly {H : Matrix W W ℂ}
    (hH : H.IsHermitian) (d : ℂ → V → ℝ)
    (h : H.charpoly = ∏ σ : V → Fin 2, (X - C (energy (fun i ↦ d (parity σ) i) σ)))
    (β : ℝ) :
    gibbsTrace H β = ((modeProduct (d 1) β 1 + modeProduct (d 1) β (-1)) +
      (modeProduct (d (-1)) β 1 - modeProduct (d (-1)) β (-1))) / 2 := by
  rw [gibbsTrace_eq_sum hH, sum_eigenvalues_of_parity_charpoly hH d h
    (fun x ↦ Real.exp (-β * x)), eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [modeProduct_eq_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, one_pow, one_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rcases neg_one_pow_eq_or ℝ (occupied σ).card with he | he
  · have hp : parity σ = 1 := by unfold parity; exact_mod_cast he
    rw [he, hp]
    ring
  · have hp : parity σ = -1 := by unfold parity; exact_mod_cast he
    rw [he, hp]
    ring

end Fermion

end ManyBody
