/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Register
import QICLean.ManyBody.Sites.BlockedCutEntropy
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Analysis.TraceNorm.RectangularTraceNorm

/-!
# A physical eigenstate from a low-entropy marginal

Use the largest spectral weight. Removing that one term leaves a
positive operator, so its full trace norm is just its trace.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}

theorem largest_weight (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ i, Real.exp (-vonNeumannEntropy ρ hρ.isHermitian) ≤ hρ.isHermitian.eigenvalues i := by
  have hs : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    have h := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [ht] at h
    exact Complex.ofReal_injective (by simpa using h.symm)
  obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ hρ.isHermitian.eigenvalues ⟨j, hj⟩
  have hp := lt_of_lt_of_le (lt_of_le_of_ne (hρ.eigenvalues_nonneg j) hj'.symm) (hi j hj)
  refine ⟨i, (Real.le_log_iff_exp_le hp).mp ?_⟩
  linarith [neg_log_le_vonNeumannEntropy hρ ht (fun j ↦ hi j (Finset.mem_univ _))]

private theorem eigenstate_le (hρ : ρ.PosSemidef) (i : ι) :
    let u := (hρ.isHermitian.eigenvectorBasis i).ofLp
    (hρ.isHermitian.eigenvalues i : ℂ) • vecMulVec u (star u) ≤ ρ := by
  have h := hρ.eq_sum_eigenvalue_smul_eigenprojector
  simp only [IsHermitian.eigenvectorUnitary_apply] at h
  refine le_trans ?_ h.ge
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  exact ((posSemidef_vecMulVec_self_star _).smul
    (by exact_mod_cast hρ.eigenvalues_nonneg j : (0 : ℂ) ≤ hρ.isHermitian.eigenvalues j)).nonneg

/-- The spectral weight controls the distance to an individual
eigenstate in full trace norm. -/
theorem eigenstate_error (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (i : ι) :
    let u := (hρ.isHermitian.eigenvectorBasis i).ofLp
    traceNorm (ρ - vecMulVec u (star u)) ≤ 2 * (1 - hρ.isHermitian.eigenvalues i) := by
  let v := hρ.isHermitian.eigenvectorBasis i
  let P := vecMulVec v.ofLp (star v.ofLp)
  let r := hρ.isHermitian.eigenvalues i
  have hp : P.trace = 1 := by
    unfold P
    rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact hρ.isHermitian.eigenvectorBasis.inner_eq_one i
  have htail : (ρ - (r : ℂ) • P).PosSemidef :=
    nonneg_iff_posSemidef.mp (sub_nonneg.mpr (eigenstate_le hρ i))
  have hr : r ≤ 1 := by
    have h := (traceNorm_nonneg _).trans_eq (traceNorm_eq_re_trace_of_posSemidef htail)
    rw [trace_sub, ht, trace_smul, hp, smul_eq_mul, mul_one, Complex.sub_re,
      Complex.one_re, Complex.ofReal_re] at h
    exact sub_nonneg.mp h
  have hsmall : (P - (r : ℂ) • P).PosSemidef := by
    rw [← one_smul ℂ P, smul_smul, mul_one, ← sub_smul]
    exact (posSemidef_vecMulVec_self_star _).smul (sub_nonneg.mpr
      (by exact_mod_cast hr : (r : ℂ) ≤ 1))
  refine (traceNorm_sub_le ρ ((r : ℂ) • P) P).trans ?_
  rw [traceNorm_sub_comm ((r : ℂ) • P), traceNorm_eq_re_trace_of_posSemidef htail,
    traceNorm_eq_re_trace_of_posSemidef hsmall, trace_sub, trace_sub, trace_smul, hp, ht,
    smul_eq_mul, mul_one, Complex.sub_re, Complex.one_re, Complex.ofReal_re, two_mul]

end TNLean.PEPS.TorusInformation
