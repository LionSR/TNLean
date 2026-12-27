/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundarySpectrum
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Exact negativity and PPT at arbitrary cuts

Only the alternating part of a nonlinear irrep can give negative eigenvalues.
Its contribution turns on at `d / (|G| + d)`. The ideal trace norm specializes the
singlet formula of Li, Pollmann, Read and Sala (arXiv:2406.08567, Appendix C)
to tensor powers of regular representations. Here we retain the white background
and calculate its effect on every eigenvalue.

## References

* Li et al., arXiv:2406.08567, Appendix C (ideal singlet partial transpose).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b n : ℕ}

private theorem traceNorm_sub_trace {X : Type*} [Fintype X] [DecidableEq X]
    {A : Matrix X X ℂ} (ha : A.IsHermitian) :
    traceNorm A - A.trace.re = 2 * (A⁻).trace.re := by
  have h := congrArg (fun M => (Matrix.trace M).re) (CFC.posPart_sub_negPart A ha)
  simp only [trace_sub, Complex.sub_re] at h
  rw [ha.traceNorm_eq_re_trace_posPart_add_negPart]
  linarith

/-- Contribution of one degree-`d` label of a group of order `q`. -/
def contribution (q d : ℕ) (v : ℝ) : ℝ :=
  (d : ℝ) ^ 3 * (d - 1 : ℝ) / (2 * q ^ 2) * max 0 (v * (q / (d : ℝ)) - (1 - v))

private theorem trace_negPart_shifted {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ((shifted G v)⁻).trace.re =
      ∑ k : IrrepLabel G, ((k.dim : ℝ) ^ 4 - k.dim ^ 3) / 2 *
        max 0 (v * (Fintype.card G / (k.dim : ℝ)) - (1 - v)) := by
  rw [CFC.negPart_def, cfcₙ_eq_cfc, trace_cfc_shifted]
  have h := sub_nonneg.mpr hv'
  rw [negPart_eq_zero.mpr h, mul_zero, zero_add]
  refine sum_congr rfl fun k _ => ?_
  rw [negPart_eq_zero.mpr (by positivity), mul_zero, zero_add, negPart_def, neg_sub,
    max_comm]

/-- Exact negativity of the uniformly noisy pair as a sum over irreducible labels. -/
theorem negativity_pair {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    negativity (noisy v (pair G)) =
      ∑ k : IrrepLabel G, contribution (Fintype.card G) k.dim v := by
  have h := traceNorm_sub_trace (shifted_hermitian (G := G) v)
  rw [trace_shifted, Complex.natCast_re, trace_negPart_shifted hv hv'] at h
  rw [negativity, partialTranspose_noisy_pair, traceNorm_smul, norm_inv, Complex.norm_natCast,
    sub_eq_iff_eq_add.mp h, mul_add, inv_mul_cancel₀ (by positivity), add_sub_cancel_right,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, contribution]
  ring

variable (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1))

/-- The complete negativity curve, independent of lengths and ordering on both sides. -/
theorem negativity_noisy_cut {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    negativity (noisy v (cut G e)) =
      ∑ k : IrrepLabel G, contribution (Fintype.card G) k.dim v := by
  rw [negativity_cut, negativity_pair hv hv']

/-- The trace norm at unit visibility is the Plancherel average of the degree. -/
theorem negativity_ideal :
    negativity (cut G e) =
      ((∑ k : IrrepLabel G, (k.dim : ℝ) ^ 3) / Fintype.card G - 1) / 2 := by
  have h₁ : noisy 1 (cut G e) = cut G e := by simp [noisy]
  rw [← h₁, negativity_noisy_cut e zero_le_one le_rfl]
  have hs : ∑ k : IrrepLabel G, (k.dim : ℝ) ^ 2 = Fintype.card G := by
    exact_mod_cast IrrepLabel.sum_dim_sq G
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hdiv : 1 = (∑ k : IrrepLabel G, (k.dim : ℝ) ^ 2) / Fintype.card G := by
    rw [hs, div_self hq]
  conv_rhs => rw [hdiv, ← sub_div]
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  have hd : (k.dim : ℝ) ≠ 0 := by exact_mod_cast k.dim_pos.ne'
  rw [contribution, one_mul, sub_self, sub_zero, max_eq_right (by positivity)]
  field_simp

/-- The PPT test using the trace norm, for this unit-trace Hermitian partial transpose. -/
theorem ppt_iff_negativity_zero (v : ℝ) :
    (partialTransposeLeft (noisy v (cut G e))).PosSemidef ↔
      negativity (noisy v (cut G e)) = 0 := by
  let A := partialTransposeLeft (noisy v (cut G e))
  have ha : A.IsHermitian := by
    unfold A
    rw [partialTranspose_noisy_cut, partialTranspose_noisy_pair, isHermitian_submatrix_equiv]
    have hm := (mixed_posSemidef (X := (Fin a → G) × (Fin b → G))).isHermitian
    have hh := (shifted_hermitian (G := G) v).smul
      (k := (Fintype.card (G × G) : ℂ)⁻¹) (by simp [IsSelfAdjoint])
    rw [IsHermitian, conjTranspose_kronecker, hm.eq, hh.eq]
  have ht : A.trace = 1 := by
    unfold A
    rw [partialTranspose_noisy_cut, trace_submatrix_equiv, trace_kronecker,
      partialTranspose_noisy_pair, trace_smul, trace_shifted, trace_mixed, mul_one, smul_eq_mul,
      inv_mul_cancel₀ (by positivity)]
  change A.PosSemidef ↔ (traceNorm A - 1) / 2 = 0
  have hn : (A⁻).PosSemidef := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)
  have he := traceNorm_sub_trace ha
  rw [ht, Complex.one_re] at he
  rw [← nonneg_iff_posSemidef, ← CFC.negPart_eq_zero_iff A ha,
    ← traceNorm_eq_zero_iff, traceNorm_eq_re_trace_of_posSemidef hn, he]
  constructor <;> intro h <;> linarith

theorem contribution_nonneg (q d : ℕ) (v : ℝ) (hd : 0 < d) :
    0 ≤ contribution q d v := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hd'))
    (by positivity)) (le_max_left _ _)

theorem contribution_eq_zero_iff {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (v : ℝ) :
    contribution q d v = 0 ↔ (1 < d → v ≤ d / ((q : ℝ) + d)) := by
  by_cases hd' : 1 < d
  · have hd1 : (1 : ℝ) < d := by exact_mod_cast hd'
    have hpos : 0 < (d : ℝ) ^ 3 * (d - 1 : ℝ) / (2 * q ^ 2) := by
      have := sub_pos.mpr hd1
      positivity
    rw [contribution, mul_eq_zero, or_iff_right hpos.ne', max_eq_left_iff]
    simp only [hd', true_implies]
    rw [sub_nonpos, ← mul_div_assoc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · have he : d = 1 := by omega
    simp [he, contribution]

/-- Every nonlinear label must pass its own threshold. This includes the abelian
case, in which the right-hand side is vacuous. -/
theorem ppt_noisy_cut_iff {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (partialTransposeLeft (noisy v (cut G e))).PosSemidef ↔
      ∀ k : IrrepLabel G, 1 < k.dim → v ≤ k.dim / ((Fintype.card G : ℝ) + k.dim) := by
  rw [ppt_iff_negativity_zero, negativity_noisy_cut e hv hv',
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => contribution_nonneg _ _ _ k.dim_pos)]
  simp only [mem_univ, true_implies, contribution_eq_zero_iff Fintype.card_pos
    (IrrepLabel.dim_pos _)]

end TNLean.PEPS.RegularBoundary
