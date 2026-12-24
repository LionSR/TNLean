/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.ResidualIsometry
public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousLeftInverse
public import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan

/-!
# One-site spans from residual isometries

This file connects the residual-isometry equations for a finite family of
matrix product tensors to the simultaneous one-site matrix span of that family.

The residual equations are the statement that the scalar one-site entry
vectors, indexed by the block label and the two virtual indices, are
orthonormal. Consequently every tuple of block matrices is a combination of the
tuples of letters, with the coefficients read off by these vectors.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {d r : ℕ} {dim : Fin r → ℕ}

/-- The one-letter entry vectors of a residual-isometry family are orthonormal on the disjoint
union of the within-sector virtual pairs.

Source: arXiv:1606.00608, equation `eq:III_isometry`, lines 549--554. -/
theorem IsResidualIsometryFamily.sum_star_mul_eq
    {U : (j : Fin r) → MPSTensor d (dim j)} (hU : IsResidualIsometryFamily U)
    (x y : BlockEntryIndex dim) :
    ∑ i : Fin d, star (U x.1 i x.2.1 x.2.2) * U y.1 i y.2.1 y.2.2 = if x = y then 1 else 0 := by
  obtain ⟨j, a, b⟩ := x
  obtain ⟨k, c, e⟩ := y
  simp_rw [mul_comm (star _)]
  obtain rfl | hjk := eq_or_ne j k
  · rw [hU.1]
    simp [eq_comm]
  · rw [hU.2 k j hjk.symm]
    simp [hjk]

/-- The letters of a residual-isometry family span the product of the block matrix algebras: the
coefficients of a tuple `M` are `∑ (M_k)_{ab} star (U_k^i)_{ab}`.

Source: arXiv:1606.00608, equation `eq:III_isometry`, lines 549--554. -/
theorem IsResidualIsometryFamily.wordTupleSpanTop_one
    {U : (j : Fin r) → MPSTensor d (dim j)} (hU : IsResidualIsometryFamily U) :
    WordTupleSpanTop U 1 := by
  rw [wordTupleSpanTop_one_iff]
  refine Submodule.eq_top_iff'.mpr fun M ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    ⟨fun i ↦ ∑ x : BlockEntryIndex dim, M x.1 x.2.1 x.2.2 * star (U x.1 i x.2.1 x.2.2), ?_⟩
  funext k
  ext c e
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hU.sum_star_mul_eq _ ⟨k, c, e⟩]
  simp

/-- Under the whole-direct-sum renormalization-fixed-point hypotheses, the
one-site word tuples of the normal-tensor blocks span the product of their
matrix algebras. This is the span consequence of the residual isometry
condition in arXiv:1606.00608, eq:III_isometry (line 551) and Corollary
III.cor3 (line 584).

**Scope restriction (whole-tensor canonical form):** the hypotheses expose
normality, irreducibility, left canonical form, and gauge-phase distinctness
block by block. The passage from the paper's single canonical-form predicate
to these hypotheses is recorded in
docs/paper-gaps/cpsv16_rfp_isometry_scope.tex. -/
theorem wordTupleSpanTop_one_of_isTransferIdempotent_directSum
    [∀ k, NeZero (dim k)]
    (B : (k : Fin r) → MPSTensor d (dim k))
    (hnormal : ∀ k, Kraus.IsNormal (B k))
    (hirr : ∀ k, Kraus.IsIrreducibleFamily (B k))
    (hleft : ∀ k, ∑ i : Fin d, (B k i)ᴴ * B k i = 1)
    (hdist : ∀ j k : Fin r, j ≠ k → ∀ h : dim j = dim k,
      ¬ GaugePhaseEquiv (cast (congrArg (MPSTensor d) h) (B j)) (B k))
    (hRFP : IsTransferIdempotent (directSumTensor B)) :
    WordTupleSpanTop B 1 := by
  classical
  obtain ⟨X, Λ, U, hXdet, hΛpos, _, hdecomp, hU⟩ :=
    exists_residualIsometryFamily_of_isTransferIdempotent_directSum B
      hnormal hirr hleft hdist hRFP
  let D : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ :=
    fun j ↦ Matrix.diagonal (fun k ↦ (Real.sqrt (Λ j k) : ℂ))
  have hDdet : ∀ j, IsUnit (D j).det := fun j ↦ by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun k _ ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hΛpos j k)).ne'
  have hL (j : Fin r) : IsUnit (X j * D j).det := by
    rw [Matrix.det_mul]
    exact (hXdet j).isUnit.mul (hDdet j)
  have h := wordTupleSpanTop_one_of_mul_mul hU.wordTupleSpanTop_one
    (fun j ↦ Matrix.mul_nonsing_inv _ (hL j))
    (fun j ↦ Matrix.mul_nonsing_inv _ (hXdet j).isUnit)
  convert h using 3 with j i
  simpa only [D, Matrix.mul_assoc] using hdecomp j i

end MPSTensor
