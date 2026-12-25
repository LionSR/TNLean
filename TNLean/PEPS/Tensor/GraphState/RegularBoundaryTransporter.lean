/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.GraphState.RegularBoundaryState

/-!
# Weighted translations of the regular boundary labels

The Gram operator of a twisted region is a weighted sum of simultaneous group
translations of its boundary labels; this module defines the sum and gives its
matrix entries.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807, proof of Theorem 6.9,
`Papers/1001.3807/paper_v3.tex`, lines 1935–1990. The derivation of the
weights from the contracted region is separate.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] Representation.invertibleFintypeCardComplex

/-- A weighted sum of simultaneous translations of all regular boundary labels.
Source: SCP10, proof of Theorem 6.9, lines 1935–1990. -/
noncomputable def regularBoundaryWeightedTranslation (b : ℕ) (w : G → ℂ) :
    Matrix (Fin b → G) (Fin b → G) ℂ :=
  ∑ g : G, w g • LinearMap.toMatrix' (regularBoundaryRepresentation (G := G) b g)

/-- Source: SCP10, proof of Theorem 6.9, lines 1935–1990. The weighted
translation matrix is the corresponding sum of group-basis delta kernels. -/
theorem regularBoundaryWeightedTranslation_apply (b : ℕ) (w : G → ℂ)
    (x y : Fin b → G) :
    regularBoundaryWeightedTranslation b w x y =
      ∑ g : G, if x = g • y then w g else 0 := by
  simp only [regularBoundaryWeightedTranslation, Matrix.sum_apply, Matrix.smul_apply,
    LinearMap.toMatrix'_apply, regularBoundaryRepresentation_apply, Pi.single_apply,
    smul_eq_mul]
  simp only [inv_smul_eq_iff, mul_ite, mul_one, mul_zero]

end TNLean.PEPS
