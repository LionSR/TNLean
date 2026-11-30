/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.QuasiLocal.LocalLimit

/-!
# The operator norm on the algebraic local algebra

The operator norm of a local observable is the operator norm of any finite-region
representative. The identity-tensor inclusions preserve this norm, so the actual `DirectLimit`
quotient relation makes the definition independent of the representative.

For positive on-site dimension, this gives the algebraic local algebra its natural normed
star-algebra structure and the C-star identity. The algebraic local algebra is not asserted to be
complete, and no quasi-local C-star algebra or quantum cellular automaton is defined here.

## Main definitions

* `SpinChain.algebraicLocalOperatorNorm` — the representative operator norm.

## Main results

* `SpinChain.norm_localObservable` — the canonical inclusion of each finite region preserves norm.
* `SpinChain.localObservable_isometry` — every local observable inclusion is an isometry.
* `SpinChain.norm_star_mul_self` — the C-star identity before completion.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2300.
-/

open scoped ComplexOrder

namespace SpinChain

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-- The operator norm of a local observable, defined from any finite-region representative.

Representative independence follows from `SpinChain.localInclusion_norm` and the defining
`DirectLimit` quotient relation: two representatives agree after inclusion into a common finite
region, where their operator norms agree.

Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
noncomputable def algebraicLocalOperatorNorm (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    AlgebraicLocalAlgebra α → ℝ :=
  DirectLimit.lift (localAlgebraMap α) (fun _ A ↦ ‖A‖)
    (fun _ _ h A ↦ (localInclusion_norm h A).symm)

/-- The operator norm of a canonical finite-region representative is its matrix operator norm.

Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
@[simp]
lemma algebraicLocalOperatorNorm_localObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    algebraicLocalOperatorNorm α (localObservable α Λ A) = ‖A‖ :=
  rfl

/-- The operator norm on the algebraic local algebra. -/
noncomputable instance instNormAlgebraicLocalAlgebra (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] :
    Norm (AlgebraicLocalAlgebra α) where
  norm := algebraicLocalOperatorNorm α

/-- The canonical inclusion of a finite-region local algebra preserves the operator norm.

Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
@[simp]
lemma norm_localObservable (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (Λ : Finset ℤ)
    (A : LocalAlgebra α Λ) :
    ‖localObservable α Λ A‖ = ‖A‖ :=
  rfl

private lemma algebraicLocalOperatorNorm_nonneg (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (A : AlgebraicLocalAlgebra α) : 0 ≤ ‖A‖ := by
  induction A using DirectLimit.induction with
  | _ Λ A =>
      change 0 ≤ ‖A‖
      exact norm_nonneg A

private lemma algebraicLocalOperatorNorm_smul (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (c : ℂ) (A : AlgebraicLocalAlgebra α) : ‖c • A‖ = ‖c‖ * ‖A‖ := by
  induction A using DirectLimit.induction with
  | _ Λ A =>
      change ‖c • A‖ = ‖c‖ * ‖A‖
      exact norm_smul c A

private lemma algebraicLocalOperatorNorm_add_le (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (A B : AlgebraicLocalAlgebra α) : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := by
  induction A, B using DirectLimit.induction₂ with
  | _ Λ A B =>
      rw [DirectLimit.add_def]
      change ‖A + B‖ ≤ ‖A‖ + ‖B‖
      exact norm_add_le A B

private lemma algebraicLocalOperatorNorm_eq_zero_iff (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (A : AlgebraicLocalAlgebra α) : ‖A‖ = 0 ↔ A = 0 := by
  induction A using DirectLimit.induction with
  | _ Λ A =>
      change ‖A‖ = 0 ↔ localObservable α Λ A = 0
      constructor
      · rw [norm_eq_zero]
        rintro rfl
        exact map_zero (localObservable α Λ)
      · intro hA
        calc
          ‖A‖ = ‖localObservable α Λ A‖ := rfl
          _ = ‖(0 : AlgebraicLocalAlgebra α)‖ := congrArg norm hA
          _ = ‖localObservable α Λ (0 : LocalAlgebra α Λ)‖ := by rw [map_zero]
          _ = ‖(0 : LocalAlgebra α Λ)‖ := rfl
          _ = 0 := norm_zero

private theorem algebraicLocalNormedSpaceCore (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] :
    NormedSpace.Core ℂ (AlgebraicLocalAlgebra α) where
  norm_nonneg := algebraicLocalOperatorNorm_nonneg α
  norm_smul := algebraicLocalOperatorNorm_smul α
  norm_triangle := algebraicLocalOperatorNorm_add_le α
  norm_eq_zero_iff := algebraicLocalOperatorNorm_eq_zero_iff α

noncomputable instance instNormedAddCommGroupAlgebraicLocalAlgebra (α : Type*) [Fintype α]
    [DecidableEq α] [Nonempty α] :
    NormedAddCommGroup (AlgebraicLocalAlgebra α) :=
  NormedAddCommGroup.ofCore (algebraicLocalNormedSpaceCore α)

private lemma algebraicLocalOperatorNorm_mul_le (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (A B : AlgebraicLocalAlgebra α) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  induction A, B using DirectLimit.induction₂ with
  | _ Λ A B =>
      rw [DirectLimit.mul_def]
      change ‖A * B‖ ≤ ‖A‖ * ‖B‖
      exact norm_mul_le A B

/-- The algebraic local algebra with its representative operator norm is a normed ring.

No completeness claim is made.
Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
noncomputable instance instNormedRingAlgebraicLocalAlgebra (α : Type*) [Fintype α]
    [DecidableEq α] [Nonempty α] :
    NormedRing (AlgebraicLocalAlgebra α) where
  dist_eq _ _ := rfl
  norm_mul_le := algebraicLocalOperatorNorm_mul_le α

/-- The algebraic local algebra with its representative operator norm is a normed complex
algebra.

No completeness claim is made.
Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
noncomputable instance instNormedAlgebraAlgebraicLocalAlgebra (α : Type*) [Fintype α]
    [DecidableEq α] [Nonempty α] :
    NormedAlgebra ℂ (AlgebraicLocalAlgebra α) where
  norm_smul_le c A := by
    induction A using DirectLimit.induction with
    | _ Λ A =>
        rw [DirectLimit.smul_def]
        change ‖c • A‖ ≤ ‖c‖ * ‖A‖
        exact (norm_smul c A).le

/-- The representative operator norm satisfies the C-star identity on the algebraic local
algebra, before completion.

Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
lemma norm_star_mul_self (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (A : AlgebraicLocalAlgebra α) :
    ‖star A * A‖ = ‖A‖ * ‖A‖ := by
  induction A using DirectLimit.induction with
  | _ Λ A =>
      rw [DirectLimit.star_def, DirectLimit.mul_def]
      change ‖star A * A‖ = ‖A‖ * ‖A‖
      exact CStarRing.norm_star_mul_self

/-- The normed star ring underlying the algebraic local algebra satisfies the C-star axiom.
It need not be complete.

Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
instance instCStarRingAlgebraicLocalAlgebra (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] :
    CStarRing (AlgebraicLocalAlgebra α) where
  norm_mul_self_le A := (norm_star_mul_self α A).ge

/-- Every canonical map from a finite region into the local algebra is an operator-norm
isometry.

Source: arXiv:1703.09188, Appendix, lines 2292--2296. -/
lemma localObservable_isometry (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (Λ : Finset ℤ) :
    Isometry (localObservable α Λ) := by
  exact AddMonoidHomClass.isometry_of_norm (localObservable α Λ) (norm_localObservable α Λ)

end SpinChain
