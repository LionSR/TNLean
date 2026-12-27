/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Sites

/-!
# The two projectors for a physical Schmidt label

Take an arbitrary orthonormal eigenbasis of the prefix marginal `A Aᴴ`.
For a basis projector `P` of eigenvalue `p`, the mirror on the suffix
is `(Aᴴ P A)ᵀ / p`, with the zero projection at a zero eigenvalue.
The transpose matters for complex states.
-/

@[expose] public section

noncomputable section

open Finset Matrix InnerProductSpace
open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires.Schmidt

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A rank-one matrix in physical coordinates. -/
def proj (u : EuclideanSpace ℂ m) := vecMulVec u.ofLp (star u.ofLp)

private theorem pair_self (u : EuclideanSpace ℂ m) (hu : ‖u‖ = 1) :
    u.ofLp ⬝ᵥ star u.ofLp = 1 := by
  rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hu]
  simp

theorem proj_trace (u : EuclideanSpace ℂ m) (hu : ‖u‖ = 1) : (proj u).trace = 1 := by
  rw [proj, trace_vecMulVec, pair_self u hu]

theorem proj_star (u : EuclideanSpace ℂ m) (hu : ‖u‖ = 1) : IsStarProjection (proj u) := by
  constructor
  · rw [IsIdempotentElem, proj, vecMulVec_mul_vecMulVec, dotProduct_comm, pair_self u hu, one_smul]
  · change (proj u)ᴴ = _
    rw [proj, conjTranspose_vecMulVec, star_star]

theorem sum_proj [DecidableEq m] (u : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) :
    ∑ i, proj (u i) = 1 := by
  apply mulVec_injective
  funext x
  rw [one_mulVec, sum_mulVec]
  have h := u.sum_repr (WithLp.toLp 2 x)
  apply_fun WithLp.ofLp at h
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct] at h
  refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) h
  rw [proj, vecMulVec_mulVec, dotProduct_comm]
  ext j
  simp [mul_comm]

/-- Mirror label, including the zero-probability case. -/
def mirror (A : Matrix m n ℂ) (P : Matrix m m ℂ) (p : ℝ) :=
  ((p : ℂ)⁻¹ • (Aᴴ * P * A))ᵀ

omit [Fintype n] in
theorem mirror_shape (A : Matrix m n ℂ) (u : EuclideanSpace ℂ m) (p : ℝ) :
    ∃ v w : n → ℂ, mirror A (proj u) p = vecMulVec v w := by
  rw [mirror, proj, mul_vecMulVec, vecMulVec_mul, ← smul_vecMulVec, transpose_vecMulVec]
  exact ⟨_, _, rfl⟩

variable {A : Matrix m n ℂ} {P : Matrix m m ℂ} {p : ℝ}

/-- The two physical projections produce precisely the same vector when
applied to the unfiltered wire. -/
theorem mirror_eq (h : IsStarProjection P) (he : A * Aᴴ * P = (p : ℂ) • P) :
    A * (mirror A P p)ᵀ = P * A := by
  have he' : P * (A * Aᴴ) = (p : ℂ) • P := by
    have hc := congrArg Matrix.conjTranspose he
    have hp : Pᴴ = P := h.isSelfAdjoint.star_eq
    simpa [conjTranspose_mul, hp] using hc
  by_cases hp : p = 0
  · subst p
    have hz : P * A = 0 := by
      rw [← self_mul_conjTranspose_eq_zero, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc A, ← Matrix.mul_assoc, he']
      simp
    rw [hz, mirror]
    simp
  rw [mirror, transpose_transpose, Matrix.mul_smul, ← Matrix.mul_assoc A,
    ← Matrix.mul_assoc, he, Matrix.smul_mul, inv_smul_smul₀ (by exact_mod_cast hp)]

theorem mirror_star (h : IsStarProjection P) (he : A * Aᴴ * P = (p : ℂ) • P) :
    IsStarProjection (mirror A P p) := by
  have hp : Pᴴ = P := h.isSelfAdjoint.star_eq
  have hh : (Aᴴ * P * A).IsHermitian := by
    change (Aᴴ * P * A)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, hp, conjTranspose_conjTranspose, Matrix.mul_assoc]
  constructor
  · have hm := mirror_eq h he
    rw [mirror, transpose_transpose] at hm
    rw [IsIdempotentElem, mirror, ← transpose_mul, Matrix.smul_mul, Matrix.mul_assoc, hm,
      ← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ, h.isIdempotentElem.eq]
  · exact (hh.smul (k := (p : ℂ)⁻¹) (by simp [IsSelfAdjoint])).transpose

theorem proj_eigen {ρ : Matrix m m ℂ} [DecidableEq m] (hρ : ρ.IsHermitian) (i : m) :
    ρ * proj (hρ.eigenvectorBasis i) =
      (hρ.eigenvalues i : ℂ) • proj (hρ.eigenvectorBasis i) := by
  rw [proj, mul_vecMulVec, ← smul_vecMulVec]
  have hi := hρ.mulVec_eigenvectorBasis i
  rw [← Complex.coe_smul] at hi
  rw [hi]

end TNLean.MPS.AreaLaw.FilteredWires.Schmidt

end
