/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.SkolemNoether
public import TNLean.PEPS.Tensor.Network.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The gauge matrix of an isomorphism of insertion algebras

An algebra isomorphism between the full matrix algebras of insertions on one edge forces equal
bond dimensions and, by Skolem--Noether, is conjugation by an invertible matrix. The file also
records the transport of invertible matrices along an equality of bond dimensions and their
transposes.

Source: arXiv:1804.04964, Section 3, lines 560--586.
-/

@[expose] public section

section

open ManyBody (Edge)

open scoped Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- The edge matrix-algebra isomorphism determines the bond dimension on that
edge and is realized as conjugation by an invertible edge matrix.

Source: arXiv:1804.04964, Section 3, lines 560--586. After the three-site
injective-chain argument constructs the algebra isomorphism $\varphi : X \mapsto Y$
between edge insertions, the source proves that it is an isomorphism between
full matrix algebras. It then concludes that the two matrix sizes agree and
writes $Y = Z_e X Z_e^{-1}$ for an invertible edge matrix $Z_e$. -/
theorem edgeGaugeFromInsertionAlgebraIsomorphism (A B : Tensor G d) (e : Edge G)
    (φ : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ ≃ₐ[ℂ]
      Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) :
    ∃ hEdge : A.bondDim e = B.bondDim e,
      ∃ Z : GL (Fin (B.bondDim e)) ℂ,
        ∀ X : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ,
          φ X = (Z : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) *
              Matrix.reindexAlgEquiv ℂ ℂ (finCongr hEdge) X *
              ((Z⁻¹ : GL (Fin (B.bondDim e)) ℂ) :
                Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) :=
  Matrix.matrixAlgEquiv_inner_of_fin φ

end PEPS
end TNLean

end

section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Transport an invertible matrix across an equality of finite index sizes. -/
noncomputable def glReindex {m n : ℕ} (h : m = n) :
    GL (Fin m) ℂ ≃* GL (Fin n) ℂ :=
  Units.mapEquiv (Matrix.reindexAlgEquiv ℂ ℂ (finCongr h)).toRingEquiv.toMulEquiv

/-- The matrix of a transported invertible matrix is the reindexed matrix. -/
theorem glReindex_coe {m n : ℕ} (h : m = n) (Z : GL (Fin m) ℂ) :
    (↑(glReindex h Z) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.reindexAlgEquiv ℂ ℂ (finCongr h) (↑Z : Matrix (Fin m) (Fin m) ℂ) :=
  rfl

/-- Transporting an invertible matrix across two successive index-size equalities is transporting
across their composite. -/
theorem glReindex_glReindex {m n k : ℕ} (h₁ : m = n) (h₂ : n = k) (Z : GL (Fin m) ℂ) :
    glReindex h₂ (glReindex h₁ Z) = glReindex (h₁.trans h₂) Z := by
  subst h₁
  subst h₂
  rfl

/-- The transpose of an invertible matrix, packaged as an invertible matrix. The
inverse is the transpose of the inverse, since transposition is an
anti-homomorphism. -/
def glTranspose {m : ℕ} (X : GL (Fin m) ℂ) : GL (Fin m) ℂ where
  val := (↑X : Matrix (Fin m) (Fin m) ℂ)ᵀ
  inv := (↑X⁻¹ : Matrix (Fin m) (Fin m) ℂ)ᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]

/-- The matrix of `glTranspose X` is the transpose of the matrix of `X`. -/
theorem glTranspose_coe {m : ℕ} (X : GL (Fin m) ℂ) :
    (↑(glTranspose X) : Matrix (Fin m) (Fin m) ℂ) =
      (↑X : Matrix (Fin m) (Fin m) ℂ)ᵀ :=
  rfl

/-- The matrix of `(glTranspose X)⁻¹` is the transpose of the inverse of `X`. -/
theorem glTranspose_inv_coe {m : ℕ} (X : GL (Fin m) ℂ) :
    (↑(glTranspose X)⁻¹ : Matrix (Fin m) (Fin m) ℂ) =
      (↑X⁻¹ : Matrix (Fin m) (Fin m) ℂ)ᵀ := by
  rw [Matrix.GeneralLinearGroup.coe_inv, glTranspose_coe,
    ← Matrix.transpose_nonsing_inv, Matrix.GeneralLinearGroup.coe_inv]

/-- Transport of an invertible matrix across a reflexive index-size equality is the identity. -/
theorem glReindex_self {m : ℕ} (h : m = m) (Z : GL (Fin m) ℂ) :
    glReindex h Z = Z := by
  ext : 1
  rw [glReindex_coe]
  simp

/-- Packaged transposition commutes with index transport. -/
theorem glTranspose_glReindex {m n : ℕ} (h : m = n) (Z : GL (Fin m) ℂ) :
    glTranspose (glReindex h Z) = glReindex h (glTranspose Z) := by
  ext : 1
  rw [glTranspose_coe, glReindex_coe, glReindex_coe, glTranspose_coe]
  exact Matrix.transpose_reindex _ _ _

/-- The inverse of the packaged transpose is the packaged transpose of the inverse. -/
theorem glTranspose_inv {m : ℕ} (Z : GL (Fin m) ℂ) :
    (glTranspose Z)⁻¹ = glTranspose Z⁻¹ := by
  ext : 1
  rw [glTranspose_inv_coe, glTranspose_coe]

/-- Packaged transposition is an involution. -/
theorem glTranspose_glTranspose {m : ℕ} (Z : GL (Fin m) ℂ) :
    glTranspose (glTranspose Z) = Z := by
  ext : 1
  rw [glTranspose_coe, glTranspose_coe, Matrix.transpose_transpose]

end PEPS
end TNLean

end
