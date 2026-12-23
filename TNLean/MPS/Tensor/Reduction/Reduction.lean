/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import QICLean.Algebra.Matrix.ComplexOfRing
import TNLean.MPS.Tensor.Defs
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Rectangular reductions of matrix product state tensors

This file introduces the source-facing notion of a reduction between MPS
tensors of possibly different bond dimensions.  The existence theorem of
Molnár--Ge--Schuch--Cirac, arXiv:1706.07329v2, Proposition 20, is separate from
the definition below.
-/

universe u v₁ v₂

/-- A positive power of an element of a nonunital subalgebra lies in it. -/
theorem NonUnitalSubalgebra.pow_mem_of_pos
    {R A : Type*} [CommSemiring R] [Semiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A]
    (S : NonUnitalSubalgebra R A) {x : A} (hx : x ∈ S)
    {N : ℕ} (hN : 0 < N) : x ^ N ∈ S := by
  cases N with
  | zero => omega
  | succ N =>
      clear hN
      induction N with
      | zero => simpa using hx
      | succ N ih => simpa [pow_succ] using S.mul_mem ih hx

namespace MPTensor

variable {α : Type u} {β₁ : Type v₁} {β₂ : Type v₂}
  [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]

/-- A rectangular reduction from `B` to `A` consists of matrices `V,W` with
$VW=1$ which intertwine every virtual word:
$V B^{\mathbf a} W=A^{\mathbf a}$.  The word clause includes the empty word.

Source: Molnár--Ge--Schuch--Cirac, arXiv:1706.07329v2, Definition following
Proposition 20, `cornerproblem.tex` lines 3137--3139; the equations are stated
at lines 3129--3132, and the empty-word equation is made explicit at lines
3934--3938. -/
def IsReduction (B : MPTensor α β₂) (A : MPTensor α β₁)
    (V : Matrix β₁ β₂ ℂ) (W : Matrix β₂ β₁ ℂ) : Prop :=
  V * W = 1 ∧
    ∀ w : List α, V * Kraus.evalWord B w * W = Kraus.evalWord A w

namespace IsReduction

variable {B : MPTensor α β₂} {A : MPTensor α β₁}
  {V : Matrix β₁ β₂ ℂ} {W : Matrix β₂ β₁ ℂ}

/-- The two rectangular matrices in a reduction have product one on the target
bond space. -/
theorem mul_eq_one (h : IsReduction B A V W) : V * W = 1 := h.1

/-- A reduction intertwines every word, including the empty word. -/
theorem evalWord (h : IsReduction B A V W) (w : List α) :
    V * Kraus.evalWord B w * W = Kraus.evalWord A w := h.2 w

/-- The empty-word instance of the intertwining equation. -/
theorem evalWord_nil (h : IsReduction B A V W) :
    V * Kraus.evalWord B [] * W = Kraus.evalWord A [] := h.2 []

/-- Scaling both tensors by the same scalar preserves a rectangular reduction. -/
theorem smul (h : IsReduction B A V W) (c : ℂ) :
    IsReduction (fun i => c • B i) (fun i => c • A i) V W := by
  refine ⟨h.mul_eq_one, fun w => ?_⟩
  simp only [Kraus.evalWord_smul, Matrix.mul_smul, Matrix.smul_mul, h.evalWord]

/-- Reciprocal scalar rescaling: scaling `W` by a nonzero `β` and `V` by
$\beta^{-1}$ again gives a rectangular reduction from `B` to `A`.

Under the identification $F^<=V$, $F^>=W$ of the fusion tensors of a pair with
the two matrices of a reduction, this is the scalar gauge freedom
$F^>\mapsto\beta F^>$, $F^<\mapsto\beta^{-1}F^<$ of arXiv:2502.20257,
`eq:scalar_fus_ten`, `main.tex` lines 1500--1504.  The statement is that a
reciprocal rescaling of a reduction is again a reduction; that every reduction
from `B` to `A` arises this way is a separate claim and is not asserted. -/
theorem reciprocal_smul (h : IsReduction B A V W) {β : ℂ} (hβ : β ≠ 0) :
    IsReduction B A (β⁻¹ • V) (β • W) := by
  refine ⟨?_, fun w ↦ ?_⟩
  · simp (disch := exact hβ) only [matrix_reciprocal_smul, h.mul_eq_one]
  · simp (disch := exact hβ) only [matrix_reciprocal_smul, h.evalWord]

/-- A reduction whose target is scaled by `c` intertwines an unscaled source
word with `c` to the word length times the corresponding unscaled target word.

This is the explicit corrected relation in MGSC18, Proposition 20,
`eq:mgsc18_reduction_proportionality_corrected_word_relation`; see
`docs/paper-gaps/mgsc18_reduction_proportionality_scalar.tex`, lines 96--120. -/
theorem evalWord_smul_target {c : ℂ}
    (h : IsReduction B (fun i => c • A i) V W) (w : List α) :
    V * Kraus.evalWord B w * W = (c ^ w.length) • Kraus.evalWord A w := by
  simpa only [Kraus.evalWord_smul] using h.evalWord w

/-- A rectangular reduction cannot increase the bond dimension: the target
bond dimension is at most the source bond dimension. -/
theorem bondDim_le {D₁ D₂ : ℕ} {B : MPTensor α (Fin D₂)} {A : MPTensor α (Fin D₁)}
    {V : Matrix (Fin D₁) (Fin D₂) ℂ} {W : Matrix (Fin D₂) (Fin D₁) ℂ}
    (h : IsReduction B A V W) : D₁ ≤ D₂ :=
  (rankCondition_iff_matrix.mp (inferInstance : RankCondition ℂ))
    D₂ D₁ W V h.mul_eq_one

/-- It is enough to state the all-word intertwining equation: its empty-word
case recovers $VW=1$. -/
theorem iff_forall_evalWord :
    IsReduction B A V W ↔
      ∀ w : List α, V * Kraus.evalWord B w * W = Kraus.evalWord A w := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    simpa using h []

/-- Three local identities already force a rectangular reduction: the caps
multiply to one, every single letter compresses as $VB^iW=A^i$, and every
ordered pair of letters absorbs the reinserted projection, $B^iWVB^j=B^iB^j$.
The all-word intertwining equation then follows by induction on the word,
peeling one letter and splitting the caps off the two factors. -/
theorem of_local_compression (hVW : V * W = 1)
    (hletter : ∀ i, V * B i * W = A i)
    (hinsert : ∀ i j, B i * W * V * B j = B i * B j) :
    IsReduction B A V W := by
  refine ⟨hVW, fun w ↦ ?_⟩
  induction w with
  | nil => simp [hVW]
  | cons i w ih =>
      cases w with
      | nil => simpa using hletter i
      | cons j w =>
          calc
            V * Kraus.evalWord B (i :: j :: w) * W =
                V * ((B i * W * V * B j) * Kraus.evalWord B w) * W := by
              rw [Kraus.evalWord_cons, Kraus.evalWord_cons, hinsert i j]
              simp [Matrix.mul_assoc]
            _ = (V * B i * W) * (V * Kraus.evalWord B (j :: w) * W) := by
              simp [Matrix.mul_assoc]
            _ = A i * Kraus.evalWord A (j :: w) := by rw [hletter i, ih]
            _ = Kraus.evalWord A (i :: j :: w) := rfl

end IsReduction

/-- Local reduction identities remain valid after applying a ring homomorphism to every
entry. The conclusion includes all words, including the empty word. -/
theorem isReduction_complexOfRing_of_local_compression {R : Type*} [CommRing R] (f : R →+* ℂ)
    (B : α → Matrix β₂ β₂ R) (A : α → Matrix β₁ β₁ R)
    (V : Matrix β₁ β₂ R) (W : Matrix β₂ β₁ R)
    (hVW : V * W = 1) (hletter : ∀ i, V * B i * W = A i)
    (hinsert : ∀ i j, B i * W * V * B j = B i * B j) :
    IsReduction (fun i ↦ Matrix.complexOfRing f (B i)) (fun i ↦ Matrix.complexOfRing f (A i))
      (Matrix.complexOfRing f V) (Matrix.complexOfRing f W) := by
  apply IsReduction.of_local_compression
  · rw [← Matrix.complexOfRing_mul, hVW, Matrix.complexOfRing_one]
  · intro i
    simp only [← Matrix.complexOfRing_mul, hletter]
  · intro i j
    simp only [← Matrix.complexOfRing_mul, hinsert]

end MPTensor

namespace Matrix

open scoped Kronecker

/-- Entrywise ring maps preserve the Kronecker products in fusion and action reductions. -/
theorem complexOfRing_kronecker {R : Type*} [CommRing R] (f : R →+* ℂ) {m n p q : Type*}
    (X : Matrix m n R) (Y : Matrix p q R) :
    complexOfRing f (X ⊗ₖ Y) = complexOfRing f X ⊗ₖ complexOfRing f Y := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [complexOfRing_apply, Matrix.kronecker_apply, map_mul]

end Matrix
