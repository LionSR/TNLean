/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.RationalContractionTrace

/-!
# Arithmetic counts for sequential rational tensor contraction

The counted evaluator is obtained directly by erasing the operation trace of
`RationalContractionTrace` to its arithmetic count (`Multiplicative ℕ`). Complex
addition uses two rational operations, complex multiplication uses six, and each
intermediate row is evaluated in full before the next matrix is applied.
-/

@[expose] public section

open BoundarySDP

namespace TNLean.MPS.AreaLaw

namespace RationalContractionCost

open RationalArithmeticTrace (erase run_erase)

/-- Rational computations together with their accumulated arithmetic count. -/
abbrev Arithmetic := WriterT (Multiplicative ℕ) Id

/-- One rational addition with its arithmetic count. -/
def rationalAdd (x y : ℚ) : Arithmetic ℚ := erase (RationalArithmeticTrace.rationalAdd x y)

/-- One rational subtraction with its arithmetic count. -/
def rationalSub (x y : ℚ) : Arithmetic ℚ := erase (RationalArithmeticTrace.rationalSub x y)

/-- One rational multiplication with its arithmetic count. -/
def rationalMul (x y : ℚ) : Arithmetic ℚ := erase (RationalArithmeticTrace.rationalMul x y)

/-- Complex addition performed as two counted rational additions. -/
def complexAdd (x y : ℚ × ℚ) : Arithmetic (ℚ × ℚ) :=
  erase (RationalArithmeticTrace.complexAdd x y)

/-- Complex multiplication performed as four counted rational multiplications,
one subtraction, and one addition. -/
def complexMul (x y : ℚ × ℚ) : Arithmetic (ℚ × ℚ) :=
  erase (RationalArithmeticTrace.complexMul x y)

/-- The counted complex addition has the usual rational value and uses exactly
two rational operations. -/
@[simp] theorem run_complexAdd (x y : ℚ × ℚ) :
    (complexAdd x y).run = (RationalComplexCode.add x y, Multiplicative.ofAdd 2) := rfl

/-- The counted complex multiplication has the usual rational value and uses
exactly six rational operations. -/
@[simp] theorem run_complexMul (x y : ℚ × ℚ) :
    (complexMul x y).run = (RationalComplexCode.mul x y, Multiplicative.ofAdd 6) := rfl

/-- The value and accumulated count of a sequential composition. -/
@[simp] theorem run_bind {α β : Type} (x : Arithmetic α) (f : α → Arithmetic β) :
    (x >>= f).run =
      ((f x.run.1).run.1, x.run.2 * (f x.run.1).run.2) := rfl

/-- Returning an already computed value performs no arithmetic operation. -/
@[simp] theorem run_pure {α : Type} (x : α) :
    (pure x : Arithmetic α).run = (x, Multiplicative.ofAdd 0) := rfl

/-- Evaluate a complex scalar product from left to right, starting with zero. -/
def dot (D : ℕ) (v w : Fin D → ℚ × ℚ) : Arithmetic (ℚ × ℚ) :=
  erase (RationalContractionTrace.dot D v w)

/-- A scalar product over `D` complex coordinates performs exactly `8D`
rational operations and returns the usual rational scalar product. -/
@[simp] theorem run_dot (D : ℕ) (v w : Fin D → ℚ × ℚ) :
    (dot D v w).run =
      (∑ i, RationalComplexCode.mul (v i) (w i), Multiplicative.ofAdd (8 * D)) := by
  have h := RationalContractionTrace.dot_value_length D v w
  rw [dot, run_erase, h.1, h.2]

/-- Evaluating every entry of a finite vector adds the counts of its entries.
Here each entry has the same prescribed count. -/
theorem run_vectorOfFnM {α : Type} {D c : ℕ}
    (f : Fin D → Arithmetic α) (v : Fin D → α)
    (h : ∀ i, (f i).run = (v i, Multiplicative.ofAdd c)) :
    (Vector.ofFnM f).run = (Vector.ofFn v, Multiplicative.ofAdd (D * c)) := by
  induction D with
  | zero => simp [Vector.ofFnM_zero]; rfl
  | succ D ih =>
    rw [Vector.ofFnM_succ]
    simp only [run_bind, ih (fun i ↦ f i.castSucc) (fun i ↦ v i.castSucc)
      (fun i ↦ h i.castSucc), h, run_pure]
    rw [Vector.ofFn_succ]
    congr 1
    change D * c + c + 0 = (D + 1) * c
    simp [Nat.add_mul]

/-- Evaluate every entry of a row-matrix product once and store the row before
returning its coordinate function. -/
def rowMul {D : ℕ} (v : Fin D → ℚ × ℚ)
    (A : RationalRectMatrixCode (Fin D) (Fin D)) : Arithmetic (Fin D → ℚ × ℚ) :=
  erase (RationalContractionTrace.rowMul v A)

/-- The stored row has the ordinary rational value and its evaluation performs
exactly `8D²` rational operations. -/
@[simp] theorem run_rowMul {D : ℕ} (v : Fin D → ℚ × ℚ)
    (A : RationalRectMatrixCode (Fin D) (Fin D)) :
    (rowMul v A).run =
      (RationalRectMatrixCode.rowMul v A, Multiplicative.ofAdd (8 * D ^ 2)) := by
  have h := RationalContractionTrace.rowMul_value_length v A
  rw [rowMul, run_erase, h.1, h.2]

/-- Propagate the stored row through a list of site matrices, performing and
counting each row multiplication before evaluating the next site. -/
def rowProduct {D : ℕ} (v : Fin D → ℚ × ℚ)
    (As : List (RationalRectMatrixCode (Fin D) (Fin D))) :
    Arithmetic (Fin D → ℚ × ℚ) :=
  erase (RationalContractionTrace.rowProduct v As)

/-- The counted row propagation agrees with sequential rational contraction and
performs exactly `8nD²` rational operations for a list of length `n`. -/
@[simp] theorem run_rowProduct {D : ℕ} (v : Fin D → ℚ × ℚ)
    (As : List (RationalRectMatrixCode (Fin D) (Fin D))) :
    (rowProduct v As).run =
      (RationalRectMatrixCode.rowProduct v As,
        Multiplicative.ofAdd (8 * As.length * D ^ 2)) := by
  have h := RationalContractionTrace.rowProduct_value_length v As
  rw [rowProduct, run_erase, h.1, h.2]

/-- Return one contracted coordinate and multiply it by the rational scalar cap. -/
def contract {D : ℕ} (cap : ℚ × ℚ) (v : Fin D → ℚ × ℚ)
    (As : List (RationalRectMatrixCode (Fin D) (Fin D))) (j : Fin D) :
    Arithmetic (ℚ × ℚ) :=
  erase (RationalContractionTrace.contract cap v As j)

/-- The final scalar multiplication adds exactly six rational operations to
the sequential contraction count. -/
@[simp] theorem run_contract {D : ℕ} (cap : ℚ × ℚ) (v : Fin D → ℚ × ℚ)
    (As : List (RationalRectMatrixCode (Fin D) (Fin D))) (j : Fin D) :
    (contract cap v As j).run =
      (RationalComplexCode.mul cap (RationalRectMatrixCode.rowProduct v As j),
        Multiplicative.ofAdd (8 * As.length * D ^ 2 + 6)) := by
  have h := RationalContractionTrace.contract_value_length cap v As j
  rw [contract, run_erase, h.1, h.2]

/-- Evaluate one physical coefficient of rational open-chain tensor data while
counting the rational operations in its sequential contraction. -/
def coefficientOfRationalParameters {q D n : ℕ} (A : OBCChainTensor q D n)
    (cap : ℚ × ℚ) (P : OBCChainTensor.ParameterIndex A → ℚ × ℚ)
    (σ : Fin n → Fin q) : Arithmetic (ℚ × ℚ) :=
  erase (RationalContractionTrace.coefficientOfRationalParameters A cap P σ)

/-- The counted coefficient evaluator returns the actual sequential rational
coefficient and performs exactly `8nD²+6` rational arithmetic operations.
Only rational additions, subtractions, and multiplications are counted. -/
@[simp] theorem run_coefficientOfRationalParameters {q D n : ℕ}
    (A : OBCChainTensor q D n) (cap : ℚ × ℚ)
    (P : OBCChainTensor.ParameterIndex A → ℚ × ℚ) (σ : Fin n → Fin q) :
    (coefficientOfRationalParameters A cap P σ).run =
      (OBCChainTensor.coefficientOfRationalParameters A cap P σ,
        Multiplicative.ofAdd (8 * n * D ^ 2 + 6)) := by
  have h := RationalContractionTrace.coefficientOfRationalParameters_value_length A cap P σ
  rw [coefficientOfRationalParameters, run_erase, h.1, h.2]

end RationalContractionCost

namespace RationalArithmeticTrace

/-- Erasing a recorded addition gives the counted addition. -/
@[simp] theorem erase_rationalAdd (x y : ℚ) :
    erase (rationalAdd x y) = RationalContractionCost.rationalAdd x y := rfl

/-- Erasing a recorded subtraction gives the counted subtraction. -/
@[simp] theorem erase_rationalSub (x y : ℚ) :
    erase (rationalSub x y) = RationalContractionCost.rationalSub x y := rfl

/-- Erasing a recorded multiplication gives the counted multiplication. -/
@[simp] theorem erase_rationalMul (x y : ℚ) :
    erase (rationalMul x y) = RationalContractionCost.rationalMul x y := rfl

/-- Erasing the recorded complex addition gives the counted program. -/
@[simp] theorem erase_complexAdd (x y : ℚ × ℚ) :
    erase (complexAdd x y) = RationalContractionCost.complexAdd x y := rfl

/-- Erasing the recorded complex multiplication gives the counted program. -/
@[simp] theorem erase_complexMul (x y : ℚ × ℚ) :
    erase (complexMul x y) = RationalContractionCost.complexMul x y := rfl

end RationalArithmeticTrace

namespace RationalContractionTrace

open RationalArithmeticTrace

/-- Erasing the scalar-product record gives the counted evaluator. -/
@[simp] theorem erase_dot (D : ℕ) (v w : Fin D → ℚ × ℚ) :
    erase (dot D v w) = RationalContractionCost.dot D v w := rfl

/-- Erasing the materialized-row record gives the counted evaluator. -/
@[simp] theorem erase_rowMul {D : ℕ} (v : Fin D → ℚ × ℚ)
    (A : RationalRectMatrixCode (Fin D) (Fin D)) :
    erase (rowMul v A) = RationalContractionCost.rowMul v A := rfl

/-- Erasure preserves sequential propagation through every site. -/
@[simp] theorem erase_rowProduct {D : ℕ} (v : Fin D → ℚ × ℚ)
    (As : List (RationalRectMatrixCode (Fin D) (Fin D))) :
    erase (rowProduct v As) = RationalContractionCost.rowProduct v As := rfl

/-- Erasure includes the final scalar-cap multiplication. -/
@[simp] theorem erase_contract {D : ℕ} (cap : ℚ × ℚ) (v : Fin D → ℚ × ℚ)
    (As : List (RationalRectMatrixCode (Fin D) (Fin D))) (j : Fin D) :
    erase (contract cap v As j) = RationalContractionCost.contract cap v As j := rfl

/-- Erasing the coefficient record gives the counted coefficient evaluator. -/
@[simp] theorem erase_coefficientOfRationalParameters {q D n : ℕ}
    (A : OBCChainTensor q D n) (cap : ℚ × ℚ)
    (P : OBCChainTensor.ParameterIndex A → ℚ × ℚ) (σ : Fin n → Fin q) :
    erase (coefficientOfRationalParameters A cap P σ) =
      RationalContractionCost.coefficientOfRationalParameters A cap P σ := rfl

end RationalContractionTrace

end TNLean.MPS.AreaLaw
