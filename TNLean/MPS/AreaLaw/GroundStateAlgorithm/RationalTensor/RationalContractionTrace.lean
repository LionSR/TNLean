/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.RationalArithmeticTrace
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.RationalContraction

/-!
# Arithmetic records for sequential rational coefficient contraction

Each scalar product records its rational operations in their evaluation order.
Every intermediate row is stored as a finite vector before the next site is
processed. Replacing the operation list by its length gives exactly the existing
counted contraction, so its correctness and arithmetic count apply without a
second counting argument. Zero-padding accommodates varying bond dimensions,
and the scalar cap and the empty chain are included.

## References

These concrete arithmetic records support the finite-precision analysis of
the contractions used in LVV, arXiv:1307.5143v1, Claim 2.7.
-/

@[expose] public section

open BoundarySDP

namespace TNLean.MPS.AreaLaw

namespace RationalContractionTrace

open RationalArithmeticTrace

/-- Evaluate a scalar product in increasing coordinate order, recording each
complex multiplication followed by its addition to the previous partial sum. -/
def dot : (D : ℕ) → (Fin D → ℚ × ℚ) → (Fin D → ℚ × ℚ) → Arithmetic (ℚ × ℚ)
  | 0, _, _ => pure (0, 0)
  | D + 1, v, w => do
    let previous ← dot D (fun i ↦ v i.castSucc) (fun i ↦ w i.castSucc)
    let term ← complexMul (v (Fin.last D)) (w (Fin.last D))
    complexAdd previous term

/-- Evaluating every entry of a finite vector adds the recorded operation counts
of its entries. -/
theorem vectorOfFnM_value_length {α : Type} {D c : ℕ}
    (f : Fin D → Arithmetic α) (v : Fin D → α)
    (h : ∀ i, (f i).run.1 = v i ∧ (f i).run.2.length = c) :
    (Vector.ofFnM f).run.1 = Vector.ofFn v ∧ (Vector.ofFnM f).run.2.length = D * c := by
  induction D with
  | zero =>
    rw [Vector.ofFnM_zero, run_pure]
    exact ⟨by ext i hi; omega, by simp⟩
  | succ D ih =>
    obtain ⟨hv, hlen⟩ :=
      ih (fun i ↦ f i.castSucc) (fun i ↦ v i.castSucc) (fun i ↦ h i.castSucc)
    obtain ⟨hlastv, hlastl⟩ := h (Fin.last D)
    rw [Vector.ofFnM_succ, Vector.ofFn_succ]
    simp only [run_bind, run_pure, hv, hlastv, List.length_append, hlen, hlastl,
      List.length_nil, add_zero]
    exact ⟨rfl, by simp [Nat.add_mul]⟩

/-- Evaluate and store every entry of the next row before returning its
coordinate function. All scalar-product operation lists are retained. -/
def rowMul {D : ℕ} (v : Fin D → ℚ × ℚ)
    (A : RationalRectMatrixCode (Fin D) (Fin D)) : Arithmetic (Fin D → ℚ × ℚ) := do
  let row ← Vector.ofFnM fun j ↦ dot D v (fun i ↦ A i j)
  pure fun j ↦ row[j.val]

/-- Propagate the stored row sequentially, recording the operations at each
site before proceeding to the remaining suffix. -/
def rowProduct {D : ℕ} (v : Fin D → ℚ × ℚ)
    (As : List (RationalRectMatrixCode (Fin D) (Fin D))) :
    Arithmetic (Fin D → ℚ × ℚ) :=
  match As with
  | [] => pure v
  | A :: As => do
    let next ← rowMul v A
    rowProduct next As

/-- Contract the sequentially propagated row at a specified boundary
coordinate and multiply by the rational scalar cap. -/
def contract {D : ℕ} (cap : ℚ × ℚ) (v : Fin D → ℚ × ℚ)
    (As : List (RationalRectMatrixCode (Fin D) (Fin D))) (j : Fin D) :
    Arithmetic (ℚ × ℚ) := do
  let row ← rowProduct v As
  complexMul cap (row j)

/-- Evaluate one coefficient of rational open-chain data with its full
operation record. The varying bond spaces are padded in the same way as in
the counted evaluator. -/
def coefficientOfRationalParameters {q D n : ℕ} (A : OBCChainTensor q D n)
    (cap : ℚ × ℚ) (P : OBCChainTensor.ParameterIndex A → ℚ × ℚ)
    (σ : Fin n → Fin q) : Arithmetic (ℚ × ℚ) :=
  contract cap (fun a : Fin D ↦ if a.val = 0 then (1, 0) else 0)
    (List.ofFn fun p : Fin n ↦ OBCChainTensor.zeroPadRationalParameters A P p (σ p))
    ⟨0, A.bondBound_pos⟩

/-- The recorded scalar product has the usual rational value and performs
exactly eight operations per coordinate. -/
theorem dot_value_length (D : ℕ) (v w : Fin D → ℚ × ℚ) :
    (dot D v w).run.1 = ∑ i, RationalComplexCode.mul (v i) (w i) ∧
      (dot D v w).run.2.length = 8 * D := by
  induction D with
  | zero =>
    rw [dot, run_pure]
    exact ⟨by simp, by simp⟩
  | succ D ih =>
    obtain ⟨hv, hlen⟩ := ih (fun i ↦ v i.castSucc) (fun i ↦ w i.castSucc)
    simp only [dot, run_bind, hv, run_complexMul, run_complexAdd, List.length_append, hlen,
      List.length_cons, List.length_nil]
    refine ⟨?_, by omega⟩
    rw [Fin.sum_univ_castSucc]
    rfl

/-- The traced materialized row has the ordinary rational value and performs
exactly `8D²` recorded rational operations. -/
theorem rowMul_value_length {D : ℕ} (v : Fin D → ℚ × ℚ)
    (A : RationalRectMatrixCode (Fin D) (Fin D)) :
    (rowMul v A).run.1 = RationalRectMatrixCode.rowMul v A ∧
      (rowMul v A).run.2.length = 8 * D ^ 2 := by
  obtain ⟨hv, hlen⟩ := vectorOfFnM_value_length
    (fun j : Fin D ↦ dot D v (fun i ↦ A i j))
    (fun j ↦ ∑ i, RationalComplexCode.mul (v i) (A i j))
    (fun j ↦ dot_value_length D v (fun i ↦ A i j))
  simp only [rowMul, run_bind, run_pure, hv, Vector.getElem_ofFn, List.length_append, hlen,
    List.length_nil, add_zero]
  exact ⟨rfl, by simp [pow_two, Nat.mul_assoc, Nat.mul_comm]⟩

/-- The traced propagation has the sequential rational value and performs
exactly `8nD²` recorded rational operations for a list of length `n`. -/
theorem rowProduct_value_length {D : ℕ} (v : Fin D → ℚ × ℚ)
    (As : List (RationalRectMatrixCode (Fin D) (Fin D))) :
    (rowProduct v As).run.1 = RationalRectMatrixCode.rowProduct v As ∧
      (rowProduct v As).run.2.length = 8 * As.length * D ^ 2 := by
  induction As generalizing v with
  | nil =>
    rw [rowProduct, run_pure, RationalRectMatrixCode.rowProduct_nil]
    exact ⟨rfl, by simp⟩
  | cons A As ih =>
    obtain ⟨hmv, hml⟩ := rowMul_value_length v A
    obtain ⟨hpv, hpl⟩ := ih (RationalRectMatrixCode.rowMul v A)
    simp only [rowProduct, run_bind, hmv, hpv, List.length_append, hml, hpl,
      RationalRectMatrixCode.rowProduct_cons, List.length_cons, true_and]
    ring

/-- The boundary contraction has the sequential rational value and its final
cap contributes exactly six recorded rational operations. -/
theorem contract_value_length {D : ℕ} (cap : ℚ × ℚ) (v : Fin D → ℚ × ℚ)
    (As : List (RationalRectMatrixCode (Fin D) (Fin D))) (j : Fin D) :
    (contract cap v As j).run.1 =
        RationalComplexCode.mul cap (RationalRectMatrixCode.rowProduct v As j) ∧
      (contract cap v As j).run.2.length = 8 * As.length * D ^ 2 + 6 := by
  obtain ⟨hpv, hpl⟩ := rowProduct_value_length v As
  simp only [contract, run_bind, hpv, run_complexMul, List.length_append, hpl, List.length_cons,
    List.length_nil, true_and]

/-- The actual traced open-chain coefficient has the sequential rational value
and exactly `8nD²+6` recorded operations, including at length zero. -/
theorem coefficientOfRationalParameters_value_length {q D n : ℕ}
    (A : OBCChainTensor q D n) (cap : ℚ × ℚ)
    (P : OBCChainTensor.ParameterIndex A → ℚ × ℚ) (σ : Fin n → Fin q) :
    (coefficientOfRationalParameters A cap P σ).run.1 =
        OBCChainTensor.coefficientOfRationalParameters A cap P σ ∧
      (coefficientOfRationalParameters A cap P σ).run.2.length = 8 * n * D ^ 2 + 6 := by
  simpa only [coefficientOfRationalParameters, OBCChainTensor.coefficientOfRationalParameters,
    List.length_ofFn] using contract_value_length cap
    (fun a : Fin D ↦ if a.val = 0 then (1, 0) else 0)
    (List.ofFn fun p : Fin n ↦ OBCChainTensor.zeroPadRationalParameters A P p (σ p))
    ⟨0, A.bondBound_pos⟩

/-- Decoding the returned value gives the actual open-chain physical
coefficient, multiplied by the decoded scalar cap. -/
theorem decode_coefficientOfRationalParameters {q D n : ℕ}
    (A : OBCChainTensor q D n) (cap : ℚ × ℚ)
    (P : OBCChainTensor.ParameterIndex A → ℚ × ℚ)
    (hP : ∀ e, decodeRationalComplex (P e) = OBCChainTensor.parameters A e)
    (σ : Fin n → Fin q) :
    decodeRationalComplex (coefficientOfRationalParameters A cap P σ).run.1 =
      decodeRationalComplex cap * A.coeff σ := by
  rw [(coefficientOfRationalParameters_value_length A cap P σ).1]
  exact OBCChainTensor.decode_coefficientOfRationalParameters A cap P hP σ

end RationalContractionTrace

end TNLean.MPS.AreaLaw
